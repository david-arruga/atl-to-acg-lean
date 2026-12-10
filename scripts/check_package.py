#!/usr/bin/env python3
"""Check a source distribution without accessing its original Git history.

This verifies packaging and integrity, not mathematical proofs. Python 3.11+.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib
from urllib.parse import unquote, urlsplit


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inside(root: Path, relative: str) -> Path:
    path = root / relative
    if path.is_symlink() or not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"Path escapes the distribution: {relative}")
    return path


def check_sources(root: Path, record: dict) -> int:
    expected = record['files']
    for relative, digest in expected.items():
        path = inside(root, relative)
        if not path.is_file() or sha256(path) != digest:
            raise ValueError(f"Missing or changed verification input: {relative}")
    actual = {str(p.relative_to(root)) for base in record['source_roots']
              for p in inside(root, base).rglob('*.lean')}
    wanted = {p for p in expected if p.endswith('.lean')}
    if actual != wanted:
        raise ValueError(f"Lean inventory mismatch: extra={sorted(actual-wanted)}, missing={sorted(wanted-actual)}")
    return len(actual)


def check_dependencies(root: Path, record: dict, used: bool = False) -> int:
    lock = json.loads((root / 'lake-manifest.json').read_text())
    config = tomllib.loads((root / 'lakefile.toml').read_text())
    if lock['packagesDir'] != '.lake/packages':
        raise ValueError('Unexpected public package directory')
    packages = lock['packages']
    public = {p['name']: {'url': p.get('url'), 'rev': p.get('rev')}
              for p in packages if p['type'] == 'git'}
    if public != record['public_dependencies'] or len(public) != sum(p['type'] == 'git' for p in packages):
        raise ValueError('Public dependency URLs or exact revisions changed')
    local = [p for p in packages if p['type'] != 'git']
    if record['component'] == 'model-checker':
        if len(local) != 1 or local[0].get('type') != 'path' or local[0].get('name') != 'ATL_LEAN' or local[0].get('dir') != 'vendor/ATL_LEAN':
            raise ValueError('Compiler must be the bundled local package')
        if config['require'] != [{'name': 'ATL_LEAN', 'path': 'vendor/ATL_LEAN'}]:
            raise ValueError('Unexpected compiler requirement')
        inside(root, 'vendor/ATL_LEAN')
        vendor = json.loads((root / 'vendor/ATL_LEAN/lake-manifest.json').read_text())
        pins = {p['name']: {'url': p.get('url'), 'rev': p.get('rev')} for p in vendor['packages']}
        if pins != public:
            raise ValueError('Compiler and root public dependency pins disagree')
    elif local or config['require'] != [{'name': 'mathlib', 'scope': 'leanprover-community', 'rev': 'v4.33.1'}]:
        raise ValueError('Unexpected compiler package dependencies')
    if used:
        for name, pin in public.items():
            directory = root / '.lake/packages' / name
            proc = subprocess.run(['git', '-C', str(directory), 'rev-parse', 'HEAD'],
                                  text=True, capture_output=True, check=False)
            if proc.returncode or proc.stdout.strip() != pin['rev']:
                raise ValueError(f'Actual public package revision mismatch: {name}')
    return len(public)


def imports(path: Path) -> list[str]:
    # Lean block comments may nest and may contain historical example imports.
    text, out, index, depth = path.read_text(), [], 0, 0
    while index < len(text):
        pair = text[index:index + 2]
        if pair == '/-':
            depth += 1
            out.append('  ')
            index += 2
        elif depth and pair == '-/':
            depth -= 1
            out.append('  ')
            index += 2
        elif not depth and pair == '--':
            end = text.find('\n', index)
            index = len(text) if end < 0 else end
        else:
            out.append(text[index] if not depth or text[index] == '\n' else ' ')
            index += 1
    return re.findall(r'^import\s+([A-Za-z0-9_.]+)', ''.join(out), re.M)


def check_modules(root: Path, record: dict) -> None:
    modules = {}
    for base in record['source_roots']:
        source = root / base
        for path in source.rglob('*.lean'):
            name = '.'.join(path.relative_to(source).with_suffix('').parts)
            if name in modules:
                raise ValueError(f'Duplicate local logical module: {name}')
            modules[name] = path
    for name, path in modules.items():
        for dependency in imports(path):
            if dependency not in modules and dependency.split('.')[0] not in {'Mathlib', 'Batteries', 'Lean', 'Init', 'Std', 'Aesop', 'Qq'}:
                raise ValueError(f'Unresolved declared import: {name} -> {dependency}')
    config = tomllib.loads((root / 'lakefile.toml').read_text())
    if record['component'] == 'compiler':
        expected = {p.stem for p in (root / 'Lean').glob('*.lean')}
        if set(config['defaultTargets']) != expected or {p['name'] for p in config['lean_lib']} != expected:
            raise ValueError('Default targets must cover all compiler library modules')
    else:
        expected = {'Path2.' + p.stem for p in (root / 'Lean/Path2').glob('*.lean')}
        if set(imports(root / 'Lean/Path2.lean')) != expected or config['defaultTargets'] != ['Path2']:
            raise ValueError('Aggregate must import every model-checker proof module')


def anchors(path: Path) -> set[str]:
    result, counts = set(), {}
    for heading in re.findall(r'^#{1,6}\s+(.+?)\s*#*$', path.read_text(), re.M):
        heading = re.sub(r'\[([^]]+)\]\([^)]*\)', r'\1', heading)
        slug = re.sub(r'[^\w\- ]', '', heading.lower()).replace(' ', '-')
        number = counts.get(slug, 0)
        counts[slug] = number + 1
        result.add(slug + (f'-{number}' if number else ''))
    return result


def check_links(root: Path) -> int:
    count = 0
    for path in root.rglob('*.md'):
        if any(part in {'.git', '.lake', 'evidence'} for part in path.relative_to(root).parts):
            continue
        text = re.sub(r'```.*?```', '', path.read_text(), flags=re.S)
        for target in re.findall(r'\[[^]\n]+\]\(([^\s)]+)\)', text):
            url = urlsplit(target)
            if url.scheme or url.netloc:
                continue
            resolved = (path.parent / unquote(url.path)).resolve() if url.path else path
            if not resolved.is_relative_to(root.resolve()) or not resolved.exists():
                raise ValueError(f'Broken local link in {path.relative_to(root)}: {target}')
            if url.fragment and resolved.suffix == '.md' and unquote(url.fragment) not in anchors(resolved):
                raise ValueError(f'Broken heading link in {path.relative_to(root)}: {target}')
            if url.fragment and resolved.suffix == '.lean':
                numbers = re.fullmatch(r'L(\d+)(?:-L(\d+))?', url.fragment)
                if numbers and max(int(x) for x in numbers.groups() if x) > len(resolved.read_text().splitlines()):
                    raise ValueError(f'Invalid source line link: {target}')
            count += 1
    return count


def check_package(root: Path, check_used_dependencies: bool = False) -> dict:
    root = root.resolve()
    manifest = root / 'provenance/source-manifest.json'
    record = json.loads(manifest.read_text())
    sources = check_sources(root, record)
    dependencies = check_dependencies(root, record, check_used_dependencies)
    check_modules(root, record)
    links = check_links(root)
    return {'status': 'PACKAGE_CHECKED_NOT_LEAN_CHECKED', 'lean_files': sources,
            'local_links': links, 'public_dependencies': dependencies,
            'used_public_revisions_checked': check_used_dependencies,
            'source_manifest_sha256': sha256(manifest)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--used-dependencies', action='store_true')
    args = parser.parse_args()
    try:
        print(json.dumps(check_package(args.root, args.used_dependencies), indent=2))
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f'Package check failed: {exc}\n')
