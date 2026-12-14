"""Check the published files and source relationships without running Lean."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((ROOT / 'data' / (name + '.json')).read_bytes())


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def imports(text):
    # The archived modules use one import per line. Ignore nested block comments.
    while '/-' in text:
        stripped = re.sub(r'/-(?:(?!/-|-/)[\s\S])*?-/',' ',text)
        if stripped == text:
            break
        text = stripped
    return re.findall(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\s]+)',text,re.M)


def main():
    sources = read('sources')
    summary = read('publication-summary')
    profiles = read('profiles')
    index = {x['path']: x for x in sources}
    check(len(index) == len(sources) == len({x['sha256'] for x in sources})
          == summary['unique_sources'], 'Duplicate or incomplete inventory')
    sums = ''.join(f"{x['sha256']}  {x['path']}\n" for x in sources)
    check(sums == (ROOT/'SOURCE-SHA256SUMS').read_text(encoding='utf8'), 'Checksum list differs')
    lake = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf8'))
    lib = lake['lean_lib'][0]
    check(lib['globs'] == sorted(profiles['main']['modules']), 'Lake module list differs')
    lock = json.loads((ROOT/'lake-manifest.json').read_bytes())
    pin = next(x['rev'] for x in lock['packages'] if x['name'] == 'mathlib')
    check(pin == lake['require'][0]['rev'] == summary['mathlib'], 'Mathlib pin differs')
    check((ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v'+summary['lean'], 'Lean version differs')
    found, edges, pages = set(), defaultdict(list), {}
    for folder, dirs, names in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {'.git','.lake','.replay','__pycache__'}]
        for name in names:
            p = Path(folder)/name
            rel = p.relative_to(ROOT).as_posix()
            check(p.suffix.lower() in {'.lean','.md','.json','.py','.toml','.yml','.txt','.license',''}, rel)
            b = p.read_bytes()
            text = b.decode('utf-8-sig')
            check(not re.search(r'(?i)(?:\b[A-Z]:[\\/]|/home/|/Users/|github_pat_[\w]{20,}|gh[pousr]_[A-Za-z0-9]{30,}|-----BEGIN (?:OPENSSH |RSA )?PRIVATE KEY-----)',text) if p.suffix!='.py' else True, rel)
            if p.suffix == '.md':
                pages[rel] = text
            if p.suffix == '.lean':
                found.add(rel)
                x = index[rel]
                check(sha256(b).hexdigest() == x['sha256'] and len(b) == x['bytes']
                      and len(text.splitlines()) == x['lines'],rel)
                edges[rel] = imports(text)
    check(found == set(index), 'Missing source')
    check(sum(x['lines'] for x in sources) == summary['source_lines'], 'Line count differs')
    expected = [{'source': p, 'imports': i} for p in sorted(edges) for i in edges[p]]
    check(sorted(read('import-relations'),key=lambda x:x['source']) == expected, 'Imports differ')
    for k, profile in profiles.items():
        modules = profile['modules']
        check(len(modules) == summary['module_counts'][k], k)
        check(set(profile['entries']) <= set(modules), k)
        missing = set()
        for m,p in modules.items():
            check(index[p]['module']==m and k in index[p]['profiles'],p)
            if k == 'main':
                check(p == lib['srcDir']+'/'+m.replace('.','/')+'.lean',p)
            missing.update(i for i in edges[p] if i.split('.')[0] not in {'Mathlib','Lean'} and i not in modules)
        check(sorted(missing) == profile['missing'], f'{k} missing {missing}')
        check(not missing or (k=='ch01' and all(i.startswith('CodexAIGCVoisin') for i in missing)), k)
    items = read('statement-relations')
    steps = read('proof-steps')
    check(len(items)==len({x['id'] for x in items})==414 and sum(bool(x['number']) for x in items)==386, 'Item counts')
    check(len(steps)==146, 'Proof-step count')
    for rows, k, line, count in [(items,'ch23','line',607),(steps,'proofs','source_line',210)]:
        names = set()
        for row in rows:
            for a in row['anchors']:
                p = profiles[k]['modules'][a['module']]
                check(p==a['path'] and index[p]['sha256']==a['source_sha256'],p)
                check(0 < a[line] <= index[p]['lines'],p)
                names.add(a['qualified_name'])
        check(len(names)==count,k)
    for file,body in pages.items():
        for target in re.findall(r'\]\(([^)]+)\)',body):
            if target.startswith('https://'):
                continue
            path, _, part = target.partition('#')
            dest = Path(os.path.normpath((ROOT/file).parent/path)) if path else ROOT/file
            rel = dest.relative_to(ROOT).as_posix()
            check(rel in found or dest.exists(), f'{file}: {target}')
            if part.startswith('L') and part[1:].isdigit():
                check(0 < int(part[1:]) <= index[rel]['lines'],target)
            elif part:
                check(f'id="{part}"' in pages[rel],target)
    print(f'PASS: {len(found)} Lean files, {len(expected)} imports, {len(items)} items, {len(steps)} proof steps')
    print('Chapter 1 has external Voisin dependencies. Lean proofs were not run.')


if __name__ == '__main__':
    main()
