"""Prepare an isolated Lake project for a source version. Never overwrite an existing checkout."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import shutil

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('version',choices=['ch23','proofs','ch04','ch05'])
key = parser.parse_args().version
profile = json.loads((root/'data/profiles.json').read_bytes())[key]
hashes = {x['path']:x['sha256'] for x in json.loads((root/'data/sources.json').read_bytes())}
out = root/'.replay'/key
if out.exists():
    raise SystemExit(f'{out} already exists. Use it or rename it first.')
out.mkdir(parents=True)
for module, rel in profile['modules'].items():
    if not re.fullmatch(r"[\w']+(?:\.[\w']+)*",module):
        raise SystemExit(module)
    data = (root/rel).read_bytes()
    if sha256(data).hexdigest()!=hashes[rel]:
        raise SystemExit(rel)
    dst = out/'src'/(module.replace('.','/')+'.lean')
    dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_bytes(data)
for name in ['lake-manifest.json','lean-toolchain']:
    shutil.copyfile(root/name,out/name)
config = (root/'lakefile.toml').read_text(encoding='utf8').split('globs =')[0]
if key in {'ch23','proofs'}:
    config = config.replace('[leanOptions]\nautoImplicit = false\n','')
config += 'globs = '+json.dumps(sorted(profile['modules']),indent=2)+'\n'
(out/'lakefile.toml').write_text(config,encoding='utf8')
print(f"Prepared {len(profile['modules'])} modules in {out}")
