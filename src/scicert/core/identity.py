from importlib.resources import files
import json
from .codec import digest,raw_digest
from .errors import require

def build_identity():
    root=files('scicert');entries={}
    def visit(directory,prefix=''):
        for item in sorted(directory.iterdir(),key=lambda x:x.name):
            name=prefix+item.name
            if item.is_dir() and item.name!='__pycache__':visit(item,name+'/')
            elif item.name.endswith(('.py','.json','.ebnf','.lean','.sci')):entries[name]=raw_digest(item.read_bytes())
    visit(root);return digest(entries)
def registry_manifest():
    root = files('scicert.spec')
    manifest = json.loads(root.joinpath('registry.json').read_text())
    for name, expected in manifest['components'].items():
        require(raw_digest(root.joinpath(name).read_bytes()) == expected, 'REGISTRY_INTEGRITY')
    return manifest


def registry_identity():
    return digest(registry_manifest())
