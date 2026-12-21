"""Package the ordered course without rewriting any authored puzzles."""
import json
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[2]
levels = root / 'dist/levels'


def bundle():
    files = ['index.json', *json.loads((levels / 'index.json').read_text())]
    if len(set(files)) != len(files) or set(files) != {
        p.relative_to(levels).as_posix() for p in levels.rglob('*.json')
    }:
        raise ValueError('The manifest must list every level exactly once')
    archive = root / 'dist/generated/proof-levels-v2.zip'
    archive.parent.mkdir(exist_ok=True)
    with ZipFile(archive, 'w') as output:
        for name in files:
            output.writestr(ZipInfo('levels/' + name), (levels / name).read_bytes(), ZIP_DEFLATED)
        output.writestr(ZipInfo('README.md'), (root / 'docs/levels-guide.md').read_bytes(), ZIP_DEFLATED)


if __name__ == '__main__':
    bundle()
