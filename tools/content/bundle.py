"""Package the editable course and its two reproducible Lean workspaces."""
import json
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[2]
levels = root / 'dist/levels'
generated = root / 'dist/generated'


def archive(filename, entries):
    with ZipFile(generated / filename, 'w') as output:
        for name, path in entries:
            output.writestr(ZipInfo(name), path.read_bytes(), ZIP_DEFLATED)


def bundle():
    files = ['index.json', *json.loads((levels / 'index.json').read_text())]
    if len(set(files)) != len(files) or set(files) != {
        p.relative_to(levels).as_posix() for p in levels.rglob('*.json')
    }:
        raise ValueError('The manifest must list every level exactly once')
    generated.mkdir(exist_ok=True)
    archive('proof-levels-v2.zip', [
        *(('levels/' + name, levels / name) for name in files),
        ('README.md', root / 'docs/levels-guide.md'),
    ])
    pins = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']
    archive('lean-check.zip', [
        ('README.md', root / 'docs/lean-replay.md'),
        *((name, root / name) for name in pins),
        *((name, generated / name) for name in ('References.lean', 'verification.json', 'frontier-check.json')),
        *(('frontier/' + name, root / 'lean/frontier' / name) for name in pins),
        ('frontier/Frontier.lean', generated / 'Frontier.lean'),
    ])


if __name__ == '__main__':
    bundle()
