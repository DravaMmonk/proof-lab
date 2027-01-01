"""Package the editable course and its reproducible Lean workspaces."""
import json
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[2]
levels = root / 'dist/levels'
generated = root / 'dist/generated'


def archive(filename, entries):
    with ZipFile(generated / filename, 'w') as output:
        for name, path in entries:
            data = path.read_bytes() if isinstance(path, Path) else path
            output.writestr(ZipInfo(name), data, ZIP_DEFLATED)


def bundle():
    files = ['index.json', *json.loads((levels / 'index.json').read_text())]
    if len(set(files)) != len(files) or set(files) != {
        p.relative_to(levels).as_posix() for p in levels.rglob('*.json')
    }:
        raise ValueError('The manifest must list every level exactly once')
    generated.mkdir(exist_ok=True)
    # Archive the playable course, including the new exercises and restrictions.
    # The source bank contains retired tasks and has its own verification order.
    course = json.loads((generated / 'course.json').read_text())
    # Group by the playable series. An older proof can move to a different
    # subject, and new player-built tasks can occur anywhere on the route.
    folders = {}
    for name in files[1:]:
        item = json.loads((levels / name).read_text())
        series = item['series']['id']
        folder = Path(name).parent
        if folders.setdefault(series, folder) != folder:
            raise ValueError(f'Inconsistent source folders for series {series}')

    def filename(level):
        return (folders[level['series']['id']] / (level['id'] + '.json')).as_posix()

    def encode(value):
        return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()

    manifest = [filename(level) for level in course]
    if len(set(manifest)) != len(course):
        raise ValueError('Duplicate playable level')
    archive('proof-levels-v2.zip', [
        ('levels/index.json', encode(manifest)),
        *(('levels/' + name, encode(level)) for name, level in zip(manifest, course)),
        ('README.md', root / 'docs/levels-guide.md'),
    ])
    pins = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']
    archive('lean-check.zip', [
        ('README.md', root / 'docs/lean-replay.md'),
        *((name, root / name) for name in pins),
        *((name, generated / name) for name in ('References.lean', 'verification.json', 'Workshop.lean',
                                                               'workshop-check.json', 'frontier-check.json')),
        *(('frontier/' + name, root / 'lean/frontier' / name) for name in pins),
        ('frontier/Frontier.lean', generated / 'Frontier.lean'),
    ])


if __name__ == '__main__':
    bundle()
