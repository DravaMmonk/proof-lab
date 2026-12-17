"""Package the published JSON files without regenerating any lessons."""
import json
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED

root = Path(__file__).resolve().parents[2]
levels = root / 'dist/levels'


def location(key):
    if key == 'index':
        return levels / 'index.json'
    series = 'arithmetic' if key.startswith('s2-') else 'foundations'
    return levels / series / (key + '.json')


def read(key):
    return json.loads(location(key).read_text(encoding='utf-8'))


def save(key, data):
    location(key).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


def publish(ids):
    from term_display import configure
    for key in ids:
        level = read(key)
        configure(level)
        save(key, level)
    save('index', [location(key).relative_to(levels).as_posix() for key in ids])
    bundle()


def bundle():
    archive = root / 'dist/generated/proof-levels-v2.zip'
    archive.parent.mkdir(exist_ok=True)
    with ZipFile(archive, 'w', compression=ZIP_DEFLATED) as output:
        for name in ['index.json', *read('index')]:
            output.write(levels / name, 'levels/' + name)
        output.write(root / 'docs/levels-guide.md', 'README.md')


if __name__ == '__main__':
    bundle()
