"""Read-only CRC and SHA-256 checks. This never runs or extracts archive content."""
import hashlib
from pathlib import Path
import posixpath
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(stream):
    h = hashlib.sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b''):
        h.update(block)
    return h.hexdigest()


def verify(path):
    with ZipFile(path) as archive:
        names = set(archive.namelist())
        require(len(names) == len(archive.infolist()), 'duplicate member')
        hashes = {}
        for name in sorted(names):
            require(not name.startswith('/') and '..' not in name.split('/'), name)
            with archive.open(name) as stream:
                hashes[name] = digest(stream)  # also checks CRC at end of stream
        manifests = {s for s in names if s.endswith('/SHA256SUMS')}
        require(manifests, path)
        checked = set()
        for manifest in manifests:
            for entry in archive.read(manifest).decode().splitlines():
                expected, relative = entry.split(None, 1)
                name = posixpath.normpath(posixpath.join(posixpath.dirname(manifest),
                                                       relative.lstrip('*')))
                require(hashes.get(name) == expected, name)
                checked.add(name)
        if path.name == 'sunflower-research-review.zip':
            name = 'multiplicity-four.zip'
            with (ROOT / name).open('rb') as f:
                require(hashes[name] == digest(f), name)
            checked.add(name)
        require(names == checked | manifests, names - checked - manifests)
        print(path.name, len(names), 'members,', len(manifests), 'manifests OK')


if __name__ == '__main__':
    files = set()
    for entry in (ROOT / 'SHA256SUMS').read_text().splitlines():
        expected, name = entry.split(None, 1)
        require(Path(name).name == name, name)
        with (ROOT / name).open('rb') as f:
            require(digest(f) == expected, name)
        if name.endswith('.zip'):
            files.add(ROOT / name)
    require(files == set(ROOT.glob('*.zip')) and len(files) == 11, 'archive inventory')
    for path in sorted(files):
        verify(path)
