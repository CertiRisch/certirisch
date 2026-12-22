#!/usr/bin/env python3
"""Rewrite only the commits that are new since the previous release, on top of the published public history
(the lead, 2026-12-21, after Preview.3's first public copy was not a fast-forward of Preview.2's).

Usage: rewrite_incremental.py REPO COMMIT PREV_MAP OUT_MAP EXEC_IDS
  REPO      a git repository holding the private history and the published public history's objects
  COMMIT    the private commit to publish (a descendant of the previous release's source commit)
  PREV_MAP  the previous release's map (notes/pre-release/maps/<release>.txt): `private public` per line, with
            `source_main <id>` and `public_main <id>` in its `#` header
  OUT_MAP   written: `private public` for every new commit (`0000…` for a pruned one)
  EXEC_IDS  notes/pre-release/exec_ids.py: the commit ids a commit's own scripts/test_preflight.sh replays
Prints the new public main.

Every commit in the previous map keeps its published id: the new commits are written on top of those commits, their
parents mapped through the previous map. Each new commit, in topological order:
  - its tree without any path `sources/…/*.pdf` (the full rewrite's `--path-glob 'sources/*.pdf'`, `*` matching `/`);
  - in its files, each id its own scripts/test_preflight.sh replays (exec_ids.py on that commit's copy, so the
    rewrite of a commit depends only on the commit and its ancestors, never on later history) written as its public
    id, at the same length, as a whole word (P3);
  - in its message, an abbreviated or full commit id translated to the public id at the same length **only when it
    names one of this commit's own ancestors** (whose public id is fixed before this commit is written); every other
    id is left as it is. So the translation does not depend on the order commits are processed in (the full rewrite's
    filter-repo translated any id it had already processed: Preview.3's first copy translated one that Preview.2's
    had not);
  - its other header lines (author, committer, encoding) as they are; signatures dropped, as by filter-repo;
  - pruned, like filter-repo, when filtering left it empty (a non-merge commit whose tree became its parent's): its
    children take its parents.
"""
import re, subprocess, sys, tempfile, os

PRUNED = '0' * 40


def git(repo, *a, data=None, env=None):
    e = dict(os.environ, **(env or {}))
    r = subprocess.run(['git', '-C', repo, *a], input=data, capture_output=True, env=e)
    if r.returncode != 0:
        raise SystemExit(f"rewrite_incremental: git {' '.join(a[:3])} failed: {r.stderr.decode(errors='replace')[:300]}")
    return r.stdout


def gits(repo, *a, **k):
    return git(repo, *a, **k).decode().strip()


def ok(repo, *a):
    return subprocess.run(['git', '-C', repo, *a], capture_output=True).returncode == 0


def main():
    repo, commit, prev_path, out_path, exec_ids = sys.argv[1:]
    commit = gits(repo, 'rev-parse', '--verify', commit + '^{commit}')
    prev, head = {}, ''
    for line in open(prev_path):
        if line.startswith('#'):
            head += line
            continue
        f = line.split()
        if len(f) == 2:
            prev[f[0]] = f[1]
    src = re.search(r'source_main ([0-9a-f]{40})', head)
    pubm = re.search(r'public_main ([0-9a-f]{40})', head)
    if not (src and pubm):
        raise SystemExit('rewrite_incremental: the previous map names no source_main/public_main')
    src, pubm = src.group(1), pubm.group(1)
    if prev.get(src) != pubm:
        raise SystemExit('rewrite_incremental: the previous map does not map its source_main to its public_main')
    if not ok(repo, 'merge-base', '--is-ancestor', src, commit):
        raise SystemExit(f'rewrite_incremental: {commit} does not descend from the previous release ({src})')
    if not ok(repo, 'cat-file', '-e', pubm + '^{commit}'):
        raise SystemExit(f'rewrite_incremental: the published public main {pubm} is not in {repo}')
    new = gits(repo, 'rev-list', '--topo-order', '--reverse', commit, '^' + src).split()
    pub = dict(prev)
    # each commit's replayed ids (from its own test_preflight.sh), as spelled, and their full private ids
    ids_of_blob, full_of, blob_new = {}, {}, {}

    def replayed(c, td):
        r = subprocess.run(['git', '-C', repo, 'rev-parse', '-q', '--verify', c + ':scripts/test_preflight.sh'],
                           capture_output=True)
        if r.returncode != 0:
            return ()
        b = r.stdout.decode().strip()
        if b not in ids_of_blob:
            f = os.path.join(td, 'test_preflight.sh')
            open(f, 'wb').write(git(repo, 'cat-file', 'blob', b))
            o = subprocess.run([sys.executable, exec_ids, '--repo', repo, f], capture_output=True, text=True)
            if o.returncode != 0:
                raise SystemExit(f'rewrite_incremental: exec_ids.py failed on {c}: {o.stderr[:200]}')
            ids_of_blob[b] = tuple(sorted({l.rsplit(':', 1)[1] for l in o.stdout.split() if l}))
        for i in ids_of_blob[b]:
            if i not in full_of:
                full_of[i] = gits(repo, 'rev-parse', '--verify', i + '^{commit}')
        return ids_of_blob[b]
    out = []

    def resolve(p):
        q = pub.get(p)
        if q is None:
            raise SystemExit(f'rewrite_incremental: parent {p} is neither published nor new')
        if q != PRUNED:
            return [q]
        res = []
        for pp in gits(repo, 'rev-list', '--parents', '-n', '1', p).split()[1:]:
            for r in resolve(pp):
                if r not in res:
                    res.append(r)
        return res

    with tempfile.TemporaryDirectory() as td:
        idx = os.path.join(td, 'index')
        # an empty work tree: update-index needs one, though only the index is used (no file is read or written)
        os.mkdir(os.path.join(td, 'wt'))
        env = {'GIT_INDEX_FILE': idx, 'GIT_WORK_TREE': os.path.join(td, 'wt')}
        for c in new:
            raw = git(repo, 'cat-file', 'commit', c)
            hdr, _, msg = raw.partition(b'\n\n')
            lines = hdr.split(b'\n')
            parents = [l.split()[1].decode() for l in lines if l.startswith(b'parent ')]
            # the tree: read the private tree, drop the PDFs under sources/, rewrite the replayed ids in files
            ids = replayed(c, td)
            idre = re.compile(r'\b(' + '|'.join(map(re.escape, ids)) + r')\b') if ids else None
            git(repo, 'read-tree', c, env=env)
            ent = git(repo, 'ls-files', '-s', '-z', env=env).split(b'\0')
            drop, upd = [], []
            for e in ent:
                if not e:
                    continue
                meta, path = e.split(b'\t', 1)
                mode, sha, _ = meta.split()
                p = path.decode(errors='surrogateescape')
                if p.startswith('sources/') and p.endswith('.pdf'):
                    drop.append(path)
                    continue
                if idre is None or mode not in (b'100644', b'100755'):
                    continue
                s = sha.decode()
                key = (s, ids)
                if key not in blob_new:
                    data = git(repo, 'cat-file', 'blob', s)
                    t = data.decode('utf-8', errors='surrogateescape')
                    if idre.search(t):
                        t2 = idre.sub(lambda m: pub[full_of[m.group(1)]][:len(m.group(1))]
                                      if pub.get(full_of[m.group(1)], PRUNED) != PRUNED else m.group(1), t)
                        blob_new[key] = gits(repo, 'hash-object', '-w', '--stdin',
                                             data=t2.encode('utf-8', errors='surrogateescape'))
                    else:
                        blob_new[key] = s
                if blob_new[key] != s:
                    upd.append(mode + b' ' + blob_new[key].encode() + b'\t' + path)
            if drop:
                git(repo, 'update-index', '--force-remove', '-z', '--stdin', data=b'\0'.join(drop) + b'\0', env=env)
            if upd:
                git(repo, 'update-index', '-z', '--index-info', data=b'\0'.join(upd) + b'\0', env=env)
            tree = gits(repo, 'write-tree', env=env)
            mparents = []
            for p in parents:
                for r in resolve(p):
                    if r not in mparents:
                        mparents.append(r)
            # pruned: a non-merge commit that filtering made empty (its private tree differed from its parent's)
            if len(parents) == 1 and len(mparents) == 1:
                ptree = gits(repo, 'rev-parse', mparents[0] + '^{tree}')
                if tree == ptree and gits(repo, 'rev-parse', c + '^{tree}') != gits(repo, 'rev-parse', parents[0] + '^{tree}'):
                    pub[c] = PRUNED
                    out.append(f'{c} {PRUNED}')
                    continue
            # the message: ids of this commit's own ancestors, translated
            text = msg.decode('utf-8', errors='surrogateescape')

            def tr(m):
                tok = m.group(0)
                r = subprocess.run(['git', '-C', repo, 'rev-parse', '-q', '--verify', tok + '^{commit}'],
                                   capture_output=True)
                if r.returncode != 0:
                    return tok
                f = r.stdout.decode().strip()
                q = pub.get(f)
                if f == c or q is None or q == PRUNED or not ok(repo, 'merge-base', '--is-ancestor', f, c):
                    return tok
                return q[:len(tok)]
            text = re.sub(r'\b[0-9a-f]{7,40}\b', tr, text)
            keep, skip = [], False
            for l in lines:
                if skip and l.startswith(b' '):
                    continue
                skip = l.startswith(b'gpgsig') or l.startswith(b'mergetag')
                if skip or l.startswith(b'tree ') or l.startswith(b'parent '):
                    continue
                keep.append(l)
            obj = (b'tree ' + tree.encode() + b'\n' + b''.join(b'parent ' + p.encode() + b'\n' for p in mparents)
                   + b'\n'.join(keep) + b'\n\n' + text.encode('utf-8', errors='surrogateescape'))
            pub[c] = gits(repo, 'hash-object', '-t', 'commit', '-w', '--stdin', data=obj)
            out.append(f'{c} {pub[c]}')
    with open(out_path, 'w') as fh:
        fh.write('\n'.join(out) + ('\n' if out else ''))
    top = resolve(commit)
    if len(top) != 1:
        raise SystemExit('rewrite_incremental: the new main is pruned into a merge of several commits')
    print(top[0])


if __name__ == '__main__':
    main()
