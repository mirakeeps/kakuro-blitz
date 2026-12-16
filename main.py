import os
import sys
from collections import deque
from itertools import combinations

sys.setrecursionlimit(10000)

# ---------- combination tables ----------
# mask: bit d (1<<d) for digit d in 1..9
COMBOS = {}   # (length, sum) -> tuple of masks
UNION = {}    # (length, sum) -> union mask of all combos
for _L in range(1, 10):
    for _digits in combinations(range(1, 10), _L):
        _s = sum(_digits)
        _m = 0
        for _d in _digits:
            _m |= 1 << _d
        COMBOS.setdefault((_L, _s), []).append(_m)
for _k in list(COMBOS):
    COMBOS[_k] = tuple(COMBOS[_k])
    _u = 0
    for _m in COMBOS[_k]:
        _u |= _m
    UNION[_k] = _u

FULL = 0
for _d in range(1, 10):
    FULL |= 1 << _d


def parse_clue(tok):
    # tok contains '\\'; return (down, across) each int or None
    i = tok.find("\\")
    left = tok[:i]
    right = tok[i + 1:]
    # clue numbers are plain ASCII digits; isdigit guards the empty side
    down = int(left) if left.isdigit() else None
    across = int(right) if right.isdigit() else None
    return down, across


def propagate(domains, runs, cell_runs, base_combos=None, seed=None):
    """Worklist propagation. domains: list of masks (0 for non-blank).
    runs: list of (cells_tuple, combos_tuple). cell_runs: per-cell run
    indices. base_combos: per-run combo tuples already filtered against
    a superset of these domains (monotonic reuse in search); seed: run
    indices to start the queue with (default: all runs).
    Returns (domains, per-run filtered combos) or None."""
    domains = domains[:]
    if base_combos is None:
        cur = [combos for _cells, combos in runs]
    else:
        cur = list(base_combos)
    inq = bytearray(len(runs))
    q = deque()
    if seed is None:
        for ri in range(len(runs)):
            q.append(ri)
            inq[ri] = 1
    else:
        for ri in seed:
            if not inq[ri]:
                q.append(ri)
                inq[ri] = 1
    while q:
        ri = q.popleft()
        inq[ri] = 0
        cells = runs[ri][0]
        combos = cur[ri]
        # singleton digits in this run + union of cell domains (the
        # union is combo-independent, so hoist it out of the filter)
        seen_single = 0
        union_d = 0
        for ci in cells:
            d = domains[ci]
            if d == 0:
                return None
            union_d |= d
            if d & (d - 1) == 0:  # singleton
                if seen_single & d:
                    return None  # same digit twice assigned in run
                seen_single |= d
        # filter combos; domains only shrink, so survivors only shrink
        surviving = []
        surviving_union = 0
        for m in combos:
            if seen_single & ~m:
                continue
            if m & ~union_d:
                continue
            ok = True
            for ci in cells:
                if domains[ci] & m == 0:
                    ok = False
                    break
            if not ok:
                continue
            surviving.append(m)
            surviving_union |= m
        if not surviving:
            return None
        if len(surviving) != len(combos):
            cur[ri] = tuple(surviving)
        # narrow cells: intersect with surviving union, and remove
        # singleton digits of other cells in the run
        for ci in cells:
            d = domains[ci]
            nd = d & surviving_union
            if d & (d - 1) != 0:  # not singleton itself
                nd &= ~seen_single
            if nd == 0:
                return None
            if nd != d:
                domains[ci] = nd
                for rj in cell_runs[ci]:
                    if not inq[rj]:
                        q.append(rj)
                        inq[rj] = 1
    return domains, cur


def search(domains, runs, cell_runs, base_combos=None, seed=None):
    res = propagate(domains, runs, cell_runs, base_combos, seed)
    if res is None:
        return None
    domains, cur = res
    # pick MRV unfilled cell
    best = -1
    best_bits = 10
    best_mask = 0
    for i, d in enumerate(domains):
        if d == 0:
            continue
        bc = d.bit_count()
        if bc > 1 and bc < best_bits:
            best = i
            best_bits = bc
            best_mask = d
            if bc == 2:
                break
    if best == -1:
        return domains  # all singletons (or no blanks)
    # try digits; only the runs through the trial cell can be affected
    # first, and the parent's filtered combos stay valid (monotonic)
    m = best_mask
    seed = cell_runs[best]
    while m:
        bit = m & -m
        m ^= bit
        trial = domains[:]
        trial[best] = bit
        res = search(trial, runs, cell_runs, cur, seed)
        if res is not None:
            return res
    return None


def solve_puzzle(grid):
    """grid: list of list of tokens (strings). Returns solved grid tokens."""
    R = len(grid)
    C = max((len(row) for row in grid), default=0)
    if C == 0:
        return []
    # Pad ragged/truncated rows with black cells so indexing is always
    # in range and the output keeps the full rectangular width.
    grid = [row + ["\\"] * (C - len(row)) for row in grid]
    is_blank = [[grid[r][c] == "." for c in range(C)] for r in range(R)]
    runs = []
    run_union = []
    # extract runs from clues
    for r in range(R):
        for c in range(C):
            if is_blank[r][c]:
                continue
            tok = grid[r][c]
            left, sep, right = tok.partition("\\")
            if not sep:
                continue
            down = int(left) if left.isdigit() else None
            across = int(right) if right.isdigit() else None
            if down is not None:
                cells = []
                rr = r + 1
                while rr < R and is_blank[rr][c]:
                    cells.append(rr * C + c)
                    rr += 1
                if cells:
                    key = (len(cells), down)
                    runs.append((tuple(cells), COMBOS.get(key, ())))
                    run_union.append(UNION.get(key, 0))
            if across is not None:
                cells = []
                cc = c + 1
                while cc < C and is_blank[r][cc]:
                    cells.append(r * C + cc)
                    cc += 1
                if cells:
                    key = (len(cells), across)
                    runs.append((tuple(cells), COMBOS.get(key, ())))
                    run_union.append(UNION.get(key, 0))
    n = R * C
    domains = [0] * n
    # per-cell run membership for the worklist
    cell_runs = [[] for _ in range(n)]
    for ri, (cells, _combos) in enumerate(runs):
        for ci in cells:
            cell_runs[ci].append(ri)
    # initial domains: FULL narrowed by the precomputed union mask of
    # each run covering the cell (cells in no run keep FULL)
    for r in range(R):
        for c in range(C):
            if is_blank[r][c]:
                domains[r * C + c] = FULL
    for (cells, combos), u in zip(runs, run_union):
        if not combos:
            continue
        for ci in cells:
            domains[ci] &= u
    solved = search(domains, runs, cell_runs)
    out = []
    for r in range(R):
        row = []
        for c in range(C):
            if is_blank[r][c]:
                d = solved[r * C + c] if solved else 0
                # d is a single bit; digit = bit_position
                row.append(str(d.bit_length() - 1) if d else ".")
            else:
                row.append(grid[r][c])
        out.append(row)
    return out


def solve_text(text):
    puzzles = []
    cur = []
    for line in text.splitlines():
        if line.strip() == "":
            if cur:
                puzzles.append(cur)
                cur = []
        else:
            cur.append(line)
    if cur:
        puzzles.append(cur)
    out_blocks = []
    for lines in puzzles:
        grid = [ln.split() for ln in lines]
        solved = solve_puzzle(grid)
        out_blocks.append("\n".join(" ".join(row) for row in solved))
    if not out_blocks:
        return ""
    return "\n\n".join(out_blocks) + "\n"


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    files = []
    if in_dir and os.path.isdir(in_dir):
        try:
            files = sorted(f for f in os.listdir(in_dir) if f.endswith(".in"))
        except OSError:
            files = []
    if files:
        os.makedirs(out_dir, exist_ok=True)
        for f in files:
            with open(os.path.join(in_dir, f), "r", encoding="utf-8") as fh:
                text = fh.read()
            result = solve_text(text)
            out_name = f[:-3] + ".out"
            with open(os.path.join(out_dir, out_name), "w", encoding="utf-8", newline="\n") as fh:
                fh.write(result)
        return
    # stdin fallback
    data = sys.stdin.read()
    if not data.strip():
        return
    sys.stdout.write(solve_text(data))


if __name__ == "__main__":
    main()
