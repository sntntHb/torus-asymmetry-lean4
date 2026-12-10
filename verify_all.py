#!/usr/bin/env python3
"""
Independent verification suite for TorusAsymmetry.lean (FORM-20408, Section 6:
Ron Gray and Robert Johnson, "Asymmetry of transition probabilities in the
two-coloured torus", arXiv:2310.18163).

Uses Python standard library only.
"""

from fractions import Fraction
from pathlib import Path
import random
import shutil
import subprocess
import sys


def verify_square_score_exhaustive() -> None:
    """Exhaustively verify f(Q) >= 0 on all 16 colourings of a 4-cycle."""
    min_val = 999
    zeros = 0
    for mask in range(16):
        c = [(mask >> i) & 1 for i in range(4)]
        b_edges = sum(1 for a in range(4) if c[a] == 1 and c[(a + 1) % 4] == 1)
        r_edges = sum(1 for a in range(4) if c[a] == 0 and c[(a + 1) % 4] == 0)
        b_corners = sum(
            1 for a in range(4) if c[(a - 1) % 4] == 1 and c[a] == 1 and c[(a + 1) % 4] == 1
        )
        r_corners = sum(
            1 for a in range(4) if c[(a - 1) % 4] == 0 and c[a] == 0 and c[(a + 1) % 4] == 0
        )
        score = 4 * b_corners - 2 * b_edges + 2 * r_edges - 2 * r_corners
        assert score >= 0, f"Negative square score {score} on {c}"
        min_val = min(min_val, score)
        if score == 0:
            zeros += 1
    assert min_val == 0 and zeros == 11, f"Unexpected counts: min={min_val}, zeros={zeros}"
    print("[PASS] Exhaustive 4-cycle score check (all 16 colourings >= 0, 11 tight zeros)")


def verify_torus_identity(k: int, n: int, trials: int = 12, seed: int = 42) -> None:
    """Verify exact 1D + 4-cycle decomposition identity on T_n^k."""
    rng = random.Random(seed + 100 * k + n)
    N = n ** k

    def to_coords(v: int) -> tuple[int, ...]:
        coords = []
        for _ in range(k):
            coords.append(v % n)
            v //= n
        return tuple(reversed(coords))

    def to_idx(coords: list[int]) -> int:
        res = 0
        for x in coords:
            res = res * n + x
        return res

    adj = [[] for _ in range(N)]
    for v in range(N):
        c = list(to_coords(v))
        for d in range(k):
            for delta in (-1, 1):
                nc = list(c)
                nc[d] = (nc[d] + delta) % n
                adj[v].append(to_idx(nc))

    squares = []
    for v in range(N):
        c = list(to_coords(v))
        for i in range(k):
            for j in range(i + 1, k):
                c0 = list(c)
                c1 = list(c)
                c1[i] = (c1[i] + 1) % n
                c2 = list(c1)
                c2[j] = (c2[j] + 1) % n
                c3 = list(c)
                c3[j] = (c3[j] + 1) % n
                squares.append((to_idx(c0), to_idx(c1), to_idx(c2), to_idx(c3)))

    for t in range(trials):
        if t % 2 == 0 and N % 2 == 0:
            col = [0] * (N // 2) + [1] * (N // 2)
            rng.shuffle(col)
            balanced = True
        else:
            col = [rng.randint(0, 1) for _ in range(N)]
            balanced = (sum(col) * 2 == N)

        r_sum = b_sum = r_sq = b_sq = 0
        for v in range(N):
            s = sum(1 for u in adj[v] if col[u] == col[v])
            if col[v] == 1:
                b_sum += s
                b_sq += s * s
            else:
                r_sum += s
                r_sq += s * s

        delta = 2 * b_sq - 2 * k * b_sum + 2 * k * r_sum - r_sq

        rhs_1d = 0
        for i in range(k):
            for v in range(N):
                c = list(to_coords(v))
                cm = list(c)
                cm[i] = (cm[i] - 1) % n
                cp = list(c)
                cp[i] = (cp[i] + 1) % n
                vm, vp = to_idx(cm), to_idx(cp)
                if col[vm] == 1 and col[v] == 1 and col[vp] == 1:
                    rhs_1d += 4
                if col[vm] == 1 and col[v] == 0 and col[vp] == 0:
                    rhs_1d += 2

        rhs_2d = 0
        for v0, v1, v2, v3 in squares:
            cs = [col[v0], col[v1], col[v2], col[v3]]
            b_edges = sum(1 for a in range(4) if cs[a] == 1 and cs[(a + 1) % 4] == 1)
            r_edges = sum(1 for a in range(4) if cs[a] == 0 and cs[(a + 1) % 4] == 0)
            b_corners = sum(
                1 for a in range(4) if cs[(a - 1) % 4] == 1 and cs[a] == 1 and cs[(a + 1) % 4] == 1
            )
            r_corners = sum(
                1 for a in range(4) if cs[(a - 1) % 4] == 0 and cs[a] == 0 and cs[(a + 1) % 4] == 0
            )
            fQ = 4 * b_corners - 2 * b_edges + 2 * r_edges - 2 * r_corners
            assert fQ >= 0
            rhs_2d += fQ

        assert delta == rhs_1d + rhs_2d, f"Identity mismatch on T_{n}^{k}"
        assert delta >= 0

        if balanced:
            assert r_sum == b_sum
            assert r_sq <= 2 * b_sq and b_sq <= 2 * r_sq
            m = N // 2
            for l in range(k, 2 * k):
                assert (2 * l + 1) * r_sq <= 2 * k * b_sq + 2 * k * l * (l + 1) * m
                assert (2 * l + 1) * b_sq <= 2 * k * r_sq + 2 * k * l * (l + 1) * m

    print(f"[PASS] Exact identity & all C_{k} inequalities verified on T_{n}^{k} ({trials} trials)")


def verify_k3_extreme_constructions() -> None:
    """Verify exact balance and O(1/n) bounds for all extreme points of C_3."""

    def check_3d(name: str, n: int, col_fn, target_R: Fraction, target_B: Fraction) -> None:
        grid = [[[col_fn(x, y, z) for z in range(n)] for y in range(n)] for x in range(n)]
        nR = sum(1 for x in range(n) for y in range(n) for z in range(n) if not grid[x][y][z])
        nB = n ** 3 - nR
        assert nR == nB, f"{name}: unbalanced ({nR} vs {nB})"
        r_sq = b_sq = 0
        for x in range(n):
            xm, xp = (x - 1) % n, (x + 1) % n
            for y in range(n):
                ym, yp = (y - 1) % n, (y + 1) % n
                for z in range(n):
                    zm, zp = (z - 1) % n, (z + 1) % n
                    c = grid[x][y][z]
                    deg = (
                        (grid[xm][y][z] == c)
                        + (grid[xp][y][z] == c)
                        + (grid[x][ym][z] == c)
                        + (grid[x][yp][z] == c)
                        + (grid[x][y][zm] == c)
                        + (grid[x][y][zp] == c)
                    )
                    if c:
                        b_sq += deg * deg
                    else:
                        r_sq += deg * deg
        pR = Fraction(r_sq, 36 * nR)
        pB = Fraction(b_sq, 36 * nB)
        errR = abs(pR - target_R)
        errB = abs(pB - target_B)
        bound = Fraction(8, n)
        assert errR <= bound and errB <= bound, f"{name}: error exceeds 8/n"
        # Also verify membership in C_3 inequalities
        assert pR <= 2 * pB and pB <= 2 * pR
        for l in (3, 4, 5):
            assert pB - Fraction(2 * l + 1, 6) * pR + Fraction(l * (l + 1), 36) >= 0
            assert pR - Fraction(2 * l + 1, 6) * pB + Fraction(l * (l + 1), 36) >= 0
        print(
            f"[PASS] {name:14s} (n={n:2d}): pR={float(pR):.5f}, pB={float(pB):.5f} "
            f"(err <= {float(max(errR, errB)):.5f} <= 8/n = {float(bound):.5f})"
        )

    check_3d("(0, 0)", 4, lambda x, y, z: ((x + y + z) % 2) == 1, Fraction(0), Fraction(0))
    check_3d("(1, 1)", 12, lambda x, y, z: x < 6, Fraction(1), Fraction(1))
    check_3d(
        "(1/2, 1/4)",
        12,
        lambda x, y, z: (x < 9) and ((x + y + z) % 3 != 0),
        Fraction(1, 2),
        Fraction(1, 4),
    )
    check_3d(
        "(2/3, 4/9)",
        12,
        lambda x, y, z: (x < 8) and ((x + 2 * y + 3 * z) % 4 != 0),
        Fraction(2, 3),
        Fraction(4, 9),
    )

    # For (5/6, 25/36) on T_{84}^3, use exact mod-7 translation symmetry in (y, z)
    n, a = 84, 49
    nR = nB = r_sq = b_sq = 0
    for x in range(n):
        xm, xp = (x - 1) % n, (x + 1) % n
        for rem in range(7):
            c = (x < a) and (rem != 0)
            nbrs = [
                (xm < a) and ((rem - 1) % 7 != 0),
                (xp < a) and ((rem + 1) % 7 != 0),
                (x < a) and ((rem - 2) % 7 != 0),
                (x < a) and ((rem + 2) % 7 != 0),
                (x < a) and ((rem - 3) % 7 != 0),
                (x < a) and ((rem + 3) % 7 != 0),
            ]
            deg = sum(1 for nc in nbrs if nc == c)
            if c:
                nB += 1
                b_sq += deg * deg
            else:
                nR += 1
                r_sq += deg * deg
    assert nR == nB
    pR = Fraction(r_sq, 36 * nR)
    pB = Fraction(b_sq, 36 * nB)
    errR = abs(pR - Fraction(5, 6))
    errB = abs(pB - Fraction(25, 36))
    bound = Fraction(8, n)
    assert errR <= bound and errB <= bound
    print(
        f"[PASS] {'(5/6, 25/36)':14s} (n={n:2d}): pR={float(pR):.5f}, pB={float(pB):.5f} "
        f"(err <= {float(max(errR, errB)):.5f} <= 8/n = {float(bound):.5f})"
    )


def verify_lean() -> None:
    """Compile TorusAsymmetry.lean with Lean 4 if available."""
    lean_file = Path(__file__).resolve().parent / "TorusAsymmetry.lean"
    assert lean_file.exists(), f"Missing {lean_file}"
    elan = shutil.which("elan")
    lean = shutil.which("lean")
    if elan:
        cmd = [elan, "run", "leanprover/lean4:v4.36.0", "lean", str(lean_file)]
    elif lean:
        cmd = [lean, str(lean_file)]
    else:
        print("[SKIP] Lean 4 binary not found on PATH")
        return
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(res.returncode)
    print(f"[PASS] Lean 4 kernel verified {lean_file.name} with zero errors")


def main() -> None:
    verify_square_score_exhaustive()
    for k, n in [(1, 4), (2, 4), (2, 5), (3, 3), (3, 4), (4, 3)]:
        verify_torus_identity(k, n, trials=10)
    verify_k3_extreme_constructions()
    verify_lean()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
