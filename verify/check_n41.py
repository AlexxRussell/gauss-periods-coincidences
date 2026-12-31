#!/usr/bin/env python3
"""Deterministic exact integer replay of the n = 41, h = 9 period-index exception (V_41 = 9, I = 2241)."""
from fractions import Fraction


def exact_det(mat):
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for k in range(n):
        piv = None
        for r in range(k, n):
            if A[r][k] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pv = A[k][k]
        det *= pv
        for r in range(k + 1, n):
            f = A[r][k] / pv
            for c in range(k, n):
                A[r][c] -= f * A[k][c]
    res = det * sign
    if res.denominator != 1:
        raise ValueError(f"Non-integer determinant: {res}")
    return int(res.numerator)


def conv(A, B, n):
    out = [0] * n
    for i, a in enumerate(A):
        if a:
            for j, b in enumerate(B):
                if b:
                    out[(i + j) % n] += a * b
    return out


def main():
    n, h = 41, 9
    if (h * h) % n != n - 1:
        raise ValueError("h^2 != -1 mod n")
    H = [1, h, n - 1, n - h]
    reps = [1, 2, 3, 4, 6, 7, 8, 11, 12, 16]

    def indicator(j):
        arr = [0] * n
        for a in H:
            arr[(a * j) % n] = 1
        return arr

    # Verify reps partition F_41^x into 10 disjoint cosets of size 4
    seen = set()
    for j in reps:
        coset = {(a * j) % n for a in H}
        if len(coset) != 4 or (seen & coset):
            raise ValueError(f"Invalid coset representative {j}")
        seen |= coset
    if seen != set(range(1, n)):
        raise ValueError("Cosets do not cover F_41^x")

    def to_row(A):
        return [A[j] - A[0] for j in reps]

    U1 = indicator(1)
    U2 = indicator(2)
    U10 = indicator(10)  # (1 + h) = 10 mod 41
    diff = [U2[k] - U10[k] for k in range(n)]

    # Index matrix: rows U1^{*s} for s = 0..9
    cur = [0] * n
    cur[0] = 1
    I_mat = []
    for _ in range(10):
        I_mat.append(to_row(cur))
        cur = conv(cur, U1, n)

    # Norm matrix: rows U_j * (U_2 - U_10) for j in reps
    N_mat = [to_row(conv(indicator(j), diff, n)) for j in reps]

    I_minors = [exact_det([row[:k] for row in I_mat[:k]]) for k in range(1, 11)]
    N_minors = [exact_det([row[:k] for row in N_mat[:k]]) for k in range(1, 11)]

    expected_I = [-1, 1, -1, 1, 3, -37, -271, -654, 3987, 2241]
    expected_N = [-1, 4, 4, -7, -6, -10, 53, -60, 291, -369]
    if I_minors != expected_I:
        raise ValueError(f"I minors mismatch: {I_minors} != {expected_I}")
    if N_minors != expected_N:
        raise ValueError(f"N minors mismatch: {N_minors} != {expected_N}")

    I_val = abs(I_minors[-1])
    N_val = abs(N_minors[-1])
    if N_val % n != 0:
        raise ValueError("n does not divide norm determinant")
    V_41 = N_val // n
    if V_41 != 9 or I_val != 2241:
        raise ValueError(f"Unexpected V_41={V_41}, I={I_val}")
    if (I_val * I_val) % (V_41 ** 3) != 0 or I_val % (V_41 ** 2) == 0:
        raise ValueError("Divisibility pattern mismatch at n=41")

    print(f"PASS n=41: V_41={V_41}, I(41,10)={I_val}=3^3*83, I_minors={I_minors}, N_minors={N_minors}")


if __name__ == "__main__":
    main()
