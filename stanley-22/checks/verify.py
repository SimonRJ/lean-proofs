#!/usr/bin/env python3
"""Reproduce the −64 and −40 coefficients in Stanley problem 22.

Run with no arguments to verify, or with --csv to print each graph's 24
determinant terms as CSV. Only the Python standard library is needed.

Graph and result: arXiv:2607.26364 and arXiv:2607.21508.
"""
import csv
import sys
from collections import Counter
from itertools import combinations, permutations


# G1 is the line graph of H1. Labels agree with the accompanying note.
H1 = (
    (0, 1), (1, 2), (2, 3), (3, 0),  # square
    (0, 4), (4, 5), (5, 0),          # triangle at 0
    (2, 6), (6, 7), (7, 2),          # triangle at 2
    (1, 8), (3, 9),                  # leaves at 1 and 3
)


# The paper's Example 2.1 labels vertices 0 through 9 of H1 as
# (9,7,10,8,4,5,3,6,2,1). In those labels, Example 2.2 replaces
# the edge (8,9) by (1,9). This is the full resulting edge set.
H2 = (
    (1, 8), (1, 9), (2, 7), (3, 6), (3, 10), (4, 5),
    (4, 9), (5, 9), (6, 10), (7, 9), (7, 10), (8, 10),
)


def verify_graph(edges):
    if not (len(edges) == len({frozenset(e) for e in edges}) == 12
            and all(u != v for u, v in edges)):
        raise ValueError("Expected twelve distinct non-loop edges")
    for centre in edges:
        neighbours = [e for e in edges if e != centre and set(centre).intersection(e)]
        for leaves in combinations(neighbours, 3):
            if len(set().union(*leaves)) == 6:  # pairwise disjoint edges of H
                raise ValueError(f"Induced claw at {centre} with leaves {leaves}")


def colour_counts(edges):
    """Count proper colourings by ordered vector of four colour multiplicities."""
    counts = Counter()
    used = {v: set() for edge in edges for v in edge}
    powers = [0] * 4

    def extend(i):
        if i == len(edges):
            counts[tuple(powers)] += 1
            return
        u, v = edges[i]
        for colour in range(4):
            if colour in used[u] or colour in used[v]:
                continue
            used[u].add(colour)
            used[v].add(colour)
            powers[colour] += 1
            extend(i + 1)
            powers[colour] -= 1
            used[u].remove(colour)
            used[v].remove(colour)

    extend(0)
    return counts


def terms(counts):
    """Extract x1^6 x2^5 x3^4 x4^3 after multiplying by det(x_i^(4-j))."""
    for p in permutations((1, 2, 3, 4)):
        inversions = sum(a > b for a, b in combinations(p, 2))
        sign = (-1) ** inversions
        powers = tuple(3 + j - i for i, j in enumerate(p, 1))
        count = counts[powers]
        yield ("".join(map(str, p)), sign, *powers, count, sign * count)


def verify(name, edges, expected):
    verify_graph(edges)
    counts = colour_counts(edges)
    rows = list(terms(counts))
    total = sum(counts.values())
    value = sum(row[-1] for row in rows)
    for powers, count in counts.items():
        if any(counts[p] != count for p in permutations(powers)):
            raise ValueError(f"{name}: colour symmetry failed at {powers}")
    result = (total, len(counts), value)
    if result != expected or len(rows) != 24:
        raise ValueError(f"{name}: computed {result}, expected {expected}")
    return rows, result


def main():
    if sys.argv[1:] not in ([], ["--csv"]):
        sys.exit("Usage: python3 verify.py [--csv]")
    if sys.argv[1:]:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow(("graph", "permutation", "sign", "x1", "x2", "x3", "x4",
                      "colourings", "contribution"))
    for name, edges, expected in (("G1", H1, (5376, 19, -64)), ("G2", H2, (7680, 31, -40))):
        rows, (total, vectors, value) = verify(name, edges, expected)
        if sys.argv[1:]:
            out.writerows((name, *row) for row in rows)
            continue
        print(f"{name} has 12 vertices and no induced claw.")
        print(f"{total} proper colourings across {vectors} ordered multiplicity vectors.")
        print("Nonzero terms of the four-variable alternant:")
        for p, _, *rest in rows:
            if rest[-1]:
                print(f"  {p}  {tuple(rest[:4])}  {rest[-1]:+d}")
        print(f"Schur coefficient for (3,3,3,3) = {value}\n")


if __name__ == "__main__":
    main()
