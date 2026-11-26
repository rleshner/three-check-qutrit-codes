"""Count one-erasure ternary stabilizer codes with three checks by Burnside's lemma."""

import argparse
from collections import Counter
from itertools import product

from census import VECTORS, wedge


def dot(left, right):
    return sum(a * b for a, b in zip(left, right)) % 3


def cycle_signature(action, addition):
    """A fixed multiset assigns one common multiplicity to every vector in a cycle."""
    remaining = set(range(1, len(VECTORS)))  # Only nonzero vectors label pure blocks.
    cycles = []
    while remaining:
        vector = next(iter(remaining))
        length, total = 0, 0
        while vector in remaining:
            remaining.remove(vector)
            length += 1
            total = addition[total][vector]
            vector = action[vector]
        cycles.append((length, total))
    return tuple(sorted(cycles))


def fixed_counts(cycles, addition, max_sites):
    """Track both the size and the vector sum while choosing cycle multiplicities."""
    ways = [[0] * len(VECTORS) for _ in range(max_sites + 1)]
    ways[0][0] = 1
    for length, total in cycles:
        # Increasing sizes allow this same cycle to be selected more than once.
        for size in range(length, max_sites + 1):
            for old_sum, amount in enumerate(ways[size - length]):
                ways[size][addition[total][old_sum]] += amount
    return [row[0] for row in ways]


def sign_patterns(size):
    """Unordered counts of plus and minus signs with difference zero modulo three."""
    return sum((size - 2 * minus) % 3 == 0 for minus in range(size // 2 + 1))


def count_by_length(max_sites):
    index = {v: i for i, v in enumerate(VECTORS)}
    addition = [[index[tuple((x + y) % 3 for x, y in zip(a, b))]
                 for b in VECTORS] for a in VECTORS]
    # Integer vector indices use the ternary digits (x, y, z) in this order.
    images = {row: [dot(row, v) for v in VECTORS] for row in VECTORS}
    signatures = Counter()
    for a, b in product(VECTORS, repeat=2):
        normal = wedge(a, b)
        for c in VECTORS:
            if dot(normal, c) == 1:
                action = [9 * x + 3 * y + z for x, y, z in zip(images[a], images[b], images[c])]
                signatures[cycle_signature(action, addition)] += 1

    group_order = sum(signatures.values())
    if group_order != 5616:
        raise ValueError("Expected all 5,616 matrices in SL(3,3).")
    totals = [0] * (max_sites + 1)
    for cycles, frequency in signatures.items():
        fixed = fixed_counts(cycles, addition, max_sites)
        for size, count in enumerate(fixed):
            totals[size] += frequency * count

    results = {}
    for n in range(4, max_sites + 1):
        orbits, remainder = divmod(totals[n], group_order)
        if remainder:
            raise ValueError("Burnside average must be an integer.")
        # Collinear normals give dependent checks. A fixed site leaves two checks.
        results[n] = (orbits - sign_patterns(n), sign_patterns(n - 1))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sites", type=int, default=12)
    max_sites = parser.parse_args().max_sites
    if max_sites < 4:
        parser.error("--max-sites must be at least four")
    print("physical  logical  pure  fixed-site  total")
    for n, (pure, fixed) in count_by_length(max_sites).items():
        print(f"{n:8}  {n - 3:7}  {pure:4}  {fixed:10}  {pure + fixed:5}")
