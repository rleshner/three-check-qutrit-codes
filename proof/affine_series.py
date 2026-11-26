"""Evaluate the all-length formula using affine permutations of the 27 ternary points."""

import argparse
from collections import Counter
from itertools import product


def cycle_index():
    points = list(product(range(3), repeat=3))
    index = {v: i for i, v in enumerate(points)}
    generators = [
        tuple(index[((x + 1) % 3, y, z)] for x, y, z in points),
        tuple(index[((x + y) % 3, y, z)] for x, y, z in points),
        tuple(index[(y, z, x)] for x, y, z in points),
    ]
    identity = tuple(range(27))
    seen, pending = {identity}, [identity]
    types = Counter()
    while pending:
        action = pending.pop()
        visited = set()
        cycles = []
        for start in identity:
            if start in visited:
                continue
            point, length = start, 0
            while point not in visited:
                visited.add(point)
                point = action[point]
                length += 1
            cycles.append(length)
        types[tuple(sorted(cycles))] += 1
        for generator in generators:
            neighbor = tuple(generator[i] for i in action)
            if neighbor not in seen:
                seen.add(neighbor)
                pending.append(neighbor)
    if len(seen) != 27 * 5616:
        raise ValueError("The generated permutations do not exhaust ASL(3,3).")
    return types


def inverse_product(degrees, limit):
    """Coefficients through the limit of the product of 1 / (1 - t^d)."""
    coefficients = [1] + [0] * limit
    for degree in degrees:
        for n in range(degree, limit + 1):
            coefficients[n] += coefficients[n - degree]
    return coefficients


def affine_counts(max_sites):
    types = cycle_index()
    group_size = sum(types.values())
    total = [0] * (max_sites + 1)
    for cycles, frequency in types.items():
        coeff = inverse_product(cycles, max_sites)
        for n in range(1, max_sites + 1):
            total[n] += frequency * (coeff[n] - coeff[n - 1])
    signs = inverse_product([2, 3], max_sites)
    results = {}
    for n in range(4, max_sites + 1):
        zero_sum_classes, remainder = divmod(total[n], group_size)
        if remainder:
            raise ValueError("The affine group average must be an integer.")
        results[n] = (zero_sum_classes - signs[n], signs[n - 1])
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-sites", type=int, default=12)
    limit = parser.parse_args().max_sites
    if limit < 4:
        parser.error("--max-sites must be at least four")
    from count_by_length import count_by_length

    affine = affine_counts(limit)
    if affine != count_by_length(limit):
        raise ValueError("The affine formula disagrees with the zero-sum multiset computation.")
    for n, (pure, fixed) in affine.items():
        print(f"{n} sites: {pure} pure + {fixed} fixed-site = {pure + fixed}")
