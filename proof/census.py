"""Enumerate ternary stabilizer codes with three independent checks."""

import argparse
import json
from collections import Counter
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path

Vector = tuple[int, int, int]
ZERO = (0, 0, 0)
VECTORS = tuple(product(range(3), repeat=3))
PAULIS = tuple(v for v in product(range(3), repeat=2) if v != (0, 0))
OUTPUT = Path(__file__).with_name("representatives.json")


def wedge(a: Vector, b: Vector) -> Vector:
    return (
        (a[1] * b[2] - a[2] * b[1]) % 3,
        (a[2] * b[0] - a[0] * b[2]) % 3,
        (a[0] * b[1] - a[1] * b[0]) % 3,
    )


def point(a: Vector) -> Vector:
    return min(a, tuple((-x) % 3 for x in a))


def block_key(a: Vector, b: Vector) -> tuple[int, Vector]:
    """Complete invariant of a 3-by-2 block under local SL(2,3)."""
    normal = wedge(a, b)
    if normal != ZERO:
        return 2, normal
    if a != ZERO or b != ZERO:
        return 1, point(a if a != ZERO else b)
    return 0, ZERO


def transvection(v: Vector, i: int, j: int) -> Vector:
    w = list(v)
    w[i] = (w[i] + w[j]) % 3
    return tuple(w)


class Blocks:
    def __init__(self):
        fibers = {}
        for block in product(VECTORS, repeat=2):
            fibers.setdefault(block_key(*block), []).append(block)
        self.keys = sorted(fibers)
        ids = {key: i for i, key in enumerate(self.keys)}
        self.representatives = [fibers[k][0] for k in self.keys]
        self.fiber_sizes = [len(fibers[k]) for k in self.keys]
        local_group = [(p, q, r, s) for p, q, r, s in product(range(3), repeat=4)
                       if (p * s - q * r) % 3 == 1]
        for key, (a, b) in zip(self.keys, self.representatives):
            local_orbit = {
                (tuple((p * x + r * y) % 3 for x, y in zip(a, b)),
                 tuple((q * x + s * y) % 3 for x, y in zip(a, b)))
                for p, q, r, s in local_group
            }
            if local_orbit != set(fibers[key]):
                raise ValueError("block key disagrees with the exact local orbit")

        projective = [v for v in VECTORS if v != ZERO and point(v) == v]
        self.all_annihilators = (1 << len(projective)) - 1
        # Each bit records one possible row relation annihilating both columns.
        self.annihilators = [
            sum(1 << i for i, u in enumerate(projective)
                if all(sum(x*y for x, y in zip(u, v)) % 3 == 0 for v in block))
            for block in self.representatives
        ]
        self.wedges = [VECTORS.index(wedge(*block)) for block in self.representatives]
        self.add = [[VECTORS.index(tuple((x+y) % 3 for x, y in zip(a, b)))
                     for b in VECTORS] for a in VECTORS]

        # Transvections generate SL(3,3). The remaining scalar -I in GL(3,3)
        # acts trivially on block types since each local -I belongs to SL(2,3).
        self.moves = [
            [ids[block_key(transvection(a, i, j), transvection(b, i, j))]
             for a, b in self.representatives]
            for i in range(3) for j in range(3) if i != j
        ]

    def multisets(self, n: int) -> set[tuple[int, ...]]:
        """Full-rank, commuting generator matrices modulo local maps and order."""
        found = set()
        prefix = []

        def visit(first, remaining, wedge_sum, annihilators):
            if remaining == 0:
                if wedge_sum == 0 and annihilators == 0:
                    found.add(tuple(prefix))
                return
            for i in range(first, len(self.keys)):
                prefix.append(i)
                visit(i, remaining-1, self.add[wedge_sum][self.wedges[i]],
                      annihilators & self.annihilators[i])
                prefix.pop()

        visit(0, n, 0, self.all_annihilators)
        return found

    def matrix(self, types) -> list[list[int]]:
        blocks = [self.representatives[t] for t in types]
        return [[block[side][r] for side in range(2) for block in blocks]
                for r in range(3)]

    def matrix_count(self, types) -> int:
        """Count labeled ordered-column matrices of this unordered block type."""
        orders = factorial(len(types)) // prod(factorial(v) for v in Counter(types).values())
        return orders * prod(self.fiber_sizes[t] for t in types)


def take_orbit(seed, unseen, moves):
    stack = [seed]
    orbit = [seed]
    unseen.remove(seed)
    while stack:
        current = stack.pop()
        for move in moves:
            target = tuple(sorted(move[t] for t in current))
            if target in unseen:
                unseen.remove(target)
                orbit.append(target)
                stack.append(target)
    return orbit


def symplectic(a, b) -> int:
    n = len(a) // 2
    return sum(a[i]*b[i+n] - a[i+n]*b[i] for i in range(n)) % 3


def weight(v) -> int:
    n = len(v) // 2
    return sum((v[i], v[n+i]) != (0, 0) for i in range(n))


def inspect_matrix(rows):
    """Check stabilizer independence, commutation, purity, and distance directly."""
    n = len(rows[0]) // 2
    columns = tuple(zip(*rows))
    span = {tuple(sum(a*b for a, b in zip(coeffs, col)) % 3 for col in columns)
            for coeffs in VECTORS}
    if len(span) != 27 or any(symplectic(a, b) for a, b in combinations(rows, 2)):
        raise ValueError("generator matrix fails stabilizer checks")
    minimum_stabilizer_weight = min(weight(v) for v in span if any(v))
    for w in range(1, n+1):
        for sites in combinations(range(n), w):
            for factors in product(PAULIS, repeat=w):
                error = [0] * (2*n)
                for i, (x, z) in zip(sites, factors):
                    error[i], error[n+i] = x, z
                if tuple(error) not in span and all(symplectic(r, error) == 0 for r in rows):
                    return w, minimum_stabilizer_weight, error
    raise ValueError("no nontrivial logical Pauli found")


def geometric_case(rows):
    """Read the classification in CLASSIFICATION.md directly from a five-site matrix."""
    columns = tuple(zip(*rows))
    local = [block_key(x, z) for x, z in zip(columns[:5], columns[5:])]
    normals = [vector for rank, vector in local if rank == 2]
    if len(normals) < 5:
        ranks = sorted(rank for rank, _ in local)
        if ranks == [1, 2, 2, 2, 2]:
            a = normals[0]
            opposite = tuple((-x) % 3 for x in a)
            if Counter(normals) == Counter({a: 2, opposite: 2}):
                return "Fixed site", ()
        raise ValueError("impure representative does not factor as the four-site code")

    # Kernel of the map with the five normals as columns.
    relations = [
        word for word in product(range(3), repeat=5)
        if all(sum(a * b for a, b in zip(word, row)) % 3 == 0 for row in zip(*normals))
    ]
    if len(relations) == 27:
        line_sizes = Counter(point(v) for v in normals).values()
        return "Plane, line multiplicities", tuple(sorted(line_sizes, reverse=True))
    if len(relations) == 9:
        fiber_patterns = {
            tuple(sorted(Counter(word).values(), reverse=True))
            for word in relations if len(set(word)) > 1
        }
        if len(fiber_patterns) == 1:
            return "Space, kernel fiber sizes", fiber_patterns.pop()
    raise ValueError("pure representative has unexpected relations among its normals")


def census(n, blocks):
    unseen = blocks.multisets(n)
    multiset_count = len(unseen)
    distances = Counter()
    labeled_matrices = 0
    distance_two = []
    while unseen:
        orbit = take_orbit(next(iter(unseen)), unseen, blocks.moves)
        types = min(orbit)
        rows = blocks.matrix(types)
        d, stabilizer_weight, logical = inspect_matrix(rows)
        distances[d] += 1
        labeled_matrices += sum(blocks.matrix_count(t) for t in orbit)
        if d == 2:
            distance_two.append({
                "pure": stabilizer_weight >= d,
                "generator_matrix": rows,
                "minimum_stabilizer_weight": stabilizer_weight,
                "weight_two_logical_pauli": logical,
                "block_invariants": [[blocks.keys[t][0], list(blocks.keys[t][1])] for t in types],
                "block_multiset_orbit_size": len(orbit),
            })

    # Independent total: select each isotropic basis vector in the orthogonal
    # complement of its predecessors but outside their span, then forget the basis.
    expected = prod(3**(2*n-i) - 3**i for i in range(3))
    if labeled_matrices != expected:
        raise ValueError("labeled-matrix mass does not match the symplectic count")
    basis_count = prod(27 - 3**i for i in range(3))
    summary = {
        "n": n, "k": n-3,
        "classes_by_distance": {str(k): v for k, v in sorted(distances.items())},
        "labeled_stabilizer_subspaces": labeled_matrices // basis_count,
        "admissible_block_multisets": multiset_count,
    }
    distance_two.sort(key=lambda rep: (not rep["pure"], rep["block_invariants"]))
    return summary, distance_two


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate representatives.json")
    args = parser.parse_args()
    blocks = Blocks()
    control, _ = census(4, blocks)
    if control["classes_by_distance"] != {"1": 12, "2": 4}:
        raise ValueError("four-site control disagrees with Table 4 of arXiv:2611.05489")
    summary, code_reps = census(5, blocks)
    cases = Counter()
    for rep in code_reps:
        family, sizes = geometric_case(rep["generator_matrix"])
        cases[family, sizes] += 1
        rep["classification"] = f"{family} {sizes}" if sizes else family
    patterns = [(3, 2), (3, 1, 1), (2, 2, 1)]
    expected_cases = [("Plane, line multiplicities", size) for size in patterns + [(2, 1, 1, 1)]]
    expected_cases += [("Space, kernel fiber sizes", size) for size in patterns]
    expected_cases.append(("Fixed site", ()))
    if cases != Counter(expected_cases):
        raise ValueError("representatives do not match the eight geometric cases one-to-one")
    artifact = {
        "field": 3,
        "coordinate_order": "X_1,...,X_n,Z_1,...,Z_n",
        "equivalence": "local Clifford operations and permutations of sites",
        "block_invariant_convention": "[rank, vector]: zero, projective line, or X cross Z",
        "four_site_control": control,
        "five_site_census": summary,
        "five_site_distance_two_representatives": code_reps,
    }
    if args.write:
        OUTPUT.write_text(json.dumps(artifact, indent=2) + "\n")
    elif artifact != json.loads(OUTPUT.read_text()):
        raise SystemExit("representatives.json differs from the recomputed census")
    for result in (control, summary):
        print(f"n={result['n']}, k={result['k']}: {result['classes_by_distance']} "
              f"classes by distance; {result['labeled_stabilizer_subspaces']:,} labeled subspaces")
    print(f"Distance-two representatives: {sum(rep['pure'] for rep in code_reps)} pure, "
          f"{sum(not rep['pure'] for rep in code_reps)} impure.")


if __name__ == "__main__":
    run()
