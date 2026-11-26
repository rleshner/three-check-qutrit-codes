"""Reanalyze the length-five records of Danielsen's ternary self-dual code archive.

The SHA-256 digest identifies the 13 source records, normalized to LF line endings.
This enumeration uses only the Python standard library.
"""

import bz2
import hashlib
import urllib.request
from collections import Counter
from itertools import combinations, permutations, product

ARCHIVE = "https://www.codetables.de/larsed/nonbinary/selfdualcodes3.txt.bz2"
FIVE_SITE_DIGEST = "2937f09f198d6b1dfb23381ed585edc8de899920b1ad8b5feb97ea8261582870"
VECTORS = tuple(product(range(3), repeat=3))
LOCAL_SYMPLECTIC_GROUP = [
    (a, b, c, d)
    for a, b, c, d in product(range(3), repeat=4)
    if (a * d - b * c) % 3 == 1
]


def records():
    request = urllib.request.Request(ARCHIVE, headers={"Range": "bytes=0-262143"})
    with urllib.request.urlopen(request, timeout=15) as response:
        prefix = response.read(262144)
    text = bz2.BZ2Decompressor().decompress(prefix, max_length=10000)
    lines = [line for line in text.splitlines() if line.startswith(b"5\t")]
    digest = hashlib.sha256(b"\n".join(lines) + b"\n").hexdigest()
    if len(lines) != 13 or digest != FIVE_SITE_DIGEST:
        raise ValueError("The length-five records do not match the archived input.")
    return [line.decode().split("\t") for line in lines]


def adjacency_matrix(edge_list):
    adjacency = [[0] * 5 for _ in range(5)]
    for edge in edge_list.split(","):
        if edge == "-":
            continue
        weight, _, endpoints = edge.rpartition("*")
        i, j = map(int, endpoints.split("-"))
        adjacency[i][j] = adjacency[j][i] = int(weight) if weight else 1
    return adjacency


def subspace_bases():
    """Enumerate rank-three subspaces of F_3^5 by their reduced row echelon bases."""
    for pivots in combinations(range(5), 3):
        free_positions = [
            (row, column)
            for row, pivot in enumerate(pivots)
            for column in range(pivot + 1, 5)
            if column not in pivots
        ]
        for values in product(range(3), repeat=len(free_positions)):
            basis = [[int(column == pivot) for column in range(5)] for pivot in pivots]
            for (row, column), value in zip(free_positions, values):
                basis[row][column] = value
            yield basis


def dot(left, right):
    return sum(x * y for x, y in zip(left, right)) % 3


def vector_number(vector):
    x, y, z = vector
    return 9 * x + 3 * y + z


def block_number(x_column, z_column):
    return 27 * vector_number(x_column) + vector_number(z_column)


def local_image(x_column, z_column, matrix):
    a, b, c, d = matrix
    new_x = tuple((a * x + c * z) % 3 for x, z in zip(x_column, z_column))
    new_z = tuple((b * x + d * z) % 3 for x, z in zip(x_column, z_column))
    return block_number(new_x, new_z)


def transvection(vector, target, source):
    result = list(vector)
    result[target] = (result[target] + result[source]) % 3
    return tuple(result)


def basis_moves():
    """Compute the local block orbits and the six elementary row operations on them.

    These operations generate SL(3,3). The remaining scalar -I in GL(3,3) already
    acts as a determinant-one local matrix on each site.
    """
    local_keys = {
        block_number(x, z): min(local_image(x, z, matrix) for matrix in LOCAL_SYMPLECTIC_GROUP)
        for x in VECTORS
        for z in VECTORS
    }
    representatives = set(local_keys.values())
    moves = []
    for target, source in permutations(range(3), 2):
        move = {}
        for key in representatives:
            x_index, z_index = divmod(key, 27)
            new_x = transvection(VECTORS[x_index], target, source)
            new_z = transvection(VECTORS[z_index], target, source)
            move[key] = local_keys[block_number(new_x, new_z)]
        moves.append(move)
    return local_keys, moves


def orbit(seed, moves):
    seen = {seed}
    pending = [seed]
    while pending:
        source = pending.pop()
        for move in moves:
            # Sorting the five block labels identifies all permutations of the sites.
            target = tuple(sorted(move[key] for key in source))
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return seen


def classify(blocks, rows):
    """Test whether every commuting single-site Pauli lies in the stabilizer."""
    columns = tuple(zip(*rows))
    stabilizer = {tuple(dot(coefficients, col) for col in columns) for coefficients in VECTORS}
    pure = True
    for site, (x_column, z_column) in enumerate(blocks):
        for p, q in product(range(3), repeat=2):
            if (p, q) == (0, 0):
                continue
            commutes = all((q * x - p * z) % 3 == 0 for x, z in zip(x_column, z_column))
            if commutes:
                one_site_pauli = [0] * 10
                one_site_pauli[site] = p
                one_site_pauli[site + 5] = q
                if tuple(one_site_pauli) not in stabilizer:
                    return "fails"
                pure = False
    return "pure" if pure else "impure"


def run():
    parent_records = records()
    bases = list(subspace_bases())
    if len(bases) != 1210:
        raise ValueError("Expected 1,210 rank-three subspaces in five dimensions.")

    local_keys, moves = basis_moves()
    representative_of = {}
    classes = {}
    eligible_incidences = 0
    for record in parent_records:
        adjacency_columns = tuple(zip(*adjacency_matrix(record[-1])))
        for x_rows in bases:
            # A subspace with basis U inside the graph stabilizer [I | A] has checks [U | UA].
            z_rows = [[dot(row, col) for col in adjacency_columns] for row in x_rows]
            blocks = list(zip(zip(*x_rows), zip(*z_rows)))
            seed = tuple(sorted(local_keys[block_number(x, z)] for x, z in blocks))
            if seed not in representative_of:
                members = orbit(seed, moves)
                representative = min(members)
                representative_of.update(dict.fromkeys(members, representative))
                rows = [x + z for x, z in zip(x_rows, z_rows)]
                classes[representative] = classify(blocks, rows)
            if classes[representative_of[seed]] != "fails":
                eligible_incidences += 1

    totals = Counter(classes.values())
    print("Archive", ARCHIVE)
    print("Length-five record digest:", FIVE_SITE_DIGEST)
    print("Parent types:", dict(Counter(record[1] for record in parent_records)))
    print("Rank-three subspaces per parent:", len(bases))
    print("Parent/subspace incidences:", len(parent_records) * len(bases))
    print("Eligible incidences:", eligible_incidences)
    print("Distinct classes:", dict(totals))
    if totals != {"fails": 55, "pure": 7, "impure": 1}:
        raise ValueError("The independent classification differs from the project's census.")


if __name__ == "__main__":
    run()
