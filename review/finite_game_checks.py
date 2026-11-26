"""Independent exact-arithmetic checks for the random-game review. Run with Python 3.9+."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod

if not __debug__:
    raise RuntimeError("The exact checks require Python assertions. Run without -O.")


def echelon(rows):
    """Return the reduced matrix and its pivot columns, using exact elimination."""
    matrix = [[F(x) for x in row] for row in rows]
    pivots = []
    for column in range(len(matrix[0]) if matrix else 0):
        i = len(pivots)
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][column]), None)
        if pivot is None:
            continue
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        scale = matrix[i][column]
        matrix[i] = [x / scale for x in matrix[i]]
        for j, row in enumerate(matrix):
            if i != j and row[column]:
                factor = row[column]
                matrix[j] = [x - factor * y for x, y in zip(row, matrix[i])]
        pivots.append(column)
    return matrix, pivots


@lru_cache(maxsize=None)
def rank(rows):
    return len(echelon(rows)[1])


@lru_cache(maxsize=None)
def threshold_face(tests):
    """Vertices of the probability simplex cut out by all linear tests >= 0."""
    dimension = len(tests[0])
    basis = tuple(tuple(int(i == j) for j in range(dimension)) for i in range(dimension))
    inequalities = basis + tests
    vertices = set()
    # A vertex is fixed by the sum equation and dimension - 1 active bounds.
    for active in combinations(inequalities, dimension - 1):
        rows = [(1,) * dimension + (1,)] + [row + (0,) for row in active]
        reduced, pivots = echelon(rows)
        if pivots != list(range(dimension)):
            continue
        x = tuple(row[-1] for row in reduced)
        if all(sum(u * v for u, v in zip(test, x)) >= 0 for test in inequalities):
            vertices.add(x)
    return vertices


def threshold_faces(board, value=0):
    rows = tuple(tuple(value - x for x in row) for row in board)
    columns = tuple(tuple(x - value for x in col) for col in zip(*board))
    return threshold_face(columns), threshold_face(rows)


def power_set(n):
    return [s for k in range(n + 1) for s in combinations(range(n), k)]


def odd_defect_count(board):
    subsets = power_set(len(board))
    count = 0
    for rows, cols in product(subsets, repeat=2):
        if len(rows) % 2 == len(cols) % 2:
            block = tuple(tuple(board[i][j] for j in cols) for i in rows)
            count += (min(len(rows), len(cols)) - rank(block)) % 2
    return count


def check_ties(n, weights):
    tie = F(0)
    rank_formula = F(0)
    singular = F(0)
    for cells in product(weights, repeat=n*n):
        board = tuple(cells[i:i+n] for i in range(0, n*n, n))
        mass = prod(weights[x] for x in cells)
        p, q = threshold_faces(board)
        if p and q:
            tie += mass
        if rank(board) < n:
            singular += mass
        rank_formula += 4 * mass * odd_defect_count(board) / 4**n
    assert rank_formula == tie
    return tie, singular


def det(cells):
    return cells[0] * cells[3] - cells[1] * cells[2]


def main():
    fair = {-1: F(1, 2), 1: F(1, 2)}
    ternary = {-1: F(1, 4), 0: F(1, 2), 1: F(1, 4)}
    for n, name, weights in [(1, "fair", fair), (2, "fair", fair),
                             (3, "fair", fair), (2, "ternary", ternary)]:
        tie, singular = check_ties(n, weights)
        print(f"{name} n={n}: primal-dual tie = rank-parity expression = {tie}, "
              f"singularity = {singular}")
    signs = list(product((-1, 1), repeat=4))
    pairs = [(a, b) for a, b in product(signs, repeat=2) if det(a) == det(b) == 0]
    # A polynomial of degree at most two vanishes identically iff it vanishes
    # at 0, 1 and 2. The endpoint pair condition tests the first two values.
    all_zero = sum(det(tuple(2*y-x for x, y in zip(a, b))) == 0 for a, b in pairs)
    assert (all_zero, len(pairs)) == (48, 64)
    print("Four-point n=2: 48/256 identically singular pencils, "
          "64/256 pairs with both endpoint matrices singular")

    matching = ((1, -1), (-1, 1))
    ones = ((1, 1), (1, 1))
    mixed = {(F(1, 2), F(1, 2))}
    pure = {(F(0), F(1)), (F(1), F(0))}
    assert threshold_faces(matching, 0) == (mixed, mixed)
    assert threshold_faces(ones, 1) == (pure, pure)
    print("Matching pennies: tie with a singleton optimal face for each player; "
          "all ones: value 1 and two vertices on each optimal face")

    positive_board = ((0, 1), (0, 1))
    negative_board = ((0, -1), (0, -1))
    assert all(threshold_faces(positive_board, 0)) and all(threshold_faces(negative_board, -1))
    assert not all(threshold_faces(negative_board, 0))
    print("Sign check: rows (0,1),(0,1) give value 0; entrywise negation gives value -1")

    for n in range(9):
        feasible = 0
        for directions in product((False, True), repeat=n):
            low = max([0] + [i for i, left in enumerate(directions, 1) if not left])
            high = min([n+1] + [i for i, left in enumerate(directions, 1) if left])
            feasible += low <= high
        assert feasible == n + 1
    print("Interval cuts: n+1 feasible orientations checked for each n = 0,...,8")

    assert det((1, 2, 2, 4)) == 0 and det((1, 2, 2, 0)) == -4
    print("Ordinary truncation: replacing 4 by 0 changes determinant 0 to -4")
    size = 8
    fixed = sum(x == 0 for x in range(size))
    selected = sum(x in {x} for x in range(size))
    assert (fixed, selected) == (1, size)
    print("Selection on the held-out symbol: a fixed singleton hits 1/8; "
          "the singleton chosen after observing the uniform symbol hits 1")


if __name__ == "__main__":
    main()
