"""Finite certificates for the free-face theorems. Python 3, no dependencies."""
from collections import Counter, deque
from itertools import combinations, product
from math import comb


def closure(d, threshold, seeds):
    """Asynchronous legal activation, counting neighbours when removed from the queue."""
    remaining = bytearray([threshold]) * (1 << d)
    queue = deque(set(seeds))
    for x in queue:
        assert 0 <= x < (1 << d)
        remaining[x] = 0
    count = 0
    while queue:
        x = queue.popleft()
        count += 1
        for bit in range(d):
            y = x ^ (1 << bit)
            if remaining[y]:
                remaining[y] -= 1
                if remaining[y] == 0:
                    queue.append(y)
    return count


# (outer dimension k, inner dimension n), code z*2**n + x.
BASE3 = {
    (2, 0): [1, 2, 3],
    (2, 1): [2, 4, 7],
    (2, 2): [5, 11, 12, 14],
    (3, 0): [3, 5, 6],
    (3, 1): [2, 4, 11, 13, 14],
    (3, 3): [24, 27, 40, 45, 50, 60],
    (4, 0): [3, 5, 10, 12, 15],
    (4, 1): [7, 12, 18, 21, 25, 31],
    (4, 2): [7, 21, 28, 31, 38, 43, 51, 56],
    (5, 0): [5, 14, 15, 18, 20, 27, 29],
    (5, 1): [13, 16, 26, 28, 33, 34, 51, 54, 61],
    (5, 2): [26, 28, 48, 70, 81, 93, 97, 98, 109, 117],
    (6, 1): [10, 34, 37, 56, 70, 75, 93, 94, 99, 110, 119],
}

# (k,h), now code (y<<k)|z, both coordinate axes free.
CROSS3 = {
    (2, 3): [15, 23],
    (3, 2): [27, 29],
    (4, 3): [57, 60, 90, 103],
    (5, 3): [103, 114, 187, 204, 212],
}

BASE4 = {
    2: [6, 10, 12, 13, 15, 18, 20, 23, 24, 27, 29],
    3: [10, 20, 24, 27, 29, 30, 35, 40, 43, 46, 48, 53, 54, 57],
    5: [36, 87, 97, 103, 108, 117, 133, 140, 152, 179, 181, 188, 191,
        194, 196, 201, 208, 211, 213, 223, 232, 237, 241, 242],
    7: [156, 288, 335, 462, 476, 479, 501, 505, 510, 541, 660, 664,
        670, 679, 708, 718, 720, 726, 766, 789, 796, 830, 839, 846, 849,
        852, 858, 863, 878, 885, 888, 946, 970, 984, 1005, 1012, 1020],
    9: [542, 911, 1394, 1526, 1669, 1822, 1921, 1951, 2012, 2028,
        2046, 2176, 2188, 2231, 2571, 2591, 2693, 2694, 2708, 2759,
        2761, 2774, 2825, 2830, 2850, 2951, 2955, 2969, 3054, 3078,
        3106, 3190, 3202, 3205, 3214, 3220, 3224, 3254, 3268, 3286,
        3292, 3335, 3342, 3459, 3466, 3468, 3527, 3711, 3724, 3781,
        3800, 3846, 3900],
}


def replay(d, r, free, paid, cost):
    free, paid_set = set(free), set(paid)
    assert len(paid_set) == len(paid) == cost
    assert free.isdisjoint(paid_set)
    assert closure(d, r, free | paid_set) == 1 << d


def check_three():
    for (k, n), paid in BASE3.items():
        rank = k*n + k*(k+3)//2
        cost = (rank + (2 if k == 2 else 0) + 2)//3
        cost += (k, n) == (3, 1)
        replay(k+n, 3, range(1 << n), paid, cost)
        if k == 3 and n != 1:
            assert all((v >> n).bit_count() >= 2 for v in paid)
    for (k, h), paid in CROSS3.items():
        free = {v for v in range(1 << (k+h)) if v >> k == 0 or v % (1 << k) == 0}
        replay(k+h, 3, free, paid, k*h//3)
        assert closure(k+h, 2, free) == 1 << (k+h)
        if k == 3:
            assert all((v % (1 << k)).bit_count() >= 2 for v in paid)
    assert not any(closure(4, 3, (0, 1, *s)) == 16
                   for s in combinations(range(2, 16), 4))
    print("Threshold 3: 13 bases, 4 two-axis patches, exceptional lower bound verified.")


def check_four():
    for n, paid in BASE4.items():
        rank = 16 + 9*n + 3*comb(n, 2)
        replay(n+3, 4, range(1 << n), paid, (rank+6)//4 + (n in (2, 9)))
    # For n=2, ten paid seeds force one per singleton layer. Translate the
    # suffix of the first one to zero. At saturation any paid-paid edge loses
    # another independent scalar. The bitmask filter implements this lemma.
    higher = [4*z+x for z in (3, 5, 6, 7) for x in range(4)]
    neighbours = [sum(1 << (u ^ (1 << i)) for i in range(5)) for u in range(32)]
    checked = 0
    sizes = Counter()
    for inner1, inner2 in product(range(4), repeat=2):
        boundary = (4, 8+inner1, 16+inner2)
        for seven in combinations(higher, 7):
            checked += 1
            paid = boundary + seven
            mask = sum(1 << u for u in paid)
            if any(mask & neighbours[u] for u in paid):
                continue
            sizes[closure(5, 4, (*range(4), *paid))] += 1
    assert checked == 183040
    assert sizes == {23: 6, 25: 13, 26: 10, 28: 3}
    print("Threshold 4: five bases and 183040 normalized n=2 candidates verified.")


# Rodionov, v2, Lemma 6 (first choice of centre in dimension ten).
EVEN = {
    4: [17, 18, 36, 72, 48, 55, 57, 58, 83, 86, 90, 92, 95, 103, 106, 108, 115, 116, 117],
    6: [81, 114, 132, 312, 195, 197, 215, 219, 231, 240, 243, 245, 249, 250, 325, 335, 336,
        342, 354, 369, 375, 379, 382, 400, 405, 410, 412, 426, 450, 474],
    8: [369, 258, 740, 1272, 769, 781, 786, 792, 907, 912, 915, 984, 1000, 1298, 1304, 1349,
        1361, 1392, 1416, 1434, 1456, 1472, 1485, 1490, 1496, 1507, 1509, 1512,
        1521, 1568, 1592, 1673, 1690, 1724, 1746, 1752, 1758, 1765, 1780, 1808,
        1860, 1937, 1982, 2000],
    10: [1169, 1266, 2756, 4984, 3480, 3516, 3601, 3641, 3679, 3684, 3728, 3733, 3773, 3869,
        3976, 3985, 3986, 3996, 4025, 4056, 5198, 5209, 5521, 5528, 5565, 5646,
        5648, 5685, 5702, 5706, 5713, 5740, 5777, 5780, 5784, 5821, 5852, 5905,
        5980, 6041, 6044, 6136, 6296, 6517, 6726, 6810, 6856, 6862, 6924, 6936,
        6969, 7004, 7017, 7096, 7116, 7130, 6250, 7485, 7609, 7695, 7705, 7985],
}
PATCH = [813, 847, 964, 982, 995, 1314, 1325, 1326, 1331, 1333, 1348, 1376, 1379, 1410, 1546,
        1566, 1591, 1675, 1686, 1716, 1532]
STARS = {0, 1, 3, 5, 9, 16, 48, 80, 144}


def check_eight_step():
    for n, paid in EVEN.items():
        rank = 16 + 9*n + 3*comb(n, 2)
        replay(n+3, 4, range(1 << n), paid, (rank+3)//4 + 1)
    free = {v for v in range(2048) if v >> 8 == 0 or v % 256 in STARS}
    replay(11, 4, free, PATCH, 21)
    assert closure(8, 2, STARS) == 256
    print("Four even bases, 21-seed completion and two-neighbour star closure verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_three()
    check_four()
    check_eight_step()
