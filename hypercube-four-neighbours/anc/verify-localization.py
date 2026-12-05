"""Finite certificates for minimum four-neighbour percolating sets in Hamming balls (Python 3.10+)."""

from math import comb

MARKED = {4: [17, 18, 36, 72, 48, 55, 57, 58, 83, 86, 90, 92, 95, 103, 106, 108, 115, 116, 117],
 6: [81, 114, 132, 312, 195, 197, 215, 219, 231, 240, 243, 245, 249, 250, 325, 335, 336,
     342, 354, 369, 375, 379, 382, 400, 405, 410, 412, 426, 450, 474],
 8: [369, 258, 740, 1272, 769, 781, 786, 792, 907, 912, 915, 984, 1000, 1298, 1304, 1349,
     1361, 1392, 1416, 1434, 1456, 1472, 1485, 1490, 1496, 1507, 1509, 1512, 1521, 1568,
     1592, 1673, 1690, 1724, 1746, 1752, 1758, 1765, 1780, 1808, 1860, 1937, 1982, 2000],
 10: [1169, 1266, 2756, 4984, 3480, 3516, 3601, 3641, 3679, 3684, 3728, 3733, 3773, 3869,
      3976, 3985, 3986, 3996, 4025, 4056, 5198, 5209, 5521, 5528, 5565, 5646, 5648, 5685,
      5702, 5706, 5713, 5740, 5777, 5780, 5784, 5821, 5852, 5905, 5980, 6041, 6044, 6136,
      6296, 6517, 6726, 6810, 6856, 6862, 6924, 6936, 6969, 7004, 7017, 7096, 7116, 7130,
      7274, 7485, 7609, 7695, 7705, 7985]}

PATCH = [813, 847, 964, 982, 995, 1314, 1325, 1326, 1331, 1333, 1348, 1376, 1379, 1410, 1546, 1566,
 1591, 1675, 1686, 1716, 2044]

LABELS = {4: {1: [3], 2: [0, 5, 9], 3: [10, 12, 15], 4: [6]},
 8: {1: [10, 24, 57, 92, 130, 149, 155, 158, 191, 195, 204, 229, 249, 254],
     2: [36, 43, 48, 66, 71, 80, 86, 90, 96, 123, 136, 170, 201, 207],
     3: [106, 108, 111, 160, 192, 240],
     4: [102]},
 12: {1: [129, 201, 297, 390, 673, 785, 931, 1059, 1060, 1120, 1212, 1233, 1243, 1286, 1314,
          1610, 1638, 1793, 1865, 1923, 2091, 2121, 2216, 2233, 2339, 2349, 2405, 2432,
          2569, 2626, 2659, 2665, 2704, 2818, 2931, 2948, 3269, 3340, 3348, 3375, 3469,
          3595, 3666, 3671, 3711, 3722, 3736, 3741, 3784, 3855, 3869, 3953, 3977, 4007,
          4053],
      2: [1031, 1035, 1097, 1185, 1601, 2051, 2052, 2056, 2069, 2145, 2181, 2369, 2565,
          3073, 3091, 3101, 3138, 3202, 3208, 3221, 3232, 3297, 3335, 3353, 3369, 3392,
          3600, 3619, 3625, 3653, 3665, 3713, 3843],
      3: [17, 1040, 1283, 1345, 1409, 2064, 3125, 3129, 3633],
      4: [0]}}


SIX = [33, 34, 3, 4, 39, 10, 45, 46, 48, 18, 53, 54, 23, 24, 59, 60, 29, 30]
LABELS[12][3].remove(17)
LABELS[12][3].append(0)
LABELS[12][4] = [17]
for old, new in [(4007, 3751), (1923, 1667)]:
    LABELS[12][1][LABELS[12][1].index(old)] = new
PATCH[PATCH.index(2044)] = 1532
ROWS = [(4, 3, [1, 2, 4, 8]), (8, 229, [1, 2, 4, 128]),
        (12, 785, [16, 256, 512, 1024])]
CENTERS = {4: (3, 7), 6: (19, 27), 8: (25, 91), 10: (284, 669)}


def verify(condition):
    if not condition:
        raise ValueError("certificate failed")


def waves(k, r, groups, helpers=(), donor=None):
    """Synchronous fibre promotions with optional one-site assistance."""
    labels = [0] * (1 << k)
    for level, sites in groups.items():
        for v in sites:
            verify(0 <= v < len(labels) and 0 < level <= r and not labels[v])
            labels[v] = level
    edges = [[v ^ (1 << i) for i in range(k)] for v in range(len(labels))]
    rounds = 0
    while min(labels) < r:
        after = labels.copy()
        for v, level in enumerate(labels):
            if level == r:
                continue
            ns = [labels[u] for u in edges[v]]
            f = ns.count(r)
            other = f - int(donor in edges[v] and labels[donor] == r)
            if f + level >= r or (v in helpers and other >= r - 1):
                after[v] = r
            elif sum(a > level for a in ns) >= r:
                after[v] += 1
        verify(after != labels)
        labels = after
        rounds += 1
    return rounds


def check_rows():
    for k, root, dirs in ROWS:
        groups = {j: vs.copy() for j, vs in LABELS[k].items()}
        c, = groups[4]
        verify((c ^ root) & ~sum(dirs) == 0 and (c ^ root).bit_count() in (2, 3))
        verify([len(groups[j]) for j in (4, 3, 2, 1)] ==
               [1, 3*k//4, comb(k, 2)//2, comb(k, 3)//4])
        radii = [max((v ^ c).bit_count() for v in groups[j]) for j in (1, 2, 3)]
        verify(max(a+b for a, b in zip(radii, [0, 2, 4])) <= 8)
        groups[1].remove(root)
        print(k, radii, waves(k, 4, groups, {root ^ h for h in dirs}, root))


def check_exterior():
    for n, seeds in MARKED.items():
        f = set(range(1 << n))
        marks = [v for v in seeds if (v >> n).bit_count() == 1]
        verify(len(marks) == 4 and {v % 16 for v in marks} == {1, 2, 4, 8})
        verify(set(seeds).isdisjoint(f) and len(set(seeds)) == len(seeds) ==
               1 + (16+9*n+3*comb(n, 2)+3)//4)
        for j, c in enumerate(CENTERS[n], 2):
            paid = seeds.copy()
            if n == 10:
                paid[paid.index(7274)] = 6250 if j == 2 else 6187
            verify(set(paid).isdisjoint(f) and len(set(paid)) == len(seeds))
            verify([v for v in paid if (v >> n).bit_count() == 1] == marks)
            verify((c % 16).bit_count() == j and c < 1 << n)
            verify(max((v ^ c).bit_count() for v in paid) <= 8)
            if j == 2 or n == 10:
                print("base", n, j, waves(n+3, 4, {4: [*f, *paid]}))
    star = {0, 1, 3, 5, 9, 16, 48, 80, 144}
    f = [v for v in range(2048) if v < 256 or v % 256 in star]
    verify(len(PATCH) == 21 and all((v>>8).bit_count() >= 2 and
           v.bit_count() <= 8 for v in PATCH))
    print("patch", waves(11, 4, {4: f+PATCH}))


def check_small():
    for n, seeds, removed, shift in [(6, SIX, 18, 10),
                                     (8, sum(LABELS[8].values(), []), 43, 3)]:
        marks = {(v % (1 << n)) ^ shift for v in MARKED[n]
                 if (v >> n).bit_count() == 1}
        verify(len(marks) == 4)
        punctured = [v for v in seeds if v != removed]
        verify(len(punctured) == len(seeds)-1)
        print("small", n, waves(n, 4, {4: punctured}, marks))
    print("six", waves(6, 4, {4: SIX}))
    # The two small odd cubes also have radius <=8.
    for n, seeds, removed, shift in [(6, SIX, 18, 10),
                                     (8, sum(LABELS[8].values(), []), 43, 3)]:
        total = [v for v in seeds if v != removed] + [v ^ shift for v in MARKED[n]]
        best = min((max((v^b).bit_count() for v in total), b) for b in range(1<<n))
        verify(best[0] <= 8)
        print("small odd radius", n+3, best)


def check_nested():
    nest = {1: {1: [0]}, 2: {2: [0], 1: [3, 12, 48]},
            3: {3: [0], 2: [33, 20, 12, 3], 1: [26, 51, 48, 15, 46]}}
    for r in (1, 2, 3):
        q = {v: j for j, sites in nest[r].items() for v in sites}
        if r > 1:
            verify(all(q.get(v, 0) >= j for j, sites in nest[r-1].items() for v in sites))
        verify(all(v.bit_count()+2*(j-1) <= 2*(r-1) for v, j in q.items()))
        print("nested", r, waves(6, r, nest[r]))


if __name__ == "__main__":
    check_rows()
    check_nested()
    check_small()
    check_exterior()
