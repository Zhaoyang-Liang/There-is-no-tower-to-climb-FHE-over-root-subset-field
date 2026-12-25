"""Inject partial exterior coordinates into five labels on physical triples."""
from collections import defaultdict
from itertools import permutations


def packing(plan, stage):
    if plan.k != 3 or plan.m < 8 or stage not in range(4):
        raise ValueError("This construction covers k=3, m>=8, stages 0..3")
    triples = plan.indices[3]
    if stage in (0, 3):
        return [0], {(((), s) if stage == 0 else (s, ())): (0, i)
                     for s, i in triples.items()}

    overlap = defaultdict(list)
    for a, b in permutations(range(plan.m), 2):
        neighbor = (a + 1) % plan.m
        third = (a + 3) % plan.m if b == neighbor else b
        overlap[tuple(sorted((a, neighbor, third)))].append((a, b))

    repeat_positions = {}
    for triple, pairs in overlap.items():
        if len(pairs) > 2:
            raise ArithmeticError("Overfull overlap bucket")
        for offset, pair in enumerate(sorted(pairs)):
            repeat_positions[pair] = (3 + offset, triples[triple])

    positions = {}
    for (a,) in plan.sets[1]:
        for pair in plan.sets[2]:
            if a in pair:
                b = pair[0] if pair[1] == a else pair[1]
                position = repeat_positions[a, b]
            else:
                triple = tuple(sorted((a, *pair)))
                position = (triple.index(a), triples[triple])
            key = ((a,), pair) if stage == 1 else (pair, (a,))
            positions[key] = position
    return list(range(5)), positions
