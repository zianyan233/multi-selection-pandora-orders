#!/usr/bin/env python3
"""Exact certificates for the multi-selection Pandora probe. Standard library only."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import comb, prod


@dataclass(frozen=True)
class Box:
    cost: F
    law: tuple

    @property
    def mean(self):
        return sum(p * v for p, v in self.law)


def binary(high, p, cost):
    return Box(F(cost), ((1 - F(p), F(0)), (F(p), F(high))))


def top(values, k):
    return tuple(sorted(values, reverse=True)[:k])


class Game:
    """Stop and select, or inspect. A fixed order always takes its first live box."""

    def __init__(self, boxes, k, h, eligible=None):
        self.boxes = tuple(boxes)
        self.k = k
        self.h = h
        self.means = tuple(box.mean for box in self.boxes)
        self.all = (1 << len(self.boxes)) - 1
        self.zero = (F(0),) * k
        self.eligible = self.all if eligible is None else eligible

    def live(self, mask):
        return (i for i in range(len(self.boxes)) if mask & (1 << i))

    @cache
    def stop(self, mask, observed):
        means = top((self.means[i] for i in self.live(mask & self.eligible)), self.h)
        return sum(top(observed + means, self.k))

    def inspect(self, mask, observed, i, continuation):
        next_mask = mask ^ (1 << i)
        return sum(p * continuation(next_mask, top(observed + (v,), self.k))
                   for p, v in self.boxes[i].law) - self.boxes[i].cost

    def actions(self, mask, observed):
        return (self.stop(mask, observed),) + tuple(
            self.inspect(mask, observed, i, self.opt) for i in self.live(mask))

    @cache
    def opt(self, mask, observed):
        return max(self.actions(mask, observed))

    @cache
    def phases(self, mask, observed, orders):
        """Stop, inspect the current head, or advance permanently to the next phase."""
        if not mask or not orders:
            return self.stop(mask, observed)
        advance = self.phases(mask, observed, orders[1:])
        head = next(i for i in orders[0] if mask & (1 << i))
        inspect = self.inspect(mask, observed, head,
                               lambda m, a: self.phases(m, a, orders))
        return max(advance, inspect)

    @cache
    def menu(self, mask, observed, orders):
        if not mask:
            return self.stop(mask, observed)
        heads = {next(i for i in order if mask & (1 << i)) for order in orders}
        scores = [self.stop(mask, observed)]
        for i in heads:
            scores.append(self.inspect(mask, observed, i,
                          lambda m, a: self.menu(m, a, orders)))
        return max(scores)

    def fixed_sample(self, mask):
        """Inspect every box in mask regardless of outcomes, then select."""
        indexes = tuple(self.live(mask))
        gross = F(0)
        for atoms in product(*(self.boxes[i].law for i in indexes)):
            observed = top(self.zero + tuple(v for _, v in atoms), self.k)
            gross += prod(p for p, _ in atoms) * self.stop(self.all ^ mask, observed)
        return gross - sum(self.boxes[i].cost for i in indexes)


def paper_three():
    return (binary(1, F(1, 2), F(1, 10)), binary(5, F(1, 5), F(1, 2)),
            Box(F(1, 2), ((F(19, 25), 0), (F(1, 5), 1), (F(1, 25), 25))))


def family(m):
    low_p = F(1, 10)
    low = binary(F(7, 2), low_p, F(1, 4))
    high = []
    signal = []
    for j in range(1, m + 1):
        t = F(j, 8 * (m + 1))
        p = t / (1 + t)
        sigma = 3 - F(j, m + 1)
        intercept = F(1, 4) + low_p * (t - 2 * t * t)
        cost = (1 - p) * intercept / (1 - low_p)
        high.append(binary(sigma + cost / p, p, cost))
        signal.append((F(1, m + 1), 2 - 4 * t))
    signal.append((F(1, m + 1), F(2)))
    return tuple(high) + (low, Box(F(0), tuple(signal)))


def values(game):
    return game.opt(game.all, game.zero)


def ratios(boxes):
    g = Game(boxes, 2, 2)
    orders = list(permutations(g.live(g.all)))
    one = max(g.phases(g.all, g.zero, (order,)) for order in orders)
    two = max(g.phases(g.all, g.zero, pair) for pair in product(orders, repeat=2))
    opt = values(g)
    print("root stop/open:", *g.actions(g.all, g.zero))
    print("OPT =", opt)
    print("one order =", one, "ratio =", one / opt)
    print("two orders =", two, "ratio =", two / opt)
    print("best fixed sample =", max(g.fixed_sample(mask) for mask in range(g.all + 1)))
    print("one closed claim =", values(Game(boxes, 2, 1)))
    return one, two, opt


def paper_checks():
    print("[v1 cross-checks]")
    g = Game(paper_three(), 2, 2)
    for x in (0, 1, F(99, 20)):
        print("Ex 4.3 x =", x, "stop/open =", *g.actions(g.all, (x, 0)))
    boxes = (binary(12, F(1, 5), F(35, 100)), binary(8, F(1, 10), F(27, 100)),
             binary(20, F(1, 10), F(37, 100)), binary(8, F(1, 10), F(19, 100)))
    for h, exact in ((1, F(135259, 25000)), (2, F(541223, 100000))):
        g = Game(boxes, 2, h)
        val = g.opt(g.all, (F(2, 5), 0))
        assert val == exact
        print("Ex 4.5 x = 2/5, h =", h, "value =", val)


def two_order_lp():
    print("[four boxes and the signal-law LP]")
    boxes = (binary(16, F(3, 10), F(3, 2)), binary(29, F(1, 2), 4),
             binary(21, F(9, 20), F(11, 4)))
    g = Game(boxes, 2, 2)
    xs = (0, 15, 21)
    states = [(x, 0) for x in xs]
    v = [g.opt(g.all, a) for a in states]
    orders = tuple(permutations(range(3)))
    for x, a in zip(xs, states):
        print("x =", x, "stop/open =", *g.actions(g.all, a))

    losses = {tuple(opt - g.phases(g.all, a, pair) for opt, a in zip(v, states))
              for pair in product(orders, repeat=2)}
    pareto = sorted(z for z in losses if not any(
        y != z and all(u <= w for u, w in zip(y, z)) for y in losses))
    delta = (F(171, 200), F(227, 400), F(3, 4))
    for state, d in zip(states, delta):
        scores = sorted(g.actions(g.all, state), reverse=True)
        assert scores[0] - scores[1] == d
    assert pareto == sorted(tuple(delta[i] if i == j else 0 for i in range(3))
                            for j in range(3))
    for z in pareto:
        print("undominated loss =", *z)
    scale = sum(1 / d for d in delta)
    probs = [1 / (d * scale) for d in delta]
    total = sum(a / b for a, b in zip(v, delta))
    dual = [a / (b * total) for a, b in zip(v, delta)]
    assert sum(probs) == sum(dual) == 1
    expected_opt = sum(p * value for p, value in zip(probs, v))
    for loss in losses:
        assert sum(p * gap for p, gap in zip(probs, loss)) >= expected_opt / total
    assert all(weight * d == value / total for weight, d, value in zip(dual, delta, v))
    print("primal signal law =", *probs)
    print("dual mixture over sacrificed rows =", *dual)
    print("finite-family minimax ratio =", 1 - 1 / total)
    one, two, opt = ratios(boxes + (Box(F(0), tuple(zip(probs, xs))),))
    assert two / opt == 1 - 1 / total and one < two < opt
    best_menu = max(sum(p * g.menu(g.all, a, pair) for p, a in zip(probs, states))
                    for pair in product(orders, repeat=2))
    assert best_menu == two
    print("two heads, unlimited switches =", best_menu)


def zero_paths(g, mask, a):
    """All optimal inspection strings on the all-zero risky realization."""
    moves = g.actions(mask, a)
    best = max(moves)
    if moves[0] == best:
        yield ()
    for i, score in zip(g.live(mask), moves[1:]):
        if score == best:
            for suffix in zero_paths(g, mask ^ (1 << i), a):
                yield (i,) + suffix


def family_checks(m):
    print("[unbounded family, m =", str(m) + "]")
    boxes = family(m)
    risky, signal = boxes[:-1], boxes[-1]
    high = risky[:-1]
    qprod = prod(b.law[0][0] for b in high)
    g0 = Game(risky, 2, 0)
    gs = [Game(risky, 2, h) for h in (1, 2)]
    designated = [Game(risky, 2, 1, 1 << i) for i in range(m + 1)]
    expected = F(0)
    for j, (prob, x) in enumerate(signal.law):
        state = (x, 0)
        w = g0.opt(g0.all, state)
        premiums = []
        for b in high:
            p, q = b.law[1][0], b.law[0][0]
            line = (F(9, 10) * b.cost - p * F(1, 10) * (x - 1)) / q
            premiums.append(qprod * line)
        premiums.append(qprod * risky[-1].cost)
        for solver, gain in zip(designated, premiums):
            assert solver.opt(solver.all, state) == w + gain
        assert premiums.count(max(premiums)) == 1 and max(premiums) == premiums[j]
        for g in gs:
            assert g.opt(g.all, state) == w + premiums[j]
            paths = list(zero_paths(g, g.all, state))
            for path in paths:
                assert set(path) == set(range(m + 1)) - {j}
                if j != m:
                    assert path[-1] == m
                assert [i for i in path if j < i < m] == list(range(j + 1, m))
        expected += prob * (w + premiums[j])
        print("x =", x, "W =", w, "premium =", premiums[j],
              "forced closed =", j + 1, "optimal zero paths =", len(paths))
    orders = []
    for bit in range((m + 1).bit_length()):
        first_group = [i for i in range(m + 1) if (i + 1) & (1 << bit)]
        second_group = [i for i in range(m + 1) if not ((i + 1) & (1 << bit))]
        orders.append((m + 1, *first_group, *second_group))
    binary_menu = tuple(orders)
    natural = (m + 1, *range(m + 1))
    forward_phases = (natural,) + binary_menu + (natural,)
    for h in (1, 2):
        g = Game(boxes, 2, h)
        actions = g.actions(g.all, g.zero)
        assert actions[-1] == expected > max(actions[:-1])
        assert g.menu(g.all, g.zero, binary_menu) == expected
        assert g.phases(g.all, g.zero, forward_phases) == expected
    print("root (both budgets) =", expected, "unique first = signal")
    print("binary menu size =", len(binary_menu), "forward phases =", len(forward_phases),
          "both achieve OPT")
    if m == 3:
        g = gs[-1]
        orders = tuple(permutations(range(m + 1)))
        best_pair = max(sum(p * g.menu(g.all, (x, 0), pair) for p, x in signal.law)
                        for pair in product(orders, repeat=2))
        assert best_pair < expected
        print("best two-head menu with unlimited switches =", best_pair)


def budget_checks():
    print("[sharp closed-claim budget constants]")
    for k, h in ((2, 2), (4, 3), (5, 5)):
        boxes = (Box(F(2), ((F(1), F(1)),)),) * k
        caps = [values(Game(boxes, k, r)) for r in range(h + 1)]
        assert caps == list(range(h + 1))
        print("k =", k, "h =", h, "values for budgets 0..h =", *caps)
        w = Game(boxes, k, 0)
        for r in range(1, h // 2 + 1):
            reserved = (1 << r) - 1
            assert w.opt(w.all ^ reserved, top(w.zero + (F(1),) * r, k)) == r
    boxes = paper_three()
    w = Game(boxes, 2, 0)
    top_two = sorted(w.live(w.all), key=lambda i: w.means[i], reverse=True)[:2]
    reserve = [w.opt(w.all ^ (1 << i), top(w.zero + (w.means[i],), 2)) for i in top_two]
    full = values(Game(boxes, 2, 2))
    assert sum(reserve) >= full
    print("Ex 4.3 fixed reserves (descending mean) =", *reserve, "full OPT =", full)


def order_and_commitment_checks():
    print("[one order and committing policies, p = 1/100]")
    p = F(1, 100)
    anchor = Box(F(0), ((F(1), 1),))
    signal = binary(1, F(1, 2), 0)
    a = binary(F(5, 8) / p, p, F(1, 2))
    b = binary(1, F(1, 2), F(1, 8))
    g = Game((a, b, anchor, signal), 2, 2)
    v = values(g)
    one = max(g.phases(g.all, g.zero, (o,)) for o in permutations(g.live(g.all)))
    assert (v, one) == (F(193, 100), F(749, 400))
    print("one-order example: OPT =", v, "one =", one, "ratio =", one / v)

    boxes = (binary(1 / p, p, F(1, 2)), anchor, signal)
    free = Game(boxes, 2, 0)
    best = F(0)
    for closed in range(free.all + 1):
        means = tuple(free.means[i] for i in free.live(closed))
        best = max(best, free.opt(free.all ^ closed, top(free.zero + means, 2)))
    v = values(Game(boxes, 2, 2))
    assert (best, v) == (2, F(9, 4) - p / 2)
    print("committing example: OPT =", v, "committing =", best, "ratio =", best / v)


def fixed_sample_check():
    print("[fixed sample, iid Bernoulli example]")
    s, k, h = 3, 2, 2
    n, p = s * s, F(1, s * s)
    c = p * (1 - F(1, s))
    g = Game((binary(1, p, c),) * n, k, h)
    totals = []
    for m in range(n + 1):
        gross = sum(comb(m, j) * p**j * (1 - p)**(m - j) *
                    (min(j, k) + min(max(k - j, 0), h, n - m) * p)
                    for j in range(m + 1))
        totals.append(gross - m * c)
        assert totals[-1] == g.fixed_sample((1 << m) - 1)
    best = max(totals)
    v = values(g)
    print("n =", n, "cap =", h, "best sample size =", totals.index(best),
          "value =", best, "OPT =", v, "ratio =", best / v)


def main():
    paper_checks()
    two_order_lp()
    budget_checks()
    order_and_commitment_checks()
    fixed_sample_check()
    family_checks(1)
    family_checks(3)
    family_checks(4)
    family_checks(6)


if __name__ == "__main__":
    main()
