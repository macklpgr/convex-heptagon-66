#!/usr/bin/env python3
"""es7.py - exact checker and SAT encoder for convex K-gons (Erdos-Szekeres).

QUESTION  Does every set of 33 points in general position contain 7 in convex
          position (points inside the 7-gon are allowed)?  32 points do not
          suffice: see `witness`.  A real counterexample is a points file with
          n = 33 for which `check` prints "avoids_k_gon": true.

COMMANDS  (Python 3.9+, standard library only; `-` as a file name means stdin)
  python es7.py check points.json [--k 7]
      points.json is [[x,y],...].  A coordinate is an integer, a decimal literal
      (taken exactly as written) or a string "p/q".  Prints one JSON line:
        n, general_position, offending  ([i,j] = equal points, [i,j,k] = collinear)
        largest_convex, witness         (indices, counterclockwise), k
        avoids_k_gon                    <- the verdict: true only if in general
                                           position AND largest_convex < k
      If not in general position, largest_convex and witness are null.
  python es7.py witness                 32 integer points with no convex 7-gon
  python es7.py cnf N K [--sym] [--out FILE]
      DIMACS; the comment header explains variables, axioms and what an answer
      means.  In Windows PowerShell use --out, since `>` may write UTF-16.
  python es7.py decode N K model.txt
      model.txt = solver output ("v ..." lines or bare literals), with or without
      --sym.  Prints one JSON line; "valid": true means the orientations satisfy
      the axioms and an exhaustive search, not using the encoding, finds no K-gon.
      "chi" lists the orientations as +/- in variable order.
  python es7.py replay file.cnf proof.lrat
      Checks an UNSAT certificate without trusting the solver.  Make one with
      `cadical --lrat --no-binary file.cnf proof.lrat`.  Prints one JSON line with
      "unsat_verified" and both SHA-256 digests.  It proves the FILE is
      unsatisfiable, not that the file says what you meant.
  python es7.py selftest                cross-checks everything above, < 60 s

  Exit status: 0 = ran (read the JSON for the verdict), 1 = bad input, invalid
  model or failed self-test, 2 = bad command line.

AS A LIBRARY  from es7 import check, exact_points, largest_convex, chirotope, find_gon
  largest_convex() needs integer points in general position (see degeneracy()).

CONVENTIONS  Points are numbered from 0.  chi(i,j,k), i<j<k, is true iff i,j,k
  turn counterclockwise; for points sorted by x: iff j lies below the line ik.
  An s-cup (s-cap) is s points, sorted by x, whose triples are all true (all false).
"""
import argparse
import hashlib
import json
import random
import sys
import time
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, product
from math import comb, lcm

# ---------------------------------------------------------------- real points


def exact_points(raw):
    """Exact integer points with the same orientations as raw (common rescaling)."""
    pts = []
    for p in raw:
        if not isinstance(p, (list, tuple)) or len(p) != 2:
            raise ValueError("every point must be a pair [x, y], got %r" % (p,))
        for c in p:
            if isinstance(c, bool) or not isinstance(c, (int, str, Fraction)):
                raise ValueError("coordinate must be an int, Fraction or 'p/q', got %r" % (c,))
        pts.append((Fraction(p[0]), Fraction(p[1])))
    scale = lcm(*(c.denominator for p in pts for c in p))
    return [(int(x * scale), int(y * scale)) for x, y in pts]


def orient(p, q, r):
    """+1 if p,q,r turn counterclockwise, -1 if clockwise, 0 if collinear."""
    d = (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    return (d > 0) - (d < 0)


def degeneracy(pts):
    """None if in general position, else indices of two equal or three collinear points."""
    first = {}
    for i, p in enumerate(pts):
        if first.setdefault(p, i) != i:
            return [first[p], i]
    for i, j, k in combinations(range(len(pts)), 3):
        if orient(pts[i], pts[j], pts[k]) == 0:
            return [i, j, k]
    return None


def largest_convex(pts):
    """Indices, counterclockwise, of a largest subset in convex position.  O(n^3).

    Walk a convex polygon counterclockwise from its lowest vertex (leftmost if tied):
    the edge directions strictly increase within [0, 360) degrees.  Conversely, a closed
    walk with that property is a convex polygon.  So sort all directed edges by direction
    once and, for each start s, relax them in that order: chain[v] is the longest
    direction-increasing walk from s to v so far.  Needs general position.
    """
    n = len(pts)
    if n < 3:
        return list(range(n))

    def by_direction(e, f):
        (_, _, ex, ey), (_, _, fx, fy) = e, f
        e_down, f_down = (ey, ex) < (0, 0), (fy, fx) < (0, 0)  # direction >= 180 degrees
        return e_down - f_down or ey * fx - ex * fy

    edges = [(u, v, pts[v][0] - pts[u][0], pts[v][1] - pts[u][1])
             for u in range(n) for v in range(n) if u != v]
    edges = [e[:2] for e in sorted(edges, key=cmp_to_key(by_direction))]
    best = (0, None, None)
    for s in range(n):
        chain = [None] * n  # (length, last vertex, chain without the last vertex)
        chain[s] = (1, s, None)
        for u, v in edges:
            c = chain[u]
            if c is None:
                continue
            if v == s:
                best = max(best, c, key=lambda t: t[0])
            elif chain[v] is None or c[0] >= chain[v][0]:
                chain[v] = (c[0] + 1, v, c)
    walk = []
    while best is not None:
        walk.append(best[1])
        best = best[2]
    return walk[::-1]


def is_convex_ccw(poly):
    """Definition: distinct vertices, every triple in cyclic order turns counterclockwise."""
    return len(set(poly)) == len(poly) and all(
        orient(p, q, r) > 0 for p, q, r in combinations(poly, 3))


def check(raw, k=7):
    pts = exact_points(raw)
    bad = degeneracy(pts)
    out = {"n": len(pts), "general_position": bad is None, "offending": bad,
           "largest_convex": None, "witness": None, "k": k, "avoids_k_gon": False}
    if bad is None:
        w = largest_convex(pts)
        if not is_convex_ccw([pts[i] for i in w]):
            raise AssertionError("BUG in es7.py: witness %r is not convex" % (w,))
        out.update(largest_convex=len(w), witness=w, avoids_k_gon=len(w) < k)
    return out


# Erdos-Szekeres construction for K = 7: six clusters of 1, 5, 10, 10, 5, 1 points, coordinates shrunk.
WITNESS = [
    (0, 95235758), (2691, 76188606), (2693, 76188607), (2696, 76188614), (2698, 76188659),
    (2700, 76189082), (3588, 57141454), (3589, 57141456), (3590, 57141457), (3591, 57141480),
    (3592, 57141480), (3593, 57141481), (3594, 57141916), (3595, 57141916), (3596, 57141918),
    (3597, 57141932), (3588, 38094304), (3589, 38094320), (3590, 38094321), (3591, 38094321),
    (3592, 38094754), (3593, 38094755), (3594, 38094755), (3595, 38094777), (3596, 38094778),
    (3597, 38094780), (2691, 19047152), (2693, 19047580), (2696, 19047622), (2698, 19047627),
    (2700, 19047628), (0, 0),
]

# ------------------------------------------- abstract orientations (chirotopes)
# An orientation of n points is a list chi of booleans indexed by tri(i,j,k); chi[0] is unused.


def tri(i, j, k):
    """Index of the triple i<j<k: 1, 2, 3, ... in order of k, then j, then i."""
    return 1 + i + j * (j - 1) // 2 + k * (k - 1) * (k - 2) // 6


def chirotope(pts):
    """Orientation of the points after sorting by (x, y), and that order as indices."""
    order = sorted(range(len(pts)), key=lambda i: pts[i])
    p = [pts[i] for i in order]
    return [None] + [orient(p[i], p[j], p[k]) > 0
                     for k in range(len(p)) for j in range(k) for i in range(j)], order


def quad(chi, a, b, c, d):
    return chi[tri(a, b, c)], chi[tri(a, b, d)], chi[tri(a, c, d)], chi[tri(b, c, d)]


def axiom_violation(n, chi):
    """First a<b<c<d where (abc, abd, acd, bcd) changes sign more than once, or None."""
    for q in combinations(range(n), 4):
        s = quad(chi, *q)
        if (s[0] != s[1]) + (s[1] != s[2]) + (s[2] != s[3]) > 1:
            return list(q)
    return None


def find_gon(n, chi, k):
    """A k-subset in convex position, or None.  Exhaustive; chi must satisfy the axioms.

    Uses only the definition: a set is in convex position iff each 4 of its points are,
    and a<b<c<d are iff an even number of the triples abc, abd, acd, bcd is true.
    """
    ok = {(a, b, c): sum(1 << d for d in range(c + 1, n) if sum(quad(chi, a, b, c, d)) % 2 == 0)
          for a, b, c in combinations(range(n), 3)}

    def grow(chosen, candidates):  # candidates: bitmask of points that keep it convex
        if len(chosen) == k:
            return list(chosen)
        while bin(candidates).count("1") >= k - len(chosen):
            low = candidates & -candidates
            candidates ^= low
            d, rest = low.bit_length() - 1, candidates
            for a, b in combinations(chosen, 2):
                rest &= ok[a, b, d]
            found = grow(chosen + (d,), rest)
            if found:
                return found
        return None

    return grow((), (1 << n) - 1)


# ------------------------------------------------------------------------- CNF

HEADER = """\
es7.py cnf {n} {k}{flag}: orientations of {n} abstract points with no convex {k}-gon
VARIABLES (points 0..{last}; C(a,b) = binomial; T(i,j,k) = 1 + i + C(j,2) + C(k,3))
  T(i,j,k), i<j<k         1..{V}: true iff i,j,k turn counterclockwise (j below line ik)
  T(l,i,j) + {V}*(2s-7)   for s=4..{k1}: forced true if an s-cup starts at l and ends with i,j
  T(l,i,j) + {V}*(2s-6)   for s=4..{k1}: the same for an s-cap
  {base} + {P}*(s-3) + 1 + l + C(r,2)   for s=3..{k1}, l<r: SEP(s,l,r), true if an s-cup runs
      from l to r, false if a ({k}+2-s)-cap does.  (Indices of impossible chains are unused.)
CLAUSES
  1. Axioms (signotope): for a<b<c<d the sequence abc, abd, acd, bcd changes sign at most once.
  2. Chains: s-cup (l..i,j) and i,j,m true  => (s+1)-cup (l..j,m); no {k}-cup.  Caps: same, negated.
     By the axioms, consecutive triples of one sign force that sign on all triples of the chain.
  3. A convex {k}-gon is a cup and a cap sharing both ends, with {k}+2 points counted twice at
     the ends: no {k}-cup, no {k}-cap, and no s-cup with a ({k}+2-s)-cap on the same l, r.
{sym}MEANING
  UNSAT => every {n} points in general position, real or abstract, contain a convex {k}-gon,
           so ES({k}) <= {n}.  (Sort real points by x; their orientations satisfy the axioms.)
  SAT   => only an ABSTRACT example (a pseudoline arrangement).  It says NOTHING about real
           points until someone finds coordinates with these orientations; there may be none.
           Only `es7.py check` on explicit coordinates establishes a real example."""

SYM_HEADER = """\
  4. --sym: T(0,j,k) true for all 0<j<k: points 1..{last} are numbered counterclockwise around 0.
     Loses nothing: point 0 (leftmost) is extreme, so the others have such an order.  Renumbering
     them keeps convexity and the axioms.  Real points: put 0 at the origin and the rest in x>0;
     (x,y) -> (y/x, 1/x) keeps orientations and sorts by angle, and 0 goes far up on the left.
     Abstract points: a violated axiom or a changed 4-gon would involve only 0 and four points,
     and `es7.py selftest` checks all 62 orientations of 5 points.
     So SAT/UNSAT is the same as without --sym, but points 1.. are in angular, not x, order.
"""


def build_cnf(n, k, sym=False):
    """(number of variables, list of clauses); HEADER documents both."""
    if n < 3 or k < 4:
        raise ValueError("cnf needs N >= 3 and K >= 4")
    V, P = comb(n, 3), comb(n, 2)
    base = V * (2 * k - 7)

    def chain(s, cap, l, i, j):  # literal: an s-cup (s-cap if cap=1) from l ends with i,j
        if s == 3:
            return -tri(l, i, j) if cap else tri(l, i, j)
        return tri(l, i, j) + V * (2 * s - 7 + cap)

    def sep(s, l, r):
        return base + P * (s - 3) + 1 + l + r * (r - 1) // 2

    clauses = []
    for a, b, c, d in combinations(range(n), 4):
        for x, y, z in combinations((tri(a, b, c), tri(a, b, d), tri(a, c, d), tri(b, c, d)), 3):
            clauses += [[-x, y, -z], [x, -y, z]]
    for l, i, j, m in combinations(range(n), 4):
        for s in range(3, min(k, i - l + 3)):  # an s-chain needs s-3 points between l and i
            for cap in (0, 1):
                longer = [chain(s + 1, cap, l, j, m)] if s + 1 < k else []
                clauses.append([-chain(s, cap, l, i, j), -chain(3, cap, i, j, m)] + longer)
    for l, i, r in combinations(range(n), 3):
        for s in range(3, min(k, i - l + 3)):
            clauses.append([-chain(s, 0, l, i, r), sep(s, l, r)])
            clauses.append([-chain(s, 1, l, i, r), -sep(k + 2 - s, l, r)])
    if sym:
        clauses += [[tri(0, j, m)] for j, m in combinations(range(1, n), 2)]
    return base + P * (k - 3), clauses


def dimacs(n, k, sym):
    nvars, clauses = build_cnf(n, k, sym)
    head = HEADER.format(n=n, k=k, last=n - 1, k1=k - 1, V=comb(n, 3), P=comb(n, 2),
                         base=comb(n, 3) * (2 * k - 7), flag=" --sym" if sym else "",
                         sym=SYM_HEADER.format(last=n - 1) if sym else "")
    lines = ["c " + h for h in head.splitlines()] + ["p cnf %d %d" % (nvars, len(clauses))]
    lines += [" ".join(map(str, c)) + " 0" for c in clauses]
    return "\n".join(lines) + "\n"


def read_model(text, n):
    """Orientation from solver output; refuses missing or contradictory variables."""
    value = {}
    for line in text.splitlines():
        words = line.replace("[", " ").replace("]", " ").replace(",", " ").split()
        if not words or words[0] == "c":
            continue
        if words[0] == "s" or words[0].isalpha() and words[0] != "v":
            if "UNSAT" in line.upper():
                raise ValueError("the solver answered UNSATISFIABLE: there is no model")
            continue
        for lit in map(int, words[words[0] == "v":]):
            if value.setdefault(abs(lit), lit > 0) != (lit > 0):
                raise ValueError("variable %d is both true and false" % abs(lit))
    missing = [v for v in range(1, comb(n, 3) + 1) if v not in value]
    if missing:
        raise ValueError("model lacks %d orientation variables, first %d" % (len(missing), missing[0]))
    return [None] + [value[v] for v in range(1, comb(n, 3) + 1)]


def decode(text, n, k):
    chi = read_model(text, n)
    bad = axiom_violation(n, chi)
    gon = find_gon(n, chi, k) if bad is None else None
    return {"n": n, "k": k, "valid": bad is None and gon is None, "axiom_violation": bad,
            "convex_k_gon": gon, "chi": "".join("+" if c else "-" for c in chi[1:])}


# ------------------------------------------------------------------- self-test


def random_points(rng, n, size, lens=False):
    """n random grid points in general position; small grids force ties in x and y.
    lens=True takes them from two facing parabolas, so all n are in convex position."""
    pts = []
    while len(pts) < n:
        p = (rng.randrange(size), rng.randrange(size))
        if lens:
            p = (p[0], rng.choice((p[0] ** 2, 2 * size * size - p[0] ** 2 + p[0])))
        if p not in pts and all(orient(a, b, p) for a, b in combinations(pts, 2)):
            pts.append(p)
        elif rng.random() < 0.02:
            pts = []  # stuck: start again
    return pts


def brute_largest(pts):
    """Largest subset in which no point lies in a triangle of three others, by enumeration."""
    def inside(p, a, b, c):
        return orient(a, b, p) == orient(b, c, p) == orient(c, a, p)

    bad = [set(t) | {p} for p in range(len(pts)) for t in combinations(range(len(pts)), 3)
           if p not in t and inside(pts[p], *(pts[i] for i in t))]
    return max(m for m in range(len(pts) + 1) for s in combinations(range(len(pts)), m)
               if not any(b <= set(s) for b in bad))


def extends(cnf, chi):
    """Can chi be extended to a model of the CNF?  Both answers are certain: False comes from
    unit propagation alone, True only after every clause was checked on a full assignment."""
    nvars, clauses = cnf
    val = chi + [None] * (nvars + 1 - len(chi))
    changed = True
    while changed:
        changed = False
        for c in clauses:
            if any(val[abs(x)] is (x > 0) for x in c):
                continue
            free = [x for x in c if val[abs(x)] is None]
            if not free:
                return False
            if len(free) == 1:
                val[abs(free[0])] = free[0] > 0
                changed = True
    if not all(any(bool(val[abs(x)]) == (x > 0) for x in c) for c in clauses):
        raise AssertionError("propagation did not decide the CNF")
    return True


def around_zero(n, chi):
    """The renumbering behind --sym: points 1.. counterclockwise around point 0."""
    def ccw(i, j, k):  # orientation of distinct i,j,k in any order
        return chi[tri(*sorted((i, j, k)))] ^ (((i > j) + (i > k) + (j > k)) % 2 == 1)

    order = [0] + sorted(range(1, n), key=lambda j: sum(ccw(0, i, j) for i in range(1, n) if i != j))
    return [None] + [ccw(order[i], order[j], order[k])
                     for k in range(n) for j in range(k) for i in range(j)], order


def all_orientations(n):
    return ([None] + list(bits) for bits in product((False, True), repeat=comb(n, 3)))


def selftest():
    rng, t0 = random.Random(7), time.time()

    def report(text):
        print(json.dumps({"ok": text, "seconds": round(time.time() - t0, 1)}), flush=True)

    def expect(got, want, what):
        if got != want:
            raise AssertionError("%s: got %r, expected %r" % (what, got, want))

    # 1. checker against enumeration, on tiny grids (many ties) and larger ones
    for trial in range(400):
        pts = random_points(rng, trial % 10, 11 if trial % 2 else 1000)
        expect(check(pts)["largest_convex"], brute_largest(pts), "largest_convex of %r" % (pts,))
    for bad, want in (([[0, 0], [5, 1], [0, 0]], [0, 2]),
                      ([[0, 0], [1, 5], ["1/3", 1], ["2/3", 2]], [0, 2, 3])):
        expect(check(bad)["offending"], want, "offending points")
    report("check = brute force on 400 random sets, n <= 9; degenerate sets are named")
    for trial in range(40):
        pts = random_points(rng, 10 + trial % 7, 60)
        size, chi = len(largest_convex(pts)), chirotope(pts)[0]
        expect((axiom_violation(len(pts), chi), find_gon(len(pts), chi, size + 1)), (None, None), str(pts))
        expect(find_gon(len(pts), chi, size) is None, False, "find_gon on %r" % (pts,))
    report("check = exhaustive 4-point search on 40 random sets, n = 10..16")

    # certificates: a tiny true proof passes, and every damaged version is refused
    tiny = ["p cnf 2 4", "1 2 0", "-1 2 0", "1 -2 0", "-1 -2 0"]
    good = ["5 2 0 1 2 0", "6 0 5 3 4 0"]
    expect(replay(tiny, good), 2, "replay of a true proof")
    for bad in (["5 2 0 1 3 0", good[1]], ["6 0 3 4 0"], good[:1], ["5 1 0 1 2 0", good[1]], ["5 2 0 1 9 0", good[1]]):
        try:
            replay(tiny, bad)
        except ValueError:
            continue
        raise AssertionError("a damaged proof was accepted: %r" % (bad,))
    report("certificate replay accepts a true proof and refuses five damaged ones")
    # 2. the 32-point witness, by both methods
    res, chi = check(WITNESS), chirotope(WITNESS)[0]
    expect((res["n"], res["largest_convex"], res["avoids_k_gon"]), (32, 6, True), "witness")
    expect(find_gon(32, chi, 7), None, "exhaustive search for a 7-gon in the witness")
    report("witness: 32 points, general position, no convex 7-gon (two methods)")

    # 3. CNF against the definition: satisfiable with chi fixed <=> axioms hold and no K-gon
    def compare(n, k, chi, sym=False, cnf=None):
        want = axiom_violation(n, chi) is None and find_gon(n, chi, k) is None
        want = want and (not sym or all(chi[tri(0, i, j)] for i, j in combinations(range(1, n), 2)))
        expect(extends(cnf or build_cnf(n, k, sym), chi), want, "CNF(%d,%d) sym=%s on %r" % (n, k, sym, chi))
        return want

    for n, k, sym in product((4, 5), (4, 5), (False, True)):
        cnf = build_cnf(n, k, sym)
        for chi in all_orientations(n):
            compare(n, k, chi, sym, cnf)
    five = [chi for chi in all_orientations(5) if axiom_violation(5, chi) is None]
    expect(len(five), 62, "number of orientations of 5 points")
    six = [f + list(b) for f in five for b in product((False, True), repeat=10)]
    six = [chi for chi in six if axiom_violation(6, chi) is None]
    expect(len(six), 908, "number of orientations of 6 points")
    for k in (4, 5, 6):
        cnf = build_cnf(6, k)
        for chi in six:
            compare(6, k, chi, cnf=cnf)
    report("CNF = definition on all orientations for N = 4, 5 and all valid ones for N = 6")
    seen = set()
    for trial in range(120):
        k = 5 + trial % 3
        n = k + trial % 4
        seen.add((k, compare(n, k, chirotope(random_points(rng, n, 40, trial >= 60))[0])))
    expect(sorted(seen), sorted(product((5, 6, 7), (False, True))), "(K, avoids) cases covered")
    for k in (6, 7):
        cnf = build_cnf(32, k, sym=True)
        expect(compare(32, k, around_zero(32, chirotope(WITNESS)[0])[0], True, cnf), k == 7, "witness")
    report("CNF = definition on 120 random sets (K = 5..7, N = K..K+3) and on the witness (K = 6, 7)")

    # 4. the renumbering lemma behind --sym; five points suffice for a proof
    for chi in five:
        new, order = around_zero(5, chi)
        expect(axiom_violation(5, new), None, "axioms after renumbering")
        expect(all(new[tri(0, i, j)] for i, j in combinations(range(1, 5), 2)), True, "--sym units")
        for q in combinations(range(5), 4):
            old = sorted(order[i] for i in q)
            expect(sum(quad(new, *q)) % 2, sum(quad(chi, *old)) % 2, "4-gon after renumbering")
    report("--sym renumbering is valid (all 62 orientations of 5 points)")
    print(json.dumps({"selftest": "passed", "seconds": round(time.time() - t0, 1)}))


# ------------------------------------------------------- UNSAT certificates


def replay(cnf_lines, proof_lines):
    """Check a text LRAT proof by unit propagation.  Returns the number of derived
    clauses once the empty clause is reached; raises ValueError at the first bad step."""
    clauses, size, declared, lits = {}, 0, None, []
    for line in cnf_lines:
        if line[:1] == "c" or not line.strip():
            continue
        if line[:1] == "p":
            declared = int(line.split()[3])
            continue
        for x in map(int, line.split()):
            if x:
                lits.append(x)
            else:
                size += 1
                clauses[size], lits = tuple(lits), []
    if declared != size or lits:
        raise ValueError("the CNF has %d clauses, its header says %s" % (size, declared))
    derived, top = 0, size
    for number, line in enumerate(proof_lines, 1):
        f = line.split()
        if not f or f[0] == "c":
            continue
        if f[1] == "d":
            for x in f[2:-1]:
                clauses.pop(int(x), None)
            continue
        x = list(map(int, f))
        cut = x.index(0, 1)
        name, clause, hints = x[0], tuple(x[1:cut]), x[cut + 1:-1]
        if x[-1] != 0 or name <= top:
            raise ValueError("proof line %d is malformed" % number)
        true, done = {-l for l in clause}, False
        for h in hints:
            if h not in clauses:
                raise ValueError("proof line %d uses clause %d, which is absent (RAT steps are not supported)" % (number, h))
            left = [l for l in clauses[h] if -l not in true]
            if not left:
                done = True
                break
            if len(left) > 1:
                raise ValueError("proof line %d: clause %d is not unit" % (number, h))
            true.add(left[0])
        if not done:
            raise ValueError("proof line %d does not follow from its hints" % number)
        clauses[name], top, derived = clause, name, derived + 1
        if not clause:
            return derived
    raise ValueError("the proof never reaches the empty clause")


def replay_files(cnf, proof):
    def digest(name):
        h = hashlib.sha256()
        with open(name, "rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
        return h.hexdigest()
    with open(cnf) as a, open(proof) as b:
        steps = replay(a, b)
    return {"unsat_verified": True, "derived_clauses": steps,
            "cnf_sha256": digest(cnf), "proof_sha256": digest(proof)}


# ---------------------------------------------------------------- command line


def read_text(name):
    data = sys.stdin.buffer.read() if name == "-" else open(name, "rb").read()
    utf16 = data[:2] in (b"\xff\xfe", b"\xfe\xff")  # PowerShell redirection
    return data.decode("utf-16" if utf16 else "utf-8-sig")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("check")
    p.add_argument("points")
    p.add_argument("--k", type=int, default=7)
    sub.add_parser("witness")
    r = sub.add_parser("replay")
    r.add_argument("cnf")
    r.add_argument("proof")
    for name in ("cnf", "decode"):
        p = sub.add_parser(name)
        p.add_argument("N", type=int)
        p.add_argument("K", type=int)
        if name == "cnf":
            p.add_argument("--sym", action="store_true")
            p.add_argument("--out")
        else:
            p.add_argument("model")
    sub.add_parser("selftest")
    a = ap.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(newline="\n")
    try:
        if a.cmd == "check":
            print(json.dumps(check(json.loads(read_text(a.points), parse_float=Fraction), a.k)))
        elif a.cmd == "replay":
            print(json.dumps(replay_files(a.cnf, a.proof)))
        elif a.cmd == "witness":
            if not (len(WITNESS) == 32 and check(WITNESS)["avoids_k_gon"]):
                raise AssertionError("BUG in es7.py: the stored witness is wrong")
            print(json.dumps(WITNESS))
        elif a.cmd == "cnf":
            text = dimacs(a.N, a.K, a.sym)
            if a.out:
                with open(a.out, "w", newline="\n") as f:
                    f.write(text)
            else:
                sys.stdout.write(text)
        elif a.cmd == "decode":
            res = decode(read_text(a.model), a.N, a.K)
            print(json.dumps(res))
            return 0 if res["valid"] else 1
        else:
            selftest()
    except (ValueError, OSError, AssertionError) as e:
        print("es7.py: %s: %s" % (type(e).__name__, e), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
