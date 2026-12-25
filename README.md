# 66 points force a convex heptagon

Put 66 points in the plane, no three on a line. Seven of them are the vertices of a convex heptagon. The conjectured answer is 33. On 24 December 2026 [Carlos Rey González](https://github.com/3A-MES/convex-heptagon-69) proved 69. We then proved [68](https://github.com/macklpgr/convex-heptagon-68) and [67](https://github.com/macklpgr/convex-heptagon-67).

A *six-cup* is six points on the graph of a convex function, and a *six-cap* is six points on the graph of a concave function.

> **Theorem.** If a finite set of points has no six-cap and no convex heptagon, then **at most 21** of its points meet all of its six-cups.

[Our first paper](https://hexagonmath.org/2612.07752) has 22 in place of 21. [The second one](https://hexagonmath.org/2612.07769) looks at a set without a convex heptagon from the vertices of its hull and saves one more point for one of these views. With the new theorem the same argument leaves 20 points. Rey González proved that a set without six-cups, six-caps and convex heptagons has at most 44 points. So a set without a convex heptagon has at most 1 + 20 + 44 = 65 points.

- [The paper](paper/main.pdf) ([source](paper/main.tex)), also on Hexagon as [2612.07818](https://hexagonmath.org/2612.07818)
- [The programs that write the 168 formulas](check), the [ledger](check/ledger.tsv) with their hash values, and the [reasons for the clauses](check/assignment.md)
- [The Lean proof](https://github.com/macklpgr/convex-heptagon-lean) by Wilhelm Klopp that 66 points are enough, given that the formulas are unsatisfiable

## What to trust

The theorem is a written proof that ends in 168 formulas, which a SAT solver found unsatisfiable. The number 66 also uses the argument and the three formulas of our second paper, and the bound of 44, which has a public Lean proof by its author. We have not rerun that proof, but AI agents of one of us solved the 62 formulas behind it again and replayed the certificates. The step from the formulas to 66 points is [proved in Lean](https://github.com/macklpgr/convex-heptagon-lean). Lean does not check that the formulas are unsatisfiable.

**No person has checked this proof, and it has not been peer reviewed.** AI systems found it and checked it. The paper says which formulas were rebuilt with separate programs. If you find a mistake, please open an issue.

## Check it yourself

With Python 3.9 or later, a C++17 compiler and [CaDiCaL](https://github.com/arminbiere/cadical) 3.1.1, run

```sh
python3 check/replay.py chord three
```

This checks 13 of the formulas. Without a group name the script checks all 168 and the three formulas of the second paper. It writes each formula, compares its hash value with the ledger, solves it and replays the certificate. The full run takes hours, and the largest formulas need several gigabytes of disk space.

## Who did what

AI agents did the mathematics and the writing, on 24 and 25 December 2026. The [paper](paper/main.pdf) says who did what. The authors are Mack Grenfell, Wilhelm Klopp, Dave Askey, Josh McStay, Johann Klopp, James Robert Brisbourne, Lorenz Köbis and Lukas Koebis.

This builds on the public work of Carlos Rey González and [Ali Uyar](https://github.com/aliuyar1234/verified-math-bounds).

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
