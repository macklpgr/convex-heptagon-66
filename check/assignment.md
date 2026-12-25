# From geometric witnesses to clauses

For each row in [the ledger](ledger.tsv), a geometric failure of the relevant statement in [the proof](proof.md) would satisfy every generated clause. This is the implication needed. All chain ranks and diagram cells use the **original** ambient set Q. Auxiliary names may coincide whenever the stated order, signs and ranks permit. Every variable constructed by a Boolean connective receives its ordinary truth value.

## Case map

| Geometric test | Assignment | Generator | Cases |
|---|---|---|---:|
| Strict paths on the two sides | [Orders, ranks and four-cup exclusion](details/strict.md) | [cover22.cpp](cover22.cpp) | 26 |
| One more path through the separator | [Incidences and actual rank witnesses](details/inclusive.md) | [split21.cpp](split21.cpp) | 47 |
| First upper chord | [Mixed ranks, path counts and overlap](details/chord.md) | [chord.cpp](chord.cpp) | 10 |
| Later upper chord | [Ordered pairs after an isolated cup](details/stage.md) | [stage.cpp](stage.cpp) | 13 |
| One pair of role labels | [Physical endpoint matching](details/two.md) | [ordered.py](ordered.py) | 1 |
| Three role labels | [Two classes with prescribed quotas](details/three.md) | [special3.py](special3.py) | 4 |
| Small isolations and part of the larger one-sided cases | [Ranks, secondary corners and auxiliary paths](details/isolated.md) | [isolated.py](isolated.py) | 11 + 24 |
| Both extreme cups isolated | [Separated paths at the two corners](details/ends.md) | [ends21.cpp](ends21.cpp) | 9 |
| Single isolation with a>b | [Protected paths and branch clauses](details/lower.md) | [lower.cpp](lower.cpp) | 11 |
| Remaining single isolations with b≥5 | [Low end and right corner](details/wide.md) | [sand.cpp](sand.cpp) | 12 |

For the split rows, m is zero or one. Only the optional earlier record b, an isolated cup ending at an upper corner, is used. Some generator sources include other routines from a weaker bound. They are inactive on these keys. The [ledger](ledger.tsv) lists the parameters needed by this proof.

For a single isolation and a+b≥6, the values a=1 and b=1 are impossible by the count in section 7 of the [proof](proof.md) (Lemma 34 of the paper). So the table starts at a=2. For a≤b, L,R are possible new isolated cups on the left or right. C,E are the two upper-chord alternatives of section 7. The last column records exclusions by the [low-end argument](details/wide.md). The Python column uses the letter followed by a,b. The C++ column uses L followed by a,b,6 and the mask 41217, 73985 or 8449 respectively for L, R or C.

| a + b | Python | C++ | Excluded |
|---|---|---|---|
| 2 + 4 | L R C E | | |
| 3 + 3 | L R C E | | |
| 2 + 5 | | L R C | E |
| 3 + 4 | L R C E | | |
| 2 + 6 | | L C | R E |
| 3 + 5 | L C | R | E |
| 4 + 4 | L R C E | | |
| 3 + 6 | | L C | R E |
| 4 + 5 | L C | R | E |
| 4 + 6 | C | L | R E |
| 5 + 5 | L C | R | E |
| 5 + 6 | C | L | R E |

The case-specific references above also give the interpretations where letter names differ. For instance the isolated Python source uses R for incoming cap rank. The conventions below use the split generators for notation.

## Ordering and turns

Literal 1 is true and −1 is false. `add` and `clause` omit clauses containing the true literal and omit false literals from the remaining clauses. The first input clause fixes 1.

Assign `L[i][j]` precisely for i<j chronologically. This is unrelated to the label L. Assign `eq` to equality. Assign `s[i][j][k]` the sign in increasing chronological order, independent of the order of the arguments, setting it true when actual points coincide. Equal points therefore agree on all incident signs. In `order` some comparisons are constants by the chosen path and event orders. The rest obey trichotomy, transitivity and substitution.

## Rank and chain variables

Color 0 denotes cups and 1 caps. `I(i,j,c,r)` means that the ambient incoming chain rank in color c on edge i,j is at least r. `O` means the outgoing version. All are false if the edge is not strict. At threshold one they equal the order literal. Thresholds 6 for cups and 5 for caps are false. Each pair of incoming and outgoing ranks sums to at most 6 or 5 respectively. The rank flags agree at equal names.

For i<j<k turning in color c the incoming c rank increases strictly from i,j to j,k and cannot decrease from i,j to i,k. In the latter case replacing j by k keeps the last turn, by the four-sign rule. The incoming opposite rank at i,k cannot exceed that at i,j by the same rule. Reflect for outgoing ranks. Nonextension at a start j gives outgoing cap rank at least two on i,j and incoming cap rank at most three. Reflect at an end i. Assign `live[j][k]` true if a selected predecessor makes a positive triple with j,k. This variable has no subsequent restrictive use.

The remaining chain flags use genuine ambient chains on the indicated endpoints and last edge.

| Flag | Meaning when true |
|---|---|
| A[i][j][k][c] | Four-chain of color c from i ending j,k |
| W[i][k][c] | Four-chain of color c from i to k |
| U[i][j][k] | Five-cup from i ending j,k |
| V[i][k] | Six-cup from i to k |

These are existential conditions, including unnamed intermediate points. Set them false when the required comparisons fail. The clauses of `ranks` and `paths` now assert the four-sign rule, chain extensions along consecutive turns, the six-cup chord condition and the impossibility of a four-chain opposite a five-chain. This interpretation of V permits a partially named cup in an earlier frame.

## Diagrams and labels

Assign `before[i]` if any marked end is strictly before i, and `after[i]` if any marked start is strictly after i. The four-cap implication of `edge` is the edge fact in the proof and its reflection. It applies to ambient cups irrespective of when the marked roles occur.

In `young`, `pin(0,i,r,e)` means that some one ambient edge into i has both cup rank at least r and cap rank at least e. With first argument 1 use outgoing ranks on a common edge from i. The indicated cells are closed downward. An incoming pin at i forces every edge from i to have incoming cup rank greater than r or incoming cap rank greater than e, according to the actual turn. Conversely incoming cup rank at least r+1 on i,j gives cell (r,1) at i by dropping j. The cap version gives (1,e). Reflect these rules for outgoing pins. Opposite cells (r,e) and (6−r,5−e) at the same point cannot both occur. The joining turn would give at least six cup edges or five cap edges.

At a marked start incoming (2,1) is present and (1,4) absent. Outgoing (5,1) is present. Incoming (4,3) at i is impossible if `after[i]` holds, since the edge would have outgoing cap rank at least three and incoming cap rank at least three. Reflect at ends and for `before`.

`tag` is exact equality of the heights in columns 1 and 2 with the respective digits. In `repeated` set just the selector for the actual common label. The allowed lists and required cup ranks follow from the label argument and the position of the possible earlier corner. `exacttag` restates the two height equalities, the upper bounds on incoming ranks and their implications for outgoing edges. In particular if h is the first height then an edge from the point has incoming cap rank at most h+1 by dropping its last endpoint. `fixed` adds the specified cup turns and retained edge ranks for the chosen witnesses.


## Input filtering

The generators count input clauses after simplification of constants. Four-name filters omit certain clauses involving many different paths. Every retained clause has the same interpretation as in the full set of geometric implications. Omitting constraints imposes no further requirement on a geometric example.

The script [replay.py](replay.py) writes every formula, compares its SHA-256 with the ledger, solves it and replays the certificate.

