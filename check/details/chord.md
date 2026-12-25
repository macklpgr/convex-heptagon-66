# The extreme chord

Start with the simultaneous angular selection of [section 3 of the proof](../proof.md) at x,p and the original upper chord. For [stage](stage.md), use the same restrictions on its new extremes.

## Chord restrictions

Assume every live point lies on or below the chord from x to p. Write I,D for cup and cap ranks ending with a specified edge and O,W for the outgoing ranks. A repeated start label at x and y forces I(x,y)≥3 by the label argument in the main proof. More generally this follows whenever L(y)≤L(x) coordinatewise. Reflect at p. Choose any earlier end q with R(q)=R(p).

For any interior live names a,b with I(x,a)≥3 and O(b,p)≥3 we have x<b<a<p and these four form a cup. Indeed the chord gives I(a,p)≥4 and O(x,b)≥4, hence O(a,p)≤2 and I(x,b)≤2. Equality a=b would join two long chains. If a<b then [x,a,b] positive forces I(x,b)≥3, while [a,b,p] positive forces O(a,p)≥3. Both negative violate the four-point sign rule. Now b<a. A negative [x,b,a] would give I(x,b)≥3, and a negative [b,a,p] would give O(a,p)≥3.

When a is a start and b an end, nonextension on their six-cups gives D(b,a),W(b,a)≥2. The cup turns give I(b,a),O(b,a)≥2. Thus A(a),B(b)≥2. Apply this first to repeated points y,q, obtaining A(x),B(p)≥2. Apply it next to all starts whose labels are bounded by L(x) and all ends whose labels are bounded by R(p). The only possible labels in either role are now 22,31,32,33. In particular a 31 start requires L(x)=22. Reflect for ends.

Let a be a 31 start. Then I(x,a)≤2 by the mixed-rank calculation, and D(x,a)≥3 by extending a witness for A(x). Every live x<t≤q likewise satisfies I(x,t)≤2 and D(x,t)≥3. If an end b<a satisfies b≤q, then D(b,a)≥2 so I(b,a)=1 by A(a)=1. But the resulting negative turn x,b,a would give D(b,a)≥4. An end q<b<a would already put q before a. Thus a is no later than every end. Reflect for 31 ends.

## The finite reduction

Choose among all possible selected collections satisfying the displayed geometric and endpoint requirements one with the least number k of paths, subject to k=t+u+2, where t,u are the counts of labels actually represented in each role. This choice is among collections on the live points, including subcollections of the first selection. Each must contain x and p in their roles with their labels repeated, have distinct starts and distinct ends, sorted high pairs, and disjoint-turn conditions at shared internal positions. Other labels of the original family may be absent. All chord restrictions already proved continue to hold. Reflect to arrange t≤u and, when t=u, L(x)≤R(p) numerically.

One more requirement follows from this minimum. Suppose dropping one path preserves x,p and both designated label repetitions. Then it loses no label. Otherwise the remaining k−1 paths have label counts t′,u′ with t′+u′+2≤k−1. Keep x,p with one additional occurrence of each designated label and one occurrence of every other label. This uses at most t′+u′+2 paths, and we can fill to exactly this number from the remaining paths. This gives a smaller collection meeting the requirements.

Thus there are ten possible pairs 1≤t≤u≤4. For each one the [assignment argument](chord.md#assignment-to-the-chord-clauses) maps the selected configurations to clauses of [chord.cpp](../chord.cpp). A verified refutation for every pair eliminates the chord assumption. No restriction on earlier stages of a deletion process is needed.

# Assignment to the chord clauses

Use the collection above. A key in [the ledger](../ledger.tsv) begins with t,u and the width. Width 2 retains just endpoints. Width 6 retains all six positions. The suffix 3 uses the base clauses and 451 adds three deductions below. Index the paths by their distinct starts in increasing order. At most 61 names are needed. The earliest start x is name 0 and p has an extra name tied to the latest end. All other names, including different path positions on distinct paths, may coincide whenever their ordering permits it.

## Shared geometric variables

Use the [common assignment](../assignment.md) for the order, ranks, paths, diagrams and exact tags. The following specifies how these variables apply here.

* Assign literal 1 true. The matrix L is strict chronological order and eq is point identity. Assign s the sign in chronological order independently of the argument order, with a positive sign on repeated actual points. Equal points agree on all these signs.
* I and O are threshold flags for the actual incoming and outgoing edge ranks of color 0 for cups and 1 for caps. An unordered or tied edge has all these thresholds false. The upper thresholds are five cup edges and four cap edges. On a common ordered edge the incoming and outgoing ranks sum to at most six for cups and five for caps. On a turn of a given color the incoming rank in this color increases strictly from the first edge to the second, and weakly from the first edge to the chord. The opposite incoming rank on the chord is no larger than on the first edge by the four-point sign rule. Reverse these for outgoing ranks. Nonextension on the witness cups gives the rank clauses on edges entering marked starts and leaving marked ends.
* For color c, A[i][j][k][c] is a four-point chain of color c from i ending j,k. W[i][k][c] indicates the existence of such a chain with those endpoints. U is the analogous five-cup ending j,k, and V[i][k] indicates a six-cup with the indicated endpoints. All are existential in Q, allowing unnamed witnesses. The clauses impose ordinary chain growth, the absence of opposite four- and five-point chains, and the six-cup chord condition. Set live[j][k] true whenever there is a named earlier point turning positively into j,k. The local filter omits four-name path and packet clauses involving more than two path indices, and sign substitution clauses involving more than three, ignoring x and the extra name p when counting. No omitted clauses are needed.
* Mark a name by before if any marked end precedes it and after if any marked start follows it. The ambient edge lemma in the main proof supplies the four-cap bound on an edge ending a five-cup before a later start and its reflection. The pin at indices d,v,r,e is occupied if a single ambient edge at v has cup rank at least r and cap rank at least e, incoming for d=0 and outgoing for d=1. These downsets obey the extension and opposite-cell rules of the common assignment. In particular the edge lemma excludes an incoming (4,3) cell when after holds and the outgoing counterpart when before holds. The marked path endpoints have positive second digit in their roles, so the cells with r=2,e=1 at these roles are indeed occupied. The first two column heights give the exact digits selected by tag.

## Path and price clauses

Set both and any to conjunction and disjunction. In price, used records the occupied labels on the relevant side and again the occurrences of the designated label at distinct points from the designated endpoint. Choose the active label sets exactly, with their actual cardinalities. The label restrictions, repetitions, chord on live points and mixed-rank turns are those proved in the main note. The inequalities with 31 permit equality of a start and an end.

For two selected paths with starts a<l and respective ends e,f, if l<e<f then [a,l,e] and [l,e,f] are positive by the two chords. Hence I(a,l)+O(e,f)≤4 by joining through the edge l,e. If f<e then l<f<e and [a,l,e],[a,f,e] are positive by the chord of a→e. At least one of [a,l,f] and [l,f,e] is positive. In the first case I(a,f)≥I(a,l) and in the second O(l,e)≥O(f,e). Thus I(a,l)+O(f,e)≤5 by joining at f or l respectively. Here I,O have their ordinary cup-rank meanings.

A path a,b,c,z,d,e has D(a,b)=4 exactly when h(a)=3, by nonextension on its first pair. Reflect for W(d,e) and g(e). Such a high second b cannot be any start, since it ends a five-cap. The sorting and shared-point cross-turn clauses were proved in the main note. If b is high and b<u and u,c′ starts a five-cup, then [b,u,c′] must be negative or b would start a six-cup. Reverse for penultimates. This accounts for paircuts.

## Suffix 451

The additional bits are 64, 128 and 256.

**64.** In extra use the mixed-rank chord argument on all retained interior names. If x<i<j with j a start and I(x,i)≤2, then D(x,i)≥3 by extending a witness for A(x). Thus [x,i,j] is positive, since a five-cap cannot end at j. Reflect at p.

**128.** For ledges choose the first three points p,u,v of a cap witnessing B(p)≥2 with O(p,u)≥2. Every t<p satisfying O(t,p)≤2 gives [t,p,u] negative, hence t,p,u,v is a four-cap.

For a path a,b,c,z,d,e with O(a,p),O(d,p)≤2 the turn [z,d,u] is negative. Otherwise a,b,c,z,d,u would be a six-cup opposite a,p,u. Also [d,u,v] is negative by the four-cap. Thus z,d,u,v is a four-cap and D(z,d)≤2. Reflect at x to obtain W(b,c)≤2 when I(x,e),I(x,b)≤2.

If d<q are penultimates with q starting a five-cap and O(q,p)≤2, then [d,q,p] must be positive. Otherwise d,q,p,u,v is a five-cap. Every earlier point would turn positively into d,q, permitting the five-cup ending d to extend to q. A six-cup end cannot start a five-cap. Reflect at x.

**256.** In predecessor, dropping any row except the first keeps x. Omit the test if that row contains p as its end or if either designated label would lack a second representative in the remaining rows. In every other case the drop must preserve both labels on that row by the minimum-size argument.

