# A single pair of six-cup labels costs at most three hits

Fix an ordered general-position planar set Q without a six-cap or convex heptagon. Compute the ranks I,D,O,W and labels L,R in Q as in [the common assignment](../assignment.md). Take any family of six-cups whose starts all have the same L and whose ends all have the same R. The labels for the two roles may differ.

**Claim.** Three points suffice to meet this entire family. This uses no split, no chord beyond the six-cups themselves and no assumptions about other live families. The statement holds in the packet model as well.

## Reduction to four separated cups

Two arcs s→e, t→f with s<t, e≠f have disjoint open intervals. Indeed I(s,t)≥3 by the equal start label, and the outgoing cup rank on the edge between e,f is at least three by the equal end label. Suppose t<e. If e<f then [s,t,e] and [t,e,f] are positive by the two chords. The two long chains join, giving at least seven cup vertices. If f<e, then [s,t,e] and [s,f,e] are positive by the chord s,e. Thus I(t,e)≥4 and O(s,f)≥4. It follows that O(t,e)≤2 and I(s,f)≤2. So [s,t,f] and [t,f,e] are both negative, by the common-source rank inequalities. The packet on s,t,f,e has two changes, impossible.

Build a simple graph on physical points of Q with an edge for each endpoint pair in the family, merging parallel edges. A point appearing in both roles is one vertex. The graph is a forest. Otherwise take a cycle, its earliest vertex a and its two neighbors b<c on that cycle. The other neighbor of b must be c. An earlier neighbor would be strictly between a and b. A later neighbor different from c would give an edge with a different start and end from a→c which overlaps it in the interior. Both are impossible. But the triangle a,b,c has [a,b,c] positive by the chord a,c. Now I(a,b)≥3 and O(b,c)≥3 join to make a seven-cup.

A vertex cover of this forest is a hit set for all the six-cups. By König's theorem its minimum size equals the maximum matching. Any matching gives entirely separated arcs by the open-interval argument and distinctness of physical endpoints. In particular, four necessary hits would imply four ordered, disjoint six-cups. In fact the minimum hit count, the endpoint cover size and the matching size agree.

## Finite exclusion

Name the 24 vertices of these four successive cups 0 through 23. The starts are 0,6,12,18 and the ends 5,11,17,23. Equal labels at distinct points have positive second digit. The common start label (h,A) and end label (g,B) independently belong to 11,21,22,31,32,33. Add an actual mixed witness x<12 with I(x,12)≥2 and D(x,12)=A, and y>11 with O(11,y)≥2 and W(11,y)=B. The witnesses can coincide with one another or other names when the order permits.

[ordered.py](../ordered.py), key 0,36,0,263, uses the weak chronology, packets, order ties, rank, path and ambient diagram clauses of [the common assignment](../assignment.md). In particular the cell (4,3) is forbidden strictly before a six-cup start by [the edge fact](../proof.md), with reflected condition after a six-cup end. The 24 prescribed names are strictly ordered. Every triple within a designated cup turns positively. The two label digits are enforced as column heights of the actual ambient diagrams. Mixed witnesses need just the lower bounds above, since the corresponding heights give upper bounds. No ranks are assumed maximal inside the selected names.

The second argument 36 is the bitmask of the third start and second end, with starts in bits zero through three. This is the single ow row.

