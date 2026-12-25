# Paths incident with the separating vertex

Use [split21.cpp](../split21.cpp), [the common interpretation](../assignment.md) and the notation and optional earlier frame of [the strict case](strict.md).

## When the point H is necessary

The prefix is empty when m=0. With m=1, orient the earlier isolated cup on the left, denoted b. Suppose N=k+l+m−1 and the current family needs k+l+1 hits. At least one side, **including** its cups incident with H, needs one hit more than its strict side. Otherwise the two inclusive transversals together cover the family in k+l hits. Say the left side needs k+1. The right-hand case is obtained by interchanging the roles of the two sides in this selection. For a specified earlier b we test both sides without reversing the prefix.

Use the slope flow of [section 3](../proof.md) to obtain k+1 paths on the inclusive side and l on the other strict side. At most one left path ends at H. If all are strict then the earlier numerical exclusions on selections, applied to counts k+1,l, give N≥k+l+m. These do not require the minimum cut to equal the number of paths retained. A count of five on one side is already excluded by the earlier ceiling row. Where an arbitrary H incidence is needed, use a cup through H which exists by liveness. Thus one of the left paths ends at H. Mark it as the extra path.

The strict selection sorts all strict penultimates and strict ends together and all high starts with their second points. Sort the high starts including the extra path. This preserves the high first-pair properties and disjointness of slope intervals. A high incoming pair ends a five-cap, hence accepts every outgoing turn in a cup. At a shared second point only the other path can supply the negative cross turn, which is unchanged. The strict penultimate sort may encounter a point p shared with the extra path as its penultimate. In the strict paths every incoming turn into a final pair p,e is positive both before and after sorting. Thus the necessary negative cross turn at p is into p,H, and does not change. No other new issue occurs in the two sorts. Index the resulting strict paths by their starts, using reversed order on the right.

## Additional cases and assignment

Follow [the common assignment](../assignment.md) for all unchanged clauses in [split21.cpp](../split21.cpp), including positivity of the second digits, ambient edge rule and four-cup lemma. The table counts rows according to the prefix.

| Prefix | Strict pairs | H role | Upper budget on the labels of selected paths | Checks |
|---|---|---|---|---:|
| Empty | 1≤l≤k≤4, k+l≥3 | Both roles if k≠l, ending if equal | k+l−1 | 15 |
| b | All ordered pairs 1≤k,l≤4 | Both roles | k+l | 32 |

With empty prefix k=l=1 is automatic from N≥2. The selected paths include the extra one in the label count. Prior event labels are not counted unless they occur on selected endpoints. As before the first five key characters are the witness mode, strict left count, strict right count, incidence code (1 ends at H, 2 starts at H), and label budget. Prefix letters and flags follow.

D uses the previous dense clauses on the strict paths and takes the extra cup simply as a witness through H. Families I and U also impose `inclusive` on the side of that witness.

* The extra path has a distinct start in the local side order and must satisfy the shared-point negative cross-turn condition at every internal position with respect to the other paths on its side. This was proved above.
* The high first pair property, its sorting, the reflected four-cap rule after any earlier end, equal-label rank growth and the open-interval restriction for equal pairs of labels hold for the extra path by the very same arguments. None of these uses strictness of its endpoint. In particular, its penultimate is not required to start a five-cap.
* Flag d uses the smaller exclusions by dropping one strict path from a side with at least two, preserving the extra path and its stated properties. The assertions concern arbitrary such selections. Reflect when an earlier row used symmetry for the empty prefix. Any shortened b witness may be restored. These predecessors are checked in ledger order. As in the strict case the tag budget is attained exactly and the label of any endpoint of a droppable path occurs again.

Family U retains actual ambient witnesses for the second digit at both ends of every chosen path. At a start v choose p<v with I(p,v)≥2 and D(p,v)=A(v), possible since the digit is positive. Use the reflected condition for end labels. Flags g,G name these witnesses at both ends of strict paths, u,U at both ends of the extra path. Flag v also retains one at the old end q of b. They can tie any other names or one another wherever the signs and chronology permit. No witness is marked as a start or end. They are omitted from the name ranges subject to the live constraints at the earlier event and both split sides. Their actual points can be anywhere in Q consistent with their ranks. The only special clauses on such a witness require the strict edge, cup threshold two and the cap-rank lower bounds from the actual second digit. All ordinary ambient rank, order, diagram and chain clauses still apply.

These exclusions rule out needing k+l+1 hits in the remaining equality cases and prove the claim. No additional matching conditions on physical endpoints or label multiplicities are assumed.

