# Two isolated cups at the ends

Use [ends21.cpp](../ends21.cpp) after the selection of [the proof](../proof.md). At totals four and five use the [isolated cases](isolated.md). The larger-label selection excludes the following possibilities.

## Statement for selections

Suppose two upper vertices H and Y isolate the outer two cups as in that reduction. Write a,b for the start and end label counts, N=a+b and K=N+2. Assume N≥6. The following combinations of K six-cups on live points are impossible.

* Index the cups by increasing start. Their starts are all distinct, as are their ends. The outer two cups x→H and Y→p are before and after all other cups respectively. Every live i<H<j or i<Y<j gives a negative triple through that vertex. All live H<i<Y give positive [H,i,Y].
* In each role every endpoint label has positive second digit. Each of L(x), R(p) occurs at least twice in its role. There are exactly a distinct start labels and b distinct end labels in the selection. Every start after H has first digit at least two by nonextension at H. Repetition gives this at x too. Reflect for ends. Thus only 21,22,31,32,33 can occur on either side and 1≤a,b≤5.
* At any internal position shared by two cups, the incoming edges differ, the outgoing edges differ and at least one of the two cross turns is negative. Assume the high first pairs have been sorted by their starts, and the high last pairs by their ends, as in the main proof. With high meaning cap rank four on the indicated first or last edge, this is exactly the sorting rule for a first digit three. In the sort only the start or end of a path changes. Its high second point accepts all outgoing turns and remains high, so any required negative cross turn there still comes from the other incoming edge. Reflect for high penultimates. This also preserves the distinct incident edges. Neither sort changes either isolated cup.

All assumptions refer to the actual geometry and ambient ranks. They hold for the K paths selected from a minimal counterexample by the cited argument. The numerical assertion itself needs no hypothesis about the transversal number. Reverse the order, keeping the same colors, to put a≤b. When a=b we may also arrange L(x)≤R(p) as two-digit numbers.

## Deleting paths

Induct on N for the numerical assertion above. At N=4,5 use the separate tests for this exact selection from the isolated-cup reduction, with its specified predecessor conditions. In particular those tests allow both labels of a path to disappear on deletion at N=5.

Consider any interior path whose removal leaves both prescribed extreme repetitions. It cannot lose just one label, since this gives the smaller selection at N−1. Nor can it lose two. In this case n=N−2≥4 labels remain on n+3 paths. Protect the two isolated paths and one further occurrence of each prescribed label, at most four paths. At most n−2 unprotected paths have a unique label. Hence one of the at least n−1 unprotected paths can be removed preserving every label and both repetitions. Use the smaller selection at n. Both applications preserve the geometric conditions, sorting and angle properties even if the ambient points of dropped paths stay in Q. Relabel paths in order of start and reflect when needed.

This is the condition encoded by `predecessor`. An interior path can lose a label only if there is no surviving duplicate in at least one of the prescribed roles. The path ending at p and the first path are protected.

## Assignment

The routines for weak order, equality, signs, chain flags, Young cells and ambient ranks in [ends21.cpp](../ends21.cpp) have the [earlier interpretation](../assignment.md). Apply every comparison and turn to the given actual names, including any cross-role coincidences. A four-point filter omits clauses, which does not affect this interpretation. The six names of a row are the selected cup in order. The extra name p repeats the last name of the last path. The first name of the first path is x. `q0,r0` stand for H,Y. A tag is the exact ambient height pair. `row` is disjunction. Assign `both` and `any` by conjunction and disjunction of their arguments respectively.

`prices` sets the label counts and the repeated labels by disjunctions over the selected endpoints. `limits` fixes the upper turns. `paircuts` uses the positive turns, the actual final and first edge ranks, the incoming rank at least three between equal start labels and its reflection. It imposes the shared-turn and high-sort properties. A high second cannot be a start or prepend another cup's last five vertices, since a five-cap already ends at this point. Reflect at high penultimates.

For the two overlap cuts write s<t for starts and e,f for their respective ends.

* If t<e<f, the chords give [s,t,e] and [t,e,f] positive. Joining yields I(s,t)+O(e,f)≤4.
* If t<f<e then [s,t,e] and [s,f,e] are positive. At least one of [s,t,f] and [t,f,e] is positive. In the former case I(s,f)≥I(s,t) and O(s,f)≥O(f,e)+1. In the latter I(t,e)≥I(s,t)+1 and O(t,e)≥O(f,e). Either case gives I(s,t)+O(f,e)≤5.

`extras` uses the following observations and their reflections. There is an interior start s. The chord [H,s,Y] gives O(H,s)≥2 and nonextension at s gives W(H,s)≥2, so B(H)≥2. Every start s after H gives D(H,s)≥2. If h(s)=2 then [H,w,s] must be positive whenever H<w<s, or D(H,w)≥2 gives h(s)≥3. In particular s with label 21 cannot be strictly after an end e other than H, since I(e,s),D(e,s)≥2 would follow. For each path s,b,c,d,z,e after H, apply the earlier edge fact to b,c starting a five-cup, giving D(b,c)≥3. Reflect to obtain W(d,z)≥3 before Y. Two selected paths cannot share any edge in the same position.

Families S and W add `strengthen`. Read the following also in reverse order.

* For any start s after H, nonextension gives W(H,s)≥2. When s<Y we also have O(H,s)≥2. If the second digit B(H)≤2, every outgoing turn from the pair s,b is positive. Otherwise [H,s,b] negative by nonextension makes W(H,s)≥3, a contradiction.
* If s<t are starts with h(s)≥h(t), then I(s,t)≥2, since otherwise every cap ending at s extends. If also A(s)≥A(t), then I(s,t)≥3, since at rank two any witness for A(s) extends negatively to t and this edge realizes at least A(s)+1. The overlap restrictions are special cases of the cuts above.
* For an end e<t before a start with A(t)=1, nonextension gives D(e,t)≥2, so I(e,t)=1. Hence h(e)≤2 or the resulting cap at t is too long. If H<e then [H,e,t] is negative as well.

Family W additionally uses `shore`. Write the isolated left cup as a₀,…,a₅=H. For any interior cup s,b,c,d,z,e and any of its vertices v, [a₃,a₄,v] is negative. Otherwise a₀,…,a₄,v is a six-cup opposed by the cap a₀,H,v. Likewise no aᵢ with i<5 can prepend either of the five-cups s,c,d,z,e or b,c,d,z,e across H.

If [a₄,c,d] is negative then D(c,d)≥3 via a₃,a₄,c,d. If it is positive then a₄,c,d,z,e is a five-cup. No aᵢ with i<4 may prepend this across H. Also every H<w<e gives [H,w,e] positive, even for ambient w. Otherwise a₄,H,w,e is an opposing four-cap since [a₄,H,w] is negative by nonextension. Reflect these statements for the right isolated cup. In particular at least one of [a₄,c,d] and [c,d,p₁] is positive, with p₁ the point immediately after Y in its isolated cup. Two negatives would give D(c,d),W(c,d)≥3, impossible.

The key begins with D, then a,b and width 6. All rows use mask 1 to suppress some four-point constraints, 256 for the deletion test and 4096 for the first geometric deductions. The total is 4353 for family B. Families S,W additionally disregard H,Y and the last point of the last row when counting distinct path groups in the packet filter. This adds 8192. At a=b these families also add 128 for the numerical order of the two extremal labels by reflection.

