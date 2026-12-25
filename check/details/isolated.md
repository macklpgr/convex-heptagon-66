# Assigning the isolated-cup clauses

Use the selections and order of the [proof](../proof.md). For [isolated.py](../isolated.py), inputs are d, the second alternative 0 or 1–4 (none, L, R, C, E), counts a,b and a mode, the sum of the indicated bits. Write s,b,c,d,z,e for a generic path, in positions 0 through 5, with subscripts to distinguish counts. The first path is A=(A₀,…,A₅) with A₀=x and A₅=H. The last point p is designated by last on the corresponding end. A point can have both roles.

## Shared base

* Literal 1 is true. lt is strict order of actual points, with neither comparison true for tied names. sig is the sign after chronological sorting, positive on repeated points. The tie clauses substitute equal names in signs, diagrams and ranks.
* I,R,O,W in the code are the actual rank thresholds I,D,O,W respectively, false on tied or reversed edges. The rank ceilings are five cup and four cap edges. On an ordered edge I+O≤6 and D+W≤5. A turn grows the corresponding incoming rank strictly on the new edge and weakly on the chord. For the opposite color the incoming rank on the chord is no larger than on the first edge. The packet permits replacing the last point of the witnessing chain by the middle point. Reflect for outgoing ranks.
* path(i,j,k,sign,r) means an ambient r-vertex chain starting at i and ending on j,k. span records the existence of a chain with specified endpoints. A four-point chain and opposite five-point chain sharing both endpoints would make a convex seven. A six-cup has every intermediate point below its chord. All triples of a selected path are positive. Its edge from position i to j has I≥i+1 and O≥6−j.
* pin(rev,v,c,d) denotes a single ambient edge at v with cup rank at least c and cap rank at least d, incoming unless rev requests outgoing. Thresholds are downward closed. Positive turns increase the first rank, negative turns the second. An incoming cell (c,d) excludes outgoing ranks bounded by c,d respectively. The cells (c,d) incoming and (6−c,5−d) outgoing cannot coexist, since either turn would join a forbidden chain. A selected start cannot end a five-cap. Reflect at ends.
* tag is the exact pair of heights in the first two columns at a marked endpoint. Counts are distinct active labels in each role. The designated repetitions are disjunctions over other endpoints. Equal labels on starts s<t give I(s,t)≥3 by [the main proof](../proof.md). Reflect at ends. The extra live E names y,y′ are actual starts with equal labels, even when their label disappears from the selected paths.
* Disjoint slope intervals at a shared point in the same position give distinct incoming neighbors, distinct outgoing neighbors and at least one negative cross turn. A high first pair has D=4 exactly when h(s)=3 by nonextension. Reflect at ends. High pair sorting is from the [chord proof](chord.md), included also in the larger sort below.

Bits 1,2,4,8 are packets, paths, ties and high sorting. Bits 16 and 32 retain all internal positions. Bit 256 enables diagrams. Bits 1024 and 2048 together omit four-name clauses involving more than two paths, ignoring x,H and also Y,p at d=2, and additional names y,y′ at E. This weakens the formulas and needs no assertion on omitted quadruples.

## Overlap and earlier witnesses

**128.** For paths with starts s<t and ends e,f, if t<e<f then [s,t,e] and [t,e,f] are positive by the two chords. Joining through t,e gives I(s,t)+O(e,f)≤4. If f<e then [s,t,e] and [s,f,e] are positive. At least one of [s,t,f],[t,f,e] is positive by the packet. In the first case I(s,f)≥I(s,t) and O(s,f)≥O(f,e)+1. In the second I(t,e)≥I(s,t)+1 and O(t,e)≥O(f,e). Either gives I(s,t)+O(f,e)≤5.

**4096.** By the edge fact in section 1 of the main proof, before a strictly later six-cup start an edge ending a five-cup has W≥3. Reflect for edges beginning five-cups after a selected end. This excludes the incoming cell (4,3) before any later start, and its reflection. We have D(b,c)≥3 on paths after H. At d=2 also W(d,z)≥3 on paths before Y.

For a start s after H, D(H,s)≥2 by nonextension at H. If h(s)=2 then [H,w,s] must be positive whenever H<w<s since D(H,w)≥2. A start with label 21 cannot admit any selected end f strictly between H and itself. Otherwise D(f,s)≥2 by nonextension at f and I(f,s)≥2 by that positive turn. Reflect at d=2. An interior start s has W(H,s)≥2 by nonextension at s. The upper chord H,p or H,Y gives O(H,s)≥2, proving B(H)≥2. Reflect at Y at d=2. The second of a high pair cannot start a six-cup, so cannot prepend the last five points of any selected path. Reflect for high penultimates.

**8192.** Set both and some to conjunction and disjunction. The predecessor rule from the proof forbids losing either label on a removable path for K≥8. At K=7 it forbids losing exactly one.

## A single isolated cup

**32768.** For any strict start t and live H<v<t a negative [H,v,t] gives W(H,v)≥3 by W(v,t)≥2. Then B(H)≥3 since [H,v,p] is positive. On any upper chord u,p (here H,p), interior names i,j with I(u,i)≥3 and O(j,p)≥3 satisfy u<j<i<p in cup position. Indeed [u,i,p],[u,j,p] positive imply O(i,p)≤2 and I(u,j)≤2. Equality is impossible. If i<j then positive [u,i,j] or [i,j,p] is impossible by these bounds, while two negatives violate the packet. At j<i, negative [u,j,i] would give I(u,j)≥3 and negative [j,i,p] would give O(i,p)≥3.

Here is a detail for I(H,s)≥3 at a strict start s. If some strict q<p has R(q)=R(p), use O(q,p)≥3 and the preceding calculation. Nonextension gives both D(q,s),W(q,s)≥2, the cup gives I(q,s),O(q,s)≥2, so A(s),B(q)=B(p)≥2. If no such strict q exists then R(p)=R(H) gives B(p)≥2, and I(H,s)≥3 with D(H,s)≥2 gives A(s)≥2 directly.

When B(p)≥2 choose p,u,v forming a cap with O(p,u)≥2. Every t<p with O(t,p)≤2 yields the four-cap t,p,u,v. Thus an end t of this kind has g(t)≥3. For a selected path s,b,c,d,z,e with O(s,p),O(z,p)≤2, the turn [d,z,u] is negative since otherwise the six-cup s,b,c,d,z,u opposes the cap s,p,u. Also [z,u,v] is negative by the four-cap. Hence d,z,u,v is a four-cap, implying D(d,z)≤2. If penultimates z<q have O(q,p)≤2 and q starts a five-cap, then [z,q,p] is positive. Otherwise z,q,p,u,v would be a five-cap, forcing every earlier point to turn positively into z,q. This appends q to a five-cup ending at z, impossible. This is the [terminal cap lemma](chord.md#suffix-451).

**131072.** For starts s<t, if h(s)≥k and h(t)≤k then I(s,t)≥2. Otherwise a cap realizing h(s) appends t. Similarly, A(s)≥k and A(t)≤k with I(s,t)≥2 force I(s,t)≥3 by extending the mixed witness. Reflect for ends.

Consider a strict end e and a start s with H<e<s. Then D(e,s),W(e,s)≥2. In particular R(e) cannot be 11. If B(e)=1, O(e,s)=1. Hence [e,s,p] is negative and [H,e,s] is positive by the packet on H,e,s,p. If A(s)=1, I(e,s)=1, forcing [H,e,s] negative instead. In this latter case B(H)≥3 by the first argument for bit 32768.

For B(e)=1 and a further start t>s, [e,s,t] is negative. Therefore W(e,s)≥3 and D(s,t)≥3 by nonextension at t and e respectively. Any further start u>t has [s,t,u] positive. Otherwise prepend the penultimate before e and append the second after u to e,s,t,u for a six-cap. In the other direction, for e<f<s both ends followed by an A(s)=1 start, [e,f,s] is negative, so g(e)≥3. A negative [H,e,f] would give D(f,s)≥4, impossible. Three such ends e<f<g turn positively by the same six-cap argument.

The remaining disjunctions about unique endpoint labels follow from the predecessor rule. Outside protected positions a unique end label means the same row supplies the sole required repeat of L(x). A unique start label requires the path ending at p or a repeat of R(p).

**262144.** Use the separation argument from the [two isolated cups proof](ends.md). For every live v>H, [A₃,A₄,v] is negative, else A₀,…,A₄,v is a six-cup opposed by A₀,H,v. No Aᵢ before H may prepend the five-cups s,c,d,z,e or b,c,d,z,e on a later selected path, and [Aᵢ,s,b] is negative by nonextension. In fact A₄ may not prepend any ambient five-cup starting after H, because [A₄,H,v] is negative even for any ambient v>H, by nonextension at H.

If [A₄,c,d] is negative, then D(c,d)≥3. Otherwise A₄,c,d,z,e is a five-cup, so [H,w,e] is positive for every H<w<e including ambient w, to avoid the opposing four-cap A₄,H,w,e. The mixed-rank calculation of bit 32768 therefore applies with chord H,e including the order implication on each intervening start t and end f. Finally D(c,d)≥3 implies [c,d,t] positive at any later start t, or h(t)≥4. So I(d,t)≥4. The same argument on b,c gives [b,c,t] positive and I(c,t)≥3 whenever c<t.


**67108864.** The C,E rows forbid simultaneous repeated strict labels on the chord extremes when y is a selected path start, by the [earlier-corner calculation](stage.md) in the proof. In E, if R(p) repeats within the strict paths then y and its extra witness y′ guarantee both actual repetitions. The [chord restrictions](chord.md) give A(y),B(p)≥2, exclude 11 and 21, and constrain 31. Every 31 start requires L(y)=22 and is no later than any strict end. Reflect for 31 ends. The order inequality permits equal actual points.

**134217728.** This uses the enlarged sorting rule. Call a start s eligible if h(s)=3 or W(u,s)≤2 for some ambient u<s. In both cases W(s,b)=1 for its first follower b. In the second case [u,s,b] is negative, so a longer cap on s,b would contradict W(u,s)≤2. Consequently b cannot start a six-cup or prepend any other path's last five vertices.

Sort all eligible starts and their seconds together by exchanges. Suppose s<t<v<b pairs s,b and t,v in an inversion of eligible pairs. If [s,t,b] were positive and h(s)=3, t would end a five-cap by replacing b in the cap using the packet. In the alternative W(u,s)≤2, the negative [u,s,b] and positive [s,t,b] give [u,s,t] negative, leading to the cap u,s,t,v. Both cases are impossible. So [s,t,b] is negative and t may replace s in its cup. Also [s,v,b] is positive, for otherwise v could start a six-cup by replacing s. Now s,v ends a five-cap in the high case. In the other case [u,s,v] is negative by the packet, so again W(s,v)=1. Thus s,v accepts the path from v. Eligibility depends only on s and persists.

An eligible first pair makes every outgoing turn positive, so any negative cross turn at a shared second must belong to the other, unchanged incoming edge. No two eligible pairs can share a second. Distinct incident neighbors and angular disjointness survive the sorting. Reflect at ends and penultimates. The code tests eligibility using only named points, a subset of those sorted by the full ambient criterion.


**268435456.** In L all starts after the second separator V follow a strict end V and cannot have label 21. The proof for h=2 at H applies equally at V. If B has start label 21 then A must bear this label too. Indeed in the original family the role was repeated and V separates B from all later starts. This property survives every allowed restriction.

In R let U be the last start, with path U,Q₁,…,Q₅. No end before U can be 11 by nonextension at U, and the label at p is repeated. Every interior end e has W(e,U)≥2. There is one such end, and [H,e,U] is positive, giving A(U)≥2. The arguments for h=2 at H and D(b,c)≥3 after H apply in reverse to g=2 and W(d,z)≥3 before U. The mixed-rank calculation applies on H,U.

For each interior path reverse the argument of bit 262144 using the last path. All needed upper negatives [i,U,Qⱼ] have i>H, so the second upper vertex need only belong to G. In particular [c,d,Q₁] negative gives W(c,d)≥3, and a positive sign makes s,b,c,d,Q₁ a five-cup. No Qⱼ with j≥2 may append this five-cup across U. This positive turn implies [s,i,U] positive for every ambient s<i<U, or s,i,U,Q₁ would be the opposite four-cap. At least one of [A₄,c,d] and [c,d,Q₁] must be positive since otherwise D(c,d)+W(c,d)≥6.


**536870912.** In C,E use [y,i,p] positive for strict y<i<p. The mixed argument with anchors y,p and the terminal cap lemma apply in both directions with A(y),B(p) as the respective guards. In particular I(y,i)≤2 with A(y)≥2 forces D(y,i)≥3 by appending i to the mixed witness. A later start t then has [y,i,t] positive. Reflect at p.

If any strict e<p has O(e,p)≥3 and t is a strict start with I(y,t)≥3, the middle pair e,t in the cup y,e,t,p gives A(t),B(e)≥2. In C this excludes every 21 start after y whenever such e exists, by label domination. In either chord alternative, if such t exists and B(p)≥2 then every strict end e labeled 11 or 21 is impossible, and 31 requires R(p)=22. Otherwise O(e,p)≥3 by domination. Moreover such a 31 end e cannot precede any strict start s. If e<t, then O(t,p)≤2 by the chord, hence W(t,p)≥3 from the mixed witness at p. Nonextension gives W(e,t)≥2, hence O(e,t)=1 and [e,t,p] negative by the low second digit. This makes g(e)≥4. For t≤e<s use s in place of t since the mixed-rank calculation gives O(s,p)≤2.

**1073741824.** At C let s be the selected start of the path ending at p. Take an actual extra path starting at t in G with L(t)=L(s), requiring t≠s if this label differs from L(x). This is possible by repetition in F since x is the only start outside G. Otherwise use a member with start s. Its end f may coincide with p. All points are live. This path need not be disjoint in angle from any selected path. The required witness persists on taking restrictions, since the selected path ending at p remains.

If R(p)=11, choose an earlier selected q with R(q)=11, so O(q,p)≥3. No actual start can follow q, by nonextension. For any start u>s, the chord s,p therefore forces I(s,u)≤2, since q≥u and the mixed-rank calculation would require q<u. In particular when t≠s, equality of the start labels forces t<s. Then f<p, since applying the same argument to a cup t→p with later start s would give a contradiction.

The L use of bit 67108864 repeats the corresponding parts of the separation argument from bit 262144 at the second isolated path B. Only later selected paths are used. The upper negatives [i,V,j] hold on G for i<V<j, and nonextension on the last pair into V still applies on all ambient points. Thus D(c,d)≥3 or [B₄,c,d] is positive, and in the latter case every ambient V<w<e is below the chord V,e.

**2147483648.** Set lo true when some end label 11 or 21 occurs. Take the smaller such label. It occurs on a strict end q<p, because B(H)≥2 and p has a repeat. It is dominated by R(p), so O(q,p)≥3. The rank calculation at H,p gives I(H,t)≤2 for every strict start t, since otherwise B(q)≥2. In C or E the same calculation at y,p gives I(y,t)≤2 at every later start, including actual starts outside the selection. Thus E is excluded by y′. In C no later start has a label dominated by L(y), excluding 21 and the repeated L(x).

For any six-cup s→p on live points and any later start t, one also has I(s,t)≤2. Indeed if s<q the mixed calculation applies on s,p. For s=q one has [q,t,p] positive by the six-cup, hence O(q,t)≥2 and W(q,t)≥2, contradicting B(q)=1. For q<s<t, nonextension gives W(q,s)≥2 and so O(q,s)=1. Therefore [q,s,t] is negative and W(s,t)≥2 forces g(q)≥3, again impossible. This proves the bit 1073741824 consequences t<s and f<p for the extra path whenever lo holds and L(s) differs from L(x), extending the case R(p)=11.

## Larger-row options

**4294967296 and 8589934592.** These only omit clauses. The first suppresses sign substitutions on ties when the four names have more than two path indices after the earlier grouping. The second suppresses turn clauses on triples of internal positions from more than two groups.

**17179869184.** The first-corner implications use only D(H,t)≥2. At a start t of label 21 or 31 one has I(H,t)=1, hence h(H)<h(t). All five start labels force h(H)=1. Four or more start labels guarantee a strict start of first digit two since L(x) repeats. Thus when lo holds, A(H)≤1 since I(H,t)≤2 and D(H,t)≤2 there.

The consequences of lo in C are also given directly on the labels. With four or more start labels, L(y) can only be 21,22,31 since no later start label is dominated by it. With all five it must be 21. At L with all five, 21 must occur on B. An end 11 follows or equals the last start. A 21 end cannot lie strictly before two starts, by the same argument used at q<s<t above. The predicate beforelo for a path s→e indicates an earlier strict end q<e carrying 11 or carrying 21 when R(e) is not 11. Thus R(q)≤R(e) in both components. For s<t<e, I(s,t)≤2 by the lo argument applied on the chord s,e.

If B(H)≤2 then W(H,s)≤2 on every strict start since [H,s,p] is positive. Thus all these starts are eligible, have W(s,b)=1 and have their seconds sorted. The direct coordinatewise comparisons of tags follow the rule in bit 131072.

For any strict start s the turn [A₀,A₁,s] is positive. Indeed h(x)≥2 since the label repeats on a strict start. Thus D(A₀,A₁)≥3 by nonextension, while a later six-cup start cannot end a five-cap. If a later start t has label 21, [H,s,t] is positive since h(t)=2, hence I(s,t)≥2 and D(s,t)=1 since A(t)=1. So [A₃,s,t] is positive. This forces [A₂,A₃,s] negative, or A₀,…,A₃,s,t is a six-cup opposing A₀,H,t.

**34359738368.** The flag lowq denotes a strict end q<p with B(q)=1 and O(q,p)≥3. This again gives I(H,t)≤2 and, in C or E, I(y,t)≤2 for all strict starts. The E witness y′ excludes lowq there. At b=4 in E the end labels must be 22,31,32,33 by bit 2147483648. In particular B(p)=B(H)≥2, and the end with label 31 forces lowq unless R(p)=22.

Suppose lowq and B(p)≥2. For any six-cup s→p and later start t, one has I(s,t)≤2. For s<q use the previous mixed-chord calculation. For q≤s<t and I(s,t)≥3 the chord s,p gives O(t,p)≤2. This implies W(t,p)≥3 by the terminal cap calculation at p. On the other hand W(q,t)≥2 by nonextension and B(q)=1 imply O(q,t)=1. Thus [q,t,p] is negative and W(q,t)≥4, impossible at an end. The same argument forces the extra witness order of bit 1073741824 under this weaker trigger.

