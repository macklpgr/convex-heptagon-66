# Strict paths on either side of an upper vertex

Use [cover22.cpp](../cover22.cpp) for the T and D rows. The [proof](../proof.md) supplies the rank and label notation, the selection by flow and the earlier isolated cup if m=1. Let k,l be **numbers of selected paths**, with at least one on each side. The assertion is N≥k+l+m−1 for the represented labels in the selection, including a witness through H where required.

## Geometry

Write a,b,c,z,p,e for the six positions of a left path. If y,u begin a right path then p,e,H,y,u is a five-cap, by nonextension and the upper corner. In particular every strict left end has first digit 3 in R and every strict right start first digit 3 in L. All [x,p,e] are positive for x<p. Thus p cannot be shared across paths and cannot be any end, since no six-cup end can start a five-cap. Also [e,i,H] is positive whenever e<i<H is live, or p,e,i,H,y,u would be a six-cap. For penultimates p<p′ the turn [p,p′,H] is positive. Otherwise p,p′,H,y,u would be a five-cap, making every earlier turn into p,p′ positive and extending the five-cup to p, impossible at p′.

We may order the p and e together. Slopes to H increase among the penultimates, and separately among the ends. At an inversion p<p′<e′<e the slope from e′ to H is smaller than that from e, in turn smaller than that from p and hence from p′. Both exchanged final pairs give negative turns to H, so they start five-caps and accept their incoming prefixes.

When h(a)=3 the edge a,b ends a five-cap and starts a six-cup. Hence every turn out of a,b is positive, no such b can start a six-cup, and such b are distinct among these paths. Order the b with the high starts by removing inversions. Indeed suppose a<a′<b′<b with both a,b and a′,b′ of this kind. For a<t<b, a negative [a,t,b] allows t to replace a in the six-cup by the four-sign rule. A positive sign allows t to replace b in the five-cap. A six-cup start cannot end a five-cap. Thus a′ can replace a, and b′ can replace b on the cap. The new a,b′ therefore accepts the original suffix from b′, and a′,b accepts the original suffix from b. In both sorts swap endpoints only. At a shared b the high pair still has every outgoing turn positive, so the negative cross turn remains on the other path. The turns at c,z are unchanged and no p is shared.

Two paths with D(c,z)=1 cannot share c, since all earlier turns into c,z are positive. Two paths with D(c,z)≥2 cannot share z either. The edge fact gives W(z,p)≥3 since z,p ends a five-cup, hence D(z,p)≤2. A negative cross turn at z would violate this bound.

Row D 0510F+ excludes five such paths on one side against one on the other. Its label budget is inactive. Indeed all selected endpoints have positive second digit even when an earlier isolated cup has been discarded. Consequently 1≤k,l≤4. For the remaining rows an extra cup through H is available by liveness, either starting or ending there, with no disjointness requirement. Reflect only with m=0.

| Earlier events | Selection | Checks |
|---|---|---|
| None, reflect to k≥l | k+l≤3 | At least two labels automatically |
| None | (3,1), (4,1), (3,2), (3,3), (4,2) | Five T rows |
| None | (2,2) | One T row with H as an end by reflection |
| None | (4,3), (4,4) | Two D rows |
| One b, by reflection if needed | (1,1) | At least two labels automatically |
| One b | (1,2), (2,1) | Four D rows, both possible roles at H |
| One b | k+l=4 | Three D rows |
| One b | k+l≥5 | Ten D rows |

For the D rows marked d we use induction on k+l in this table. The assertions apply to any such selection, even if the actual minimum transversal is larger. Drop one path on any side with at least two. The smaller selection has at least as many labels as the present upper budget for a failure, by the immediate predecessor row or the trivial two-label observation. In all uses the smaller proof needs no new H witness. Any suppressed witnesses from the earlier b may be reinstated. Thus on a proposed failure the budget is reached exactly and neither label of a droppable path can disappear on removing it. This is precisely the extra assumption of flag d. Flag f uses a local four-cup exclusion proved in the assignment argument.

## Assignment

Every active clause uses the [common interpretation](../assignment.md). The names of different paths can coincide, with ties governed by their order and the strict inequalities specified for those roles.

The key begins with a mode digit for the optional earlier frame. The next four characters give the two strict path counts, H incidence code and upper bound on selected labels. The codes 0,1,2 mean no witness through H, one ending at H, or one starting there. The sole F in place of a numerical bound is the character difference F minus 0, larger than twelve. The letter b records m=1. A plus separates the flags d and f when present.

For b choose x→q as the earlier isolated cup and choose a surviving cup from a start y of label L(x) and a surviving cup to an end p of label R(q). These exist by repetition in the original family. The last pair into q and the first pair from y give a cap by nonextension. Hence the repeated labels both have first digit at least two. The optional mode bit 1 names the penultimate of the cup to p and second of the cup from y. Bit 2 names the middle four points in the earlier cup. All later witnesses, including both strict sides and H, were live then, hence strictly after q. The upper negatives through q apply to those live names. Auxiliary rank witnesses in inclusive U rows need not be live. The selected earlier witnesses can be restored after any permitted path deletion.

Both selections have a live upper corner H. Thus every retained left name, H, and every retained right name in that order form a negative triple. All selected cups have positive triples.

For T,D the right paths are indexed in reverse chronological order, keeping colors unchanged. All statements below in left-path notation apply there with ranks reflected. `splitorder` indexes the selected paths by their distinct starts in this local convention. The sorting in the proof ensures that strict ends and penultimates agree in their relative order, which need not be the order of starts. The turns among distinct penultimates and H, the first pairs at starts with h=3, the distinctness conditions on c and z and the cross-turn clauses at shared internal positions are all the path properties proved there. When present, `ext` is an arbitrary witness through H. It only contributes cup turns, live names and endpoint roles, with no disjointness requirement against the strict paths.

In `tagbudget` mark exactly the role labels on the selected paths, including `ext` if present. The prefix names are excluded. Clauses forbid any set of limit+1 markers. The roles are exchanged for right paths.

For D, `any` and `same` record ordinary disjunction and equality of role labels. The extra implications of `dense` use the following facts.

* A strict penultimate cannot be a strict end. A high start's second vertex cannot itself be a start. If a strict end precedes b then D(b,c)≥3, by the reflected edge fact applied to the five-cup starting b,c.
* Two distinct paths with equal start labels and equal end labels have disjoint open intervals. Write x<t for their starts, f,g for their respective ends. If t<f<g then both turns of x,t,f,g are positive by the two cup chords. The ranks I(x,t)≥3 and O(f,g)≥3 would yield a seven-cup. If t<g<f, use the chord of x→f in the mixed chord calculation in [the main proof](../proof.md), with q=g and y=t, which forces g<t. Equality t=f is allowed. The order and distinctness of endpoints rule out all other overlaps.

Flag d activates `degrees`. Boolean markers give the disjunctions of their labels among all selected roles. The predecessor argument above yields a lower bound equal to the numerical budget and also a second occurrence for every label on a path that can be dropped. The single path of a one-path side and any H witness are protected.

### Flag f

When four paths are selected on the right, their second vertices in chronological order are distinct. This follows from the distinct penultimates property for reversed paths. In `fans(0)` mark i,j active exactly when a retained name h on that strict side gives h<i<j and [h,i,j] positive. The following lemma proves the exclusion. Mirror it for `fans(1)`.

**Lemma.** Suppose there are at least four distinct second vertices on live six-cups strictly right of H. No live four-cup Y,a,b,c strictly left of H satisfies D(a,b)≥3 and D(b,c)≥2.

Take any five-cup X,x₁,…,x₄ on live right points. Then [b,X,x₁] is negative, since a six-cup across H is impossible. Hence [a,b,X] is positive or a four-cap ending a,b appends X,x₁. For a right second vertex A let p_A denote an associated start. Nonextension makes Y,H,p_A,A and c,H,p_A,A caps.

No such A starts a six-cup on live right points. Otherwise its first follower X would give [p_A,A,X] negative. The five-cap Y,H,p_A,A,X would oppose the four-cup Y,a,b,X just established.

We have [b,c,A] negative, or Y,a,b,c,A opposes Y,H,p_A,A. For A<B also [b,A,B] is negative, by the same argument with the five-cup Y,a,b,A,B opposite the four-cap ending at B. Take u<b with [u,b,c] negative. Thus u,b,c,A and u,b,A,B are four-caps. A five-cap cannot end with two right seconds, since the first would prepend to the five-cup beginning at the second and would start a six-cup on live right points. Consequently [c,A,B] and every [A,B,C] for A<B<C are positive. Four such vertices A<B<C<D now give the five-cup c,A,B,C,D opposite c,H,p_D,D. This contradiction proves the lemma.

The witnesses of the rank bounds can be anywhere in the ambient configuration. Only the four-cup and the stated right cups require live points. Names retained only as witnesses to the earlier corner never supply an active turn in this rule.

