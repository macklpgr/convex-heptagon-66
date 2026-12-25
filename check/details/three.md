# Three role labels before any genuine split

Use [the two-label argument](two.md) and its notation. Among six-cups in Q, take a family F having in total three endpoint labels, counting the two roles separately. Reflect Q if necessary so that all starts have one label and ends have two. Let X be the union of the family.

The extreme chord has already been excluded by [the chord rows](chord.md). Here we rule out any interior upper vertex with cups on only one strict side, if five hits are required.

## Two observations

Divide F into the two classes determined by the end label. Each class needs at most three hits by the two-label argument. Hence both need at least two hits and at least one needs three. Within a class needing d hits there are d entirely separated cups by the physical endpoint matching of the two-label argument.

In particular each class has both labels different from 11. Take the first end e and a later start t from its separated cups. The first follower of t forces W(e,t)≥2, so g(e)≥2. Reflect for starts. In a class needing three hits, neither label can be 21. Now e is before two later starts t<u. If R(e)=21, then W(e,t)≥2 forces O(e,t)=1. Thus [e,t,u] is negative and W(t,u)≥2 gives W(e,t)≥3. Reflect for starts.

## Cases 1 to 4, a one-sided upper corner

Suppose H is an interior upper vertex. Every live triple i,H,j with i<H<j is negative. No cup can straddle H by its chord. If neither strict side contains a cup, H suffices, so suppose only one does. Keep all strict cups and just one cup incident with H on the opposite side. Such a cup exists since H is interior and every point of X is live. The strict family needs at least four hits by the deletion of H. The chosen extra cup is disjoint from every strict cup. The reduced family still needs five hits, so still has both classes, with the two observations applying anew.

Designate a class actually needing three hits as A and the other as B. The desired path counts are three and two. Subtract one in the class of the extra cup to obtain quotas on the strict family. Each strict class individually needs at least its quota and the union needs at least four. Select that many paths on the strict family by the slope-interval network in [section 3 of the main proof](../proof.md). Route each end through its class vertex with capacity equal to its quota from that vertex to the sink. A cut without a large link pays the quotas of class vertices on the source side. Its unit gaps must cover all original cups of the classes on the sink side. It therefore costs at least four by the stated hitting bounds. Integral flow of four gives distinct starts, distinct ends and disjoint turn intervals at shared internal positions. Restoring the extra cup gives five paths with those same properties.

The end classes are still A and B. Within each class index the paths by increasing starts. By the two-label argument, consecutive paths in that order are entirely separated except that an end may equal the next start. No assumption is made about the order between classes. The four possible positions of the designated cup are

| Case | Cup ending or starting at H |
|---:|---|
| 1 | A₀ ends at H |
| 2 | B₀ ends at H |
| 3 | A₂ starts at H |
| 4 | B₁ starts at H |

## Finite checks

[special3.py](../special3.py) names vertices 0–17 of the A paths and 18–29 of the B paths, increasing in each group of six. It uses the packet, true ambient rank thresholds, path consequences, ties and diagram cells of [the common assignment](../assignment.md). Labels are exact column heights. Every path triple is positive. The rank on an edge between distinct starts is I≥3, and that between two ends within a class has O≥3. If two paths of different classes with starts s<t overlap, the edge between their ends has O≤2 by the overlap proof of the two-label argument. The endpoints in one role cannot agree across classes of ends.

In cases 1 to 4, for equal internal positions of two paths in different classes, at least one cross turn is negative by the slope intervals. The only restriction on all triples across H is their negativity at H. No additional witnesses or sorting of high second vertices is used. Cases 1 to 4 use the respective keys s3-k-0-199495, with k the case index.

