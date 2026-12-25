"""Two ordered packets of K and L cups, all starts equal-tag, separate equal-tag ends.
Witness masks start with all K+L starts, then K+L ends. Modes1/2/4 standard,
8 positive-turn witness, 16 extra h witness, 32 first-family endpoint cover,
64 distinct end tags, 256 diagrams, 512 overlap rank, 1024 sparse packets, 2048 angular paths touching allowed, 4096 no touches,
8192 endpoints disjoint, 16384 high bridges, 32768 disjoint all names (experiments).
"""
from functools import lru_cache
from itertools import combinations, permutations
def formula(kind,witness,mode,stream=None,view=None):
    K,L=3,2
    assert kind in (0,1,2,3,4)
    assert not mode&(32|8192|32768)
    assert (kind==0)!=bool(mode&2048)
    n0=K+L
    starts=[6*i for i in range(n0)];ends=[s+5 for s in starts]
    aset=list(range(6*n0));names=[str(i)for i in aset]
    rows=[aset[:6*K],aset[6*K:]];vs=[]
    if mode&2048 and not mode&4096:
        rows=[list(range(i,i+6))for i in starts]
        for w in (starts[:K],starts[K:]):
            for i,j in zip(w,w[1:]):
                rows.extend([[i+4,j],[i+5,j+1]])
    if kind==0:
        # A three separated, B earlier x->q and y->p, q before all other starts.
        x0,q0,y0,p0=18,23,24,29
        rows.append([q0]+aset[:18]+[p0])
    else:
        # 1 or 2 one ending H before all strict, 3 or 4 one starting H after all strict.
        if kind<3:
            w=starts[0] if kind==1 else starts[K]
            H=w+5
            for a in starts:
                if a!=w:rows.append([H,a])
        else:
            w=starts[K-1] if kind==3 else starts[-1]
            H=w
            for a in starts:
                if a!=w:rows.append([a+5,H])
    for i,v in enumerate(starts+ends):
        if not(witness>>i&1):continue
        def mk(t):
            names.append(f'{v}{t}');return len(names)-1
        x=mk('x');p=mk('p')if mode&8 else None;z=mk('z')if mode&16 else None
        def pre(a):
            rows.append(a[::-1] if i>=n0 else a)
        pre([x,v] if p is None else [p,x,v])
        if z is not None:pre([z,v])
        vs.append((v,i>=n0,x,p,z))
    N=range(len(names));bit=[1<<(i//6)if i<6*n0 else 0 for i in N]
    V=1;F=[[1]]if stream is None else None
    if stream is not None:stream([1])
    def var():
        nonlocal V
        V+=1;return V
    def add(*w):
        if 1 in w:return
        if stream is not None:stream([x for x in w if x!=-1])
        else:F.append([x for x in w if x!=-1])
    lt=[[0]*len(N)for _ in N]
    for row in rows:
        for i,j in combinations(row,2):lt[i][j]=1
    for k in N:
        for i in N:
            if lt[i][k]:
                for t in N:
                    if lt[k][t]:lt[i][t]=1
    for i in N:
        assert not lt[i][i]
        lt[i][i]=-1
        for k in N:
            if lt[i][k]==0:lt[i][k]=-1 if lt[k][i]==1 else var()
    for i,k in combinations(N,2):add(-lt[i][k],-lt[k][i])
    for i in N:
        for k in N:
            if lt[i][k]!=-1:
                for t in N:add(-lt[i][k],lt[i][t],lt[t][k])
    T={q:var()for q in combinations(N,3)}
    def sig(i,j,k):return T[tuple(sorted((i,j,k)))]
    @lru_cache(None)
    def rank(i,j,s,k,rev):
        lim=5 if s==1 else 4
        if k>lim or lt[i][j]==-1:return -1
        if k==1:return lt[i][j]
        t=var();add(-t,rank(i,j,s,k-1,rev))
        return t
    def I(i,j,k,s=1):return rank(i,j,s,k,0)
    def O(i,j,k,s=1):return rank(i,j,s,k,1)
    def R(i,j,k):return I(i,j,k,-1)
    def W(i,j,k):return O(i,j,k,-1)
    @lru_cache(None)
    def grows(i,j):return var()
    @lru_cache(None)
    def path(i,j,k,s,length):return var()
    @lru_cache(None)
    def span(i,j,s,length):return var()
    for i in N:
      for j in N:
        e=lt[i][j]
        if e==-1:continue
        for s,h in [(1,5),(-1,4)]:
            for k in range(2,h+1):add(-I(i,j,k,s),-O(i,j,h+2-k,s))
        for k in N:
            d=lt[j][k]
            if d==-1 or lt[i][k]==-1:continue
            t=sig(i,j,k)
            for s,h in [(1,5),(-1,4)]:
                b=t*s
                for z in range(1,h+1):
                    add(-b,-I(i,j,z,s),-d,I(j,k,z+1,s))
                    add(-b,-O(j,k,z,s),-e,O(i,j,z+1,s))
                    if z>1:
                        add(-b,-I(i,j,z,s),-d,I(i,k,z,s))
                        add(b,-I(i,k,z,s),-e,-d,I(i,j,z,s))
                        add(-b,-O(j,k,z,s),-e,O(i,k,z,s))
                        add(b,-O(i,k,z,s),-e,-d,O(j,k,z,s))
            if mode&2:
                add(-e,-d,-span(i,k,1,6),t)
                for s in (1,-1):
                    add(-path(i,j,k,s,4),span(i,k,s,4))
                    add(-path(i,j,k,s,4),I(j,k,3,s))
                    add(-path(i,j,k,s,5),-span(i,k,-s,4))
                add(-path(i,j,k,1,5),I(j,k,4))
            if not mode&3:continue
            for l in N:
                u=lt[k][l]
                if u==-1 or lt[i][l]==-1 or lt[j][l]==-1:continue
                if mode&1024 and (bit[i]|bit[j]|bit[k]|bit[l]).bit_count()>2:continue
                q=sig(j,k,l)
                for s in (1,-1):
                    if mode&1:
                        y=sig(i,j,l);w=sig(i,k,l)
                        add(-e,-d,-u,-s*t,s*y,-s*w)
                        add(-e,-d,-u,-s*t,s*w,-s*q)
                    if mode&2:
                        add(-e,-d,-u,-s*t,-s*q,path(i,k,l,s,4))
                        add(-path(i,j,k,s,4),-u,-s*q,path(i,k,l,s,5))
                if mode&2:add(-path(i,j,k,1,5),-u,-q,span(i,l,1,6))
    if mode&4:
        for i,j in combinations(N,2):
            if 1 in (lt[i][j],lt[j][i]):continue
            def same(A,B):
                add(lt[i][j],lt[j][i],-A,B)
                add(lt[i][j],lt[j][i],A,-B)
            for k in N:
                for s in (1,-1):
                    for z in range(2,6):
                        for r in (I,O):
                            same(r(i,k,z,s),r(j,k,z,s))
                            same(r(k,i,z,s),r(k,j,z,s))
                if k in (i,j):continue
                for l in range(k+1,len(N)):
                    if l not in (i,j):same(sig(i,k,l),sig(j,k,l))
    for x in starts:
        for q in combinations(range(x,x+6),3):add(sig(*q))
    if kind==0:
        for i in aset:
            if i not in (x0,p0):add(sig(x0,i,p0))
        for i in starts:
            if i==x0:continue
            for q in combinations([x0,q0,i,p0],3):add(sig(*q))
    else:
        for i in aset:
            if i==H:continue
            for j in aset:
                if j==H or i==j:continue
                if lt[i][H]==1 and lt[H][j]==1:add(-sig(i,H,j))
    for i,j in permutations(starts,2):add(-lt[i][j],I(i,j,3))
    for grp in [ends[:K],ends[K:]]:
        for i,j in combinations(grp,2):add(O(i,j,3))
    if mode&2048:
        for w in (starts[:K],starts[K:]):
            for i,j in zip(w,w[1:]):add(-lt[j][i+5])
        for i in starts[:K]:
            for j in starts[K:]:
                add(lt[i][j],lt[j][i]);add(lt[i+5][j+5],lt[j+5][i+5])
                for t in ([]if mode&262144 else range(1,5)):
                    a=i+t;b=j+t
                    add(lt[a][b],lt[b][a],-sig(a-1,a,b+1),-sig(b-1,b,a+1))
        if mode&8192:
            for i,j in combinations(starts+ends,2):add(lt[i][j],lt[j][i])
        if mode&32768:
            for i,j in combinations(aset,2):add(lt[i][j],lt[j][i])
        if mode&16384:
            for i,j in permutations(starts,2):
                a=i+1;b=j+1
                add(-lt[i][j],-R(i,a,4),-R(j,b,4),lt[a][b])
                add(-R(i,a,4),-lt[a][b],-sig(a,b,b+1))
                add(-R(i,a,4),lt[a][j],lt[j][a])
            for i,j in permutations(ends,2):
                a=i-1;b=j-1
                add(-W(a,i,4),-lt[b][a],-sig(b-1,b,a))
                add(-W(a,i,4),lt[a][j],lt[j][a])
    if mode&32 and L:
        # choose a cover of size K of the first family's physical graph,
        # and L arcs of the second avoiding the cover.
        for s,e in zip(starts[:K],ends[:K]):
            q=var()
            for x in range(6*K,6*n0):
                add(-q,lt[s][x],lt[x][s]);add(q,lt[e][x],lt[x][e])
    if mode&512 and L:
        for s,t in permutations(starts,2):
            e=s+5;f=t+5
            if s//6<K and t//6<K or s//6>=K and t//6>=K:continue
            add(-lt[s][t],-lt[t][e],-O(e,f,3))
            add(-lt[s][t],-lt[t][e],-O(f,e,3))
    if mode&256:
        # pin(rev,v,c,d) means an incoming pair with ranks >=(c,d), reflected for rev.
        @lru_cache(None)
        def pin(r,v,c,d):
            if c>5 or d>4:return -1
            q=var()
            if c>1:add(-q,pin(r,v,c-1,d))
            if d>1:add(-q,pin(r,v,c,d-1))
            return q
        for rev,hits,other in ((False,starts,ends),(True,ends,starts)):
            for i in N:
                for j in N:
                    if (e:=lt[i][j])==-1:continue
                    x,y=(j,i)if rev else (i,j)
                    if y in hits:add(-e,-pin(rev,x,4,3))
                    c0=O if rev else I
                    d0=W if rev else R
                    for c in range(1,6):
                        add(-c0(i,j,c+1),pin(rev,x,c,1))
                        for d in range(1,5):
                            add(-c0(i,j,c),-d0(i,j,d),pin(rev,y,c,d))
                            add(-e,-pin(rev,x,c,d),c0(i,j,c+1),d0(i,j,d+1))
                    for d in range(1,5):add(-d0(i,j,d+1),pin(rev,x,1,d))
            for i in hits:
                add(-pin(rev,i,1,4))
            for i in other:add(pin(rev,i,5,1))
            for i,j in combinations(N,2):
                if 1 in (lt[i][j],lt[j][i]):continue
                for c in range(1,6):
                    for d in range(1,5):
                        a=pin(rev,i,c,d);b=pin(rev,j,c,d)
                        add(lt[i][j],lt[j][i],a,-b);add(lt[i][j],lt[j][i],-a,b)
        for i in N:
            for c in range(1,6):
                for d in range(1,5):add(-pin(False,i,c,d),-pin(True,i,6-c,5-d))
    groups=[]
    for rev,V0 in ((False,starts),(True,ends[:K]),(True,ends[K:])):
        if not V0:continue
        allowed=(11,21,22,31,32,33)
        if mode&65536:allowed=(21,22,31,32,33)
        if mode&131072 and len(groups)<2:allowed=(22,31,32,33)
        gr=[(t,var())for t in allowed];groups.append(gr)
        add(*(q for t,q in gr))
        def neg(i,j,k):return W(j,i,k)if rev else R(i,j,k)
        def pos(i,j,k):return O(j,i,k)if rev else I(i,j,k)
        for t,q in gr:
            h=t//10;a=t%10
            for v in V0:
                add(-q,pin(rev,v,1,h));add(-q,-pin(rev,v,1,h+1))
                add(-q,pin(rev,v,2,a));add(-q,-pin(rev,v,2,a+1))
            for v,r,x,p,z in vs:
                if v not in V0:continue
                add(-q,neg(x,v,a));add(-q,pos(x,v,2))
                if z is not None:add(-q,neg(z,v,h))
        for v,r,x,p,z in vs:
            if v not in V0:continue
            if p is not None:add(sig(p,x,v))
    if mode&64 and L:
        for a,x in groups[1]:
            for b,y in groups[2]:
                if a==b:add(-x,-y)
    if view is not None:
        def show(m):
            for d,g in enumerate(groups):
                print('R'if d else'L',[t for t,q in g if q in m])
            g=[]
            for i in sorted(N,key=lambda i:sum(lt[t][i]in m for t in N)):
                if not g or lt[g[-1][-1]][i]in m:g.append([])
                g[-1].append(i)
            print(' '.join('/'.join(names[j]for j in a)for a in g))
            for i in starts+ends:
                r=i in ends
                print(i,[(names[j],sum(f((i,j)[not r],(j,i)[not r],k)in m for k in range(1,6)),sum(h((i,j)[not r],(j,i)[not r],k)in m for k in range(1,5)))for j in N for f,h in [((O,W)if r else(I,R))]if (lt[i][j]if r else lt[j][i])in m])
        view.append(show)
    return V,F
