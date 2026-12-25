"""Build the isolated-cup inputs, in ledger order within each row."""
from itertools import combinations,permutations
from functools import lru_cache
def formula(det,kind,a0,b0,mode,send):
    assert det in (1,2) and mode&256
    assert a0>=1 and b0>=1
    names=[];bit=[];rows=[];arcs=[];starts=[];ends=[]
    def new(name,group):
        names.append(name);bit.append(1<<group)
        return len(names)-1
    K=a0+b0+2
    for i in range(K):
        z=[new(chr(65+i)+str(j),i)if j in (0,5)or mode&(16 if j in(1,4)else 32)else None for j in range(6)]
        starts.append(z[0]);ends.append(z[5]);arcs.append(z)
        rows.append([x for x in z if x is not None])
    assert (kind==0 and K<=7)or(det==1 and kind in(1,2,3,4)and K>=8)
    if kind==1:
        for t in starts[2:]:rows.append([ends[1],t])
    if kind==2:
        for e in ends[1:-1]:rows.append([e,starts[-1]])
    if kind==4:
        anchor=new('y',K+1);yp=new('yp',K+2)
        bit[anchor]=bit[yp]=0
        rows.extend([[ends[0],anchor,yp]])
    if mode&1073741824:
        assert kind==3
        extra=[new('X'+str(i),K+3)for i in range(6)]
        rows.extend([extra,[ends[0],extra[0]]])
    live=range(len(names)-(1 if mode&1073741824 else 0))
    N=range(len(names))
    x,H=starts[0],ends[0]
    Y=starts[-1]
    rows.append(starts)
    for s in starts[1:]:rows.append([H,s])
    if det==2:
        for e in ends[:-1]:rows.append([e,Y])
    if mode&2048:
        bit[x]=bit[H]=0
        if det==2:bit[Y]=bit[ends[-1]]=0
    V=1;send([1])
    def var():
        nonlocal V
        V+=1;return V
    def add(*w):
        if 1 in w:return
        send([x for x in w if x!=-1])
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
            if mode&8589934592 and (bit[i]|bit[j]|bit[k]).bit_count()>2 and i%6 not in (0,5) and j%6 not in (0,5) and k%6 not in (0,5):continue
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
                    if mode&4294967296 and (bit[i]|bit[j]|bit[k]|bit[l]).bit_count()>2:continue
                    if l not in (i,j):same(sig(i,k,l),sig(j,k,l))
    for arc in arcs:
        z=[x for x in arc if x is not None]
        for t in combinations(z,3):add(sig(*t))
        add(span(z[0],z[-1],1,6))
        for i,j in combinations(range(6),2):
            if arc[i]is None or arc[j]is None:continue
            add(I(arc[i],arc[j],i+1));add(O(arc[i],arc[j],6-j))
    for i,j in combinations(ends,2):add(lt[i][j],lt[j][i])
    for v in starts:
        for i in N:add(-lt[i][v],W(i,v,2))
    for v in ends:
        for i in N:add(-lt[v][i],R(v,i,2))
    for i in live:
        if lt[i][H]==1:
            for j in live:
                if lt[H][j]==1:add(-sig(i,H,j))
        if det==2 and lt[i][Y]==1:
            for j in live:
                if lt[Y][j]==1:add(-sig(i,Y,j))
        if det==2 and lt[H][i]==1 and lt[i][Y]==1:add(sig(H,i,Y))
    last=[var()for _ in ends]
    add(*last)
    for e,at in zip(ends,last):
        for i in live:
            if i==e:continue
            add(-at,lt[i][e])
            if det==1 and e!=H and lt[H][i]==1:add(-at,sig(H,i,e))
    for one,two in combinations(arcs,2):
        s,e=one[0],one[-1];t,f=two[0],two[-1]
        if mode&128:
            for k in range(1,6):
                add(-lt[t][e],-I(s,t,k),-O(e,f,5-k))if k<5 else add(-lt[t][e],-I(s,t,k),-lt[e][f])
                add(-lt[t][e],-I(s,t,k),-O(f,e,6-k))
        for r in range(1,5):
            v,u=one[r],two[r]
            if v is None:continue
            before=next(j for j in range(r-1,-1,-1)if one[j]is not None)
            after=next(j for j in range(r+1,6)if one[j]is not None)
            if after==r+1 and before==r-1:
                add(lt[v][u],lt[u][v],-sig(one[r-1],v,two[r+1]),-sig(two[r-1],u,one[r+1]))
            if after==r+1:add(lt[v][u],lt[u][v],lt[one[after]][two[after]],lt[two[after]][one[after]])
            if before==r-1:add(lt[v][u],lt[u][v],lt[one[before]][two[before]],lt[two[before]][one[before]])
        if mode&8 and mode&16:
            add(-R(s,one[1],4),-R(t,two[1],4),lt[one[1]][two[1]])
            add(-W(one[4],e,4),-W(two[4],f,4),-lt[e][f],lt[one[4]][two[4]])
            add(-W(one[4],e,4),-W(two[4],f,4),-lt[f][e],lt[two[4]][one[4]])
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
    @lru_cache(None)
    def tag(v,r,t):
        a=var();h=t//10;k=t%10
        add(-a,pin(r,v,1,h));add(-a,-pin(r,v,1,h+1));add(-a,pin(r,v,2,k));add(-a,-pin(r,v,2,k+1))
        return a
    codes=[11,21,22,31,32,33]
    for r,points,nlabels in ((False,starts,a0),(True,ends,b0)):
        seen=[var()for t in codes]
        for v in points:
            add(*(tag(v,r,t)for t in codes))
            if not r or det==2:add(-tag(v,r,11))
        for i,t in enumerate(codes):
            for v in points:add(-tag(v,r,t),seen[i])
            add(-seen[i],*(tag(v,r,t)for v in points))
            for u,v in permutations(points,2):
                add(-tag(u,r,t),-tag(v,r,t),-lt[u][v],O(u,v,3)if r else I(u,v,3))
        for s in combinations(seen,nlabels+1):add(*[-t for t in s])
        if not mode&512:
            for s in combinations(seen,len(codes)-nlabels+1):add(*s)
    for t in codes:
        add(-tag(starts[0],False,t),*(tag(v,False,t)for v in starts[1:]))
        for e,at in zip(ends,last):
            add(-at,-tag(e,True,t),*(tag(v,True,t)for v in ends if v!=e))
    if mode&4096:
        # Local edge consequences and same-position exclusions.
        for s,b,c,d,z,e in arcs:
            if s!=starts[0]:
                add(R(H,s,2))
                if b is not None and c is not None:add(R(b,c,3))
                for w in N:
                    if w in (H,s):continue
                    add(-lt[H][w],-lt[w][s],pin(False,s,1,3),sig(H,w,s))
                for f in ends[1:]:
                    add(-tag(s,False,21),-lt[f][s])
            if det==2 and e!=ends[-1]:
                if d is not None and z is not None:add(W(d,z,3))
                for w in N:
                    if w in (Y,e):continue
                    add(-lt[e][w],-lt[w][Y],pin(True,e,1,3),sig(e,w,Y))
                for t in starts[:-1]:add(-tag(e,True,21),-lt[e][t])
            if b is None:continue
            for t,u,v,w,q,f in arcs:
                if t==s:continue
                add(-R(s,b,4),lt[b][t],lt[t][b])
                add(-W(z,e,4),lt[z][f],lt[f][z])
                if c is not None:
                    add(-R(s,b,4),-lt[b][u],-sig(b,u,v))
                    add(-W(z,e,4),-lt[q][z],-sig(w,q,z))
        add(pin(True,H,2,2))
        if det==2:add(pin(False,Y,2,2))
        # Sharp EDGE before later starts.
        for i in N:
            before=var();after=var()
            for f in ends:add(-lt[f][i],before)
            for s in starts:add(-lt[i][s],after)
            for j in N:
                add(-before,-O(i,j,4),R(i,j,3))
                add(-after,-I(j,i,4),W(j,i,3))
    if mode&8192:
        assert K>=7
        # A path may not be dropped if this deletes at least one label,
        # unless an extreme or its sole repeated witness is lost.
        def both(a,b):
            v=var();add(-v,a);add(-v,b);add(-a,-b,v);return v
        def some(xs):
            z=var();add(-z,*xs)
            for v in xs:add(-v,z)
            return z
        for k in range(1,K):
            if K>=9 and k==1 and kind in (1,3):continue
            skip=[last[k]]
            x=starts[0]
            skip.append(-some([both(tag(x,False,t),tag(s,False,t))for j,s in enumerate(starts)if j and j!=k for t in codes]))
            for i,p in enumerate(ends):
                if i==k:continue
                reps=some([both(tag(p,True,t),tag(e,True,t))for j,e in enumerate(ends)if j not in(i,k)for t in codes])
                skip.append(both(last[i],-reps))
            shared=[some([both(tag(pts[k],r,t),tag(v,r,t))for j,v in enumerate(pts)if j!=k for t in codes])for r,pts in ((False,starts),(True,ends))]
            for i in (0,1):
                add(*skip,shared[i],*([-shared[1-i]]if K==7 else []))
    if mode&32768:
        assert det==1
        for t in starts[1:]:
            for v in live:
                if v==H or v==t:continue
                add(-lt[H][v],-lt[v][t],pin(True,H,2,3),sig(H,v,t))
        for p,at in zip(ends[1:],last[1:]):
            for i in live:
                if i in(H,p)or lt[H][i]!=1:continue
                for j in live:
                    if j in(H,p,i)or lt[H][j]!=1:continue
                    add(-at,-I(H,i,3),-O(j,p,3),lt[j][i])
                    add(-at,-I(H,i,3),-O(j,p,3),sig(H,j,i))
                    add(-at,-I(H,i,3),-O(j,p,3),sig(j,i,p))
                add(-at,-I(H,i,3),-O(i,p,3))
                # Mixed witness of B(p) creates a cap of four.
                if i in ends:add(-at,O(i,p,3),-pin(True,p,2,2),pin(True,i,1,3))
            for s,b,c,d,z,e in arcs[1:]:
                add(-at,-I(H,s,3),pin(False,s,2,2))
                add(-at,-I(H,s,3),pin(True,p,2,2))
                if d is None:continue
                add(-at,-pin(True,p,2,2),O(s,p,3),O(z,p,3),-R(d,z,3))
                for a,u,v,w,q,f in arcs[1:]:
                    if a==s:continue
                    add(-at,-pin(True,p,2,2),-lt[z][q],O(q,p,3),-W(q,f,4),sig(z,q,p))
    if mode&131072:
        # Direct label transitions, low classes and terminal chains in H,p.
        assert det==1
        for r,points in ((False,starts),(True,ends)):
            for i,j in permutations(points,2):
                a,b=(j,i)if r else(i,j)
                f=O if r else I
                for k in (1,2,3):
                    add(-lt[i][j],-pin(r,a,1,k),pin(r,b,1,k+1),f(i,j,2))
                    add(-f(i,j,2),-pin(r,a,2,k),pin(r,b,2,k+1),f(i,j,3))
        for s in starts[1:]:
            for e in ends[1:]:
                add(-lt[e][s],pin(False,s,2,2),pin(True,e,2,2))
                add(-lt[e][s],-tag(e,True,11))
                # A low end before a start forces every intervening later start to face it positively from H.
                add(-lt[e][s],pin(True,e,2,2),sig(H,e,s))
                add(-lt[e][s],pin(False,s,2,2),-sig(H,e,s))
                add(-lt[e][s],pin(False,s,2,2),pin(True,H,2,3))
                for t in starts[1:]:
                    if t<=s:continue
                    add(-lt[e][s],pin(True,e,2,2),pin(True,e,1,3))
                    add(-lt[e][s],pin(True,e,2,2),pin(False,t,1,3))
                    for u in starts[1:]:
                        if u<=t:continue
                        add(-lt[e][s],pin(True,e,2,2),sig(s,t,u))
                for f in ends[1:]:
                    if f==e:continue
                    add(-lt[e][f],-lt[f][s],pin(False,s,2,2),pin(True,e,1,3))
                    add(-lt[e][f],-lt[f][s],pin(False,s,2,2),sig(H,e,f))
                    for g in ends[1:]:
                        if g==e or g==f:continue
                        add(-lt[e][f],-lt[f][g],-lt[g][s],pin(False,s,2,2),sig(e,f,g))
        # Source-label and target-label degree-one paths can only occur at protected positions.
        if K>=8 and mode&8192:
            for i in range(1,K):
                if K>=9 and i==1 and kind in (1,3):continue
                e=ends[i];s=starts[i]
                for t in codes:
                    add(-tag(e,True,t),*(tag(f,True,t)for f in ends if f!=e),
                        *(both(tag(s,False,l),tag(starts[0],False,l))for l in codes))
                    add(-tag(s,False,t),*(tag(u,False,t)for u in starts if u!=s),last[i],
                        *(both(both(last[j],tag(e,True,l)),tag(p,True,l))for j,p in enumerate(ends)if j!=i for l in codes))
    if mode&262144:
        assert mode&48==48
        A,B=arcs[0][3:5]
        for z in live:
            if lt[H][z]==1:add(-sig(A,B,z))
        for i in N:
            if lt[H][i]==-1:continue
            for j in N:
                if lt[i][j]==-1 or lt[H][j]==-1:continue
                # A five-cup starting after H cannot accept the penultimate of the isolated path.
                add(-lt[H][i],-O(i,j,4),-sig(B,i,j))
        for s,b,c,d,z,e in arcs[1:]:
            for a in arcs[0][:-1]:
                add(-sig(a,s,b));add(-sig(a,s,c));add(-sig(a,b,c))
            add(sig(B,c,d),R(c,d,3))
            for i in N:
                if i in (H,e):continue
                if lt[H][i]!=-1 and lt[i][e]!=-1:
                    add(-sig(B,c,d),-lt[H][i],-lt[i][e],sig(H,i,e))
            for t in starts[1:]:
                if s==t:continue
                add(-lt[d][t],-R(c,d,3),sig(c,d,t))
                add(-lt[d][t],-R(c,d,3),I(d,t,4))
                add(-lt[c][t],sig(b,c,t))
                add(-lt[c][t],I(c,t,3))
            for f in ends[1:]:
                if f==e:continue
                if lt[f][e]!=-1:
                    for t in starts[1:]:
                        add(-sig(B,c,d),-I(H,t,3),-O(f,e,3),-lt[t][e],lt[f][t])
    if kind in (1,2):
        middle=ends[1]if kind==1 else starts[-1]
        for i in live:
            if lt[H][i]!=1 or lt[i][middle]!=1:continue
            add(sig(H,i,middle))
            for j in live:
                if lt[middle][j]==1:add(-sig(i,middle,j))
    elif kind in (3,4):
        y=starts[1]if kind==3 else anchor
        if kind==4:
            add(-lt[starts[1]][y])
            for t in codes:
                add(-tag(starts[0],False,t),-tag(y,False,t))
                add(-tag(y,False,t),tag(yp,False,t))
            add(*(tag(y,False,t)for t in codes[1:]))
            for v in (y,yp):
                add(pin(True,v,5,1))
                add(-pin(False,v,1,4))
                for i in N:
                    add(-lt[i][v],W(i,v,2));add(-lt[i][v],-pin(False,i,4,3))
            add(I(y,yp,3))
            for at,p in zip(last,ends):
                for t in codes:add(-at,-tag(H,True,t),tag(p,True,t))
        else:
            for t in codes:add(-tag(starts[0],False,t),tag(y,False,t))
        for p,at in zip(ends[1:],last[1:]):
            for i in live:
                if i in (y,p)or lt[H][i]!=1:continue
                add(-at,-lt[y][i],sig(y,i,p))
                add(-at,-I(y,i,3),-O(i,p,3))
                for j in live:
                    if j in (i,y,p) or lt[H][j]!=1:continue
                    add(-at,-I(y,i,3),-O(j,p,3),-lt[y][j],lt[j][i])
                    add(-at,-I(y,i,3),-O(j,p,3),-lt[y][j],sig(y,j,i))
                    add(-at,-I(y,i,3),-O(j,p,3),-lt[y][j],sig(j,i,p))
    if mode&67108864:
        assert K>=8 and mode&8192
        if kind in (3,4):
            y=starts[1]if kind==3 else anchor
            more_y=some([both(both(tag(y,False,t),tag(s,False,t)),lt[y][s])for s in starts[1:]for t in codes])
            for p,at in zip(ends[1:],last[1:]):
                more_p=some([both(tag(p,True,t),tag(e,True,t))for e in ends[1:]if e!=p for t in codes])
                if kind==3:add(-at,-more_y,-more_p)
                if kind==4:
                    add(-at,-more_y,-more_p,lt[y][starts[1]])
                    # Whenever p repeats on the strict side, both chord extremes in G are repeated.
                    add(-at,-more_p,pin(False,y,2,2))
                    add(-at,-more_p,pin(True,p,2,2))
                    for s in starts[1:]:
                        add(-at,-more_p,-tag(s,False,21))
                        add(-at,-more_p,-tag(s,False,31),tag(y,False,22))
                    for e in ends[1:]:
                        add(-at,-more_p,-tag(e,True,11))
                        add(-at,-more_p,-tag(e,True,21))
                        add(-at,-more_p,-tag(e,True,31),tag(p,True,22))
                        for s in starts[1:]:
                            add(-at,-more_p,-tag(s,False,31),-lt[e][s])
                            add(-at,-more_p,-tag(e,True,31),-lt[e][s])
        if kind==1:
            z=ends[1]
            for i in live:
                if lt[z][i]!=1:continue
                add(-sig(arcs[1][3],arcs[1][4],i))
            for s,b,c,d,e,f in arcs[2:]:
                for v in arcs[1][:-1]:add(-sig(v,s,c));add(-sig(v,b,c))
                add(R(c,d,3),sig(arcs[1][4],c,d))
                for i in N:
                    if i in(z,f):continue
                    add(-sig(arcs[1][4],c,d),-lt[z][i],-lt[i][f],sig(z,i,f))
    if mode&134217728:
        assert mode&8192 and mode&48==48
        # Ambient eligibility of a first pair. Reflexive rule at last.
        left=[];right=[]
        for s,b,c,d,z,e in arcs:
            L=some([pin(False,s,1,3)]+[both(lt[i][s],-W(i,s,3))for i in N if lt[i][s]!=-1])
            Rg=some([pin(True,e,1,3)]+[both(lt[e][i],-R(e,i,3))for i in N if lt[e][i]!=-1])
            left.append(L);right.append(Rg)
            add(-L,-W(s,b,2));add(-Rg,-R(z,e,2))
            add(-L,-pin(True,b,5,1));add(-Rg,-pin(False,z,5,1))
            for t,u,v,w,q,f in arcs:
                if t==s:continue
                add(-L,lt[b][t],lt[t][b])
                add(-Rg,lt[z][f],lt[f][z])
                add(-L,-lt[b][u],-sig(b,u,v))
                add(-Rg,-lt[q][z],-sig(w,q,z))
        for i,j in combinations(range(K),2):
            add(-left[i],-left[j],lt[arcs[i][1]][arcs[j][1]])
            for a,b in ((i,j),(j,i)):
                add(-right[a],-right[b],-lt[ends[a]][ends[b]],lt[arcs[a][4]][arcs[b][4]])
    if mode&268435456:
        # Additional implications for the left and right alternatives.
        assert kind in (1,2)
        if kind==1:
            Vleft=ends[1]
            add(-tag(starts[1],False,21),tag(starts[0],False,21))
            for t in starts[2:]:add(-tag(t,False,21))
            for s,b,c,d,z,e in arcs[2:]:
                add(R(Vleft,s,2))
                for i in N:
                    if i in (s,Vleft):continue
                    add(-lt[Vleft][i],-lt[i][s],pin(False,s,1,3),sig(Vleft,i,s))
        if kind==2:
            U=starts[-1]
            Q=arcs[-1]
            add(pin(False,U,2,2))
            for e in ends:add(-tag(e,True,11))
            for s,b,c,d,z,e in arcs[1:-1]:
                add(W(e,U,2));add(W(d,z,3))
                for i in N:
                    if i in (e,U):continue
                    add(-lt[e][i],-lt[i][U],pin(True,e,1,3),sig(e,i,U))
                for t in starts[1:-1]:
                    add(-tag(e,True,21),-lt[e][t])
                for a in Q[1:]:
                    add(-sig(z,e,a));add(-sig(d,e,a));add(-sig(d,z,a))
                for i in (s,b,c,d,z,e):add(-sig(i,Q[1],Q[2]))
                add(sig(c,d,Q[1]),W(c,d,3))
                add(sig(arcs[0][4],c,d),sig(c,d,Q[1]))
                for a in Q[2:]:add(-sig(c,d,Q[1]),-sig(d,Q[1],a))
                for i in N:
                    if i in (s,U):continue
                    add(-sig(c,d,Q[1]),-lt[s][i],-lt[i][U],sig(s,i,U))
                for f in ends[1:-1]:
                    add(-lt[f][c],-W(c,d,3),sig(f,c,d))
                    add(-lt[f][c],-W(c,d,3),O(f,c,4))
                    add(-lt[f][d],sig(f,d,z))
                    add(-lt[f][d],O(f,d,3))
                for i in live:
                    if i in (H,U,s)or lt[H][i]!=1 or lt[i][U]!=1:continue
                    add(-I(H,s,3),-O(i,U,3),lt[i][s])
                    add(-I(H,s,3),-O(i,U,3),sig(H,i,s))
                    add(-I(H,s,3),-O(i,U,3),sig(i,s,U))
                add(-I(H,s,3),-O(s,U,3))
    if mode&536870912:
        assert kind in (3,4)
        y=starts[1]if kind==3 else anchor
        # If O(e,p) and I(y,t) are both large, the middle pair e,t is ordered as a cup.
        for p,at in zip(ends[1:],last[1:]):
            pr=some([O(e,p,3)for e in ends[1:]if e!=p])
            yl=some([I(y,t,3)for t in starts[1:]if t!=y]+([I(y,yp,3)]if kind==4 else[]))
            for t in starts[1:]:
                if t!=y:
                    add(-at,-pr,-I(y,t,3),pin(False,t,2,2))
                if kind==3 and t!=y:
                    add(-at,-pr,-tag(t,False,21))
                for e in ends[1:]:
                    if e!=p:
                        add(-at,-yl,-O(e,p,3),pin(True,e,2,2))
                    if t==y or e==p:continue
                    add(-at,-pin(False,y,2,2),-lt[e][t],I(y,e,3),sig(y,e,t))
                    add(-at,-pin(True,p,2,2),-lt[e][t],O(t,p,3),sig(e,t,p))
            for e in ends[1:]:
                if e==p:continue
                add(-at,-yl,-pin(True,p,2,2),-tag(e,True,11))
                add(-at,-yl,-pin(True,p,2,2),-tag(e,True,21))
                add(-at,-yl,-pin(True,p,2,2),-tag(e,True,31),tag(p,True,22))
                for s in starts[1:]:
                    add(-at,-yl,-pin(True,p,2,2),-tag(e,True,31),-lt[e][s])
            for s,b,c,d,z,e in arcs[1:]:
                add(-at,-pin(False,y,2,2),I(y,e,3),I(y,b,3),-W(b,c,3))
                for a,u,v,w,q,f in arcs[1:]:
                    if a==s:continue
                    add(-at,-pin(False,y,2,2),-lt[u][b],I(y,u,3),-R(a,u,4),sig(y,u,b))
        if kind==4:
            for i in live:
                if lt[H][i]!=1 or i in (y,yp):continue
                add(-lt[y][i],-lt[i][yp],I(y,i,3),-pin(False,y,2,2),sig(y,i,yp))
    if mode&1073741824:
        t,b,c,d,z,e=extra
        y=starts[1]
        add(-lt[t][y])
        for p,at in zip(ends[1:],last[1:]):
            add(-at,-lt[p][e])
            add(-at,-lt[e][p],sig(H,e,p))
            add(-at,-lt[e][p],sig(y,e,p))
        for a in arcs[0][:-1]:add(-sig(a,H,e))
        for i in N:
            add(-lt[i][t],W(i,t,2));add(-lt[i][t],-pin(False,i,4,3))
            add(-lt[e][i],R(e,i,2));add(-lt[e][i],-pin(True,i,4,3))
        add(pin(True,t,5,1));add(-pin(False,t,1,4))
        add(pin(False,e,5,1));add(-pin(True,e,1,4))
        add(*(tag(t,False,l)for l in codes[1:]))
        add(*(tag(e,True,l)for l in codes))
        for i,j,k in combinations(extra,3):add(sig(i,j,k))
        add(span(t,e,1,6));add(R(b,c,3))
        for i,j in combinations(range(6),2):
            add(I(extra[i],extra[j],i+1));add(O(extra[i],extra[j],6-j))
        for p,s,at in zip(ends[1:],starts[1:],last[1:]):
            for l in codes:
                add(-at,-tag(s,False,l),tag(t,False,l))
                add(-at,-tag(s,False,l),tag(starts[0],False,l),lt[t][s],lt[s][t])
                add(-at,-tag(s,False,l),tag(starts[0],False,l),-tag(p,True,11),lt[t][s])
                add(-at,-tag(s,False,l),tag(starts[0],False,l),-tag(p,True,11),lt[e][p])
            for i in starts[1:]:
                add(-at,-tag(p,True,11),-lt[s][i],-I(s,i,3))
            add(-at,-tag(p,True,11),-lt[s][t],-I(s,t,3))
        for s in starts:
            for l in codes:
                add(-tag(s,False,l),-tag(t,False,l),-lt[s][t],I(s,t,3))
                add(-tag(s,False,l),-tag(t,False,l),-lt[t][s],I(t,s,3))
    if mode&2147483648:
        # If the least end label is 11 or 21, earlier low q prior to p controls all suffix starts.
        lo=some([tag(e,True,h)for e in ends for h in (11,21)])
        if b0>=5:add(lo)
        if kind==4:add(-lo)
        if kind==3:
            for t in starts[2:]:
                add(-lo,-I(starts[1],t,3))
                add(-lo,-tag(t,False,21))
                for l in codes:add(-lo,-tag(t,False,l),-tag(starts[0],False,l))
            if mode&1073741824:
                t=extra[0]
                add(-lo,-I(starts[1],t,3))
                add(-lo,-lt[starts[1]][t],-tag(t,False,21))
        for s,p,at in zip(starts[1:],ends[1:],last[1:]):
            for u in starts[1:]:
                if u!=s:add(-at,-lo,-lt[s][u],-I(s,u,3))
            if mode&1073741824:
                t,e=extra[0],extra[-1]
                for l in codes:
                    add(-at,-lo,-tag(s,False,l),tag(starts[0],False,l),lt[t][s])
                    add(-at,-lo,-tag(s,False,l),tag(starts[0],False,l),lt[e][p])
        for s in starts[1:]:add(-lo,-I(H,s,3))
    if mode&17179869184:
        assert mode&8192 and mode&2147483648
        for t in starts[1:]:
            # Low starts constrain the rank at the first corner.
            add(-tag(t,False,21),-pin(False,H,1,2))
            add(-tag(t,False,31),-pin(False,H,1,3))
            if kind==3 and t!=starts[1]:
                y=starts[1]
                for alpha in codes:
                    for beta in codes:
                        if alpha//10>=beta//10 and alpha%10>=beta%10:
                            add(-lo,-tag(y,False,alpha),-tag(t,False,beta))
        if a0>=4:
            add(-lo,-pin(False,H,2,2))
            if kind==3:
                add(-lo,tag(starts[1],False,21),tag(starts[1],False,22),tag(starts[1],False,31))
        if a0==5:
            add(-pin(False,H,1,2))
            if kind==3:add(-lo,tag(starts[1],False,21))
            if kind==1:add(tag(starts[1],False,21))
        for f in ends[1:]:
            add(-tag(f,True,11),-lt[f][starts[-1]])
            add(-tag(f,True,21),-lt[f][starts[-2]])
        for i in range(1,K):
            s,e=starts[i],ends[i]
            beforelo=some([both(lt[q][e],tag(q,True,11))for q in ends[1:]if q!=e]+
                [both(lt[q][e],both(tag(q,True,21),-tag(e,True,11)))for q in ends[1:]if q!=e])
            for t in starts[i+1:]:
                add(-beforelo,-lt[t][e],-I(s,t,3))
        for i,j in combinations(range(1,K),2):
            s,b,c,d,z,e=arcs[i];t,u,v,w,q,f=arcs[j]
            add(pin(True,H,2,3),lt[b][u])
            for alpha in codes:
                for beta in codes:
                    if alpha//10<beta//10:continue
                    rank0=3 if alpha%10>=beta%10 else 2
                    add(-tag(s,False,alpha),-tag(t,False,beta),I(s,t,rank0))
                    add(-tag(e,True,beta),-tag(f,True,alpha),-lt[e][f],O(e,f,rank0))
                    add(-tag(f,True,beta),-tag(e,True,alpha),-lt[f][e],O(f,e,rank0))
        for s,b,c,d,z,e in arcs[1:]:
            add(sig(arcs[0][0],arcs[0][1],s))
            add(pin(True,H,2,3),-W(s,b,2))
            for t in starts[1:]:
                if t<=s:continue
                add(-tag(t,False,21),-R(s,t,2))
                add(-tag(t,False,21),-sig(arcs[0][2],arcs[0][3],s))
    if mode&34359738368:
        assert mode&8192
        for p,s,at in zip(ends[1:],starts[1:],last[1:]):
            lowq=some([both(-pin(True,q,2,2),O(q,p,3))for q in ends[1:]if q!=p])
            for t in starts[1:]:
                add(-at,-lowq,-I(H,t,3))
                if kind==3 and t!=starts[1]:add(-at,-lowq,-I(starts[1],t,3))
                if t>s:add(-at,-lowq,-pin(True,p,2,2),-I(s,t,3))
            if kind==4:
                add(-at,-lowq)
                if b0==4:add(-at,tag(p,True,22))
            if mode&1073741824:
                t,e=extra[0],extra[-1]
                add(-at,-lowq,-I(H,t,3))
                add(-at,-lowq,-I(starts[1],t,3))
                for l in codes:
                    add(-at,-lowq,-pin(True,p,2,2),-tag(s,False,l),tag(starts[0],False,l),lt[t][s])
                    add(-at,-lowq,-pin(True,p,2,2),-tag(s,False,l),tag(starts[0],False,l),lt[e][p])
    return V
