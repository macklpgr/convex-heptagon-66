"""Four ordered cups. Corner 0 none, 1/2/3 indexed end. Witness bitmask s0..3,e0..3.
4-digit labels encode common L*100+R. Modes 1/2/4 packet/path/tie, 8 add full cap from A, 16 add positive turn at A,
32 add h witness edge. 64 full length h cap. 128 exact ambient ranks with no further points (control).
256 ambient diagrams, 512 require h=3 both ways.
"""
from functools import lru_cache
from itertools import combinations
def formula(corner,witness,tags,mode,stream=None,view=None):
    starts=[0,6,12,18];ends=[5,11,17,23]
    assert 0<=corner<4
    aset=list(range(24));names=[str(i)for i in aset]
    if tags:assert all(q in (11,21,22,31,32,33) for q in divmod(tags,100))
    rows=[];vs=[]
    for i,v in enumerate(starts+ends):
        if not(witness>>i&1):continue
        tag=tags%100 if i>=4 else tags//100
        def mk(t):
            names.append(f'{v}{t}');return len(names)-1
        x=mk('x')
        def pre(a):
            rows.append(a[::-1] if i>=4 else a)
        pre([x,v])
        p=mk('p')if mode&16 else None
        if p is not None:pre([p,x,v])
        low=[];high=[]
        if mode&8:
            assert tags
            low=[mk(f'a{j}')for j in range(tag%10-1)]
            pre(low+[x,v])
        if mode&32:
            z=x if tag and tag//10==tag%10 else mk('z')
            if mode&64:
                assert tags
                high=[mk(f'h{j}')for j in range(tag//10-1)]
            pre(high+[z,v])
        else:z=None
        vs.append((v,i>=4,x,p,z,low,high))
    N=range(len(names));bit=[0]*len(N)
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
    for row in [aset]+rows:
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
    if corner:
        H=ends[corner]
        for i in range(H):
            for j in range(H+1,24):add(-sig(i,H,j))
    for i,j in combinations(starts,2):add(I(i,j,3))
    for i,j in combinations(ends,2):add(O(i,j,3))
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
    for rev,V0,t0 in ((False,starts,tags//100),(True,ends,tags%100)):
        allowed=[t0]if t0 else [31,32,33]if mode&512 else [11,21,22,31,32,33]
        gr=[(t,var())for t in allowed];groups.append(gr)
        add(*(q for t,q in gr))
        def neg(i,j,k):return W(j,i,k)if rev else R(i,j,k)
        def pos(i,j,k):return O(j,i,k)if rev else I(i,j,k)
        for t,q in gr:
            h=t//10;a=t%10
            for v in V0:
                add(-q,pin(rev,v,1,h));add(-q,-pin(rev,v,1,h+1))
                add(-q,pin(rev,v,2,a));add(-q,-pin(rev,v,2,a+1))
            for v,r,x,p,z,low,high in vs:
                if r!=rev:continue
                add(-q,neg(x,v,a));add(-q,pos(x,v,2))
                if z is not None:add(-q,neg(z,v,h))
        for v,r,x,p,z,low,high in vs:
            if r!=rev:continue
            if p is not None:add(sig(p,x,v))
            for row in (low+[x,v],high+[z,v]if z is not None else []):
                for triple in combinations(row,3):add(-sig(*triple))
    if mode&128:
        for i in N:
            for j in N:
                if lt[i][j]==-1:continue
                for sign,h in ((1,5),(-1,4)):
                    for level in range(2,h+1):
                        for side,rankf in ((False,I),(True,O)):
                            xs=[]
                            for k in N:
                                if k==i or k==j:continue
                                a,b=(j,k)if side else(k,i)
                                if lt[a][b]==-1:continue
                                p=var();xs.append(p)
                                add(-p,sig(i,j,k)*sign)
                                add(-p,rankf(a,b,level-1,sign))
                            add(-rankf(i,j,level,sign),*xs)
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
