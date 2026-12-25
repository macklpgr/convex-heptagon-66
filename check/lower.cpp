// Single detached cup on the left, more start than end labels. KEY CNF [FILTER]
#include <array>
#include <vector>
#include <algorithm>
#include <initializer_list>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int N=80,T=1,F=-1;
int mode,n=0,nc=0,nv=1;
int own[N],st[N],en[N],before[N],after[N];
FILE *out;
vector<int> keep;
int wrote=0;
bool emit(){
 ++nc;
 if(!keep.empty()&&(wrote==(int)keep.size()||keep[wrote]!=nc))return false;
 ++wrote;return true;
}
void filter(const char *p){
 FILE *in=fopen(p,"r");assert(in);
 int i;while(fscanf(in,"%d",&i)==1){
    assert(i>0&&(keep.empty()||keep.back()<i));keep.push_back(i);
 }
 fclose(in);assert(!keep.empty()&&keep[0]==1);
}
int fresh(){return ++nv;}
int lit(int x,bool b){return b?x:-x;}
void add(initializer_list<int> c){
 for(int x:c) {assert(x);if(x==T)return;}
 if(!emit())return;
 for(int x:c)if(x!=F)fprintf(out,"%d ",x);
 fputs("0\n",out);
}
int L[N][N],eq[N][N],s[N][N][N],I0[N][N][2][8],O0[N][N][2][8];
int cap[2]={6,5};
int I(int i,int j,int c,int r){return r==1?L[i][j]:I0[i][j][c][r];}
int O(int i,int j,int c,int r){return r==1?L[i][j]:O0[i][j][c][r];}
int A[N][N][N][2],W[N][N][2],U[N][N][N],V[N][N],live[N][N];
int high[N][2];
void force(int i,int j){assert(i!=j&&L[j][i]!=T);L[i][j]=T;L[j][i]=F;}
bool ok(int i,int j){return L[i][j]!=F;}
bool ok(int i,int j,int k){return ok(i,j)&&ok(i,k)&&ok(j,k);}
int newpt(int h,bool start=false,bool end=false){
 int id=n++; assert(n<=N);own[id]=h;st[id]=start;en[id]=end;return id;
}

// k=N+2 paths with a single isolated first path x -> H. Weak order.
using Row=array<int,6>;
int countL,countR,K,width,x,p,H,gy,ge,core,left2,right2;
Row path0[14];unsigned long long block[N];
void setup(char *key){
 countL=key[0]-'0';countR=key[1]-'0';width=key[2]-'0';mode=atoi(key+3);
 assert(2<=countR&&countR<countL&&countL<=5&&countL+countR>=6);
 assert(width==6);
 K=countL+countR+2;
 for(int i=0;i<K;i++)for(int j=0;j<6;j++){
   if(j>=width/2&&j<6-width/2){path0[i][j]=-1;continue;}
   int t=path0[i][j]=newpt(i,j==0,j==5);
   block[t]=1<<i;
 }
 x=0;block[0]=0;p=newpt(-1,false,true);
 H=path0[0][5];block[H]=0;
 if(mode&32768){
    if(mode&536870912){
      assert((mode&4194304)&&((mode>>23)&7)>=1&&((mode>>23)&7)<=3);
      gy=path0[1][0];ge=path0[1][5];
    }else{
      gy=newpt(K,true);ge=newpt(K,false,true);block[gy]=block[ge]=1ULL<<K;
    }
 }

}
void initial(){
 force(H,p);
 if(mode&4194304){
   if(((mode>>23)&7)==1)force(path0[1][5],path0[2][0]);
   if(((mode>>23)&7)==2)for(int j=1;j<K-1;j++)force(path0[j][5],path0[K-1][0]);
 }
 if(mode&32768){force(H,gy);force(gy,ge);force(gy,p);}
 for(int i=0;i<K;i++){
   Row &r=path0[i];
   if(i){force(path0[i-1][0],r[0]);force(H,r[0]);}
   int t=r[0];
   for(int j=1;j<6;j++)if(r[j]>=0){force(t,r[j]);t=r[j];}
   force(r[4]>=0?r[4]:r[0],p);
 }
}
bool local4(int i,int j,int k,int l,int a){
 if(!(mode&1))return true;
 int ct=__builtin_popcountll(block[i]|block[j]|block[k]|block[l]);
 if(ct<=a)return true;
 if((mode&524288)&&(i==x||l==p))return true;
 return false;
}
void row(vector<int> a){
 for(int i:a){assert(i);if(i==T)return;}
 if(!emit())return;
 for(int i:a)if(i!=F)fprintf(out,"%d ",i);
 fprintf(out,"0\n");
}
int both(int a,int b){
 if(a==F||b==F)return F;
 if(a==T)return b;
 if(b==T)return a;
 int q=fresh();add({-q,a});add({-q,b});add({q,-a,-b});return q;
}
int any(vector<int> a){
 if(find(a.begin(),a.end(),T)!=a.end())return T;
 int q=fresh();
 for(int i:a)add({-i,q});
 a.push_back(-q);row(a);return q;
}


void order(){
 for(int i=0;i<n;i++)L[i][i]=F,eq[i][i]=T;
 initial();
for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(L[i][k]==T)
  for(int j=0;j<n;j++)if(L[k][j]==T)force(i,j);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    if(!L[i][j]){
      L[i][j]=fresh();L[j][i]=fresh();eq[i][j]=eq[j][i]=fresh();
      add({L[i][j],L[j][i],eq[i][j]});
      add({-L[i][j],-L[j][i]});add({-L[i][j],-eq[i][j]});add({-L[j][i],-eq[i][j]});
    }else eq[i][j]=eq[j][i]=F;
    for(int k=j+1;k<n;k++){
      int a=fresh();
      s[i][j][k]=s[i][k][j]=s[j][i][k]=s[j][k][i]=s[k][i][j]=s[k][j][i]=a;
    }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
  for(int k=0;k<n;k++)if(i!=k&&j!=k){
    add({-L[i][j],-L[j][k],L[i][k]});
    add({-eq[i][j],-L[j][k],L[i][k]});
    add({-eq[i][j],-L[k][j],L[k][i]});
    if(eq[i][j]!=F)for(int l=k+1;l<n;l++)if(l!=i&&l!=j&&local4(i,j,k,l,3))add({-eq[i][j],-s[i][k][l],s[j][k][l]});
  }
 }
}
void ranks(){
 for(int i=0;i<n;i++){
  high[i][0]=fresh();high[i][1]=fresh();
  for(int j=0;j<n;j++)if(ok(i,j)){
    live[i][j]=fresh();
    for(int c=0;c<2;c++)for(int r=2;r<=6;r++){
       I0[i][j][c][r]=r<cap[c]?fresh():F;
       O0[i][j][c][r]=r<cap[c]?fresh():F;
       add({-I(i,j,c,r),I(i,j,c,r-1)});add({-O(i,j,c,r),O(i,j,c,r-1)});
    }
    for(int c=0;c<2;c++)for(int r=2;r<cap[c];r++)add({-I(i,j,c,r),-O(i,j,c,cap[c]+1-r)});
    W[i][j][0]=fresh();W[i][j][1]=fresh();V[i][j]=fresh();
    // Equal role names denote identical ranks on any ordered incident edge.
  }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j)){
   int e=L[i][j];
   if(st[j]){add({-I(i,j,1,4)});add({-e,O(i,j,1,2)});}
   if(en[i]){add({-O(i,j,1,4)});add({-e,I(i,j,1,2)});}
   for(int k=0;k<n;k++)if(ok(i,j,k)){
     int t=s[i][j][k];
     add({-e,-L[j][k],-t,live[j][k]});
     add({-V[i][k],-e,-L[j][k],t});
     for(int c=0;c<2;c++){
       int p=c?-t:t;
       for(int r=1;r<cap[c];r++){
           add({-p,-I(i,j,c,r),-L[j][k],I(j,k,c,r+1)});
           add({-p,-O(j,k,c,r),-e,O(i,j,c,r+1)});
           add({-p,-I(i,j,c,r),-L[j][k],I(i,k,c,r)});
           add({p,-e,-L[j][k],-I(i,k,c,r),I(i,j,c,r)});
           add({-p,-O(j,k,c,r),-e,O(i,k,c,r)});
           add({p,-e,-L[j][k],-O(i,k,c,r),O(j,k,c,r)});
       }
       int a=A[i][j][k][c]=fresh();
       add({-a,e});add({-a,I(j,k,c,3)});add({-a,p});add({-a,W[i][k][c]});
     }
     int a=U[i][j][k]=fresh();
     add({-a,e});add({-a,I(j,k,0,4)});add({-a,t});add({-a,-W[i][k][1]});
   }
   for(int k=0;k<n;k++)if(k!=i&&eq[i][k]!=F&&ok(k,j))for(int c=0;c<2;c++)for(int r=2;r<cap[c];r++){
       add({-eq[i][k],-I(i,j,c,r),I(k,j,c,r)});
       add({-eq[i][k],-O(i,j,c,r),O(k,j,c,r)});
   }
   for(int k=0;k<n;k++)if(k!=j&&eq[j][k]!=F&&ok(i,k))for(int c=0;c<2;c++)for(int r=2;r<cap[c];r++){
       add({-eq[j][k],-I(i,j,c,r),I(i,k,c,r)});
       add({-eq[j][k],-O(i,j,c,r),O(i,k,c,r)});
   }
 }
}
void paths(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j))
 for(int k=0;k<n;k++)if(ok(i,j,k))for(int l=0;l<n;l++)if(ok(i,j,l)&&ok(i,k,l)&&ok(j,k,l)&&local4(i,j,k,l,2)){
    int a=L[i][j],b=L[j][k],d=L[k][l];
    int x=s[i][j][k],y=s[i][j][l],z=s[i][k][l],w=s[j][k][l];
    for(int c=0;c<2;c++){
      int u=c?-1:1;
      add({-a,-b,-d,-u*x,u*y,-u*z});add({-a,-b,-d,-u*x,u*z,-u*w});
      add({-a,-b,-d,-u*x,-u*w,A[i][k][l][c]});
      add({-A[i][j][k][c],-d,-u*w,-W[i][l][1-c]});
    }
    add({-A[i][j][k][0],-d,-w,U[i][k][l]});
    add({-U[i][j][k],-d,-w,V[i][l]});
 }
}
int shape[2][N][6][5];
int pin(int d,int a,int r,int e){return (r>=6||e>=5)?F:shape[d][a][r][e];}
void young(){
 for(int d=0;d<2;d++){
  auto edge=[&](int i,int j){return d?L[j][i]:L[i][j];};
  auto rnk=[&](int i,int j,int c,int r){return d?O(j,i,c,r):I(i,j,c,r);};
  for(int i=0;i<n;i++)for(int r=1;r<6;r++)for(int e=1;e<5;e++){
      int a=shape[d][i][r][e]=fresh();
      if(r>1)add({-a,pin(d,i,r-1,e)});
      if(e>1)add({-a,pin(d,i,r,e-1)});
      if(d?en[i]:st[i]){
         if(e==4)add({-a});
         if(r==2&&e==1)add({a});
      }
      if(d?st[i]:en[i]){
         if(r==5&&e==1)add({a});
      }
      if(r==4&&e==3)add({-a,d?-before[i]:-after[i]});
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
    if(eq[i][j]!=F)for(int r=1;r<6;r++)for(int e=1;e<5;e++)add({-eq[i][j],-pin(d,i,r,e),pin(d,j,r,e)});
    int b=edge(i,j);if(b==F)continue;
    for(int r=1;r<6;r++)for(int e=1;e<5;e++){
       add({-rnk(i,j,0,r),-rnk(i,j,1,e),pin(d,j,r,e)});
       add({-b,-pin(d,i,r,e),rnk(i,j,0,r+1),rnk(i,j,1,e+1)});
       if(e==1)add({-rnk(i,j,0,r+1),pin(d,i,r,1)});
       if(r==1)add({-rnk(i,j,1,e+1),pin(d,i,1,e)});
    }
  }
 }
 for(int i=0;i<n;i++)for(int r=1;r<6;r++)for(int e=1;e<5;e++)
   add({-pin(0,i,r,e),-pin(1,i,6-r,5-e)});
}

int has[N][2][34];
int tag(int i,int d,int code){
 int &r=has[i][d][code]; if(!r){
   r=fresh();int h=code/10,a=code%10;
   int a0=pin(d,i,1,h),a1=pin(d,i,1,h+1);
   int b0=pin(d,i,2,a),b1=pin(d,i,2,a+1);
   add({-r,a0});add({-r,-a1});add({-r,b0});add({-r,-b1});
   add({r,-a0,a1,-b0,b1});
 }
 return r;
}

void edge(){
 for(int i=0;i<n;i++){
    before[i]=fresh();after[i]=fresh();
    for(int j=0;j<n;j++){
       if(en[j])add({-L[j][i],before[i]});
       if(st[j])add({-L[i][j],after[i]});
    }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(ok(i,j)){
     add({-before[i],-O(i,j,0,4),I(i,j,1,3)});
     add({-after[j],-I(i,j,0,4),O(i,j,1,3)});
 }
}
int types[6]={11,21,22,31,32,33};
void price(int d,int total){
 vector<int> used,again;
 int root=d?p:x;
 for(int h:types){
   vector<int> z;
   for(int i=0;i<K;i++){
      int v=path0[i][5*d];
      z.push_back(tag(v,d,h));
      again.push_back(both(both(tag(v,d,h),tag(root,d,h)),-eq[v][root]));
   }
   used.push_back(any(z));
 }
 row(again);
 if(mode&8192){
    int begin=d?0:1;
    for(int m=1;m<64;m++)if(d||!(m&1)){
       int ct=__builtin_popcount(m);
       for(int side=0;side<2;side++)if(ct==(side?total:6-begin-total)+1){
          vector<int> clause;for(int i=begin;i<6;i++)if(m&(1<<i))clause.push_back(side?-used[i]:used[i]);
          row(clause);
       }
    }
 }
 for(int m=0;m<64;m++){
    int nt=__builtin_popcount(m);
    if(nt==total)continue;
    vector<int> z;
    for(int i=0;i<6;i++)z.push_back((m>>i&1)?-used[i]:used[i]);
    row(z);
 }

 for(int i=0;i<K;i++){
   int v=path0[i][5*d];
   vector<int> z;for(int h:types)z.push_back(tag(v,d,h));row(z);
   if(!d)add({-tag(v,d,11)});
 }
}
void prices(){
 vector<int> actual;
 for(int i=0;i<K;i++){
   int e=path0[i][5];
   add({-L[p][e]});actual.push_back(eq[e][p]);
   for(int j=0;j<K;j++)if(i!=j)add({-eq[e][path0[j][5]]});
 }
 row(actual);
 price(0,countL);price(1,countR);
 add({pin(1,H,2,2)});
 for(int h:path0[0])if(h>=0&&h!=H){
    add({-s[h][H][p]});
    for(int j=1;j<K;j++)for(int i:path0[j])if(i>=0)add({-s[h][H][i]});
 }
 for(int j=1;j<K;j++)for(int i:path0[j])if(i>=0)add({-L[i][p],s[H][i][p]});
}
void paircuts(){
 for(int i=0;i<K;i++){
   auto &r=path0[i];
   int a=r[0],b=r[1],c=r[2],z=r[3],q=r[4],e=r[5];
   add({V[a][e]});
   for(int g=0;g<6;g++)if(r[g]>=0)
     for(int j=g+1;j<6;j++)if(r[j]>=0)
       for(int k=j+1;k<6;k++)if(r[k]>=0)add({s[r[g]][r[j]][r[k]]});
   if(width>=4){add({O(a,b,0,5)});add({I(q,e,0,5)});}
   for(int j=0;j<K;j++)if(j!=i){
     auto &t=path0[j];
     int l=t[0],f=t[5];
     for(int h:types){
       if(i<j)add({-tag(a,0,h),-tag(l,0,h),I(a,l,0,3)});
       if(ok(e,f))add({-tag(e,1,h),-tag(f,1,h),-L[e][f],O(e,f,0,3)});
     }
     if(i<j)for(int k=1;k<=5;k++){
       if(ok(e,f)&&ok(l,e))add({-I(a,l,0,k),-L[l][e],-O(e,f,0,max(1,5-k))});
       if(ok(f,e)&&k<=5)add({-I(a,l,0,k),-O(f,e,0,6-k)});
     }
     if(width>=4){
       int u=t[1],v=t[4];
       int h=I(a,b,1,4),g=O(q,e,1,4);
       add({-h,-eq[b][l]});add({-g,-eq[q][f]});
       if(i<j)add({-h,-I(l,u,1,4),L[b][u]});
       add({-g,-O(v,f,1,4),-L[e][f],L[q][v]});
       if(width==6){
          if(ok(b,u,t[2]))add({-h,-L[b][u],-s[b][u][t[2]]});
          if(ok(t[3],v,q))add({-g,-L[v][q],-s[t[3]][v][q]});
          for(int k=1;k<=4;k++)
             add({-eq[r[k]][t[k]],-s[r[k-1]][r[k]][t[k+1]],-s[t[k-1]][t[k]][r[k+1]]});
       }
     }
   }
 }
}
void extra(){
 if(mode&32)for(int i=1;i<K;i++){
    int a=path0[i][0],b=path0[i][1],e=path0[i][5];
    add({I(H,a,1,2)});
    if(width==6)add({I(b,path0[i][2],1,3)});
    for(int j=1;j<K;j++)if(i!=j){
       int t=path0[j][0],f=path0[j][5];
       add({-tag(a,0,21),-L[f][a]});
       add({-tag(e,1,11),-L[e][t]});
       for(int w:path0[j])if(w>=0&&ok(w,a))add({-L[w][a],pin(0,a,1,3),s[H][w][a]});
    }
    for(int j=0;j<K;j++)if(i!=j){
       int t=path0[j][0],f=path0[j][5];
       for(int h=1;h<=3;h++){
          if(ok(a,t)){
             add({-L[a][t],-pin(0,a,1,h),pin(0,t,1,h+1),I(a,t,0,2)});
             add({-L[a][t],-pin(0,a,2,h),pin(0,t,2,h+1),-I(a,t,0,2),I(a,t,0,3)});
          }
          if(ok(f,e)){
             add({-L[f][e],-pin(1,e,1,h),pin(1,f,1,h+1),O(f,e,0,2)});
             add({-L[f][e],-pin(1,e,2,h),pin(1,f,2,h+1),-O(f,e,0,2),O(f,e,0,3)});
          }
       }
    }
 }
 if(mode&64)for(int i=H+1;i<p;i++)for(int j=H+1;j<p;j++)if(i!=j&&ok(i,j)){
   add({-L[i][j],-I(H,i,0,3),-O(j,p,0,3)});
   add({-L[i][j],-I(H,j,0,3),-O(i,p,0,3),s[H][i][j]});
   add({-L[i][j],-I(H,j,0,3),-O(i,p,0,3),s[i][j][p]});
   if(st[j])add({-pin(0,H,2,2),-L[i][j],I(H,i,0,3),s[H][i][j]});
   if(en[i])add({-pin(1,p,2,2),-L[i][j],O(j,p,0,3),-L[j][p],s[i][j][p]});
 }
}

void ledges(){
 if(width<4||!(mode&128))return;
 int capL=pin(0,H,2,2),capR=pin(1,p,2,2);
 for(int i=1;i<K;i++){
   auto &r=path0[i];int a=r[0],b=r[1],c=r[2],z=r[3],d=r[4],e=r[5];
   for(int j=1;j<K;j++)if(i!=j){
     auto &t=path0[j];
     int q=t[4],u=t[1];
     if(ok(d,q))add({-capR,-L[d][q],-O(q,t[5],1,4),O(q,p,0,3),s[d][q][p]});
     if(ok(u,b))add({-capL,-L[u][b],-I(t[0],u,1,4),I(H,u,0,3),s[H][u][b]});
   }
   if(width==6){
     add({-capR,O(a,p,0,3),O(d,p,0,3),-I(z,d,1,3)});
     add({-capL,I(H,e,0,3),I(H,b,0,3),-O(b,c,1,3)});
   }
 }
}

// K=7 drops preserving both roots and repeats cannot lose exactly one tag.
// K>=8 such drops cannot lose either.
void predecessor(){
 if(!(mode&256)||K<7)return;
 for(int i=1;i<K;i++){
   if((mode&2097152)&&K>8&&i==1)continue;
   vector<int> permit={eq[path0[i][5]][p]};
   if((mode&32768)&&i==1&&K>8){
      permit.push_back(left2);
      if(mode&131072){
        if(mode&4194304){
            vector<int> same;
            for(int t:types)same.push_back(both(tag(x,0,t),tag(gy,0,t)));
            permit.push_back(both(core,any(same)));
        }else permit.push_back(core);
      }
   }
   for(int d=0;d<2;d++){
     int root=d?p:x;vector<int> avail;
     for(int j=0;j<K;j++)if(j!=i){
       int v=path0[j][5*d];
       for(int h:types)avail.push_back(both(both(tag(v,d,h),tag(root,d,h)),-eq[v][root]));
     }
     permit.push_back(-any(avail));
   }
   int duplicate[2];
   for(int d=0;d<2;d++){
     vector<int> same;int v=path0[i][5*d];
     for(int j=0;j<K;j++)if(j!=i)
       for(int h:types)same.push_back(both(tag(v,d,h),tag(path0[j][5*d],d,h)));
     duplicate[d]=any(same);
   }
   for(int d=0;d<2;d++){
     auto test=permit;test.push_back(duplicate[d]);
     if(K==7)test.push_back(-duplicate[1-d]);row(test);
   }
 }
}

// Propagate consequences at the end H and the spare upper edge H,p.
void sharpen(){
 if(!(mode&8192))return;
 int Bp=pin(1,p,2,2);
 vector<int> late;
 for(int i=1;i<K;i++){
    int a=path0[i][0],high=I(H,a,0,3);
    late.push_back(high);
    add({high,-pin(0,H,2,2),pin(0,a,1,3)});
    add({-high,Bp});
    add({-tag(a,0,21),-pin(0,H,1,2)});
    add({-tag(a,0,31),-pin(0,H,1,3)});
    add({-tag(a,0,21),-I(H,a,0,2)});
    add({-tag(a,0,31),-I(H,a,0,2)});
    for(int j=1;j<K;j++){
        int e=path0[j][5];
        add({-high,-O(e,p,0,3),L[e][a]});
        add({-high,-O(e,p,0,3),pin(1,e,2,2)});
        add({-high,-O(e,p,0,3),pin(0,a,2,2)});
        add({-high,-O(e,p,0,3),s[H][e][a]});
        add({-high,-O(e,p,0,3),s[e][a][p]});
        add({-high,-L[e][p],L[e][a],O(e,p,1,3)});
    }
 }
 int occurs=any(late);
 for(int i=1;i<K;i++){
    int e=path0[i][5];
    add({-occurs,-tag(e,1,11)});add({-occurs,-tag(e,1,21)});
    add({-occurs,-tag(e,1,31),tag(p,1,22)});
    for(int j=1;j<K;j++)add({-occurs,-tag(e,1,31),-L[e][path0[j][0]]});
 }
 if(countL==5)add({-pin(0,H,1,2)});
 if(countR>4)add({-occurs});
}

// The earlier five-cup prefix and every later live five-cup are separated by H.
void separation(){
 if(!(mode&16384)||width<6)return;
 auto &a=path0[0];
 for(int i=1;i<K;i++){
   auto r=path0[i];
   int z=r[2],d=r[3],e=r[5],h=s[a[4]][z][d];
   add({-s[a[3]][a[4]][z]});add({h,I(z,d,1,3)});
   for(int j=0;j<5;j++){
      add({-s[a[j]][r[0]][z]});add({-s[a[j]][r[1]][z]});
   }
   for(int v=0;v<n;v++)if(ok(H,v,e)){
      add({-h,-L[H][v],-L[v][e],s[H][v][e]});
   }
 }
}

// After removing the isolated x->H the residual family cannot genuinely split.
void upper(){
 if(!(mode&32768))return;
 auto &first=path0[1],&last=path0[K-1];
 int y=first[0],e=first[5],u=last[0];
 core=fresh();left2=fresh();right2=fresh();
 add({core,left2,right2});
 add({-core,-left2});add({-core,-right2});add({-left2,-right2});
 // Extra y and its end can always stand for the first strict path in a split case.
 add({V[gy][ge]});add({-L[y][gy]});add({-L[p][ge]});
 add({s[H][gy][p]});add({-L[ge][p],s[H][ge][p]});
 for(int i:path0[0])if(i>=0&&i!=H){add({-s[i][H][gy]});add({-s[i][H][ge]});}
 add({-tag(gy,0,11)});
 // The chord at y is tested against all selected strict names, even if y is unselected.
 for(int j=1;j<K;j++)for(int v:path0[j])if(v>=0){
    add({-core,-L[gy][v],-L[v][p],s[gy][v][p]});
 }
 add({-core,-L[ge][p],s[gy][ge][p]});
 if(mode&65536){
    for(int a:types)for(int b:types)
       add({-core,-tag(x,0,a),-tag(p,1,b),tag(gy,0,a),tag(H,1,b)});
 }
 if(mode&131072)for(int a:types)
    add({-core,-tag(x,0,a),-tag(gy,0,a),eq[gy][y]});
 if(mode&262144){
    for(int i=1;i<K;i++){
       int a=path0[i][0],b=path0[i][5];
       for(int t:types){
          add({-core,-tag(p,1,t),tag(H,1,t),-L[gy][a],-tag(a,0,21)});
          for(int h:types)if(h!=t)for(int r:{11,21})
             for(int v:{22,32,33})
                add({-core,-tag(gy,0,t),-tag(x,0,h),-tag(p,1,v),-tag(b,1,r)});
       }
    }
 }
 // The first strict path is itself isolated on the left.
 add({-left2,L[e][path0[2][0]]});
 for(int i=1;i<=1;i++)for(int a:path0[i])if(a>=0&&a!=e)
   for(int j=2;j<K;j++)for(int b:path0[j])if(b>=0)add({-left2,-s[a][e][b]});
 // The final path is isolated on the right.
 add({-right2,eq[last[5]][p]});
 for(int i=1;i<K-1;i++){
   add({-right2,L[path0[i][5]][u]});
   for(int a:path0[i])if(a>=0)
     for(int b:last)if(b>=0&&b!=u)add({-right2,-s[a][u][b]});
 }
}

// C uses one protected first strict start when this label repeats x.
void quota(){
 if(!(mode&524288))return;
 auto &y=path0[1];
 for(int m:types){
    if(mode&32768){
        add({core,eq[gy][y[0]]});add({core,eq[ge][y[5]]});
        add({-core,-tag(x,0,m),-tag(gy,0,m),eq[ge][y[5]]});
        vector<int> dups;
        for(int k=1;k<K;k++)for(int t:types){
            int e=path0[k][5];
            dups.push_back(both(both(tag(p,1,t),tag(e,1,t)),L[e][p]));
        }
        int hasdup=any(dups);
        for(int k=2;k<K;k++)
            add({-core,-tag(x,0,m),-tag(gy,0,m),-hasdup,-tag(path0[k][0],0,m)});
    }
 }
 // Direct comparison for every pair in an ordered role.
 for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j){
    for(int d=0;d<2;d++){
       int a=path0[i][d*5],b=path0[j][d*5];
       if(d?!ok(b,a):!ok(a,b))continue;
       int lit=d?L[b][a]:L[a][b];
       for(int h:types)for(int t:types)if(h/10>=t/10)
          add({-lit,-tag(a,d,h),-tag(b,d,t),d?O(b,a,0,2+(h%10>=t%10)):I(a,b,0,2+(h%10>=t%10))});
    }
 }
 // The crossing obstruction from x survives all choices of strict successors.
 if(width==6){
   auto &A0=path0[0];
   for(int i=1;i<K;i++){
      int a=path0[i][0];
      add({s[x][A0[1]][a]});
      for(int j=1;j<K;j++)if(i!=j){
         int b=path0[j][0];
         if(!ok(a,b))continue;
         add({-L[a][b],-tag(b,0,21),s[A0[1]][a][b]});
         for(int r=2;r<4;r++)add({-L[a][b],-tag(b,0,21),-s[A0[r]][A0[r+1]][a]});
      }
   }
 }
}

// Sort first and last pairs using eligibility decided in the ambient order.
void autosort(){
 if(!(mode&1048576)||width<4)return;
 for(int d=0;d<2;d++){
   int v[14],w[14],g[14];
   for(int i=0;i<K;i++){
     v[i]=path0[i][5*d];w[i]=path0[i][1+3*d];g[i]=fresh();
     add({-pin(d,v[i],1,3),g[i]});
     for(int j=0;j<n;j++)if(d?ok(v[i],j):ok(j,v[i])){
        int edge=d?L[v[i]][j]:L[j][v[i]];
        int rank=d?I(v[i],j,1,3):O(j,v[i],1,3);
        add({-edge,rank,g[i]});
     }
     add({-g[i],d?-I(w[i],v[i],1,2):-O(v[i],w[i],1,2)});
   }
   for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j){
     add({-g[i],-g[j],-L[v[i]][v[j]],L[w[i]][w[j]]});
     add({-g[i],-eq[w[i]][v[j]]});
     if(width<6)continue;
     if(!d&&ok(w[i],w[j],path0[j][2]))add({-g[i],-L[w[i]][w[j]],-s[w[i]][w[j]][path0[j][2]]});
     if(d&&ok(path0[j][3],w[j],w[i]))add({-g[i],-L[w[j]][w[i]],-s[path0[j][3]][w[j]][w[i]]});
   }
 }
}

// Branches L,R,C,E of the single-detached reduction.
void sides(){
 if(!(mode&4194304))return;
 assert(width==6&&(mode&32768)&&(mode&65536)&&(mode&131072));
 int branch=(mode>>23)&7;
 assert(branch>=0&&branch<=4);
 if(branch==1)add({left2});
 if(branch==2)add({right2});
 if(branch==3||branch==4){
   add({core});
   for(int h:types)add({-tag(x,0,h),branch==3?tag(gy,0,h):-tag(gy,0,h)});
 }
 int y=path0[1][0],V0=path0[1][5],Y=path0[K-1][0];
 vector<int> extraR,extraY;
 for(int j=1;j<K;j++){
    int a=path0[j][0],e=path0[j][5];
    for(int h:types){
       extraR.push_back(both(L[e][p],both(tag(e,1,h),tag(p,1,h))));
       extraY.push_back(both(L[gy][a],both(tag(a,0,h),tag(gy,0,h))));
    }
 }
 int manyP=any(extraR),manyY=any(extraY);
 add({-core,-eq[gy][y],-manyP,-manyY});
 for(int i=0;i<K;i++){
    int a=path0[i][0],e=path0[i][5];
    add({-right2,-tag(e,1,11)});
    add({-left2,-tag(a,0,21),tag(x,0,21)});
    add({-left2,-tag(a,0,21),tag(y,0,21)});
    add({-core,-manyP,-tag(a,0,21),tag(x,0,21)});
    add({-core,-manyP,-tag(a,0,21),tag(gy,0,21)});
    if(i==0)continue;
    for(int t:path0[i])if(i<K-1)add({-right2,s[H][t][Y]});
    if(i==1)for(int j=0;j<5;j++)add({-left2,s[H][path0[1][j]][V0]});
    if(i>=2){
       add({-left2,-tag(a,0,21)});
       for(int v:path0[i])add({-left2,-s[path0[1][3]][path0[1][4]][v]});
    }
    add({-core,-L[gy][a],-manyP,-tag(a,0,21)});
    add({-core,-L[gy][a],-manyP,-tag(a,0,31),tag(gy,0,21),tag(gy,0,22)});
    if(ok(gy,a))for(int j=1;j<K;j++){
       int b=path0[j][5];
       add({-core,-I(gy,a,0,3),-O(b,p,0,3),L[b][a]});
       add({-core,-I(gy,a,0,3),-O(b,p,0,3),pin(0,a,2,2)});
       add({-core,-I(gy,a,0,3),-O(b,p,0,3),pin(1,b,2,2)});
    }
    if(i<K-1){
       Row r=path0[i],z=path0[K-1];
       for(int v:r)add({-right2,-s[v][z[1]][z[2]]});
       for(int j=1;j<=5;j++){
          add({-right2,-s[r[3]][r[5]][z[j]]});
          add({-right2,-s[r[3]][r[4]][z[j]]});
       }
       int turn=s[r[2]][r[3]][z[1]];
       add({-right2,turn,O(r[2],r[3],1,3)});
       add({-right2,turn,s[path0[0][4]][r[2]][r[3]]});
       for(int w=0;w<n;w++)if(ok(a,w,Y))
          add({-right2,-turn,-L[a][w],-L[w][Y],s[a][w][Y]});
    }
 }
 // Threshold implications at the first pair before every later start.
 for(int j=1;j<K;j++){
   auto &r=path0[j];int a=r[0],b=r[1],c=r[2],d=r[3];
   for(int v:r)add({-s[path0[0][3]][path0[0][4]][v]});
   for(int k=1;k<K;k++)if(j!=k){
      int t=path0[k][0];
      add({-L[c][t],s[b][c][t]});
      add({-L[c][t],I(c,t,0,3)});
      add({-L[d][t],-I(c,d,1,3),s[c][d][t]});
      add({-L[d][t],-I(c,d,1,3),I(d,t,0,4)});
   }
 }
}

// Every selected 11 end lies weakly after every six-cup start. For an end after it,
// no later start can give incoming cup rank three from its start.
void tail(){
 if(!(mode&134217728))return;
 vector<int> starts,ends;
 for(int i=1;i<K;i++){starts.push_back(path0[i][0]);ends.push_back(path0[i][5]);}
 if(mode&32768){starts.push_back(gy);ends.push_back(ge);}
 vector<int> has;
 for(int q:ends){
    has.push_back(tag(q,1,11));has.push_back(tag(q,1,21));
    for(int t:starts)add({-tag(q,1,11),-L[q][t]});
    for(size_t i=0;i<starts.size();i++){
       int z=starts[i],e=ends[i];
       if(!ok(q,e))continue;
       for(int t:starts)if(ok(z,t))
          add({-tag(q,1,11),-L[q][e],-I(z,t,0,3)});
    }
 }
 int low=any(has);
 for(int a:starts)for(int b:starts)if(ok(a,b))for(int q:ends)if(ok(q,a))
    add({-tag(q,1,21),-L[q][a],-L[a][b]});
 // E carries an actual second L(y) from the strict family.
 if(mode&32768){
   for(int t:types)add({-low,-core,-tag(x,0,t),tag(gy,0,t)});
   for(int t:starts)if(ok(gy,t))add({-low,-core,-I(gy,t,0,3)});
 }

 for(int i=1;i<K;i++){
   int z=path0[i][0],e=path0[i][5];
   for(int t:starts)if(ok(z,t))
      add({-low,-eq[e][p],-I(z,t,0,3)});

 }
}

// Direct terminal consequences in the isolated-on-the-right branch.
void ridge(){
 if(!(mode&268435456))return;
 assert(((mode>>23)&7)==2&&(mode&4194304));
 auto &A0=path0[0],&B0=path0[K-1];
 int h=A0[4],Y=B0[0],f=B0[1];
 add({pin(0,Y,2,2)});
 for(int i=1;i<K-1;i++){
    auto &r=path0[i];
    int a=r[0],b=r[1],c=r[2],d=r[3],z=r[4],e=r[5];
    add({O(e,Y,1,2)});add({O(d,z,1,3)});
    add({-tag(a,0,21),-pin(0,h,1,2)});
    add({-tag(e,1,21),-pin(1,f,1,2)});
    add({-tag(e,1,21),-pin(1,Y,1,2)});
    for(int k=2;k<6;k++)add({-s[c][d][f],-s[d][f][B0[k]]});
    for(int k=0;k<4;k++)add({-s[h][c][d],-s[A0[k]][h][c]});
    for(int j=1;j<K-1;j++){
      auto &t=path0[j];int u=t[0],v=t[5];
      add({-tag(e,1,21),-L[e][u]});
      if(i!=j){
         add({-eq[c][t[2]],I(c,d,1,2),I(t[2],t[3],1,2)});
         add({-eq[d][t[3]],-I(c,d,1,2),-I(t[2],t[3],1,2)});
         if(ok(v,c)){
            add({-L[v][c],-O(c,d,1,3),s[v][c][d]});
            add({-L[v][c],-O(c,d,1,3),O(v,c,0,4)});
         }
         if(ok(v,d)){
            add({-L[v][d],s[v][d][z]});
            add({-L[v][d],O(v,d,0,3)});
         }
      }
      for(int w:t){
         add({-I(H,a,0,3),-O(w,Y,0,3),L[w][a]});
         if(w!=a){
           add({-I(H,a,0,3),-O(w,Y,0,3),s[H][w][a]});
           add({-I(H,a,0,3),-O(w,Y,0,3),s[w][a][Y]});
         }
         if(ok(e,w))add({-L[e][w],pin(1,e,1,3),s[e][w][Y]});
      }
    }
 }
 if(countL==5)add({-pin(0,h,1,2)});
}

void limits(){prices();paircuts();extra();ledges();upper();predecessor();sharpen();separation();quota();autosort();sides();tail();ridge();}


int main(int argc,char**argv){
 assert(argc==3||argc==4);if(argc==4)filter(argv[3]);
 setup(argv[1]);out=fopen(argv[2],"w");fprintf(out,"p cnf %12d %12d\n",0,0);bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();paths();
 assert(keep.empty()||(int)keep.size()==wrote);
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);
}
