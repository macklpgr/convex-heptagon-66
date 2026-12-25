// Adapted from balanced/chord for surplus 1 and 0 with earlier b,c.
#include <array>
#include <vector>
#include <algorithm>
#include <initializer_list>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int N=110,T=1,F=-1;
int mode,n=0,nc=0,nv=1;
int own[N],st[N],en[N],before[N],after[N];
FILE *out;
vector<int> wanted;
size_t kept=0;
void select_inputs(char *name){
 FILE *in=fopen(name,"r");assert(in);
 int i;
 while(fscanf(in,"%d",&i)==1){
    assert(i>0 && (wanted.empty() || wanted.back()<i));
    wanted.push_back(i);
 }
 fclose(in);
 assert(!wanted.empty()&&wanted[0]==1);
}
bool emit(){
 ++nc;
 if(!wanted.empty() && (kept==wanted.size()||wanted[kept]!=nc))return false;
 ++kept;
 return true;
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

// Adapted from balanced/chord/plan.hpp. Active paths with earlier one-sided payments.
#include <string>
string prior;
bool two;int q0,r0;
using Row=array<int,6>;
int countL,countR,K,width,x,p,wn;
struct Witness{int d,v,w,b;} wit[30];
void addw(int v,int d){int w=newpt(-1),b=(mode&16)?newpt(-1):-1;wit[wn++]={d,v,w,b};}
Row path0[16],old[3];int block[N];
void setup(char *key){
 two=(*key++=='D');
 countL=key[0]-'0';countR=key[1]-'0';width=key[2]-'0';mode=atoi(key+3);
 assert(1<=countL&&countL<=5&&1<=countR&&countR<=6);
 assert(width==2||width==4||width==6);
 K=countL+countR+2-prior.size();
 for(int i=0;i<K;i++)for(int j=0;j<6;j++){
   if(j>=width/2&&j<6-width/2){path0[i][j]=-1;continue;}
   int t=path0[i][j]=newpt(i,j==0,j==5);
   block[t]=1<<i;
 }
 x=0;block[0]=0;p=newpt(-1,false,true);
 for(int a=0;a<prior.size();a++){
    for(int j=0;j<6;j++){old[a][j]=newpt(-1,j==0,j==5);block[old[a][j]]=1<<(K+a);}
 }
 if(mode&4){addw(x,0);addw(p,1);}
 if(mode&8)for(int i=0;i<K;i++){
   if(!(mode&4)||i)addw(path0[i][0],0);
   addw(path0[i][5],1);
 }
}
void initial(){
 q0=path0[0][5];r0=two?path0[K-1][0]:p;
 for(int a=1;a<K;a++)force(q0,path0[a][0]);
 if(two)for(int a=1;a<K-1;a++)force(path0[a][5],r0);
 for(int a=0;a<prior.size();a++){
    auto &r=old[a];
    for(int j=0;j<5;j++)force(r[j],r[j+1]);
    auto sep=[&](int t){if(prior[a]=='b')force(r[5],t);else force(t,r[0]);};
    for(int j=0;j<=p;j++)sep(j);
    for(int b=a+1;b<prior.size();b++)for(int t:old[b])sep(t);
 }
 for(int i=0;i<wn;i++){
   auto [d,v,w,b]=wit[i];
   if(d){force(v,w);if(b>=0)force(w,b);}
   else{force(w,v);if(b>=0)force(b,w);}
 }
 for(int i=0;i<K;i++){
   Row &r=path0[i];
   if(i)force(path0[i-1][0],r[0]);
   int t=r[0];
   for(int j=1;j<6;j++)if(r[j]>=0){force(t,r[j]);t=r[j];}
   force(r[4]>=0?r[4]:r[0],p);
 }
}
bool local4(int i,int j,int k,int l,int a){
 return !(mode&1)||__builtin_popcount(block[i]|block[j]|block[k]|block[l])<=a;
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
 initial();if(mode&32768)force(path0[1][5],path0[2][0]);if(mode&65536)for(int i=1;i<K-1;i++)force(path0[i][5],path0[K-1][0]);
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

int types[]={11,21,22,31,32,33};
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
   if(!d||two||i==0)add({-tag(v,d,11)});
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
 for(int i=0;i<K;i++)for(int j=0;j<K;j++){
    int a=path0[i][0],b=path0[j][5];
    add({-tag(b,1,11),-L[b][a]});
 }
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
 for(int i=0;i<wn;i++){
   auto [d,v,w,b]=wit[i];
   int a=d?v:w,o=d?w:v;
   add({d?O(a,o,0,2):I(a,o,0,2)});
   for(int r=2;r<=3;r++){
      add({-pin(d,v,2,r),d?O(a,o,1,r):I(a,o,1,r)});
   }
   if(b>=0)add({s[v][w][b]});
 }
}

void limits(){
 prices();paircuts();extra();
 for(int i=1;i<K;i++){
    auto &r=path0[i];
    for(int j:r)if(j>=0)for(int a:path0[0])if(a>=0&&a!=q0)add({-s[a][q0][j]});
 }
 if(two){
    add({eq[path0[K-1][5]][p]});
    for(int i=0;i<K-1;i++)for(int h:path0[i])if(h>=0)
       for(int j:path0[K-1])if(j>=0&&j!=r0)add({-s[h][r0][j]});
 }
 for(int i=1;i<K-(int)two;i++)for(int j:path0[i])if(j>=0)add({-L[j][r0],s[q0][j][r0]});
}

// Propagate consequences at the end H and the spare upper edge H,p.
void sharpen(){int H=q0;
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
void dune(){
 assert(!two&&width==6);
 int H=q0;
 add({pin(1,H,2,2)});
 vector<int> eligible(K,F);
 auto A0=path0[0];
 for(int i=1;i<K;i++){
   auto &r=path0[i];
   int a=r[0],b=r[1],c=r[2],d=r[3],z=r[4],e=r[5];
   add({I(H,a,1,2)});add({I(b,c,1,3)});
   add({O(H,a,1,2)});add({O(H,a,0,2)});
   add({pin(1,H,2,3),-O(a,b,1,2)});
   for(int w=0;w<n;w++)if(ok(H,w,a))add({-L[H][w],-L[w][a],pin(0,a,1,3),s[H][w][a]});
   for(int j=1;j<K;j++){
      int f=path0[j][5];
      if(!ok(f,a))continue;
      add({-tag(a,0,21),-L[f][a]});
      add({-L[f][a],pin(0,a,2,2),-I(f,a,0,2)});
      add({-L[f][a],pin(0,a,2,2),-pin(0,f,1,3)});
      add({-L[f][a],pin(0,a,2,2),-s[H][f][a]});
   }
   for(int j=0;j<6;j++)add({-s[A0[3]][A0[4]][r[j]]});
   for(int j=0;j<5;j++){
     add({-s[A0[j]][a][c]});add({-s[A0[j]][b][c]});
     if(j<4)add({-s[A0[4]][c][d],-s[A0[j]][A0[4]][c]});
   }
   add({s[A0[4]][c][d],I(c,d,1,3)});
   for(int w=0;w<n;w++)if(ok(H,w,e))add({-s[A0[4]][c][d],-L[H][w],-L[w][e],s[H][w][e]});
   int g=eligible[i]=fresh();
   add({-pin(0,a,1,3),g});
   for(int u=0;u<n;u++)if(ok(u,a))add({-L[u][a],O(u,a,1,3),g});
   add({-g,-O(a,b,1,2)});
   for(int j=1;j<K;j++)if(i!=j){
     int t=path0[j][0],v=path0[j][1],w=path0[j][2];
     add({-g,-eq[b][t]});
     if(ok(b,v,w))add({-g,-L[b][v],-s[b][v][w]});
     if(i>j)add({-g,-eligible[j],L[v][b]});
   }
 }
 for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(i!=j){
    auto &r=path0[i];auto &t=path0[j];
    if(i<j)for(int h=0;h<5;h++)add({-eq[r[h]][t[h]],-eq[r[h+1]][t[h+1]]});
    for(int h:types)for(int g:types)if(h/10>=g/10){
        int k=h%10>=g%10?3:2;
        if(i<j)add({-tag(r[0],0,h),-tag(t[0],0,g),I(r[0],t[0],0,k)});
        if(ok(t[5],r[5]))add({-L[t[5]][r[5]],-tag(r[5],1,h),-tag(t[5],1,g),O(t[5],r[5],0,k)});
    }
 }
}

// Chronology and low digits after H. A first strict path is reserved in predecessor().
void chronology(){
 int H=q0;
 for(int i=1;i<K;i++){
    auto &r=path0[i];
    int a=r[0],b=r[1],c=r[2],d=r[3],z=r[4],e=r[5];
    for(int j=1;j<K;j++)if(i!=j){
       auto &v=path0[j];
       int t=v[0],u=v[1],f=v[5];
       if(i<j){
           add({-L[c][t],s[b][c][t]});add({-L[c][t],I(c,t,0,3)});
           add({-I(c,d,1,3),-L[d][t],s[c][d][t]});
           add({-I(c,d,1,3),-L[d][t],I(d,t,0,4)});
           for(int h=1;h<=3;h++){
              add({-I(a,t,0,3),-L[t][e],-L[e][f],-pin(1,f,1,h),pin(1,e,1,h+1)});
           }
       }
       if(!ok(e,t))continue;
       int low=pin(1,e,2,2);
       add({-L[e][t],pin(0,t,2,2),low});
       add({-L[e][t],low,s[H][e][t]});
       add({-L[e][t],pin(0,t,2,2),pin(1,H,2,3)});
       for(int k=j+1;k<K;k++){
          int w=path0[k][0];
          add({-L[e][t],low,pin(1,e,1,3)});
          add({-L[e][t],low,pin(0,w,1,3)});
          add({-L[e][t],low,-O(t,w,1,3)});
          for(int l=k+1;l<K;l++)add({-L[e][t],low,s[t][w][path0[l][0]]});
       }
       for(int k=1;k<K;k++)if(k!=i&&k!=j){
          int w=path0[k][5];
          if(!ok(e,w,t))continue;
          add({-L[e][w],-L[w][t],pin(0,t,2,2),pin(1,e,1,3)});
          add({-L[e][w],-L[w][t],pin(0,t,2,2),s[H][e][w]});
          for(int l=1;l<K;l++)if(l!=k&&l!=j&&l!=i){
              int h=path0[l][5];
              if(ok(w,h,t))add({-L[e][w],-L[w][h],-L[h][t],pin(0,t,2,2),s[e][w][h]});
          }
       }
    }
 }
}

void predecessor(){
 if(!(mode&256))return;
 for(int i=2;i<K;i++){
   vector<int> permit={eq[path0[i][5]][p]};
   for(int d=0;d<2;d++){
     if((mode&512)&&(d==1||!(mode&1024)))continue;
     int root=d?p:x;
     vector<int> avail;
     for(int j=0;j<K;j++)if(j!=i){
       int v=path0[j][5*d];
       for(int h:types)avail.push_back(both(both(tag(v,d,h),tag(root,d,h)),-eq[v][root]));
     }
     permit.push_back(-any(avail));
   }
   for(int d=0;d<2;d++)for(int h:types){
     vector<int> test=permit;
     test.push_back(-tag(path0[i][5*d],d,h));
     for(int j=0;j<K;j++)if(j!=i)test.push_back(tag(path0[j][5*d],d,h));
     row(test);
   }
 }
}


// Sort first and last pairs using eligibility decided in the ambient order.
void autosort(){
 if(width<4)return;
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

void ledges(){
 int H=q0;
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

// Both outer cups are isolated. The left and right barriers constrain
// every interior cup and every visible intermediate chord.
void shore(){
 for(int d=1;d<2;d++){
   auto pt=[&](int i,int h){return path0[d?K-1-i:i][d?5-h:h];};
   auto lt=[&](int a,int b){return d?L[b][a]:L[a][b];};
   auto D=[&](int a,int b,int r){return d?O(b,a,1,r):I(a,b,1,r);};
   int H=pt(0,5),l=pt(0,4),prev=pt(0,3),far=pt(K-1,1);
   for(int i=1;i<K-1;i++){
      int a=pt(i,0),b=pt(i,1),c=pt(i,2),u=pt(i,3),z=pt(i,4),e=pt(i,5);
      for(int j=0;j<6;j++)add({-s[prev][l][pt(i,j)]});
      for(int j=0;j<5;j++){
         add({-s[pt(0,j)][a][c]});
         add({-s[pt(0,j)][b][c]});
         if(j<4)add({-s[l][c][u],-s[pt(0,j)][l][c]});
      }
      add({s[l][c][u],D(c,u,3)});
      add({s[l][c][u],s[c][u][far]});
      for(int w=0;w<n;w++)if(lt(H,w)!=F&&lt(w,e)!=F){
         add({-s[l][c][u],-lt(H,w),-lt(w,e),s[H][w][e]});
      }
   }
 }
}

// The one-corner selection in the large right-label cases; see cover21/wide.md.
void sand(){
 assert(!two&&countL>=2&&countR>=5);
 int H=q0,y=path0[1][0],z=path0[1][5],w=path0[K-1][0];
 bool left=mode&32768,right=mode&65536;
 assert(!(left&&right));
 if(right){
    assert(countR==5);
    add({eq[path0[K-1][5]][p]});add({pin(0,w,2,2)});
    shore();
 }
 if(!left&&!right){
    for(int h:types)add({-tag(x,0,h),tag(y,0,h)});
 }
 for(int i=1;i<K;i++){
   auto &q=path0[i];
   int a=q[0],e=q[5];
   if(!left&&!right){
     for(int u:q)if(u!=y)add({-L[y][u],-L[u][p],s[y][u][p]});
     if(i>1){
        add({-I(y,a,0,3)});
        add({-tag(a,0,21)});
        for(int h:types){
           add({-tag(x,0,h),-tag(a,0,h)});
           if(countL==2)add({-tag(path0[2][0],0,h),tag(a,0,h)});
        }
        if(countL==2)for(int j=i+1;j<K;j++)add({I(a,path0[j][0],0,3)});
     }
   }
   if(left&&i>1){
      add({-tag(a,0,21)});
      for(int j=0;j<5;j++){
          int v=path0[1][j];
          add({s[H][v][z]});
          for(int u:q)add({-s[v][z][u]});
          for(int t:{a,q[1]})add({-s[v][t][q[2]]});
      }
      for(int u:q)add({-s[path0[1][3]][path0[1][4]][u]});
      int h=s[path0[1][4]][q[2]][q[3]];
      add({h,I(q[2],q[3],1,3)});
      for(int u=0;u<n;u++)if(ok(z,u,e))add({-h,-L[z][u],-L[u][e],s[z][u][e]});
   }
   if(right){
     add({-tag(e,1,11)});
     if(i<K-1){
        add({O(e,w,1,2)});add({O(q[3],q[4],1,3)});
        for(int v:q){
           add({s[H][v][w]});
           for(int j=1;j<=5;j++)add({-s[v][w][path0[K-1][j]]});
        }
        for(int t=1;t<K-1;t++){
           int v=path0[t][0];
           add({-tag(e,1,21),-L[e][v]});
           add({-I(H,v,0,3),-O(e,w,0,3),L[e][v]});
           add({-I(H,v,0,3),-O(e,w,0,3),s[H][e][v]});
           add({-I(H,v,0,3),-O(e,w,0,3),s[e][v][w]});
        }
     }
   }
   for(int j=i+1;j<K;j++){
       int h=I(a,path0[j][0],0,3);
       add({-eq[e][p],-h});
       for(int r=1;r<K;r++)if(r!=i){
          int f=path0[r][5];
          // A low end f<e with O(f,e)>=3 forbids a high-rank later start.
          if(ok(f,e)){
             add({-tag(f,1,11),-L[f][e],-L[path0[j][0]][e],-h});
             add({-tag(f,1,21),tag(e,1,11),-L[f][e],-L[path0[j][0]][e],-h});
          }
       }
   }
 }
}

int main(int argc,char**argv){
 assert(argc==3||argc==4);if(argc==4)select_inputs(argv[3]);setup(argv[1]);out=fopen(argv[2],"w");fprintf(out,"p cnf %12d %12d\n",0,0);if(emit())fprintf(out,"1 0\n");
 order();if(mode&8192)block[q0]=block[r0]=0;ranks();edge();young();limits();sharpen();dune();chronology();predecessor();autosort();ledges();sand();paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,int(kept));fclose(out);assert(kept==wanted.size()||wanted.empty());
}
