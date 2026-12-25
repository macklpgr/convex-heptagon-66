// Transversals of six-cups. See proof.md and ../cover22/assignment.md.
// Usage: generate FAMILY KEY OUTPUT.cnf [LIST-OF-INPUT-CLAUSE-NUMBERS]
// Omitting the list emits the full relaxation.
#include <array>
#include <vector>
#include <algorithm>
#include <initializer_list>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int N=72,T=1,F=-1;
int mode,n=0,nc=0,nv=1;
int M=0;
char type[N];
int X[N],Q[N],Y0[N],P0[N];
int first[N],last[N];
int mid[N][6],before[N],after[N],sec[N],pen[N];
int zz[N][6],ff[N][6];
int st[N],en[N];
int H;
char family;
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
 int id=n++; assert(n<=N);st[id]=start;en[id]=end;return id;
}
#include <string>
using namespace std;
int stop[N],tailfull[N],branches;
struct Slot {
 int lr[2],d;
} slot[N];
struct Wing {
 int l,r;
 vector<array<int,6>> cup;
} wing[2];
int addframe(char t,bool full){
 int h=M++;type[h]=t;first[h]=n;tailfull[h]=full;
 int x=X[h]=newpt(h,true),q=Q[h]=newpt(h,false,true);
 int y=Y0[h]=newpt(h,true),p=P0[h]=newpt(h,false,true);
 if(t!='a'){
    auto r=mid[h];r[0]=t=='b'?x:y;r[5]=t=='b'?q:p;
    if(full||(mode&2))for(int i=1;i<5;i++)r[i]=newpt(h);
 }
 if(full||(mode&1)){pen[h]=newpt(h);sec[h]=newpt(h);}
 if(full){
    int *z=zz[h],*f=ff[h];z[4]=pen[h];z[5]=t=='b'?p:q;f[0]=t=='c'?x:y;f[1]=sec[h];
    for(int j=0;j<4;j++)z[j]=newpt(h,j==0);
    for(int j=2;j<6;j++)f[j]=newpt(h,false,j==5);
 }
 last[h]=n;return h;
}
void prefixsetup(string key){
 mode=key[0]-'0';
 auto a=key.find('_'), b=key.find('_',a+1), c=key.find('_',b+1);
 string pre=key.substr(1,a-1), sharing=key.substr(a+1,b-a-1);
 assert(b+1==c && c+1==key.size());
 for(char t:pre)addframe(t,mode==8);
 int tot=M;
 H=newpt(-1);
 branches=sharing.size();
 for(int e=0;e<branches;e++)slot[e].d=sharing[e]=='r';
 for(int d=0;d<2;d++){
    auto &w=wing[d];w.l=n;
    int cnt=1;
    if(mode&4)cnt=branches;
    for(int j=0;j<cnt;j++){
       array<int,6> r;
       for(int i=0;i<6;i++)r[i]=newpt(-1,i==0,i==5);
       w.cup.push_back(r);
    }
    for(int j=0;j<branches;j++){
       int side=slot[j].d;
       slot[j].lr[d]=j<cnt?w.cup[j][side?5:0]:newpt(-1,!side,side);
    }
    w.r=n;
 }
 for(int h=0;h<tot;h++)stop[h]=n;
}
void prefixorder(){
 for(int d=0;d<2;d++){
    auto &w=wing[d];
    for(int i=w.l;i<w.r;i++)if(d)force(H,i);else force(i,H);
    for(auto &r:w.cup)for(int j=0;j<5;j++)force(r[j],r[j+1]);
 }
}

int kpair[2],budget,incident;
array<int,6> ext;

void setup(string key){
 // mode / k-left / k-right / incident side (0=neither 1=left 2=right) / limit / prior payments
 mode=key[0]-'0';kpair[0]=key[1]-'0';kpair[1]=key[2]-'0';incident=key[3]-'0';budget=key[4]-'0';

 for(int j=5;j<key.size();j++)addframe(key[j],false);
 H=newpt(-1,incident==2,incident==1);
 for(int d=0;d<2;d++){
    auto &w=wing[d];w.l=n;
    for(int j=0;j<kpair[d];j++){
       array<int,6> r;
       for(int i=0;i<6;i++)r[i]=newpt(-1,i==0,i==5);
       if(d)reverse(r.begin(),r.end());
       w.cup.push_back(r);
    }
    if(incident==d+1){
       for(int i=0;i<5;i++)ext[i]=newpt(-1,i==0&&!d,i==0&&d);
       ext[5]=H;
    }
    w.r=n;
 }
 for(int h=0;h<M;h++)stop[h]=n;
}
void splitorder(){
 for(int d=0;d<2;d++){
    auto &w=wing[d];
    for(int i=w.l;i<w.r;i++)if(d)force(H,i);else force(i,H);
    auto prior=[&](int i,int j){if(d)force(j,i);else force(i,j);};
    for(auto &r:w.cup)for(int j=0;j<5;j++)prior(r[j],r[j+1]);
    for(int j=1;j<w.cup.size();j++)prior(w.cup[j-1][0],w.cup[j][0]);
    if(incident==d+1)for(int i=0;i<5;i++)prior(ext[i],ext[i+1]);
 }
}

void order(){
 for(int i=0;i<n;i++)L[i][i]=F,eq[i][i]=T;
 if(family=='S')prefixorder();
 else if(family!='P')splitorder();
 for(int h=0;h<M;h++){
    int x=X[h],q=Q[h],y=Y0[h],p=P0[h];
    if(tailfull[h]){
       for(int j=0;j<5;j++){force(zz[h][j],zz[h][j+1]);force(ff[h][j],ff[h][j+1]);}
       if(type[h]=='b')force(q,zz[h][0]);
       if(type[h]=='c')force(ff[h][5],y);
    }
    if(type[h]=='a'){
      force(x,q);force(q,y);force(y,p);
      for(int j=last[h];j<stop[h];j++)force(x,j);
      if(tailfull[h]||(mode&1)){force(x,pen[h]);force(pen[h],q);force(y,sec[h]);force(sec[h],p);}

    }
    if(type[h]!='a'&&(tailfull[h]||(mode&2)))for(int i=0;i<5;i++)force(mid[h][i],mid[h][i+1]);
    if(type[h]=='b'){
       if(tailfull[h]||(mode&1)){force(q,pen[h]);force(pen[h],p);force(y,sec[h]);}
       force(x,q);force(q,y);force(q,p);
       for(int j=last[h];j<stop[h];j++)force(q,j);
    }
    if(type[h]=='c'){
       if(tailfull[h]||(mode&1)){force(pen[h],q);force(x,sec[h]);force(sec[h],y);}
       force(y,p);force(x,y);force(q,y);
       for(int j=last[h];j<stop[h];j++)force(j,y);
    }
 }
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
    if(eq[i][j]!=F)for(int l=k+1;l<n;l++)if(l!=i&&l!=j)add({-eq[i][j],-s[i][k][l],s[j][k][l]});
  }
 }
 for(int h=0;h<M;h++){
   int x=X[h],q=Q[h],y=Y0[h],p=P0[h];
   if(type[h]=='a')for(int j=first[h];j<stop[h];j++)if(j!=x&&j!=p){
      add({-L[p][j]});add({-L[j][x]});
      add({-L[x][j],-L[j][p],s[x][j][p]});
   }
   if(type[h]=='b'){
      for(int i=0;i<((tailfull[h]||(mode&2))?5:1);i++)for(int j=first[h];j<stop[h];j++)if(ok(q,j))add({-L[q][j],-s[mid[h][i]][q][j]});
   }
   if(type[h]=='c'){
      for(int i=((tailfull[h]||(mode&2))?1:5);i<6;i++)for(int j=first[h];j<stop[h];j++)if(ok(j,y))add({-L[j][y],-s[j][y][mid[h][i]]});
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
 for(int k=0;k<n;k++)if(ok(i,j,k))for(int l=0;l<n;l++)if(ok(i,j,l)&&ok(i,k,l)&&ok(j,k,l)){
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
void pairpay(){
 for(int h=0;h<M;h++)if(type[h]=='a'&&last[h]<stop[h]){
    int x=X[h],p=P0[h];
    int A=tag(x,0,33),B=tag(p,1,33);
    add({-A,-B});
    for(int j=last[h];j<stop[h];j++){
       add({-A,L[j][p]});add({-B,L[j][p]});
       for(int a:{22,32,33}){
          if(st[j])add({-B,-tag(x,0,a),-tag(j,0,a)});
          if(en[j])add({-A,-tag(p,1,a),-tag(j,1,a)});
       }
    }
 }
}

void prefixfixed(){
 for(int i=wing[0].l;i<wing[0].r;i++)for(int j=wing[1].l;j<wing[1].r;j++)add({-s[i][H][j]});
 for(int d=0;d<2;d++){
    auto &w=wing[d];
    for(auto &r:w.cup)for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)add({s[r[i]][r[j]][r[k]]});
    for(int i=w.l;i<w.r;i++)if(d?st[i]:en[i]){
       add({pin(1-d,i,1,3)});
       for(int j=w.l;j<w.r;j++){
          if(j==i)continue;
          if(d)add({-L[j][i],s[H][j][i]});
          else add({-L[i][j],s[i][j][H]});
       }
    }
 }
 for(int j=0;j<branches;j++){
    Slot &a=slot[j];int x=a.lr[0],y=a.lr[1],d=a.d;
    add({d?O(x,y,0,3):I(x,y,0,3)});
    add({tag(x,d,31),tag(x,d,32),tag(x,d,33)});
    for(int t:{31,32,33}){
       add({-tag(x,d,t),tag(y,d,t)});
       for(int e=0;e<j;e++)if(slot[e].d==d)add({-tag(x,d,t),-tag(slot[e].lr[0],d,t)});
    }
 }
}
void tagbudget(){
 int marker[2][34]={};
 vector<int> v;
 for(int d=0;d<2;d++)for(int t:{11,21,22,31,32,33}){
    marker[d][t]=fresh();v.push_back(marker[d][t]);
    for(int i=H;i<n;i++)if(d?en[i]:st[i])
       add({-tag(i,d,t),marker[d][t]});
 }
 int limit=budget;
 for(int m=1;m<(1<<v.size());m++)if(__builtin_popcount((unsigned)m)==limit+1){
    if(!emit())continue;
    for(int i=0;i<v.size();i++)if(m>>i&1)fprintf(out,"%d ",-v[i]);
    fprintf(out,"0\n");
 }
}
void splitfixed(){
 for(int i=wing[0].l;i<wing[0].r;i++)for(int j=wing[1].l;j<wing[1].r;j++)add({-s[i][H][j]});
 tagbudget();
 auto impose=[&](array<int,6> r){
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)add({s[r[i]][r[j]][r[k]]});
 };
 if(incident)impose(ext);
 for(int d=0;d<2;d++){
    auto &w=wing[d];
    auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
    auto D=[&](int i,int j,int r){return d?O(j,i,1,r):I(i,j,1,r);};
    for(auto &r:w.cup)impose(r);
    for(int i=w.l;i<w.r;i++)if(d?st[i]:en[i]){
       add({pin(1-d,i,1,3)});
       for(int j=w.l;j<w.r;j++)if(j!=i)add({-lt(i,j),s[i][j][H]});
    }
    for(auto &r:w.cup){
       int a=r[0],b=r[1],c=r[2],z=r[3],p=r[4],e=r[5],high=pin(d,a,1,3),nf=D(c,z,2);
       add({-high,D(a,b,4)});
       for(auto &t:w.cup){
           if(&r==&t)continue;
           add({-eq[p][t[4]]});add({-eq[e][t[5]]});add({-lt(e,t[5]),lt(p,t[4])});
           add({-lt(p,t[4]),s[p][t[4]][H]});
           add({-high,-pin(d,t[0],1,3),-lt(a,t[0]),lt(b,t[1])});
           add({nf,D(t[2],t[3],2),-eq[c][t[2]]});
           add({-nf,-D(t[2],t[3],2),-eq[z][t[3]]});
           for(int q=1;q<=3;q++)
               add({-eq[r[q]][t[q]],-s[r[q-1]][r[q]][t[q+1]],-s[t[q-1]][t[q]][r[q+1]]});
       }
    }
 }
}

void exacttag(int v,int d,int h,int a,int g){
 add({-g,pin(d,v,1,h)});add({-g,-pin(d,v,1,h+1)});add({-g,pin(d,v,2,a)});add({-g,-pin(d,v,2,a+1)});
 auto rnk=[&](int x,int y,int c,int r){return d?O(y,x,c,r):I(x,y,c,r);};
 auto edge=[&](int x,int y){return d?L[y][x]:L[x][y];};
 for(int u=0;u<n;u++){
    int e=edge(u,v);
    if(e!=F){
       add({-g,-rnk(u,v,1,h+1)});
       add({-g,-rnk(u,v,0,2),-rnk(u,v,1,a+1)});
    }
    if((e=edge(v,u))!=F){
       add({-g,-rnk(v,u,1,h+2)});
       add({-g,-e,rnk(v,u,0,2),rnk(v,u,1,h+1)});
       add({-g,-e,rnk(v,u,0,3),rnk(v,u,1,a+1)});
    }
 }
}
void repeated(int i,int j,int d,bool hi){
 int c[5];for(int &x:c)x=fresh();
 if(hi)add({c[1],c[3],c[4]});
 else add({c[0],c[1],c[2],c[3],c[4]});
 int pair[5]={21,22,31,32,33};
 for(int q=0;q<5;q++)for(int x:{i,j})exacttag(x,d,pair[q]/10,pair[q]%10,c[q]);
 add({d?O(i,j,0,3):I(i,j,0,3)});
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
void fixed(){
 edge();young();
 for(int h=0;h<M;h++){
    int x=X[h],q=Q[h],y=Y0[h],p=P0[h];
    if(type[h]!='a'&&(tailfull[h]||(mode&2))){
      auto r=mid[h];
      for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int l=j+1;l<6;l++)add({s[r[i]][r[j]][r[l]]});
    }
    if(tailfull[h]||(mode&1)){
      add({O(type[h]=='c'?x:y,sec[h],0,5)});
      add({I(pen[h],type[h]=='b'?p:q,0,5)});
    }
    if(tailfull[h]){
       for(int *v:{zz[h],ff[h]})for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++)add({s[v[i]][v[j]][v[k]]});
    }
    repeated(x,y,0,type[h]=='a'); repeated(q,p,1,type[h]=='a');
    if(type[h]=='a'){
       add({s[x][q][y]});add({s[q][y][p]});
       add({I(x,q,1,3)});add({O(y,p,1,3)});
       add({O(x,q,0,4)});add({I(y,p,0,4)});
    }
    if(type[h]=='b'){
       add({V[x][q]});
    }
    if(type[h]=='c'){
       add({V[y][p]});
    }
 }
}
string flags;
void densesetup(string key){
 auto q=key.find('+');
 if(q!=string::npos)flags=key.substr(q+1);
 setup(key.substr(0,q));
}
bool use(char opt){return flags.find(opt)!=string::npos;}
void clause(vector<int> v){
 for(int t:v){assert(t);if(t==T)return;}
 if(!emit())return;
 for(int t:v)if(t!=F)fprintf(out,"%d ",t);
 fprintf(out,"0\n");
}
int any(vector<int> v){
 int t=fresh();
 for(int a:v)add({-a,t});
 v.push_back(-t);clause(v);return t;
}
int same(int i,int j,int d){
 vector<int> v;
 for(int t:{11,21,22,31,32,33}){
    int a=tag(i,d,t),b=tag(j,d,t),c=fresh();
    add({-a,-b,c});add({-c,a});add({-c,b});v.push_back(c);
 }
 return any(v);
}
void degrees(){
 vector<int> marks;
 for(int d=0;d<2;d++)for(int t:{11,21,22,31,32,33}){
   vector<int> vs;
   for(int i=H;i<n;i++)if(d?en[i]:st[i])vs.push_back(tag(i,d,t));
   marks.push_back(any(vs));
   for(int xi=0;xi<vs.size();xi++){
      int index=-1,pos=0;
      for(int i=H;i<n;i++)if(d?en[i]:st[i]){
          if(pos++==xi){index=i;break;}
      }
      if(index==H)continue;
      bool protect=false;
      for(int a=0;a<2;a++)if(index>=wing[a].l&&index<wing[a].r){
         if(kpair[a]==1||(incident==a+1&&index>=wing[a].r-5))protect=true;
      }
      if(protect)continue;
      vector<int> test=vs;
      test[xi]=-test[xi];clause(test);
   }
 }
 // every selected tag except a protected incidence occurs twice, N >= budget
 for(int m=1;m<(1<<marks.size());m++)if(__builtin_popcount((unsigned)m)==marks.size()-budget+1){
    vector<int> v;
    for(int i=0;i<marks.size();i++)if(m>>i&1)v.push_back(marks[i]);
    clause(v);
 }
}
void fans(int d){
 auto &w=wing[d];
 auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
 auto D=[&](int i,int j,int r){return d?O(j,i,1,r):I(i,j,1,r);};
 auto ok3=[&](int i,int j,int k){return d?ok(k,j,i):ok(i,j,k);};
 for(int i=w.l;i<w.r;i++)for(int j=w.l;j<w.r;j++)if(lt(i,j)!=F){
    int active=fresh();
    for(int h=w.l;h<w.r;h++)if(ok3(h,i,j))add({-lt(h,i),-lt(i,j),-s[h][i][j],active});
    for(int k=w.l;k<w.r;k++)if(ok3(i,j,k))add({-active,-lt(i,j),-lt(j,k),-s[i][j][k],-D(i,j,3),-D(j,k,2)});
 }
}
void dense(){
 if(use('d'))degrees();
 for(int d=0;d<2;d++){
    if(use('f')&&kpair[1-d]>=4)fans(d);
    auto &w=wing[d];

    auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
    auto D=[&](int i,int j,int r){return d?O(j,i,1,r):I(i,j,1,r);};
    auto C=[&](int i,int j,int r){return d?O(j,i,0,r):I(i,j,0,r);};
    for(auto &r:w.cup){
       int a=r[0],b=r[1],c=r[2],z=r[3],p=r[4],e=r[5],high=pin(d,a,1,3);
       for(auto &t:w.cup)if(&r!=&t){
          add({-eq[p][t[5]]});
          add({-lt(t[5],b),D(b,c,3)});
          add({-high,-eq[b][t[0]]});
          if(lt(a,t[0])!=F){
             int la=same(a,t[0],d),re=same(e,t[5],1-d);
             add({-la,-lt(a,t[0]),C(a,t[0],3)});
             add({-la,-re,-lt(a,t[0]),-lt(t[0],e)});
          }
       }
    }
 }
}
void cycle(){
 int d=use('R');
 auto &w=wing[d];
 for(int r=0;r<2;r++){
    vector<int> vals;
    for(auto &a:w.cup)vals.push_back(a[r?5:0]);
    for(int t:{11,21,22,31,32,33}){
       vector<int> p;
       for(int i:vals)p.push_back(tag(i,d^r,t));
       for(int a=0;a<p.size();a++){
          vector<int> q=p;q[a]=-q[a];clause(q);
          for(int b=a+1;b<p.size();b++)for(int c=b+1;c<p.size();c++)add({-p[a],-p[b],-p[c]});
       }
    }
 }
}

void inclusive(){
 if(!incident)return;
 int d=incident-1;
 auto &w=wing[d];
 auto lt=[&](int i,int j){return d?L[j][i]:L[i][j];};
 auto C=[&](int i,int j,int r){return d?O(j,i,0,r):I(i,j,0,r);};
 auto D=[&](int i,int j,int r){return d?O(j,i,1,r):I(i,j,1,r);};
 auto &t=ext;
 for(auto &r:w.cup){
    add({-eq[r[0]][t[0]]});
    for(int q=1;q<=4;q++){
       add({-eq[r[q]][t[q]],-s[r[q-1]][r[q]][t[q+1]],-s[t[q-1]][t[q]][r[q+1]]});
    }
    for(int b=0;b<2;b++){
       auto &x=b?t:r;
       auto &y=b?r:t;
       int high=pin(d,x[0],1,3);
       add({-high,D(x[0],x[1],4)});
       add({-high,-eq[x[1]][y[0]]});
       add({-high,-pin(d,y[0],1,3),-lt(x[0],y[0]),lt(x[1],y[1])});
       if(lt(x[5],y[1])!=F)add({-lt(x[5],y[1]),D(y[1],y[2],3)});
       if(lt(x[0],y[0])!=F){
          int la=same(x[0],y[0],d),re=same(x[5],y[5],1-d);
          add({-la,-lt(x[0],y[0]),C(x[0],y[0],3)});
          add({-la,-re,-lt(x[0],y[0]),-lt(y[0],x[5])});
       }
    }
 }
}
// Add actual ambient vertices witnessing A on selected starts and B on selected ends.
struct Extra { int vertex,role,point; };
vector<Extra> extra;
void beginextra(){
 auto addname=[&](int v,int d){
    int point=newpt(-1);
    extra.push_back({v,d,point});
 };
 for(int d=0;d<2;d++){
    auto &w=wing[d];
    if(use('g'))for(auto &r:w.cup)addname(r[5],1-d);
    if(use('G'))for(auto &r:w.cup)addname(r[0],d);
    if(incident==d+1){
       if(use('u'))addname(H,1-d);
       if(use('U'))addname(ext[0],d);
    }
 }
 if(use('v'))for(int h=0;h<M;h++)if(type[h]!='a'){
    addname(type[h]=='b'?Q[h]:Y0[h],type[h]=='b');
 }
}
void actual(){
 for(auto &e:extra){
    int d=e.role,v=e.vertex;
    int x=d?v:e.point, y=d?e.point:v;
    add({L[x][y]});add({d?O(x,y,0,2):I(x,y,0,2)});
    for(int r=2;r<=3;r++)add({-pin(d,v,2,r),d?O(x,y,1,r):I(x,y,1,r)});
 }
}

int main(int argc,char** argv){
 assert(argc==4||argc==5);
 family=argv[1][0];string key=argv[2];
 if(argc==5)select_inputs(argv[4]);
 if(family=='P'){
    mode=key.at(0)-'0';assert(key.size()==5);
    for(int i=1;i<=4;i++)addframe(key[i],i==4||((mode&4)&&i==3));
    for(int i=0;i<M;i++)stop[i]=n;
 }else if(family=='S')prefixsetup(key);
 else {assert(family=='D'||family=='I'||family=='U');densesetup(key);if(family=='U')beginextra();}
 out=fopen(argv[3],"w");assert(out);
 fprintf(out,"p cnf %12d %12d\n",0,0);
 if(emit())fprintf(out,"1 0\n");
 order();ranks();fixed();pairpay();
 if(family=='S')prefixfixed();
 else if(family!='P'){
    splitfixed();
    dense();
    if(family=='I'||family=='U')inclusive();
    if(family=='U')actual();
 }
 paths();
 assert(wanted.empty()||kept==wanted.size());
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,int(kept));fclose(out);
}
