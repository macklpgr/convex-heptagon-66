// Minimum label surplus in a chord interval. KEY CNF [FILTER]
#include <array>
#include <vector>
#include <algorithm>
#include <initializer_list>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int N=64,T=1,F=-1;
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

// k=N+2 active paths, labels in 22,31,32,33. Weak total order.
using Row=array<int,6>;
int countL,countR,K,width,x,p;
Row path0[12];int block[N];
void setup(char *key){
 countL=key[0]-'0';countR=key[1]-'0';width=key[2]-'0';mode=atoi(key+3);
 assert(1<=countL&&countL<=4&&1<=countR&&countR<=4);
 assert(width==2||width==6);assert(mode==3||mode==451);
 K=countL+countR+2;
 for(int i=0;i<K;i++)for(int j=0;j<6;j++){
   if(j>=width/2&&j<6-width/2){path0[i][j]=-1;continue;}
   int t=path0[i][j]=newpt(i,j==0,j==5);
   block[t]=1<<i;
 }
 x=0;block[0]=0;p=newpt(-1,false,true);

}
void initial(){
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
int types[4]={22,31,32,33};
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
 for(int m=0;m<16;m++){
    int nt=__builtin_popcount(m);
    if(nt==total)continue;
    vector<int> z;
    for(int i=0;i<4;i++)z.push_back((m>>i&1)?-used[i]:used[i]);
    row(z);
 }
 add({tag(root,d,22),tag(root,d,32),tag(root,d,33)});
 for(int i=0;i<K;i++){
   int v=path0[i][5*d];
   vector<int> z;for(int h:types)z.push_back(tag(v,d,h));row(z);
   add({-tag(v,d,31),tag(root,d,22)});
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
 if(countL==countR&&(mode&2))for(int a:types)for(int b:types)if(a>b)add({-tag(x,0,a),-tag(p,1,b)});
 for(int i=0;i<p;i++)if(ok(x,i,p))add({-L[i][p],s[x][i][p]});
 for(int i=0;i<K;i++)for(int j=0;j<K;j++){
   int a=path0[i][0],b=path0[j][5];
   add({-tag(a,0,31),-L[b][a]});
   add({-tag(b,1,31),-L[b][a]});
   if(i>0){
      int r=both(I(x,a,0,3),O(b,p,0,3));
      add({-r,L[b][a]});add({-r,s[x][b][a]});add({-r,s[b][a][p]});
   }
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
 if(mode&64)for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i!=j&&ok(i,j)){
   add({-L[i][j],-I(x,i,0,3),-O(j,p,0,3)});
   add({-L[i][j],-I(x,j,0,3),-O(i,p,0,3),s[x][i][j]});
   add({-L[i][j],-I(x,j,0,3),-O(i,p,0,3),s[i][j][p]});
   if(st[j])add({-L[i][j],I(x,i,0,3),s[x][i][j]});
   if(en[i])add({-L[i][j],O(j,p,0,3),-L[j][p],s[i][j][p]});
 }
}

// Terminal edges facing the extreme chord.
void ledges(){
 if(width<4||!(mode&128))return;
 for(int i=0;i<K;i++){
   auto &r=path0[i];int a=r[0],b=r[1],c=r[2],z=r[3],d=r[4],e=r[5];
   for(int j=0;j<K;j++)if(i!=j){
     auto &t=path0[j];
     int q=t[4],u=t[1];
     if(ok(d,q))add({-L[d][q],-O(q,t[5],1,4),O(q,p,0,3),s[d][q][p]});
     if(ok(u,b))add({-L[u][b],-I(t[0],u,1,4),I(x,u,0,3),s[x][u][b]});
   }
   if(width==6){
     if(a!=x)add({O(a,p,0,3),O(d,p,0,3),-I(z,d,1,3)});
     add({I(x,e,0,3),I(x,b,0,3),-O(b,c,1,3)});
   }
 }
}

// The tests with strictly fewer selected paths have already ruled out
// k'=t'+u'+2 paths containing x,p and repeats, at all smaller counts.
void predecessor(){
 if(!(mode&256))return;
 for(int i=1;i<K;i++){
   vector<int> permit={eq[path0[i][5]][p]};
   for(int d=0;d<2;d++){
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

void limits(){prices();paircuts();extra();ledges();predecessor();}


int main(int argc,char**argv){
 assert(argc==3||argc==4);if(argc==4)filter(argv[3]);
 setup(argv[1]);out=fopen(argv[2],"w");fprintf(out,"p cnf %12d %12d\n",0,0);bool shown=emit();assert(shown);fprintf(out,"1 0\n");
 order();ranks();edge();young();limits();paths();
 assert(keep.empty()||(int)keep.size()==wrote);
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",nv,wrote);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",mode,nv,nc);
}
