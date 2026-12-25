// Necessary conditions for k disjoint final edges before a middle hull vertex,
// and l disjoint initial pairs strictly after it.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <initializer_list>
#include <vector>
using namespace std;
constexpr int N=48,T=1,F=-1;
int top=1,nc=0,k,p,P,E,H,s,n,G,L;
FILE* out;
int fresh(){return ++top;}
void add(initializer_list<int> c){
 for(int x:c){if(x==T)return;assert(x);}
 for(int x:c)if(x!=F)fprintf(out,"%d ",x);
 fputs("0\n",out);nc++;
}
int lt[N][N],sg[N][N][N],rankv[N][N][2][2][8],A[N][N][N][2],B[N][N][2],C[N][N][N],D[N][N];
int cap[2]={6,5};
int I(int i,int j,int c,int r){return r==1?lt[i][j]:rankv[i][j][0][c][r];}
int O(int i,int j,int c,int r){return r==1?lt[i][j]:rankv[i][j][1][c][r];}
bool isp(int i){return P<=i&&i<E;}
bool ise(int i){return E<=i&&i<H;}
bool iss(int i){return s<=i&&i<G;}
bool isg(int i){return G<=i&&i<G+L;}
void init(){
 P=4;E=P+k;H=E+k;s=H+1;G=s+L;n=G+L+4;assert(n<=N);
 for(int i=0;i<n;i++) for(int j=0;j<n;j++)lt[i][j]=F;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   if((isp(i)&&ise(j)&&i-P>j-E)||(iss(i)&&isg(j)&&i-s>j-G)){
      int v=fresh();lt[i][j]=v;lt[j][i]=-v;
   }else lt[i][j]=T;
   for(int h=j+1;h<n;h++){
      int x=fresh();
      sg[i][j][h]=sg[i][h][j]=sg[j][i][h]=sg[j][h][i]=sg[h][i][j]=sg[h][j][i]=x;
      if(h<=P||i>=G+L-1)add({x});
      if(j==H)add({-x});
   }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][j]!=F)
  for(int h=0;h<n;h++)if(lt[j][h]!=F&&h!=i)add({-lt[i][j],-lt[j][h],lt[i][h]});
}
void ranks(){
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int c=0;c<=1;c++){
   int e=lt[i][j],mi=cap[c]-1,mo=cap[c]-1;
   if(!c&&(isp(j)||(ise(i)&&j<H)))mi=4;
   if(c&&ise(i))mo=3;
   if(c&&isp(i)&&isp(j))mo=3;
   if(!c&&(isg(i)||(iss(j)&&i>H)))mo=4;
   if(c&&iss(j))mi=3;
   if(c&&isg(i)&&isg(j))mi=3;
   for(int r=2;r<=7;r++){
     rankv[i][j][0][c][r]=e!=F&&r<=mi?fresh():F;
     rankv[i][j][1][c][r]=e!=F&&r<=mo?fresh():F;
   }
   if(e==F)continue;
   for(int r=2;r<cap[c];r++){
      add({-I(i,j,c,r),I(i,j,c,r-1)});
      add({-O(i,j,c,r),O(i,j,c,r-1)});
      add({-I(i,j,c,r),-O(i,j,c,cap[c]+1-r)});
   }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][j]!=F){
    int e=lt[i][j];
    if(isp(j))add({-e,O(i,j,0,2)});
    if(ise(i))add({-e,I(i,j,1,2)});
    if(isp(i))add({-e,I(i,j,1,2),I(i,j,0,5)});
    if(isg(i))add({-e,I(i,j,0,2)});
    if(iss(j))add({-e,O(i,j,1,2)});
    if(isg(j))add({-e,O(i,j,1,2),O(i,j,0,5)});
    if(i>=H){
       add({-O(i,j,0,4),-O(i,j,1,3)});
       add({-O(i,j,0,4),I(i,j,1,3)});
    }
    if(i>H){
       int t=sg[H][i][j];
       add({-e,t,I(i,j,1,4)});
       add({-e,-t,-O(i,j,0,5)});
       if(j<G+L){
          add({-e,t,O(i,j,0,5)});
          add({-e,-t,O(i,j,1,2)});
       }
       if(iss(i)&&isg(j)&&i-s>=j-G)add({-e,-t});
       if(iss(j)||isg(j)&&isg(i))add({-e,t});
    }
    if(j<=H){
       add({-I(i,j,0,4),-I(i,j,1,3)});
       add({-I(i,j,0,4),O(i,j,1,3)});
    }
    if(j<H){
       int t=sg[i][j][H];
       add({-e,t,O(i,j,1,4)});
       add({-e,-t,-I(i,j,0,5)});
       if(i>=P){
          add({-e,t,I(i,j,0,5)});
          add({-e,-t,I(i,j,1,2)});
       }
       if(isp(i)&&ise(j)&&j-E<=i-P)add({-e,-t});
       if(ise(i)||isp(j)&&isp(i))add({-e,t});
    }
    for(int h=0;h<n;h++)if(h!=i&&lt[j][h]!=F&&lt[i][h]!=F)
     for(int c=0;c<=1;c++){
       int z=sg[i][j][h]*(c?-1:1);
       for(int r=1;r<cap[c];r++){
          add({-z,-I(i,j,c,r),-lt[j][h],I(j,h,c,r+1)});
          add({-z,-O(j,h,c,r),-lt[i][j],O(i,j,c,r+1)});
          add({-z,-I(i,j,c,r),-lt[j][h],I(i,h,c,r)});
          add({z,-e,-lt[j][h],-I(i,h,c,r),I(i,j,c,r)});
          add({-z,-O(j,h,c,r),-e,O(i,h,c,r)});
          add({z,-e,-lt[j][h],-O(i,h,c,r),O(j,h,c,r)});
       }
     }
 }
}
void paths(){
 for(int i=0;i<n;i++)for(int l=0;l<n;l++)if(lt[i][l]!=F){
    D[i][l]=fresh();for(int c=0;c<=1;c++)B[i][l][c]=fresh();
    for(int j=0;j<n;j++)if(lt[i][j]!=F&&lt[j][l]!=F){
       int x=sg[i][j][l];add({-D[i][l],-lt[i][j],-lt[j][l],x});
       for(int c=0;c<=1;c++){
         int a=A[i][j][l][c]=fresh();
         add({-a,lt[i][j]});add({-a,I(j,l,c,3)});
         add({-a,c?-x:x});add({-a,B[i][l][c]});
       }
       int f=C[i][j][l]=fresh();
       add({-f,lt[i][j]});add({-f,I(j,l,0,4)});add({-f,x});add({-f,-B[i][l][1]});
    }
 }
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(lt[i][j]!=F)
 for(int l=0;l<n;l++)if(lt[i][l]!=F&&lt[j][l]!=F)
 for(int m=0;m<n;m++)if(lt[i][m]!=F&&lt[j][m]!=F&&lt[l][m]!=F){
    int a=lt[i][j],b=lt[j][l],d=lt[l][m];
    int x=sg[i][j][l],y=sg[i][j][m],z=sg[i][l][m],w=sg[j][l][m];
    for(int c=0;c<=1;c++){
      int u=c?-1:1;
      add({-a,-b,-d,-u*x,u*y,-u*z});add({-a,-b,-d,-u*x,u*z,-u*w});
      add({-a,-b,-d,-u*x,-u*w,A[i][l][m][c]});
      add({-A[i][j][l][c],-d,-u*w,-B[i][m][1-c]});
    }
    add({-A[i][j][l][0],-d,-w,C[i][l][m]});
    add({-C[i][j][l],-d,-w,D[i][m]});
 }
}
int main(int argc,char**argv){
 k=atoi(argv[1]);L=atoi(argv[2]);out=fopen(argv[3],"w");fprintf(out,"p cnf %12d %12d\n",0,0);fprintf(out,"1 0\n");nc=1;
 init();ranks();paths();
 fseek(out,0,SEEK_SET);fprintf(out,"p cnf %12d %12d\n",top,nc);fclose(out);
 fprintf(stderr,"%d %d vars %d cls\n",k,top,nc);
}

