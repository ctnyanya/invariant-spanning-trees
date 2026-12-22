// Program B: shares no code with program A. Reads graph6 lines produced by geng (nauty) from stdin.
// Aut(G) is found by backtracking. A spanning tree is invariant iff it is a union of edge orbits, so the
// invariant spanning trees are counted by a pruned DFS over edge orbits with a union-find structure.
// For every graph it also checks the bound of Lemma 2: tau <= f^{f-1} n^{r-1} (f>=1) or k*2*n^{r-2} (f=0),
// where k is the number of edge orbits consisting of a single inverted edge.
#include <cstdio>
#include <iostream>
#include <map>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
typedef long long ll;
int n; bool A[12][12];
vector<vector<int>> gens; int img[12]; bool used_[12];
int eo[70], vo[12]; int find_(int*u,int x){while(u[x]!=x)x=u[x]=u[u[x]];return x;}
int id_[12][12]; ll autc; 
void rec(int k){ if(k==n){autc++; for(int i=0;i<n;i++){int a=find_(vo,i),b=find_(vo,img[i]);if(a!=b)vo[a]=b;}
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i][j]){int a=find_(eo,id_[i][j]),b=find_(eo,id_[img[i]][img[j]]);if(a!=b)eo[a]=b;} return;}
  for(int c=0;c<n;c++)if(!used_[c]){bool ok=true;for(int j=0;j<k&&ok;j++)ok=(A[k][j]==A[c][img[j]]);if(!ok)continue;used_[c]=true;img[k]=c;rec(k+1);used_[c]=false;}}
vector<vector<pair<int,int>>> orb; ll total;
void dfs(size_t i,int comps,vector<int> uf,int remain){ // remain: number of edges in the remaining orbits
  if(comps==1){total++;return;}               // already a spanning tree, no further orbit can be added
  if(i==orb.size()||remain<comps-1)return;
  vector<int> u=uf;bool ok=true;int c=comps;
  auto fd=[&](int x){while(u[x]!=x)x=u[x];return x;};
  for(auto&e:orb[i]){int a=fd(e.first),b=fd(e.second);if(a==b){ok=false;break;}u[a]=b;c--;}
  if(ok)dfs(i+1,c,u,remain-(int)orb[i].size());
  dfs(i+1,comps,uf,remain-(int)orb[i].size());}
ll ipow(ll b,int e){ll r=1;while(e-->0)r*=b;return r;}
int main(){string l;ll all=0,sym=0,viol=0;struct B{ll c=-1;int num=0;string ex;ll aut=0;};map<int,B> best;
 while(getline(cin,l)){n=l[0]-63;int k=0,m=0;for(int j=0;j<n;j++)for(int i=0;i<=j;i++)A[i][j]=A[j][i]=false;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){A[i][j]=A[j][i]=true;id_[i][j]=id_[j][i]=m++;}
  all++;for(int i=0;i<n;i++)vo[i]=i;for(int i=0;i<m;i++)eo[i]=i;autc=0;for(int i=0;i<n;i++)used_[i]=false;rec(0);if(autc==1)continue;sym++;
  map<int,int> sz;for(int i=0;i<n;i++)sz[find_(vo,i)]++;int f=0,r=0;for(auto&p:sz)if(p.second==1)f++;else r++;
  map<int,vector<pair<int,int>>> mo;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(A[i][j])mo[find_(eo,id_[i][j])].push_back({i,j});
  orb.clear();int inv=0;for(auto&p:mo){orb.push_back(p.second);if(p.second.size()==1&&find_(vo,p.second[0].first)==find_(vo,p.second[0].second))inv++;}
  sort(orb.begin(),orb.end(),[](auto&a,auto&b){return a.size()>b.size();});
  total=0;vector<int>uf(n);for(int i=0;i<n;i++)uf[i]=i;dfs(0,n,uf,m);
  bool bad; if(f>0) bad= total>(f==1?1:ipow(f,f-1))*ipow(n,r-1); else bad = (r>=2? total>inv*2*ipow(n,r-2) : total>(n==2));
  if(bad){viol++;printf("bound violated: %s\n",l.c_str());}
  B&b=best[f];if(total>b.c){b.c=total;b.num=1;b.ex=l;b.aut=autc;}else if(total==b.c)b.num++;}
 printf("n=%d connected graphs %lld, with nontrivial automorphisms %lld, violations of Lemma 2: %lld\n",n,all,sym,viol);
 for(auto&p:best)printf("  |fix|=%d: max %lld, attained by %d graph(s), e.g. %s |Aut|=%lld\n",p.first,p.second.c,p.second.num,p.second.ex.c_str(),p.second.aut);}
