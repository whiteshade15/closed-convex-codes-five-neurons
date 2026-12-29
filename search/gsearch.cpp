// gsearch.cpp : recuit sur des enveloppes de points entiers étiquetés, pour un complexe quelconque à 5 neurones (adapté de search/vsearch.cpp du dépôt closed-convex-codes-delta-c4). Heuristique, sans valeur de preuve.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef uint32_t u32;
int D; mt19937_64 rng; int R(int a,int b){return a+rng()%(b-a+1);} double U(){return (rng()>>11)*0x1p-53;}
struct H{int a[3];int b;}; typedef vector<H> Poly; typedef array<Poly,5> Real; // a.x<=b
int W(const char*s){int m=0;for(;*s;s++)m|=1<<(*s-'1');return m;}
u32 base=0,delta=0; vector<int> opt; // 12 mots
ll G(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a<0?-a:a;}
u32 code(const Real&r){ // plans dedupliqués
  static thread_local vector<array<int,4>> P; P.clear(); vector<pair<int,int>> hs[5];
  for(int i=0;i<5;i++)for(auto&h:r[i]){ int g=0;for(int k=0;k<D;k++)g=G(g,h.a[k]); 
    array<int,4>p={h.a[0],h.a[1],D==3?h.a[2]:0,h.b}; int gg=G(g,h.b); for(auto&x:p)x/=gg; int s=1; for(int k=0;k<3;k++)if(p[k]){if(p[k]<0)s=-1;break;} for(auto&x:p)x*=s;
    int j=find(P.begin(),P.end(),p)-P.begin(); if(j==(int)P.size())P.push_back(p); hs[i].push_back({j,s});}
  int n=P.size(); u32 C=0; static thread_local int sg[64];
  auto emit=[&](){int w=0;for(int i=0;i<5;i++){bool ok=1;for(auto&q:hs[i])if(sg[q.first]*q.second>0){ok=0;break;} if(ok)w|=1<<i;} C|=1u<<w;};
  auto dot=[&](int j,const ll*v){return P[j][0]*v[0]+P[j][1]*v[1]+P[j][2]*v[2];};
  auto S=[](ll x){return (x>0)-(x<0);};
  bool any=false; set<array<ll,4>> seen;
  auto pencil=[&](vector<int>&Z,const ll*dirs2,int nd){}; (void)pencil;
  if(D==2){ for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ ll d=(ll)P[i][0]*P[j][1]-(ll)P[i][1]*P[j][0]; if(!d)continue; any=true;
      ll v[3]={(ll)P[i][3]*P[j][1]-(ll)P[i][1]*P[j][3],(ll)P[i][0]*P[j][3]-(ll)P[i][3]*P[j][0],0}; if(d<0){d=-d;v[0]=-v[0];v[1]=-v[1];}
      vector<int> Z; bool dup=false; for(int k=0;k<n;k++){sg[k]=S(dot(k,v)-P[k][3]*d); if(!sg[k]){ if(k<j&&k!=i){dup=true;break;} Z.push_back(k);} } if(dup)continue; emit();
      for(int z:Z)for(int e=-1;e<=1;e+=2){ll q[3]={-e*P[z][1],e*P[z][0],0}; for(int k:Z)sg[k]=S(dot(k,q)); for(int f=-1;f<=1;f++){sg[z]=f;emit();} } } }
  else for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){ auto&A=P[i];auto&B=P[j];auto&E=P[k];
      ll c1[3]={(ll)B[1]*E[2]-B[2]*E[1],(ll)B[2]*E[0]-B[0]*E[2],(ll)B[0]*E[1]-B[1]*E[0]}; ll d=A[0]*c1[0]+A[1]*c1[1]+A[2]*c1[2]; if(!d)continue; any=true;
      ll c2[3]={(ll)E[1]*A[2]-E[2]*A[1],(ll)E[2]*A[0]-E[0]*A[2],(ll)E[0]*A[1]-E[1]*A[0]}, c3[3]={(ll)A[1]*B[2]-A[2]*B[1],(ll)A[2]*B[0]-A[0]*B[2],(ll)A[0]*B[1]-A[1]*B[0]};
      ll v[3]; for(int t=0;t<3;t++)v[t]=A[3]*c1[t]+B[3]*c2[t]+E[3]*c3[t]; if(d<0){d=-d;for(auto&x:v)x=-x;}
      ll g=G(G(d,v[0]),G(v[1],v[2])); array<ll,4> key={v[0]/g,v[1]/g,v[2]/g,d/g}; if(!seen.insert(key).second)continue;
      vector<int> Z; for(int t=0;t<n;t++){sg[t]=S(dot(t,v)-P[t][3]*d); if(!sg[t])Z.push_back(t);} emit();
      set<array<ll,3>> rs;
      for(size_t x=0;x<Z.size();x++)for(size_t y=x+1;y<Z.size();y++){auto&X=P[Z[x]];auto&Y=P[Z[y]]; ll q[3]={(ll)X[1]*Y[2]-X[2]*Y[1],(ll)X[2]*Y[0]-X[0]*Y[2],(ll)X[0]*Y[1]-X[1]*Y[0]};
        ll gg=G(G(q[0],q[1]),q[2]); if(!gg)continue; for(auto&t:q)t/=gg; for(int t=0;t<3;t++)if(q[t]){if(q[t]<0)for(auto&u:q)u=-u;break;}
        if(!rs.insert({q[0],q[1],q[2]}).second)continue;
        for(int e=-1;e<=1;e+=2){ ll r1[3]={e*q[0],e*q[1],e*q[2]}; vector<int> Y2; for(int t:Z){sg[t]=S(dot(t,r1)); if(!sg[t])Y2.push_back(t);} emit();
          for(int z:Y2)for(int f=-1;f<=1;f+=2){ auto&N=P[z]; ll s[3]={f*(r1[1]*N[2]-r1[2]*N[1]),f*(r1[2]*N[0]-r1[0]*N[2]),f*(r1[0]*N[1]-r1[1]*N[0])};
            for(int t:Y2)sg[t]=S(dot(t,s)); for(int h=-1;h<=1;h++){sg[z]=h;emit();} } } } }
  return any?C:0; }
int optOf(u32 C){int s=0;for(int k=0;k<(int)opt.size();k++)if(C>>opt[k]&1)s|=1<<k;return s;}
int symS[4096]; Real sym(const Real&r){Real q;int p[5]={0,4,3,2,1};for(int i=0;i<5;i++)q[p[i]]=r[i];return q;}
map<int,Real> arch; 
void wr(ostream&o,int s,const Real&r){o<<s<<" "<<D;for(auto&P:r){o<<" "<<P.size();for(auto&h:P){for(int k=0;k<D;k++)o<<" "<<h.a[k];o<<" "<<h.b;}}o<<"\n";}
bool rd(istream&i,int&s,Real&r,int&d){ if(!(i>>s>>d))return false; for(auto&P:r){int n;i>>n;P.assign(n,H{});for(auto&h:P){h={{0,0,0},0};for(int k=0;k<d;k++)i>>h.a[k];i>>h.b;}} return true;}

typedef vector<array<int,4>> Pool; // x,y,z,masque
int M=14;int M0=3;int FLATD=3; // FLATD=1 : tous les points sur l'axe des x
bool toH(const Pool&P,Real&r){ // false si un V_i est vide
  for(int i=0;i<5;i++){ r[i].clear(); static thread_local vector<array<int,3>> Q; Q.clear(); for(auto&p:P)if(p[3]>>i&1){array<int,3>q={p[0],p[1],p[2]};if(find(Q.begin(),Q.end(),q)==Q.end())Q.push_back(q);}
    int n=Q.size(); if(!n)return false; auto&R_=r[i];
    auto add=[&](ll a,ll b,ll c){ ll g=G(G(a,b),c); if(!g)return; a/=g;b/=g;c/=g; ll mx=-1e18; for(auto&q:Q)mx=max(mx,a*q[0]+b*q[1]+c*q[2]); H h={{(int)a,(int)b,(int)c},(int)mx}; for(auto&k:R_)if(k.a[0]==h.a[0]&&k.a[1]==h.a[1]&&k.a[2]==h.a[2])return; R_.push_back(h);};
    if(D==2){ if(n==1){add(1,0,0);add(-1,0,0);add(0,1,0);add(0,-1,0);continue;}
      bool flat=true; for(int x=2;x<n;x++)if((Q[1][0]-Q[0][0])*(Q[x][1]-Q[0][1])!=(Q[1][1]-Q[0][1])*(Q[x][0]-Q[0][0]))flat=false;
      if(flat){int a=Q[1][0]-Q[0][0],b=Q[1][1]-Q[0][1];add(a,b,0);add(-a,-b,0);add(b,-a,0);add(-b,a,0);continue;}
      for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){int a=Q[y][1]-Q[x][1],b=Q[x][0]-Q[y][0];int c=a*Q[x][0]+b*Q[x][1];bool ok=1;for(auto&q:Q)if(a*q[0]+b*q[1]>c){ok=0;break;}if(ok)add(a,b,0);} }
    else { auto sub=[&](int x,int y){return array<ll,3>{Q[x][0]-Q[y][0],Q[x][1]-Q[y][1],Q[x][2]-Q[y][2]};}; auto cr=[](array<ll,3>a,array<ll,3>b){return array<ll,3>{a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};};
      auto z=[](array<ll,3>a){return !a[0]&&!a[1]&&!a[2];};
      if(n==1){for(int e=-1;e<=1;e+=2){add(e,0,0);add(0,e,0);add(0,0,e);}continue;}
      array<ll,3> d=sub(1,0),N={0,0,0}; for(int x=2;x<n;x++){auto t=cr(d,sub(x,0)); if(!z(t)){N=t;break;}}
      if(z(N)){ array<ll,3> e={0,0,0}; e[d[0]?1:0]=1; auto u=cr(d,e),v=cr(d,u); for(int s=-1;s<=1;s+=2){add(s*d[0],s*d[1],s*d[2]);add(s*u[0],s*u[1],s*u[2]);add(s*v[0],s*v[1],s*v[2]);} continue;}
      bool flat=true; for(int x=2;x<n;x++){auto t=sub(x,0); if(N[0]*t[0]+N[1]*t[1]+N[2]*t[2])flat=false;}
      if(flat){ ll g=G(G(N[0],N[1]),N[2]);for(auto&x:N)x/=g; add(N[0],N[1],N[2]);add(-N[0],-N[1],-N[2]); for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){auto a=cr(sub(y,x),N); bool ok=1; for(int k=0;k<n;k++){auto t=sub(k,x); if(a[0]*t[0]+a[1]*t[1]+a[2]*t[2]>0){ok=0;break;}} if(ok)add(a[0],a[1],a[2]);} continue;}
      for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int w=y+1;w<n;w++){auto a=cr(sub(y,x),sub(w,x)); if(z(a))continue; bool p=0,m=0; for(int k=0;k<n;k++){auto t=sub(k,x); ll s=a[0]*t[0]+a[1]*t[1]+a[2]*t[2]; p|=s>0;m|=s<0;} if(p&&m)continue; int e=p?-1:1; add(e*a[0],e*a[1],e*a[2]);} } }
  return true;}
Pool symP(Pool p){for(auto&q:p){int m=q[3];q[3]=(m&1)|(m>>4&1)<<1|(m>>3&1)<<2|(m>>2&1)<<3|(m>>1&1)<<4;}return p;}
int cl(int x){return max(-M,min(M,x));}
void mut(Pool&P){if(P.empty()){P.push_back({0,0,0,1});return;}double u=U();int n=P.size(),j=R(0,n-1);
  if(u<.45){int s=U()<.7?1:4;for(int k=0;k<D;k++)if(U()<.6)P[j][k]=cl(P[j][k]+R(-s,s));}
  else if(u<.65)P[j][3]^=1<<R(0,4);
  else if(u<.72&&n>4)P.erase(P.begin()+j);
  else if(u<.8&&n<20){auto q=P[j];for(int k=0;k<D;k++)q[k]=cl(q[k]+R(-3,3));if(U()<.5)q[3]&=R(1,31);P.push_back(q);}
  else if(u<.9&&n<20){int i=R(0,n-1);auto q=P[i];int t=R(1,3);int s=R(1,3);bool ok=true;for(int k=0;k<D;k++){int v=t*P[i][k]+s*P[j][k];if(v%(t+s))ok=false;q[k]=v/(t+s);}if(ok){q[3]=U()<.5?(P[i][3]|P[j][3]):(P[i][3]&P[j][3])|1<<R(0,4);P.push_back(q);}}
  else if(u<.93&&n<20&&n>4){ if(D==2){auto&a=P[R(0,n-1)],&b=P[R(0,n-1)],&e=P[R(0,n-1)],&f=P[R(0,n-1)];ll dx=b[0]-a[0],dy=b[1]-a[1],ex=f[0]-e[0],ey=f[1]-e[1],dd=dx*ey-dy*ex;if(dd){ll t=(ll)(e[0]-a[0])*ey-(ll)(e[1]-a[1])*ex;if((t*dx)%dd==0&&(t*dy)%dd==0){ll x=a[0]+t*dx/dd,y=a[1]+t*dy/dd;if(abs(x)<=M&&abs(y)<=M){array<int,4>q={(int)x,(int)y,0,(a[3]&b[3])|(e[3]&f[3])|(U()<.3?1<<R(0,4):0)};P.push_back(q);}}}}}
  else if(u<.95){int i=R(0,n-1);swap(P[i][3],P[j][3]);}
  else P[j][3]=P[R(0,n-1)][3];
  for(size_t i=0;i<P.size();)if(!P[i][3])P.erase(P.begin()+i);else i++;
  if(FLATD<3)for(auto&p:P)for(int k=FLATD;k<3;k++)p[k]=0; }
int fatmask(const Pool&P,const Real&r,const vector<int>&fac){ int F=0; if(D!=2)return 0; int n=P.size();
  for(size_t f=0;f<fac.size();f++){ int a=fac[f]; bool ok=false; static thread_local vector<int> Q; Q.clear(); for(int i=0;i<n;i++)if((P[i][3]&a)==a)Q.push_back(i);
    for(size_t x=0;x<Q.size()&&!ok;x++)for(size_t y=x+1;y<Q.size()&&!ok;y++)for(size_t z=y+1;z<Q.size()&&!ok;z++){ auto&A=P[Q[x]];auto&B=P[Q[y]];auto&E=P[Q[z]];
      if((ll)(B[0]-A[0])*(E[1]-A[1])==(ll)(B[1]-A[1])*(E[0]-A[0]))continue; ll sx=A[0]+B[0]+E[0],sy=A[1]+B[1]+E[1]; bool out=true;
      for(int j=0;j<5&&out;j++)if(!(a>>j&1)){ bool in=true; for(auto&h:r[j])if((ll)h.a[0]*sx+(ll)h.a[1]*sy>3LL*h.b){in=false;break;} if(in)out=false; }
      if(out)ok=true; }
    if(ok)F|=1<<f; }
  return F; }
// usage: gsearch D seed secondes out "base,mots,.." "mots,facultatifs,.." fichier_connus [archives .p ...]
// le mot vide s'écrit "0". Sortie : out (demi-espaces) et out.p (points).
int main(int c,char**v){D=atoi(v[1]);rng.seed(atoi(v[2]));M=getenv("M")?atoi(getenv("M")):14;if(getenv("FLATD"))FLATD=atoi(getenv("FLATD"));double T=atof(v[3]);string out=v[4];
  auto split=[&](string s){vector<int> r;stringstream ss(s);string t;while(getline(ss,t,','))r.push_back(t=="0"?0:W(t.c_str()));return r;};
  vector<int> bw=split(v[5]); opt=split(v[6]); int no=opt.size(); for(int w:bw)base|=1u<<w; delta=base;for(int o:opt)delta|=1u<<o;
  vector<int> fac; for(int w:bw){bool mx=true;for(int x:bw)if(x!=w&&(x&w)==w)mx=false;for(int x:opt)if((x&w)==w)mx=false;if(mx)fac.push_back(w);}
  map<int,vector<Pool>> ar; set<int> known,targets; auto add=[&](int s,const Pool&p){auto&a=ar[s];if(a.size()<6)a.push_back(p);else a[R(0,5)]=p;};
  {ifstream f(v[7]);int s;char ch;while(f>>ch>>s){if(ch=='k')known.insert(s);else targets.insert(s);}} // lignes "k S" (connu) ou "t S" (cible)
  for(int i=8;i<c;i++){ifstream f(v[i]);int s,n;while(f>>s>>n){Pool p(n);for(auto&q:p)f>>q[0]>>q[1]>>q[2]>>q[3];Real h;if(!toH(p,h))continue; if(getenv("FATTEN"))ar[s].push_back(p); else add(s,p);}}
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  ofstream o(out,ios::app),op(out+".p",ios::app); ll it=0;double nxt=60;int nf=0; bool FAT=getenv("FAT")&&D==2; double FATW=getenv("FATW")?atof(getenv("FATW")):0.3; int TGS=getenv("TGS")?atoi(getenv("TGS")):-1; int nfac=fac.size(); set<int> seenSF;
  if(getenv("FATTEN")){ int k=atoi(getenv("FATTEN")); set<pair<int,int>> seen2; int nw=0;
    for(auto&kv:ar)for(auto&p0:kv.second){ Pool q; int dd[4][2]={{1,0},{-1,0},{0,1},{0,-1}}; for(auto&x:p0)for(auto&d:dd)q.push_back({k*x[0]+d[0],k*x[1]+d[1],0,x[3]});
      Real h; if(!toH(q,h))continue; u32 C=code(h); if(!C||(C&~delta)||(C&base)!=base)continue; int s=optOf(C); int Fm=fatmask(q,h,fac); if(!seen2.insert({s,Fm}).second)continue;
      wr(o,s,h); op<<s<<" "<<q.size();for(auto&x:q)op<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3];op<<endl; nw++; }
    cerr<<"FATTEN "<<nw<<"\n"; return 0; }
  auto pen0=[&](u32 C,u32 tc){return C==0?99.:3.0*__builtin_popcount(C&~delta)+2.0*__builtin_popcount(base&~C)+1.0*__builtin_popcount((C^tc)&delta&~base);};
  auto init=[&](){Pool p;int m=min(M,6);for(int f:fac){int k=R(1,2);while(k--)p.push_back({R(-m,m),FLATD>1?R(-m,m):0,D==3&&FLATD>2?R(-m,m):0,f});}return p;};
  while(el()<T){vector<int> un;for(int s:targets)if(!known.count(s))un.push_back(s);if(un.empty())break;int tg=un[R(0,un.size()-1)]; if(TGS>=0)tg=TGS;
    Pool cur; if(ar.empty())cur=init(); else {int best=99;vector<int> cand;for(auto&k:ar){int h=__builtin_popcount(k.first^tg)+R(0,1);if(h<best){best=h;cand.clear();}if(h==best)cand.push_back(k.first);}
      auto&cv=ar[cand[R(0,cand.size()-1)]];cur=cv[R(0,cv.size()-1)];}
    u32 tc=base;for(int k=0;k<no;k++)if(tg>>k&1)tc|=1u<<opt[k];
    Real h;double pc=toH(cur,h)?pen0(code(h),tc):99;int N=D==2?6000:2000;
    for(int st=0;st<N;st++){it++;double temp=1.1*(1-(double)st/N)+.15;Pool q=cur;int m=U()<.6?1:R(2,3);while(m--)mut(q);if(!toH(q,h))continue;u32 C=code(h);if(!C)continue;double p=pen0(C,tc);
      if(!(C&~delta)&&(C&base)==base){int s=optOf(C);bool nw=!known.count(s);
        if(FAT){ int Fm=fatmask(q,h,fac); p+=FATW*(nfac-__builtin_popcount(Fm)); if(Fm&&seenSF.insert(s<<8|Fm).second){ int am=0; for(int k=0;k<no;k++)if(!(s>>k&1))for(size_t f=0;f<fac.size();f++)if((Fm>>f&1)&&(opt[k]&fac[f])==opt[k]){am|=1<<k;break;}
            for(int t=am;;t=(t-1)&am){ if(!known.count(s|t)){nw=true;known.insert(s|t);} if(!t)break; } } }
        if(nw||U()<.01||ar.empty())add(s,q);if(nw){known.insert(s);wr(o,s,h);o.flush();op<<s<<" "<<q.size();for(auto&x:q)op<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3];op<<endl;nf++;}}
      if(p<=pc||U()<exp((pc-p)/temp)){cur=q;pc=p;}if(pc==0)break;}
    if(el()>nxt){nxt+=60;cerr<<(int)el()<<"s it="<<it<<" nouveaux="<<nf<<" connus="<<known.size()<<"\n";}}
  cerr<<"FIN it="<<it<<" nouveaux="<<nf<<" connus="<<known.size()<<"\n";}
