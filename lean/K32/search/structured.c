/* K32 round-2 structured search: EXTEND a k0/d0 encoder by one channel (k0+1, d0+1) or SHORTEN a
   k/d0 encoder to width d0-1, using exact GF(2) decoder solvability as the score.
   Score (fixed indexing): insert ALL cross products m_i*m_j (i<j) into a basis first, then count the
   squares m_i^2 independent modulo that span. A decoder exists iff count == k (exact, not heuristic).
   (The old C++ scorer criticised in the brief treated the first k triangular products as diagonals;
   here diagonals are only i==j.)
   Usage: structured extend|shorten d0 seed seconds maskhex...   -> prints WITNESS/BEST hex masks. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
typedef unsigned __int128 u128;
static uint64_t rs;
static uint64_t rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static u128 clmul(uint64_t a,uint64_t b){ u128 r=0; while(a){ int i=__builtin_ctzll(a); r^=((u128)b)<<i; a&=a-1;} return r; }
static int hb(u128 v){ uint64_t hi=(uint64_t)(v>>64); return hi?127-__builtin_clzll(hi):(v?63-__builtin_clzll((uint64_t)v):-1); }
static u128 B[128];
static int ins(u128 v){ for(;;){ int h=hb(v); if(h<0) return 0; if(!B[h]){B[h]=v;return 1;} v^=B[h]; } }
static int K,D;
static int score(const uint64_t*m){ memset(B,0,sizeof B); int rc=0,sc=0;
  for(int i=0;i<K;i++) for(int j=i+1;j<K;j++) rc+=ins(clmul(m[i],m[j]));
  for(int i=0;i<K;i++) sc+=ins(clmul(m[i],m[i]));
  return sc*256-rc; }
int main(int c,char**v){
  if(c<6){fprintf(stderr,"usage: structured extend|shorten d0 seed seconds maskhex...\n");return 2;}
  int ext=!strcmp(v[1],"extend"); int d0=atoi(v[2]); uint64_t seed=strtoull(v[3],0,10); double secs=atof(v[4]);
  int k0=c-5; uint64_t m0[64],m[64],best[64];
  for(int i=0;i<k0;i++) m0[i]=strtoull(v[5+i],0,16);
  K=ext?k0+1:k0; D=ext?d0+1:d0-1; uint64_t mask=(1ULL<<D)-1;
  rs=seed*0x9E3779B97F4A7C15ULL+1; for(int i=0;i<10;i++) rnd();
  printf("mode=%s k0=%d d0=%d -> k=%d d=%d seed=%llu seconds=%.0f\n",v[1],k0,d0,K,D,(unsigned long long)seed,secs);
  int bestv=-1<<30; time_t t0=time(0); long it=0,starts=0;
  while(difftime(time(0),t0)<secs){
    starts++;
    /* structured start: extension keeps old channels (optionally all multiplied by X, which keeps
       their products' rank) and adds one new channel; shortening applies a random choice per start of
       drop-top-bit, divide-by-X-when-possible, or reduce modulo X^D + (random low tail). */
    int var=rnd()%3;
    for(int i=0;i<k0;i++){
      uint64_t x=m0[i];
      if(ext){ m[i]= (var==1)? (x<<1) : x; }
      else if(var==0) m[i]=x&mask;
      else if(var==1) m[i]=(x&1)? (x&mask) : (x>>1);
      else { uint64_t t=rnd()&mask; /* reduce x mod (X^D + t) */
        for(int b=63;b>=D;b--) if((x>>b)&1) x^=(1ULL<<b)^(t<<(b-D)); m[i]=x&mask; }
    }
    if(ext) m[k0]=rnd()&mask;
    int cur=score(m),stall=0; double T=1.0;
    while(stall<50000 && difftime(time(0),t0)<secs){
      /* moves confined: extension mostly edits the new channel, shortening edits any channel */
      int i = ext ? ((rnd()%4)? k0 : (int)(rnd()%K)) : (int)(rnd()%K);
      uint64_t old=m[i]; m[i]^=1ULL<<(rnd()%D); if(rnd()%3==0) m[i]^=1ULL<<(rnd()%D);
      if(!m[i]){m[i]=old;continue;}
      int s=score(m); it++;
      if(s>=cur || exp((s-cur)/T)>(rnd()%1000000)/1e6){ stall = s>cur?0:stall+1; cur=s; } else { m[i]=old; stall++; }
      T*=0.9999; if(T<0.05)T=0.05;
      if(cur>bestv){bestv=cur; memcpy(best,m,sizeof(uint64_t)*K);}
      if((cur+255)/256>=K) break;
    }
    if((bestv+255)/256>=K) break;
  }
  int sc=(bestv+255)/256;
  printf("end iterations=%ld starts=%ld best_independent_squares=%d of %d\n",it,starts,sc,K);
  printf("%s",sc>=K?"WITNESS":"BEST"); for(int q=0;q<K;q++) printf(" %llx",(unsigned long long)best[q]); printf("\n");
  return sc>=K?0:1; }
