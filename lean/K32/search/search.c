/* K32 witness search: randomized local search for PolyRMFE k d encoders (k <= 64, 2d-1 <= 127).
   Encoder masks m_0..m_{k-1} < 2^d (bit s = coefficient of X^s). A decoder exists iff the k squares
   m_i^2 (carry-less) are linearly independent modulo the span of the cross products m_i*m_j, i<j.
   Score = number of squares independent modulo that span (k = witness found).
   Usage: search k d seed seconds   -> log lines on stdout, "WITNESS m0 m1 ..." (hex) on success. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
typedef unsigned __int128 u128;
static uint64_t rs;
static uint64_t rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static u128 clmul(uint64_t a, uint64_t b){ u128 r=0; while(a){ int i=__builtin_ctzll(a); r ^= ((u128)b) << i; a &= a-1; } return r; }
static int hb(u128 v){ uint64_t hi=(uint64_t)(v>>64); return hi ? 127-__builtin_clzll(hi) : (v ? 63-__builtin_clzll((uint64_t)v) : -1); }
static int K, D;
static u128 basis[128];
static int insert(u128 v){ for(;;){ int h=hb(v); if(h<0) return 0; if(!basis[h]){ basis[h]=v; return 1; } v^=basis[h]; } }
/* returns score*256 - rank(cross) */
static int evaluate(const uint64_t *m){
  for(int i=0;i<128;i++) basis[i]=0;
  int rc=0;
  for(int i=0;i<K;i++) for(int j=i+1;j<K;j++) rc += insert(clmul(m[i],m[j]));
  int sc=0;
  for(int i=0;i<K;i++) sc += insert(clmul(m[i],m[i]));
  return sc*256 - rc;
}
int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"usage: search k d seed seconds\n"); return 2; }
  K=atoi(argv[1]); D=atoi(argv[2]); uint64_t seed=strtoull(argv[3],0,10); double secs=atof(argv[4]);
  rs = seed*0x9E3779B97F4A7C15ULL + 1; for(int i=0;i<10;i++) rnd();
  uint64_t mask = (D==64)?~0ULL:((1ULL<<D)-1);
  uint64_t m[64], best[64]; int bestv=-1000000;
  time_t t0=time(0); long it=0, restarts=0;
  printf("start k=%d d=%d seed=%llu seconds=%.0f\n",K,D,(unsigned long long)seed,secs); fflush(stdout);
  while(difftime(time(0),t0) < secs){
    for(int i=0;i<K;i++) m[i]=rnd()&mask;
    int cur=evaluate(m), stall=0; restarts++;
    double T=2.0;
    while(stall < 200000 && difftime(time(0),t0) < secs){
      int i=rnd()%K; uint64_t old=m[i];
      int nb = 1 + (rnd()%3==0);
      for(int b=0;b<nb;b++) m[i] ^= 1ULL<<(rnd()%D);
      if(m[i]==0){ m[i]=old; continue; }
      int v=evaluate(m); it++;
      if(v>=cur || exp((v-cur)/T) > (rnd()%1000000)/1e6){ if(v>cur) stall=0; else stall++; cur=v; }
      else { m[i]=old; stall++; }
      T *= 0.99999; if(T<0.05) T=0.05;
      if(cur>bestv){ bestv=cur; for(int q=0;q<K;q++) best[q]=m[q];
        printf("t=%.0fs it=%ld restart=%ld best_score=%d cross_rank=%d\n",difftime(time(0),t0),it,restarts,(bestv+255)/256,((bestv+255)/256)*256-bestv); fflush(stdout); }
      if(cur/256 >= K || (cur+255)/256 >= K) break;
    }
    if((bestv+255)/256 >= K) break;
  }
  int sc=(bestv+255)/256;
  printf("end iterations=%ld restarts=%ld best_score=%d of %d\n",it,restarts,sc,K);
  printf("%s",sc>=K?"WITNESS":"BEST"); for(int q=0;q<K;q++) printf(" %llx",(unsigned long long)best[q]); printf("\n");
  return sc>=K?0:1;
}
