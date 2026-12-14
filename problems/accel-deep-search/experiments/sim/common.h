#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
typedef struct { u64 *v; size_t n, cap; } stk;
static void push(stk *s, u64 x){ if(s->n==s->cap){ s->cap=s->cap?s->cap*2:1024; s->v=realloc(s->v,s->cap*8);} s->v[s->n++]=x; }
static u64 maxv=0; static size_t maxL=0,maxR=0;
#define CHK(x) do{ u64 _x=(x); if(_x>maxv)maxv=_x; if(_x > (1ULL<<62)) { fprintf(stderr,"overflow at step %llu\n",n); exit(2);} }while(0)
