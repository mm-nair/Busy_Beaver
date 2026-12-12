#define main main_orig
#include "clsbfs2.c"
#undef main
int main(){ S s; s.n=1; s.m[0]=5; s.j[0]=5; for(int r=0;r<5;r++){ S o; int e=y2(&s,r,&o); printf("r%d e=%d n=%d:",r,e,o.n); for(int i=0;i<o.n;i++) printf(" (%d,%d)",o.m[i],o.j[i]); int n=build(&s,r); printf("  word:"); for(int i=0;i<n;i++)printf("%d",word[i]); printf("\n"); } }
