#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int Wt[6][2], Dt[6][2], Nt[6][2];
static unsigned char *L; static long lcap, lstart, lend;
static unsigned char R[4096]; static long rlen;
static unsigned char word[6];
static long long kdelta;
static int zone, st; static long pos;
static unsigned long long steps, extends;
static long mindepth;

#define WIN 64
#define LEVELS 40
#define HBITS 22
#define HSIZE (1u << HBITS)
typedef struct { uint64_t key, val; unsigned long long steps; unsigned char state; } Ent;
static Ent *tab[LEVELS];

static void parse(const char *s) {
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
    const char *t = s + 7 * i + 3 * b;
    if (t[2] == '-') { Nt[i][b] = -1; continue; }
    Wt[i][b] = t[0] - '0'; Dt[i][b] = t[1] == 'R' ? 1 : -1; Nt[i][b] = t[2] - 'A';
  }
}

static int chain(unsigned char *w, int s, int dir, unsigned char *out) {
  unsigned char c[6]; memcpy(c, w, 6);
  int p = dir == 1 ? 0 : 5, q = s, n = 0;
  while (p >= 0 && p < 6) {
    int b = c[p];
    if (Nt[q][b] < 0) return 0;
    c[p] = Wt[q][b]; p += Dt[q][b]; q = Nt[q][b];
    if (++n > 500) return 0;
  }
  if ((p >= 6 ? 1 : -1) != dir || q != s) return 0;
  memcpy(out, c, 6); return 1;
}

typedef struct {
  unsigned char *L; long llen; long lbase;
  unsigned char R[256]; long rlen;
  unsigned char word[6]; long long kd;
  int zone, st; long pos; unsigned long long steps, extends; long deep;
} Sim;

static void sim_absorb(Sim *s) {
  while (s->rlen > 6 && memcmp(s->R, s->word, 6) == 0 && !(s->zone == 1 && s->pos < 6)) {
    memmove(s->R, s->R + 6, s->rlen - 6); s->rlen -= 6;
    if (s->zone == 1) s->pos -= 6;
    s->kd++;
  }
}

static int sim_step(Sim *s) {
  if (s->zone == 0) {
    if (s->pos < 0) return 9;
    int b = s->L[s->pos];
    if (Nt[s->st][b] < 0) return 1;
    s->L[s->pos] = Wt[s->st][b]; s->pos += Dt[s->st][b]; s->st = Nt[s->st][b]; s->steps++;
    long depth = s->llen - s->pos; if (depth > s->deep) s->deep = depth;
    if (s->pos >= s->llen) {
      unsigned char o[6];
      if (!chain(s->word, s->st, 1, o)) return 2;
      memcpy(s->word, o, 6); s->zone = 1; s->pos = 0; if (s->rlen == 0) s->R[s->rlen++] = 0;
    }
  } else {
    if (s->pos >= s->rlen) s->R[s->rlen++] = 0;
    int b = s->R[s->pos];
    if (Nt[s->st][b] < 0) return 3;
    s->R[s->pos] = Wt[s->st][b]; s->pos += Dt[s->st][b]; s->st = Nt[s->st][b]; s->steps++;
    if (s->pos >= s->rlen) { s->R[s->rlen++] = 0; s->extends++; if (s->extends % 2 == 0) sim_absorb(s); if (s->rlen > 200) return 4; }
    if (s->pos < 0) {
      unsigned char o[6];
      if (!chain(s->word, s->st, -1, o)) return 5;
      memcpy(s->word, o, 6); s->zone = 0; s->pos = s->llen - 1;
    }
  }
  return 0;
}

static int tick_on(unsigned char *cells, long n, unsigned long long *stp, long *deep, long long *kd) {
  Sim s; memset(&s, 0, sizeof s);
  s.L = cells; s.llen = n; s.rlen = 1; s.R[0] = 0; s.zone = 1; s.pos = 0; s.st = 1;
  const char *w0 = "\0\1\0\1\1\1"; memcpy(s.word, w0, 6);
  for (;;) {
    int r = sim_step(&s);
    if (r) return r;
    if (s.extends == 12 && s.zone == 1 && s.pos == s.rlen - 1) break;
  }
  if (memcmp(s.word, w0, 6) != 0 || s.st != 1) return 7;
  *stp = s.steps; *deep = s.deep; *kd = s.kd;
  return 0;
}

static void unpack(uint64_t k, unsigned char *c) { for (int i = WIN - 1; i >= 0; i--) { c[i] = k & 1; k >>= 1; } }
static uint64_t pack(unsigned char *c) { uint64_t k = 0; for (int i = 0; i < WIN; i++) k = (k << 1) | c[i]; return k; }

static Ent *lookup(int j, uint64_t key) {
  uint64_t h = (key * 0x9E3779B97F4A7C15ull + (uint64_t)j * 0xD1B54A32D192ED03ull) >> (64 - HBITS);
  for (int probe = 0; probe < 8; probe++) {
    Ent *e = &tab[j][(h + probe) & (HSIZE - 1)];
    if (e->state == 0) return e;
    if (e->key == key) return e;
  }
  return &tab[j][h & (HSIZE - 1)];
}

static int getF(int j, uint64_t key, uint64_t *val, unsigned long long *stp) {
  Ent *e = lookup(j, key);
  if (e->state && e->key == key) {
    if (e->state == 2) return 0;
    *val = e->val; *stp = e->steps; return 1;
  }
  uint64_t v; unsigned long long s;
  int ok;
  if (j == 0) {
    unsigned char c[WIN]; unpack(key, c);
    long deep; long long kd;
    int r = tick_on(c, WIN, &s, &deep, &kd);
    ok = (r == 0 && deep < WIN - 4 && kd == 2);
    if (ok) v = pack(c);
  } else {
    uint64_t v1, v2; unsigned long long s1, s2;
    ok = getF(j - 1, key, &v1, &s1) && getF(j - 1, v1, &v2, &s2);
    if (ok) { v = v2; s = s1 + s2; }
  }
  e = lookup(j, key);
  e->key = key; e->state = ok ? 1 : 2;
  if (ok) { e->val = v; e->steps = s; *val = v; *stp = s; }
  return ok;
}

static void lpush_front(void) {
  if (lstart == 0) {
    long ncap = lcap * 2; unsigned char *n = calloc(ncap, 1);
    memcpy(n + (ncap - lcap) + lstart, L + lstart, lend - lstart);
    lstart += ncap - lcap; lend += ncap - lcap; free(L); L = n; lcap = ncap;
  }
  L[--lstart] = 0;
}

int main(int argc, char **argv) {
  parse(argv[1]);
  const char *left = argv[2];
  unsigned long long report = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
  int maxlev = argc > 4 ? atoi(argv[4]) : 30;
  lcap = 1 << 20; L = calloc(lcap, 1); lstart = lcap / 2; lend = lstart;
  for (int i = 0; i < 200; i++) L[lend++] = 0;
  for (const char *c = left; *c; c++) L[lend++] = *c - '0';
  for (int j = 0; j < LEVELS; j++) tab[j] = calloc(HSIZE, sizeof(Ent));
  unsigned long long ticks = 0, nextrep = report, full = 0;
  for (;;) {
    uint64_t key = pack(L + lend - WIN);
    int applied = 0;
    for (int j = maxlev; j >= 0; j--) {
      uint64_t v; unsigned long long s;
      if (getF(j, key, &v, &s)) {
        unpack(v, L + lend - WIN); steps += s; ticks += 1ull << j; applied = 1; break;
      }
    }
    if (!applied) {
      long n = lend - lstart;
      unsigned long long s; long deep; long long kd;
      unsigned char *copy = malloc(n); memcpy(copy, L + lstart, n);
      int r = tick_on(L + lstart, n, &s, &deep, &kd);
      if (r == 9) {
        memcpy(L + lstart, copy, n);
        for (int i = 0; i < 4096; i++) lpush_front();
        free(copy);
        continue;
      }
      free(copy);
      if (r == 1 || r == 3) { printf("HALT ticks %llu steps %llu\n", ticks, steps + s); break; }
      if (r) { printf("STOP code %d ticks %llu steps %llu\n", r, ticks, steps); break; }
      if (kd != 2) { printf("odd wall gain %lld at ticks %llu\n", kd, ticks); }
      steps += s; ticks++; full++;
      if (getenv("BLOCKLOG")) {
        static long lastblk = -1;
        long best = 0, cur = 0; long i = lstart;
        static const unsigned char w[12] = {1,0,1,1,1,1,1,1,1,1,1,0};
        while (i + 12 <= lend) {
          if (memcmp(L + i, w, 12) == 0) { cur++; if (cur > best) best = cur; i += 12; }
          else { cur = 0; i++; }
        }
        if (best != lastblk) {
          printf("BLK ticks %llu block %ld ", ticks, best);
          long q = lstart; while (q < lend && L[q] == 0) q++;
          for (; q < lend; q++) putchar('0' + L[q]);
          printf("\n"); lastblk = best; fflush(stdout);
        }
      }
      if (lstart > 0 && L[lstart] == 1) for (int i = 0; i < 64; i++) lpush_front();
    }
    if (report && ticks >= nextrep) {
      fprintf(stderr, "ticks %llu steps %llu full %llu\n", ticks, steps, full);
      while (nextrep <= ticks) nextrep += report;
    }
  }
  long i = lstart; while (i < lend && L[i] == 0) i++;
  printf("left ");
  for (; i < lend; i++) putchar('0' + L[i]);
  printf("\nfull ticks %llu\n", full);
  return 0;
}
