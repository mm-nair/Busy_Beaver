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

#define HBITS 24
#define HSIZE (1u << HBITS)
static uint64_t *hkey, *hval; static uint32_t *hsteps; static unsigned char *hused;

static void parse(const char *s) {
  for (int i = 0; i < 6; i++) for (int b = 0; b < 2; b++) {
    const char *t = s + 7 * i + 3 * b;
    if (t[2] == '-') { Nt[i][b] = -1; continue; }
    Wt[i][b] = t[0] - '0'; Dt[i][b] = t[1] == 'R' ? 1 : -1; Nt[i][b] = t[2] - 'A';
  }
}

static int chain(int s, int dir, unsigned char *out) {
  unsigned char c[6]; memcpy(c, word, 6);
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

static void absorb(void) {
  while (rlen > 6 && memcmp(R, word, 6) == 0 && !(zone == 1 && pos < 6)) {
    memmove(R, R + 6, rlen - 6); rlen -= 6;
    if (zone == 1) pos -= 6;
    kdelta++;
  }
}

static void lpush_front(void) {
  if (lstart == 0) {
    long ncap = lcap * 2; unsigned char *n = calloc(ncap, 1);
    memcpy(n + (ncap - lcap) + lstart, L + lstart, lend - lstart);
    lstart += ncap - lcap; lend += ncap - lcap; free(L); L = n; lcap = ncap;
  }
  L[--lstart] = 0;
}

static uint64_t suffix_key(void) {
  uint64_t k = 0;
  for (int i = 0; i < 64; i++) k = (k << 1) | L[lend - 64 + i];
  return k;
}

static void set_suffix(uint64_t v) {
  for (int i = 63; i >= 0; i--) { L[lend - 64 + i] = v & 1; v >>= 1; }
}

static int step_once(void) {
  if (zone == 0) {
    if (pos < 0) { lpush_front(); pos = 0; }
    long p = lstart + pos;
    int b = L[p];
    if (Nt[st][b] < 0) return 1;
    L[p] = Wt[st][b]; pos += Dt[st][b]; st = Nt[st][b]; steps++;
    long depth = (lend - lstart) - pos;
    if (depth > mindepth) mindepth = depth;
    if (lstart + pos >= lend) {
      unsigned char o[6];
      if (!chain(st, 1, o)) return 2;
      memcpy(word, o, 6); zone = 1; pos = 0; if (rlen == 0) R[rlen++] = 0;
    }
  } else {
    if (pos >= rlen) R[rlen++] = 0;
    int b = R[pos];
    if (Nt[st][b] < 0) return 3;
    R[pos] = Wt[st][b]; pos += Dt[st][b]; st = Nt[st][b]; steps++;
    if (pos >= rlen) { R[rlen++] = 0; extends++; if (extends % 2 == 0) absorb(); if (rlen > 4000) return 4; }
    if (pos < 0) {
      unsigned char o[6];
      if (!chain(st, -1, o)) return 5;
      memcpy(word, o, 6); zone = 0; pos = lend - lstart - 1;
      long depth = 1; if (depth > mindepth) mindepth = depth;
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  parse(argv[1]);
  const char *left = argv[2];
  unsigned long long report = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
  lcap = 1 << 20; L = calloc(lcap, 1); lstart = lcap / 2; lend = lstart;
  for (const char *c = left; *c; c++) L[lend++] = *c - '0';
  const char *w0 = "010111"; for (int i = 0; i < 6; i++) word[i] = w0[i] - '0';
  rlen = 1; R[0] = 0; zone = 1; pos = 0; st = 1;
  hkey = calloc(HSIZE, 8); hval = calloc(HSIZE, 8); hsteps = calloc(HSIZE, 4); hused = calloc(HSIZE, 1);
  unsigned long long hits = 0, misses = 0, ticks = 0, nextrep = report;
  for (;;) {
    if (!(zone == 1 && pos == 0 && rlen == 1 && R[0] == 0 && st == 1 && extends % 12 == 0 && memcmp(word, "\0\1\0\1\1\1", 6) == 0 && lend - lstart > 70)) {
      fprintf(stderr, "not at tick boundary\n"); return 1;
    }
    uint64_t key = suffix_key();
    uint32_t h = (uint32_t)((key * 0x9E3779B97F4A7C15ull) >> (64 - HBITS));
    if (hused[h] && hkey[h] == key) {
      set_suffix(hval[h]); steps += hsteps[h]; extends += 12; kdelta += 2; hits++;
    } else {
      unsigned long long s0 = steps, e0 = extends; long long k0 = kdelta;
      mindepth = 0;
      int r = 0;
      while (!(extends == e0 + 12 && zone == 1 && pos == rlen - 1)) {
        r = step_once();
        if (r) break;
      }
      if (r == 1 || r == 3) { printf("HALT ticks %llu steps %llu\n", ticks, steps); break; }
      if (r) { printf("STOP code %d ticks %llu steps %llu\n", r, ticks, steps); break; }
      if (!(rlen == 2 && R[0] == 0 && R[1] == 0)) {
      }
      rlen = 1; R[0] = 0; pos = 0;
      misses++;
      if (mindepth < 60 && kdelta == k0 + 2) {
        hused[h] = 1; hkey[h] = key; hval[h] = suffix_key(); hsteps[h] = (uint32_t)(steps - s0);
      }
    }
    ticks++;
    if (report && ticks >= nextrep) {
      fprintf(stderr, "ticks %llu steps %llu hits %llu misses %llu\n", ticks, steps, hits, misses);
      nextrep += report;
    }
  }
  long i = lstart; while (i < lend && L[i] == 0) i++;
  printf("left ");
  for (; i < lend; i++) putchar('0' + L[i]);
  printf("\nhits %llu misses %llu\n", hits, misses);
  return 0;
}
