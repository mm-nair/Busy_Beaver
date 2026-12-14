#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int Wt[6][2], Dt[6][2], Nt[6][2];
static unsigned char *L; static long lcap, lstart, lend;
static unsigned char R[4096]; static long rlen;
static unsigned char word[6];
static long long kdelta, peels;
static int zone, st; static long pos;
static unsigned long long steps, extends;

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

static void lpush_back(unsigned char *w, int n) {
  if (lend + n >= lcap) {
    long ncap = lcap * 2; unsigned char *nn = calloc(ncap, 1);
    memcpy(nn + lstart, L + lstart, lend - lstart); free(L); L = nn; lcap = ncap;
  }
  memcpy(L + lend, w, n); lend += n;
}

int main(int argc, char **argv) {
  parse(argv[1]);
  const char *left = argv[2];
  unsigned long long maxticks = strtoull(argv[3], 0, 10);
  int stop_on_peel = atoi(argv[4]);
  long long K = argc > 5 ? atoll(argv[5]) : -1;
  unsigned long long plain_steps = argc > 6 ? strtoull(argv[6], 0, 10) : 0;
  lcap = 1 << 20; L = calloc(lcap, 1); lstart = lcap / 2; lend = lstart;
  for (const char *c = left; *c; c++) L[lend++] = *c - '0';
  const char *w0 = "010111"; for (int i = 0; i < 6; i++) word[i] = w0[i] - '0';
  rlen = 1; R[0] = 0; zone = 1; pos = 0; st = 1;
  unsigned long long lastrec = 0;
  const char *blockword = getenv("TRACE_WORD");
  long lastcount = -1;
  for (;;) {
    if (zone == 0) {
      long p = lstart + pos;
      if (pos < 0) { lpush_front(); pos = 0; p = lstart; }
      int b = L[p];
      if (Nt[st][b] < 0) { printf("HALT ticks %llu steps %llu\n", extends / 12, steps); break; }
      L[p] = Wt[st][b]; pos += Dt[st][b]; st = Nt[st][b]; steps++;
      if (lstart + pos >= lend) {
        unsigned char o[6];
        if (!chain(st, 1, o)) {
          lpush_back(word, 6); kdelta--; peels++;
          if (stop_on_peel) { printf("PEEL ticks %llu steps %llu\n", extends / 12, steps); break; }
          if (K >= 0 && K + kdelta == 0) {
            printf("WALL GONE ticks %llu steps %llu\n", extends / 12, steps);
            lpush_back(R, rlen);
            unsigned long long s0 = steps;
            while (steps - s0 < plain_steps) {
              long p = lstart + pos;
              if (pos < 0) { lpush_front(); pos = 0; p = lstart; }
              if (lstart + pos >= lend) { unsigned char z0 = 0; lpush_back(&z0, 1); p = lstart + pos; }
              int bb = L[p];
              if (Nt[st][bb] < 0) { printf("HALT plain steps %llu\n", steps); break; }
              L[p] = Wt[st][bb]; pos += Dt[st][bb]; st = Nt[st][bb]; steps++;
            }
            long i2 = lstart; while (i2 < lend && L[i2] == 0) i2++;
            printf("plain ");
            for (; i2 < lend; i2++) putchar('0' + L[i2]);
            printf("\nstate %c pos %ld\n", 'A' + st, pos - (i2 - lstart));
            return 0;
          }
          continue;
        }
        memcpy(word, o, 6); zone = 1; pos = 0; if (rlen == 0) R[rlen++] = 0;
      }
    } else {
      if (pos >= rlen) R[rlen++] = 0;
      int b = R[pos];
      if (Nt[st][b] < 0) { printf("HALT-right ticks %llu steps %llu\n", extends / 12, steps); break; }
      R[pos] = Wt[st][b]; pos += Dt[st][b]; st = Nt[st][b]; steps++;
      if (pos >= rlen) { R[rlen++] = 0; extends++; if (extends % 2 == 0) absorb(); if (rlen > 4000) { printf("right overflow\n"); break; } }
      if (pos < 0) {
        unsigned char o[6];
        if (!chain(st, -1, o)) {
          memmove(R + 6, R, rlen); memcpy(R, word, 6); rlen += 6; pos += 6; kdelta--; peels++;
          if (stop_on_peel) { printf("PEEL-L ticks %llu steps %llu\n", extends / 12, steps); break; }
          continue;
        }
        memcpy(word, o, 6); zone = 0; pos = lend - lstart - 1;
      }
      if (extends / 12 >= maxticks) { printf("LIMIT ticks %llu\n", extends / 12); break; }
      if (blockword && pos == rlen - 1 && extends % 12 == 0 && st == 1) {
        int wl = strlen(blockword); long cnt = 0;
        for (long i = lstart; i + wl <= lend; i++) {
          int ok = 1; for (int j = 0; j < wl; j++) if (L[i + j] != blockword[j] - '0') { ok = 0; break; }
          if (ok) { cnt++; i += wl - 1; }
        }
        if (cnt != lastcount) {
          lastcount = cnt;
          long i = lstart; while (i < lend && L[i] == 0) i++;
          printf("T %llu count %ld ", extends / 12, cnt);
          for (; i < lend; i++) putchar('0' + L[i]);
          printf("\n");
        }
      }
    }
  }
  long i = lstart; while (i < lend && L[i] == 0) i++;
  printf("left ");
  for (; i < lend; i++) putchar('0' + L[i]);
  printf("\nwall ");
  for (int j = 0; j < 6; j++) putchar('0' + word[j]);
  printf(" k%+lld peels %lld\nright ", kdelta, peels);
  for (long j = 0; j < rlen; j++) putchar('0' + R[j]);
  printf("\n");
  return 0;
}
