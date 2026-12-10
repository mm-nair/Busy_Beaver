#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <fstream>
#include <iostream>

typedef unsigned __int128 u128;
typedef unsigned long long u64;

struct Seg {
  bool wall;
  std::vector<unsigned char> c;
  u64 k;
};

int W_[6][2], D_[6][2], N_[6][2];
std::vector<Seg> segs;
size_t si;
long off;
int state;
u128 steps = 0;

void parse(const char* s) {
  for (int i = 0; i < 6; i++)
    for (int b = 0; b < 2; b++) {
      const char* t = s + 7 * i + 3 * b;
      if (t[2] == '-') { N_[i][b] = -1; continue; }
      W_[i][b] = t[0] - '0'; D_[i][b] = t[1] == 'R' ? 1 : -1; N_[i][b] = t[2] - 'A';
    }
}

bool chain(std::vector<unsigned char>& w, int dir, std::vector<unsigned char>& out, u64& n) {
  out = w;
  int st = state;
  long P = (long)w.size();
  long pos = dir == 1 ? 0 : P - 1;
  n = 0;
  while (pos >= 0 && pos < P) {
    int b = out[pos];
    if (N_[st][b] < 0) return false;
    out[pos] = W_[st][b];
    pos += D_[st][b];
    st = N_[st][b];
    if (++n > 5000) return false;
  }
  int ed = pos >= P ? 1 : -1;
  return ed == dir && st == state;
}

void merge_e() {
  std::vector<Seg> m;
  size_t newsi = 0;
  long newoff = off;
  for (size_t i = 0; i < segs.size(); i++) {
    Seg& s = segs[i];
    if (s.wall && s.k == 0) continue;
    if (!m.empty() && !m.back().wall && !s.wall) {
      if (i == si) { newoff = off + (long)m.back().c.size(); newsi = m.size() - 1; }
      m.back().c.insert(m.back().c.end(), s.c.begin(), s.c.end());
      continue;
    }
    if (!m.empty() && m.back().wall && s.wall && m.back().c == s.c) {
      m.back().k += s.k;
      continue;
    }
    if (i == si) { newsi = m.size(); newoff = off; }
    m.push_back(std::move(s));
  }
  segs.swap(m);
  si = newsi;
  off = newoff;
}

void move_out(int dir) {
  long j = (long)si + dir;
  while (true) {
    if (j < 0) {
      Seg e; e.wall = false; e.c.push_back(0); e.k = 0;
      segs.insert(segs.begin(), e); si = 0; off = 0; break;
    }
    if (j >= (long)segs.size()) {
      Seg e; e.wall = false; e.c.push_back(0); e.k = 0;
      segs.push_back(e); si = segs.size() - 1; off = 0; break;
    }
    Seg& s = segs[j];
    if (!s.wall) { si = j; off = dir == 1 ? 0 : (long)s.c.size() - 1; break; }
    std::vector<unsigned char> out; u64 n;
    if (chain(s.c, dir, out, n)) {
      s.c = out;
      steps += (u128)n * s.k;
      j += dir;
      continue;
    }
    Seg piece; piece.wall = false; piece.c = s.c; piece.k = 0;
    s.k -= 1;
    if (dir == 1) {
      segs.insert(segs.begin() + j, piece); si = j; off = 0;
    } else {
      segs.insert(segs.begin() + j + 1, piece); si = j + 1; off = (long)piece.c.size() - 1;
    }
    break;
  }
  merge_e();
}

bool step() {
  Seg& s = segs[si];
  int b = s.c[off];
  if (N_[state][b] < 0) return false;
  s.c[off] = W_[state][b];
  int d = D_[state][b];
  state = N_[state][b];
  steps += 1;
  off += d;
  if (off < 0 || off >= (long)s.c.size()) move_out(d);
  return true;
}

void compress(int maxp = 12, int kmin = 8) {
  std::vector<Seg> nw;
  size_t newsi = 0; long newoff = off;
  for (size_t idx = 0; idx < segs.size(); idx++) {
    Seg& s = segs[idx];
    bool ishead = idx == si;
    if (s.wall || (long)s.c.size() < maxp * kmin) {
      if (ishead) { newsi = nw.size(); newoff = off; }
      nw.push_back(std::move(s));
      continue;
    }
    std::vector<unsigned char>& c = s.c;
    long n = (long)c.size(), i = 0, start = 0;
    bool placed = false;
    auto flushE = [&](long a, long b) {
      if (b <= a) return;
      Seg e; e.wall = false; e.k = 0; e.c.assign(c.begin() + a, c.begin() + b);
      if (ishead && !placed && off >= a && off < b) { newsi = nw.size(); newoff = off - a; placed = true; }
      nw.push_back(std::move(e));
    };
    while (i < n) {
      int bp = 0; long bc = 0;
      for (int p = 1; p <= maxp; p++) {
        if (i + (long)p * kmin > n) break;
        long jj = i + p;
        while (jj + p <= n && memcmp(&c[jj], &c[i], p) == 0) jj += p;
        long cnt = (jj - i) / p;
        if (cnt >= kmin && cnt * p > bc * bp) { bp = p; bc = cnt; }
      }
      if (bp && !(ishead && off >= i && off < i + bp * bc)) {
        flushE(start, i);
        Seg w; w.wall = true; w.k = bc; w.c.assign(c.begin() + i, c.begin() + i + bp);
        nw.push_back(std::move(w));
        i += bp * bc; start = i;
      } else i++;
    }
    flushE(start, n);
  }
  segs.swap(nw);
  si = newsi; off = newoff;
  merge_e();
  for (size_t i = 0; i < segs.size(); i++) {
    if (segs[i].wall || i == si) continue;
    std::vector<unsigned char>& c = segs[i].c;
    for (int side = 0; side < 2; side++) {
      long nb = side == 0 ? (long)i - 1 : (long)i + 1;
      if (nb < 0 || nb >= (long)segs.size() || !segs[nb].wall) continue;
      std::vector<unsigned char>& w = segs[nb].c;
      size_t P = w.size();
      if (P == 0 || c.size() % P != 0 || c.empty()) continue;
      bool all = true;
      for (size_t q = 0; q < c.size(); q += P)
        if (memcmp(&c[q], &w[0], P) != 0) { all = false; break; }
      if (!all) continue;
      segs[nb].k += c.size() / P;
      segs[i].wall = true; segs[i].k = 0;
      break;
    }
  }
  merge_e();
}

std::string u128s(u128 v) {
  if (v == 0) return "0";
  std::string r;
  while (v) { r.insert(r.begin(), char('0' + (int)(v % 10))); v /= 10; }
  return r;
}

void summary(FILE* f, size_t maxw) {
  std::string out;
  for (size_t i = 0; i < segs.size(); i++) {
    Seg& s = segs[i];
    std::string t;
    for (auto x : s.c) t.push_back('0' + x);
    if (s.wall) out += "(" + t + ")^" + std::to_string(s.k) + " ";
    else {
      if (t.size() > 40) t = t.substr(0, 18) + ".." + t.substr(t.size() - 18);
      out += (i == si ? "*" : "") + t + " ";
    }
  }
  if (out.size() > maxw) out = out.substr(0, maxw);
  fprintf(f, "%s\n", out.c_str());
}

int main(int argc, char** argv) {
  parse(argv[1]);
  std::ifstream in(argv[2]);
  long head; int st; in >> head >> st;
  std::string rest; std::getline(in, rest);
  std::string cells; std::getline(in, cells);
  u64 maxsteps_hi = strtoull(argv[3], 0, 10);
  u128 maxsteps = (u128)maxsteps_hi * (u128)1000000000ULL;
  u64 rep = strtoull(argv[4], 0, 10);
  Seg e; e.wall = false; e.k = 0;
  for (char ch : cells) e.c.push_back(ch - '0');
  segs.push_back(e); si = 0; off = head; state = st;
  compress();
  u64 it = 0;
  const char* evdir = getenv("FUEL_EVENT_DIR");
  u64 lastfuel = 0;
  int nev = 0;
  while (steps < maxsteps) {
    if (evdir && it % 100000 == 0) {
      u64 best = 0;
      for (auto& s : segs) if (s.wall && s.c.size() == 6) {
        int ones = 0; for (auto x : s.c) ones += x;
        if (ones == 5 && s.k > best) best = s.k;
      }
      if (best && best != lastfuel) {
        if (lastfuel && best < lastfuel) {
          std::string t; long h = 0;
          for (size_t i = 0; i < segs.size(); i++) {
            if (i == si) h = (long)t.size() + off;
            Seg& s = segs[i];
            if (s.wall) for (u64 r = 0; r < s.k; r++) for (auto x : s.c) t.push_back('0' + x);
            else for (auto x : s.c) t.push_back('0' + x);
          }
          char fn[4096];
          snprintf(fn, sizeof fn, "%s/ev%03d_fuel%llu.snap", evdir, nev++, (unsigned long long)best);
          FILE* g = fopen(fn, "w");
          fprintf(g, "%ld %d %s\n%s\n", h, state, u128s(steps).c_str(), t.c_str());
          fclose(g);
          printf("EVENT %d fuel %llu at steps %s\n", nev - 1, (unsigned long long)best, u128s(steps).c_str());
          fflush(stdout);
        }
        lastfuel = best;
      }
    }
    if (!step()) {
      printf("HALT after %s steps from snapshot, state %c\n", u128s(steps).c_str(), 'A' + state);
      summary(stdout, 2000);
      return 0;
    }
    it++;
    if (it % 100000 == 0) compress();
    if (rep && it % rep == 0) { printf("%s ", u128s(steps).c_str()); summary(stdout, 600); fflush(stdout); }
  }
  printf("no halt within %s steps\n", u128s(steps).c_str());
  summary(stdout, 2000);
  if (argc > 5) {
    std::string t; long h = 0;
    for (size_t i = 0; i < segs.size(); i++) {
      if (i == si) h = (long)t.size() + off;
      Seg& s = segs[i];
      if (s.wall) for (u64 r = 0; r < s.k; r++) for (auto x : s.c) t.push_back('0' + x);
      else for (auto x : s.c) t.push_back('0' + x);
    }
    FILE* g = fopen(argv[5], "w");
    fprintf(g, "%ld %d %s\n%s\n", h, state, u128s(steps).c_str(), t.c_str());
    fclose(g);
  }
}
