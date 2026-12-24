// r4_lift.cpp — étape 20 : les motifs relevés au-delà de R3, pour la condition à quatre points
//     a < b < c < e  ⇒  max(ab,ce) ≤ max(ac,be) ≤ max(ae,bc)      (R4, sec:r4 du draft).
//
// À ordre fixé, R4 s'écrit x ≤ max(y,z) sur des paires : les solutions sont stables par max,
// donc la plus GRANDE complétion s'obtient en partant de +∞ sur les trous et en abaissant
// jusqu'au point fixe ; l'ordre est complétable ssi aucune paire connue ne doit baisser.
// C'est exact et polynomial, mais une contradiction peut traverser plusieurs trous : le
// certificat ne tient plus forcément sur quatre éléments (partie 1).
//
//   g++ -O2 -std=c++17 experiments/cpp/r4_lift.cpp -o build/r4_lift
//   ./build/r4_lift > experiments/cpp/r4_lift.out      (parties séparées : 0, 1, 2, 3)

#include "fiedler_order.h"
#include "lifted_patterns.h"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <random>
#include <set>
#include <vector>

using Matrix = std::vector<std::vector<int>>;
using Order = std::vector<int>;
constexpr int MISS = -1, INF = 1 << 28;

// --- R4 à ordre fixé -----------------------------------------------------------------------

//! Plus grande complétion R4 le long de s ; false si une paire connue devrait baisser.
bool greatest(const Order& s, Matrix& H, const Matrix* fixed) {
	int n = s.size();
	for (bool moved = true; moved;) {
		moved = false;
		auto lower = [&](int a, int b, int m) {
			if (H[a][b] <= m) return true;
			if (fixed && (*fixed)[a][b] != MISS) return false;
			H[a][b] = H[b][a] = m;
			return moved = true;
		};
		for (int i = 0; i < n; ++i)
			for (int j = i + 1; j < n; ++j)
				for (int k = j + 1; k < n; ++k)
					for (int l = k + 1; l < n; ++l) {
						int a = s[i], b = s[j], c = s[k], e = s[l];
						int in = std::max(H[a][e], H[b][c]);
						if (!lower(a, c, in) || !lower(b, e, in)) return false;
						int al = std::max(H[a][c], H[b][e]);
						if (!lower(a, b, al) || !lower(c, e, al)) return false;
					}
	}
	return true;
}

bool completable(const Order& s, const Matrix& D, int = MISS) {
	Matrix H = D;
	for (auto& r : H)
		for (int& v : r)
			if (v == MISS) v = INF;
	return greatest(s, H, &D);
}

//! La paire connue de gauche dépasse les deux paires connues de droite.
bool above(const Matrix& D, int a, int b, int c, int d, int e, int f) {
	int x = D[a][b], y = D[c][d], z = D[e][f];
	return x != MISS && y != MISS && z != MISS && x > std::max(y, z);
}
bool violated(const Matrix& D, int a, int b, int c, int e) {
	return above(D, a, b, a, c, b, e) || above(D, c, e, a, c, b, e) || above(D, a, c, a, e, b, c) || above(D, b, e, a, e, b, c);
}
bool locallyOk(const Order& s, const Matrix& D) {
	int n = s.size();
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j)
			for (int k = j + 1; k < n; ++k)
				for (int l = k + 1; l < n; ++l)
					if (violated(D, s[i], s[j], s[k], s[l])) return false;
	return true;
}

// --- instances -----------------------------------------------------------------------------

Matrix robinson(int n, std::mt19937& g) {
	Matrix D(n, std::vector<int>(n, 0));
	for (int k = 1; k < n; ++k)
		for (int i = 0; i + k < n; ++i) {
			int base = k > 1 ? std::max(D[i][i + k - 1], D[i + 1][i + k]) : 0;
			D[i][i + k] = D[i + k][i] = base + std::uniform_int_distribution<int>(k > 1 ? 0 : 1, 2)(g);
		}
	return D;
}
//! R4 mais en général pas Robinson : distances sur la ligne bruitées, abaissées à la plus
//! grande matrice R4 en dessous.
Matrix onlyR4(int n, std::mt19937& g) {
	Matrix D(n, std::vector<int>(n, 0));
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) D[i][j] = D[j][i] = 2 * (j - i) + std::uniform_int_distribution<int>(0, n / 2)(g);
	Order s(n);
	std::iota(s.begin(), s.end(), 0);
	greatest(s, D, nullptr);
	return D;
}
Matrix arbitrary(int n, std::mt19937& g) {
	Matrix D(n, std::vector<int>(n, 0));
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) D[i][j] = D[j][i] = std::uniform_int_distribution<int>(1, 4)(g);
	return D;
}
const char* famName(int f) { return f == 0 ? "Robinson" : f == 1 ? "R4 seul" : f == 2 ? "quelconque" : "R4 perturbée"; }
Matrix instance(int fam, int n, int holes, std::mt19937& g) {
	Matrix D = fam == 0 ? robinson(n, g) : fam == 2 ? arbitrary(n, g) : onlyR4(n, g);
	Order p(n);
	std::iota(p.begin(), p.end(), 0);
	std::shuffle(p.begin(), p.end(), g);
	Matrix E = D;
	std::vector<std::pair<int, int>> Z;
	for (int i = 0; i < n; ++i)
		for (int j = 0; j < n; ++j) {
			E[p[i]][p[j]] = D[i][j];
			if (i < j) Z.push_back({i, j});
		}
	std::shuffle(Z.begin(), Z.end(), g);
	for (int h = 0; h < holes; ++h) E[Z[h].first][Z[h].second] = E[Z[h].second][Z[h].first] = MISS;
	if (fam == 3 && holes + 1 < (int)Z.size()) { // échange de deux paires connues
		auto a = Z[holes], b = Z[holes + 1];
		std::swap(E[a.first][a.second], E[b.first][b.second]);
		E[a.second][a.first] = E[a.first][a.second];
		E[b.second][b.first] = E[b.first][b.second];
	}
	return E;
}

// --- recherche -----------------------------------------------------------------------------

struct Run { std::set<Order> orders; long nodes = 0, leaves = 0; bool aborted = false; };

//! Tous les ordres complétables, à renversement près (s_0 < s_{n-1}). Préfixe avec anticipation
//! (étape 14) et motifs 2×2 (étape 17) ; B (facultatif) : milieux laissés par le relevé.
Run search(const Matrix& D, const std::vector<std::vector<uint64_t>>* B, long limit, bool first) {
	int n = D.size();
	Run R;
	Order s;
	uint64_t used = 0, all = (1ULL << n) - 1;
	std::vector<uint64_t> before(n, 0); // before[v] ∋ u : u doit précéder v (tous deux restants)
	std::function<bool()> rec = [&]() -> bool {
		if (++R.nodes > limit) { R.aborted = true; return true; }
		if ((int)s.size() == n) {
			if (s[0] > s[n - 1]) return false;
			++R.leaves;
			if (completable(s, D)) { R.orders.insert(s); if (first) return true; }
			return false;
		}
		int k = s.size();
		for (int x = 0; x < n; ++x) {
			if (used >> x & 1) continue;
			uint64_t rest = all & ~used & ~(1ULL << x);
			if (before[x] & rest) continue;
			bool ok = true;
			if (B) { // σ_j entre σ_i et tout ce qui suit
				uint64_t after = 1ULL << x;
				for (int i = k - 1; i >= 0 && ok; --i) {
					for (uint64_t r = rest; r && ok; r &= r - 1) ok = !(after & ~(*B)[s[i]][__builtin_ctzll(r)]);
					after |= 1ULL << s[i];
				}
			}
			for (int i = 0; i < k && ok; ++i) // quadruplets (σ_i, σ_j, x, y), y restant
				for (int j = i + 1; j < k && ok; ++j)
					for (uint64_t r = rest; r && ok; r &= r - 1) ok = !violated(D, s[i], s[j], x, __builtin_ctzll(r));
			if (!ok) continue;
			auto save = before;
			for (int i = 0; i < k && ok; ++i) // deux placés, deux restants
				for (uint64_t r = rest; r && ok; r &= r - 1) {
					int u = __builtin_ctzll(r);
					for (uint64_t q = rest; q; q &= q - 1) {
						int v = __builtin_ctzll(q);
						if (u != v && !(before[u] >> v & 1) && violated(D, s[i], x, u, v)) before[u] |= 1ULL << v;
					}
				}
			for (uint64_t r = rest; r && ok; r &= r - 1) {
				int u = __builtin_ctzll(r);
				for (uint64_t q = before[u] & rest; q && ok; q &= q - 1) ok = !(before[__builtin_ctzll(q)] >> u & 1);
			}
			if (ok) {
				s.push_back(x); used |= 1ULL << x;
				bool stop = rec();
				s.pop_back(); used &= ~(1ULL << x);
				if (stop) return true;
			}
			before = save;
		}
		return false;
	};
	rec();
	return R;
}

Order canon(Order s) {
	if (s.front() > s.back()) std::reverse(s.begin(), s.end());
	return s;
}

enum class How { Cut, Unique, Search };
Run lifted4(const Matrix& D, long limit, bool first, How& how) {
	lifted::Lift<int> L(D, MISS, lifted::allowedPatternsR4<int>);
	Run R;
	how = How::Cut;
	if (L.contradiction()) return R;
	if (L.decided()) {
		how = How::Unique;
		auto s = canon(L.order());
		if (completable(s, D)) R.orders.insert(s);
		return R;
	}
	how = How::Search;
	return search(D, &L.between(), limit, first);
}
Run sorted4(const Matrix& D, long limit, bool first, bool& done) {
	Order s;
	auto r = fiedler::certifiedSort<int>(D, MISS, s, lifted::allowedPatternsR4<int>, completable);
	done = r != fiedler::Sort::Undecided;
	Run R;
	How h;
	if (!done) return lifted4(D, limit, first, h);
	if (r == fiedler::Sort::Unique) R.orders.insert(canon(s));
	return R;
}

int main(int argc, char** argv) {
	int part = argc > 1 ? std::atoi(argv[1]) : -1;
	using clk = std::chrono::steady_clock;
	auto ms = [](clk::time_point a) { return 1000 * std::chrono::duration<double>(clk::now() - a).count(); };
	auto holes = [](int n, int pct) { return (int)std::lround(n * (n - 1) / 2.0 * pct / 100); };

	if (part == -1 || part == 0) {
		std::printf("== 0. validation ==\n");
		std::mt19937 g(4);
		long tests = 0, agree = 0;
		for (int t = 0; t < 60; ++t) { // plus grande complétion contre toutes les complétions
			int n = 5, h = 1 + t % 4;
			Matrix D = instance(t % 4, n, h, g);
			std::vector<std::pair<int, int>> Z;
			std::set<int> W{INF};
			for (int i = 0; i < n; ++i)
				for (int j = i + 1; j < n; ++j)
					if (D[i][j] == MISS) Z.push_back({i, j}); else W.insert(D[i][j]);
			Order s(n);
			std::iota(s.begin(), s.end(), 0);
			do {
				Matrix E = D;
				std::function<bool(size_t)> fill = [&](size_t k) {
					if (k == Z.size()) return locallyOk(s, E);
					for (int v : W) {
						E[Z[k].first][Z[k].second] = E[Z[k].second][Z[k].first] = v;
						if (fill(k + 1)) return true;
					}
					return false;
				};
				++tests; agree += fill(0) == completable(s, D);
			} while (std::next_permutation(s.begin(), s.end()));
		}
		std::printf("ordre fixé, plus grande complétion contre énumération des complétions : accord %ld/%ld\n", agree, tests);
		int inst = 0, same = 0;
		for (int fam = 0; fam < 4; ++fam)
			for (int n = 4; n <= 7; ++n)
				for (int h = 0; h <= 6; ++h)
					for (int t = 0; t < 10; ++t) {
						if (h > n * (n - 1) / 2 - 3) continue;
						Matrix D = instance(fam, n, h, g);
						std::set<Order> truth;
						Order s(n);
						std::iota(s.begin(), s.end(), 0);
						do if (s[0] < s[n - 1] && completable(s, D)) truth.insert(s);
						while (std::next_permutation(s.begin(), s.end()));
						How how; bool done;
						++inst;
						same += search(D, nullptr, 1e9, false).orders == truth && lifted4(D, 1e9, false, how).orders == truth &&
								sorted4(D, 1e9, false, done).orders == truth;
					}
		std::printf("tous les ordres complétables (recherche, relevé, tri certifié) contre force brute, n = 4..7 : %d/%d\n", same, inst);
	}

	if (part == -1 || part == 1) {
		std::printf("\n== 1. taille du certificat à ordre fixé (ordres non complétables, n = 7) ==\n");
		std::printf("(plus petit nombre d'éléments sur lesquels l'ordre restreint n'est déjà pas complétable ; %% des ordres non complétables)\n");
		std::printf("famille        trous |   ordres  non compl. |      4      5      6      7\n");
		for (int fam : {0, 1})
			for (int h : {0, 1, 2, 4, 6, 8, 10}) {
				std::mt19937 g(50 + h + 100 * fam);
				const int n = 7;
				long tot = 0, bad = 0, size[8] = {};
				for (int t = 0; t < 40; ++t) {
					Matrix D = instance(fam, n, h, g);
					for (int u = 0; u < 300; ++u) {
						Order s(n);
						std::iota(s.begin(), s.end(), 0);
						std::shuffle(s.begin(), s.end(), g);
						++tot;
						if (completable(s, D)) continue;
						++bad;
						int best = n;
						for (int m = 0; m < 1 << n; ++m) {
							int c = __builtin_popcount(m);
							if (c < 4 || c >= best) continue;
							Order r;
							for (int i = 0; i < n; ++i)
								if (m >> i & 1) r.push_back(s[i]);
							// restreint aux éléments choisis : les autres sont ignorés
							Matrix E(c, std::vector<int>(c));
							for (int a = 0; a < c; ++a)
								for (int b = 0; b < c; ++b) E[a][b] = D[r[a]][r[b]];
							Order id(c);
							std::iota(id.begin(), id.end(), 0);
							if (!completable(id, E)) best = c;
						}
						++size[best];
					}
				}
				std::printf("%-13s %5d | %8ld %11ld |", famName(fam), h, tot, bad);
				for (int c = 4; c <= 7; ++c) std::printf(" %5.2f%%", 100.0 * size[c] / std::max(bad, 1L));
				std::printf("\n");
				std::fflush(stdout);
			}
	}

	if (part == -1 || part == 2) {
		std::printf("\n== 2. rigidité : R3 contre R4 sur les mêmes instances (20 par ligne) ==\n");
		std::printf("(triplets au milieu décidé, en %% : 1 = par intersection de quadruplets sans propagation, 2 = au point fixe ;\n");
		std::printf(" unique = tous décidés ; tri = tri certifié concluant ; coupées = réfutées à la racine)\n");
		std::printf("famille        n %%trous |  R3 : 1       2  unique  tri  coupées |  R4 : 1       2  unique  tri  coupées\n");
		for (int fam : {0, 1})
			for (int n : {12, 20, 30})
				for (int pct : {0, 5, 10, 20, 40}) {
					std::mt19937 g(1000 * n + pct + fam);
					double a[2] = {}, b[2] = {};
					int uq[2] = {}, so[2] = {}, cu[2] = {};
					const int inst = 20;
					for (int t = 0; t < inst; ++t) {
						Matrix D = instance(fam, n, holes(n, pct), g);
						for (int r = 0; r < 2; ++r) {
							auto rule = r ? lifted::allowedPatternsR4<int> : lifted::allowedPatterns<int>;
							int tot = 0, one = 0;
							for (int i = 0; i < n; ++i)
								for (int j = i + 1; j < n; ++j)
									for (int k = j + 1; k < n; ++k) {
										int m = 7;
										for (int z = 0; z < n && (m & (m - 1)); ++z)
											if (z != i && z != j && z != k) m &= fiedler::middles<int>(D, MISS, i, j, k, z, rule);
										++tot; one += !(m & (m - 1));
									}
							lifted::Lift<int> L(D, MISS, rule);
							a[r] += 100.0 * one / tot / inst;
							b[r] += (L.contradiction() ? 100.0 : 100.0 - 100.0 * L.undecided() / tot) / inst;
							cu[r] += L.contradiction(); uq[r] += !L.contradiction() && L.decided();
							Order s;
							so[r] += fiedler::certifiedSort<int>(D, MISS, s, rule, r ? completable : nullptr) != fiedler::Sort::Undecided;
						}
					}
					std::printf("%-12s %2d %5d%% |", famName(fam), n, pct);
					for (int r = 0; r < 2; ++r) std::printf(" %6.1f %7.1f %7d %4d %8d %s", a[r], b[r], uq[r], so[r], cu[r], r ? "\n" : "|");
					std::fflush(stdout);
				}
	}

	if (part == -1 || part == 3) {
		const long LIMIT = 200'000;
		std::printf("\n== 3. R4 : tous les ordres complétables ; S = étape 17 (anticipation + motifs 2×2), L = relevé puis S guidée, T = tri certifié puis L ==\n");
		std::printf("(10 instances par ligne ; abandon au-delà de 2·10^5 nœuds, temps d'abandon compris ; ordres = moyenne des instances finies)\n");
		std::printf("famille        n %%trous | fin S  L | ordres | L : coupées uniques | tri | nœuds S         L | temps S (ms)       L         T |    S/L     S/T | accord\n");
		for (int fam : {0, 1, 3})
			for (int n : {10, 14, 20, 30})
				for (int pct : {0, 5, 10, 20, 40}) {
					std::mt19937 g(2000 * n + pct + fam);
					double ts = 0, tl = 0, tt = 0, ns = 0, nl = 0, ord = 0;
					int fs = 0, fl = 0, cu = 0, uq = 0, so = 0, ok = 0, cmp = 0;
					const int inst = 10;
					for (int t = 0; t < inst; ++t) {
						Matrix D = instance(fam, n, holes(n, pct), g);
						How how; bool done;
						auto t0 = clk::now(); Run a = search(D, nullptr, LIMIT, false); ts += ms(t0);
						t0 = clk::now(); Run b = lifted4(D, LIMIT, false, how); tl += ms(t0);
						t0 = clk::now(); Run c = sorted4(D, LIMIT, false, done); tt += ms(t0);
						fs += !a.aborted; fl += !b.aborted; ns += a.nodes; nl += b.nodes;
						cu += how == How::Cut; uq += how == How::Unique; so += done;
						if (!b.aborted) ord += b.orders.size();
						if (!a.aborted && !b.aborted && !c.aborted) { ++cmp; ok += a.orders == b.orders && b.orders == c.orders; }
					}
					double k = inst;
					std::printf("%-12s %2d %5d%% | %4d %3d | %6.1f | %11d %7d | %3d | %7.0f %9.0f | %12.3f %7.3f %9.3f | %6.1f %7.1f | %d/%d\n", famName(fam), n, pct,
							fs, fl, ord / std::max(fl, 1), cu, uq, so, ns / k, nl / k, ts / k, tl / k, tt / k, ts / tl, ts / tt, ok, cmp);
					std::fflush(stdout);
				}
	}
	return 0;
}
