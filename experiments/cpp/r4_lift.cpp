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
//   ./build/r4_lift > experiments/cpp/r4_lift.out      (parties séparées : 0 à 6)

#include "fiedler_order.h"
#include "lifted_patterns.h"
#include "tree_certificate.h"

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
//! Exact sur quatre éléments : max(ab,ce) ≤ max(ae,bc) aussi, à travers un trou de ac ou be (étape 22).
bool violated4(const Matrix& D, int a, int b, int c, int e) {
	return violated(D, a, b, c, e) || above(D, a, b, a, e, b, c) || above(D, c, e, a, e, b, c);
}
bool locallyOk(const Order& s, const Matrix& D) {
	int n = s.size();
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j)
			for (int k = j + 1; k < n; ++k)
				for (int l = k + 1; l < n; ++l)
					if (violated4(D, s[i], s[j], s[k], s[l])) return false;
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

// --- étape 22 : ce qui échappe aux quadruplets ------------------------------------------------

//! Condition (n), exacte pour R3 à trous à ordre fixé.
bool nested(const Order& s, const Matrix& D) {
	int n = s.size();
	std::vector<std::vector<int>> mx(n, std::vector<int>(n, -1));
	for (int len = 1; len < n; ++len)
		for (int i = 0; i + len < n; ++i) {
			int j = i + len, in = len > 1 ? std::max(mx[i][j - 1], mx[i + 1][j]) : -1, d = D[s[i]][s[j]];
			if (d != MISS && d < in) return false;
			mx[i][j] = std::max(in, d);
		}
	return true;
}
bool fits(const Order& s, const Matrix& D, bool r4) { return r4 ? locallyOk(s, D) && completable(s, D) : nested(s, D); }

std::vector<Order> allOrders(const Matrix& D, bool r4) { // force brute
	std::vector<Order> C;
	Order s(D.size());
	std::iota(s.begin(), s.end(), 0);
	do if (s.front() < s.back() && fits(s, D, r4)) C.push_back(s);
	while (std::next_permutation(s.begin(), s.end()));
	return C;
}

struct Escape {
	int inst = 0, empty = 0, emptyMissed = 0, uniq = 0;
	long pos = 0, posMissed = 0, val = 0, valMissed = 0, valFixed = 0, valRigid = 0, valRigidMissed = 0;
};

void escape(const Matrix& D, bool r4, Escape& e) {
	const int n = D.size();
	auto rule = r4 ? lifted::allowedPatternsR4<int> : lifted::allowedPatterns<int>;
	lifted::Lift<int> L(D, MISS, rule);
	auto C = allOrders(D, r4);
	++e.inst;
	if (C.empty()) { ++e.empty; e.emptyMissed += !L.contradiction(); return; }
	const bool rigid = L.decided();
	e.uniq += rigid;
	std::vector<std::vector<uint64_t>> real(n, std::vector<uint64_t>(n, 0)); // milieux réalisés
	for (auto& s : C)
		for (int i = 0; i < n; ++i)
			for (int k = i + 1; k < n; ++k)
				for (int j = i + 1; j < k; ++j) { real[s[i]][s[k]] |= 1ULL << s[j]; real[s[k]][s[i]] |= 1ULL << s[j]; }
	for (int x = 0; x < n; ++x)
		for (int y = x + 1; y < n; ++y) {
			e.pos += n - 2 - __builtin_popcountll(real[x][y]);
			e.posMissed += __builtin_popcountll(L.between()[x][y] & ~real[x][y]);
		}
	std::set<int> W;
	for (int x = 0; x < n; ++x)
		for (int y = x + 1; y < n; ++y)
			if (D[x][y] != MISS) W.insert(D[x][y]);
	Matrix E = D;
	for (int x = 0; x < n; ++x)
		for (int y = x + 1; y < n; ++y) {
			if (D[x][y] != MISS) continue;
			for (int v : W) {
				E[x][y] = E[y][x] = v;
				bool possible = false;
				for (auto& s : C) if (fits(s, E, r4)) { possible = true; break; }
				if (possible) continue;
				lifted::Lift<int> M(E, MISS, rule);
				bool miss = !M.contradiction();
				++e.val; e.valMissed += miss; e.valFixed += miss && M.decided();
				if (rigid) { ++e.valRigid; e.valRigidMissed += miss; }
			}
			E[x][y] = E[y][x] = MISS;
		}
}

//! Les ordres de C forment-ils un seul PQ-arbre ? (intervalles communs forts)
bool oneTree(const std::vector<Order>& C) {
	const Order& s = C[0];
	const int n = s.size();
	std::vector<std::vector<char>> com(n, std::vector<char>(n, 1));
	std::vector<int> pos(n);
	for (auto& o : C) {
		for (int i = 0; i < n; ++i) pos[o[i]] = i;
		for (int i = 0; i < n; ++i)
			for (int j = i, lo = n, hi = -1; j < n; ++j) {
				lo = std::min(lo, pos[s[j]]); hi = std::max(hi, pos[s[j]]);
				if (hi - lo != j - i) com[i][j] = 0;
			}
	}
	double c;
	treecert::write(s, com, std::vector<std::string>(n), c);
	return c == 2.0 * C.size();
}

//! Blocs de l'arbre de D0 non reliés dans D : pour z hors du bloc S, les couples {y,y'} de S entre
//! lesquels UN quadruplet de D exclut z doivent relier S.
long looseBlocks(const Matrix& D, const treecert::Blocks& T0, lifted::Rule<int> rule) {
	const int n = D.size();
	const auto& tb = lifted::tables();
	std::vector<std::vector<uint64_t>> no(n, std::vector<uint64_t>(n, 0)); // no[z][y] ∋ y'
	for (int l = 3; l < n; ++l)
		for (int k = 2; k < l; ++k)
			for (int j = 1; j < k; ++j)
				for (int i = 0; i < j; ++i) {
					int e[4] = {i, j, k, l}, p = tb.proj[rule(D, MISS, i, j, k, l)];
					for (int o = 0; o < 4; ++o) {
						int t[3], c = 0;
						for (int q = 0; q < 4; ++q) if (q != o) t[c++] = e[q];
						for (int q = 0; q < 3; ++q)
							if (!(p >> (3 * o + q) & 1)) {
								int y = t[(q + 1) % 3], w = t[(q + 2) % 3];
								no[t[q]][y] |= 1ULL << w; no[t[q]][w] |= 1ULL << y;
							}
					}
				}
	long bad = 0;
	for (int i = 0; i < n; ++i) {
		uint64_t S = 1ULL << T0.s[i];
		for (int j = i + 1; j < n; ++j) {
			S |= 1ULL << T0.s[j];
			if (!T0.com[i][j]) continue;
			for (int z = 0; z < n; ++z) {
				if (S >> z & 1) continue;
				uint64_t seen = S & -S, todo = seen;
				while (todo) {
					int y = __builtin_ctzll(todo);
					todo &= todo - 1;
					uint64_t nw = no[z][y] & S & ~seen;
					seen |= nw; todo |= nw;
				}
				bad += seen != S;
			}
		}
	}
	return bad;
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

	if (part == -1 || part == 4) {
		std::printf("\n== 4. ce qui échappe aux quadruplets, R3 et R4 sur les mêmes instances (n = 7, force brute) ==\n");
		std::printf("(positions : « z entre x et y » vrai dans aucun ordre complétable ; valeurs : v ∈ W impossible dans un trou, tous ordres confondus ;\n");
		std::printf(" manq = non réfuté par propagation ; dont fixé = il ne reste qu'un ordre, qu'un test à ordre fixé écarte ; rigides = racine déjà décidée)\n");
		std::printf("famille      trous cond | inst  sans ordre (manq) | rigides | positions imp.    manq      %% | valeurs imp.    manq      %%  dont fixé | rigides : valeurs imp.  manq\n");
		for (int fam : {0, 1, 3})
			for (int h : {0, 2, 4, 6, 8, 10, 12})
				for (int r4 = 0; r4 < 2; ++r4) {
					std::mt19937 g(4000 + h + 100 * fam);
					Escape e;
					for (int t = 0; t < 150; ++t) escape(instance(fam, 7, h, g), r4, e);
					std::printf("%-12s %5d   R%d | %4d %11d (%d) | %7d | %14ld %7ld %6.2f | %12ld %7ld %6.2f %10ld | %12ld %11ld\n", famName(fam), h, 3 + r4, e.inst, e.empty, e.emptyMissed, e.uniq,
							e.pos, e.posMissed, 100.0 * e.posMissed / std::max(e.pos, 1L), e.val, e.valMissed, 100.0 * e.valMissed / std::max(e.val, 1L), e.valFixed, e.valRigid, e.valRigidMissed);
					std::fflush(stdout);
				}
	}

	if (part == -1 || part == 5) {
		std::printf("\n== 5. R4 : conflits à ordre fixé qui échappent à tous les quadruplets ==\n");
		for (int n : {5, 6})
			for (int h = 1; h <= 5; ++h) {
				std::mt19937 g(5);
				long bad = 0, hidden = 0;
				Matrix ex;
				Order id(n);
				std::iota(id.begin(), id.end(), 0);
				for (int t = 0; t < 1'000'000; ++t) {
					Matrix D = arbitrary(n, g);
					for (int q = 0; q < h;) {
						int x = g() % n, y = g() % n;
						if (x == y || D[x][y] == MISS) continue;
						D[x][y] = D[y][x] = MISS; ++q;
					}
					if (completable(id, D)) continue;
					++bad;
					if (locallyOk(id, D) && !hidden++) ex = D;
				}
				std::printf("n = %d, %d trous : %ld conflits, dont %ld invisibles des quadruplets\n", n, h, bad, hidden);
				if (hidden) {
					std::printf("  exemple, ordre 1..%d :\n", n);
					for (auto& r : ex) { for (int v : r) if (v == MISS) std::printf("  m"); else std::printf(" %2d", v); std::printf("\n"); }
				}
				std::fflush(stdout);
			}
	}

	if (part == -1 || part == 6) {
		std::printf("\n== 6. condition suffisante : blocs de l'arbre de D0 reliés par des quadruplets de D (n = 7, force brute) ==\n");
		std::printf("(D0 complète ; arbre : ses ordres forment un PQ-arbre, certifié ; reliés : la condition tient ; égaux : ordres(D) = ordres(D0))\n");
		std::printf("famille      cond trous inst | arbre | reliés | égaux | reliés sans égalité (doit être 0) | D0 à un seul arbre mais non certifié\n");
		for (int fam : {0, 1})
			for (int r4 = 0; r4 < 2; ++r4)
				for (int h : {0, 1, 2, 4, 6}) {
					if (fam == 1 && !r4) continue;
					std::mt19937 g(6000 + h + 100 * fam);
					auto rule = r4 ? lifted::allowedPatternsR4<int> : lifted::allowedPatterns<int>;
					int tree = 0, ok = 0, eq = 0, wrong = 0, miss = 0;
					const int inst = 200, n = 7;
					for (int t = 0; t < inst; ++t) {
						Matrix D0 = instance(fam, n, 0, g), D = D0;
						for (int q = 0; q < h;) {
							int x = g() % n, y = g() % n;
							if (x == y || D[x][y] == MISS) continue;
							D[x][y] = D[y][x] = MISS; ++q;
						}
						auto C0 = allOrders(D0, r4);
						lifted::Lift<int> L(D0, MISS, rule);
						auto T0 = treecert::build(D0, MISS, L.between(), C0[0], rule);
						bool one = oneTree(C0);
						if (!T0.certified()) { miss += one; continue; }
						++tree;
						bool c = looseBlocks(D, T0, rule) == 0, same = allOrders(D, r4) == C0;
						ok += c; eq += same; wrong += (c && !same) || !one;
					}
					std::printf("%-12s   R%d %5d %4d | %5d | %6d | %5d | %d | %d\n", famName(fam), 3 + r4, h, inst, tree, ok, eq, wrong, miss);
					std::fflush(stdout);
				}
	}

	if (part == -1 || part == 7) {
		std::printf("\n== 7. ordre unique certifié par les triplets consécutifs (%% des instances) ==\n");
		std::printf("(1 passe : les n - 2 triplets consécutifs décidés par intersection de quadruplets ; 2 passes : les deux triplets des bouts\n");
		std::printf(" après avoir filtré les quadruplets par les triplets de la première passe ; propagation : racine décidée au point fixe)\n");
		std::printf("famille        n %%trous |  R3 : 1 passe  2 passes  propagation |  R4 : 1 passe  2 passes  propagation\n");
		const auto& tb = lifted::tables();
		for (int fam : {0, 1})
			for (int n : {10, 20, 30})
				for (int pct : {0, 5, 10, 20, 30, 40}) {
					std::printf("%-12s %2d %5d%% |", famName(fam), n, pct);
					for (int r4 = 0; r4 < 2; ++r4) {
						if (fam == 1 && !r4) { std::printf(" %14s %9s %12s |", "-", "-", "-"); continue; }
						auto rule = r4 ? lifted::allowedPatternsR4<int> : lifted::allowedPatterns<int>;
						std::mt19937 g(7000 * n + pct + fam);
						int one = 0, two = 0, all = 0;
						const int inst = 50;
						for (int t = 0; t < inst; ++t) {
							Matrix D = instance(fam, n, holes(n, pct), g);
							lifted::Lift<int> L(D, MISS, rule);
							if (L.contradiction() || !L.decided()) continue;
							++all;
							Order s = L.order();
							// milieux de {a,b,c} (bits dans l'ordre des positions de s), passe 1 ou 2
							std::function<int(std::array<int, 3>, int)> mid = [&](std::array<int, 3> p, int pass) {
								int m = 7;
								for (int z = 0; z < n; ++z) {
									if (z == p[0] || z == p[1] || z == p[2]) continue;
									std::array<int, 4> q{p[0], p[1], p[2], z};
									std::sort(q.begin(), q.end());
									int a = rule(D, MISS, s[q[0]], s[q[1]], s[q[2]], s[q[3]]);
									if (pass == 2) {
										int c = 0;
										for (int o = 0; o < 4; ++o) {
											std::array<int, 3> u;
											for (int i = 0, k = 0; i < 4; ++i) if (i != o) u[k++] = q[i];
											c |= mid(u, 1) << (3 * o);
										}
										a &= tb.compat[c];
									}
									m &= tb.proj[a] >> (3 * (std::find(q.begin(), q.end(), z) - q.begin())) & 7;
								}
								return m;
							};
							int in = 0, ends1 = 0, ends2 = 0;
							for (int i = 0; i + 2 < n; ++i) {
								bool end = i == 0 || i == n - 3, ok = mid({i, i + 1, i + 2}, 1) == 2;
								if (!end) in += ok;
								else { ends1 += ok; ends2 += ok || mid({i, i + 1, i + 2}, 2) == 2; }
							}
							one += in == n - 4 && ends1 == 2;
							two += in == n - 4 && ends2 == 2;
						}
						std::printf(" %13d%% %8d%% %11d%% %s", 100 * one / inst, 100 * two / inst, 100 * all / inst, r4 ? "\n" : "|");
					}
					std::fflush(stdout);
				}
	}
	return 0;
}
