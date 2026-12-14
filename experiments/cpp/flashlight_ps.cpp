// flashlight_ps.cpp — piste B, étape 7 : la recherche lampe de poche des complétions
// minimales d̂ (checkB4.jl, checkB5.jl) en C++, avec
//   - un filtre PSTree C++ (deps/pc-tree, include/pctree/PSTree.h) : si la matrice
//     prescrite D′ a une ligne complète p, le PSTree de pivot p est construit et une
//     contradiction des secteurs rejette la prescription (sain : les secteurs valent
//     pour tout ordre compatible par paires, donc pour tout ordre (n)) ;
//   - un oracle exact « coin d'abord » : par le lemme du coin, les extrémités {a,b}
//     d'un ordre (n) portent la plus grande valeur connue de D′ (ou une entrée
//     manquante) ; on fixe le coin (a,b), puis on place les éléments de gauche à
//     droite. Second seuil : pour tout i placé et tout y restant avec d′(σ_i,y)
//     connue, l'intervalle [σ_i, y] contiendra tout ce qui est placé après σ_i,
//     donc max(paires connues de [i,k]) ≤ d′(σ_i,y) ; en particulier les lignes
//     de a et de b sont monotones (a : croissante, b : décroissante vers b) ;
//     règle complète (étape 8, paper/resultB.tex, prop:prefix) : aussi
//     d′(σ_j,y) ≤ d′(σ_i,y) pour i < j ≤ k (ligne de y sur le préfixe) et, pour
//     b, toutes les paires connues entre éléments restants sous d′(σ_i,b) ;
//   - une réduction des jumeaux : deux éléments de lignes identiques dans D et D′
//     sont interchangeables (la prescription et les témoins sont symétriques), on
//     impose leur ordre ;
//   - les témoins (paire connue de D de même valeur emboîtée dans chaque trou
//     prescrit de valeur > m), testés dès que les deux extrémités du trou sont
//     placées.
// Validation contre la force brute (n ≤ 7), puis passage à l'échelle sur des
// ultramétriques à trous (beaucoup d'égalités) et des Robinson à trous.
//
// Construction (depuis la racine du dépôt, sous-modules deps/robinson et
// deps/robinson/deps/pc-tree initialisés) :
//   cmake -S deps/robinson/deps/pc-tree -B build/pc -DCMAKE_BUILD_TYPE=Release \
//         -DPCTREE_BUILD_TESTS=OFF -DUSE_OBSERVER=OFF && cmake --build build/pc
//   g++ -O2 -std=c++17 -Ideps/robinson/deps/pc-tree/include \
//       experiments/cpp/flashlight_ps.cpp build/pc/libPCTree.a -o build/flashlight_ps
//   ./build/flashlight_ps > experiments/cpp/flashlight_ps.out

#include <pctree/PSTree.h>

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>

using pc_tree::ps::Dist;
using pc_tree::ps::Matrix;
using pc_tree::ps::MISSING;
using pc_tree::ps::PSTree;

using Pres = std::map<std::pair<int, int>, Dist>;

// --- générateurs -----------------------------------------------------------------

Matrix randomRobinson(int n, int maxinc, std::mt19937& rng) {
	Matrix D(n, std::vector<Dist>(n, 0));
	for (int k = 1; k < n; ++k) {
		for (int i = 0; i + k < n; ++i) {
			int j = i + k;
			Dist base = k > 1 ? std::max(D[i][j - 1], D[i + 1][j]) : 0;
			std::uniform_int_distribution<int> u(k > 1 ? 0 : 1, maxinc);
			D[i][j] = D[j][i] = base + u(rng);
		}
	}
	return D;
}

Matrix randomUltrametric(int n, std::mt19937& rng, int maxchildren = 4) {
	Matrix D(n, std::vector<Dist>(n, 0));
	std::function<void(int, int, int)> split = [&](int lo, int hi, int h) {
		if (hi <= lo) return;
		int k = std::uniform_int_distribution<int>(2, std::min(maxchildren, hi - lo + 1))(rng);
		std::vector<int> c(hi - lo);
		std::iota(c.begin(), c.end(), lo);
		std::shuffle(c.begin(), c.end(), rng);
		std::vector<int> cuts(c.begin(), c.begin() + (k - 1));
		std::sort(cuts.begin(), cuts.end());
		std::vector<int> first{lo}, last;
		for (int x : cuts) { last.push_back(x); first.push_back(x + 1); }
		last.push_back(hi);
		for (int a = 0; a < k; ++a)
			for (int b = 0; b < k; ++b)
				if (a != b)
					for (int i = first[a]; i <= last[a]; ++i)
						for (int j = first[b]; j <= last[b]; ++j) D[i][j] = h;
		for (int a = 0; a < k; ++a) split(first[a], last[a], h - std::uniform_int_distribution<int>(1, 2)(rng));
	};
	split(0, n - 1, 2 * n);
	return D;
}

// Relabels at random and removes `holes` pairs.
Matrix punch(Matrix D, int holes, std::mt19937& rng) {
	int n = D.size();
	std::vector<int> perm(n);
	std::iota(perm.begin(), perm.end(), 0);
	std::shuffle(perm.begin(), perm.end(), rng);
	Matrix E(n, std::vector<Dist>(n, 0));
	for (int i = 0; i < n; ++i)
		for (int j = 0; j < n; ++j) E[perm[i]][perm[j]] = D[i][j];
	std::vector<std::pair<int, int>> pairs;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) pairs.push_back({i, j});
	std::shuffle(pairs.begin(), pairs.end(), rng);
	for (int h = 0; h < holes && h < (int)pairs.size(); ++h) {
		auto [i, j] = pairs[h];
		E[i][j] = E[j][i] = MISSING;
	}
	return E;
}

// --- critère (n), plus petite complétion -----------------------------------------

bool critN(const std::vector<int>& s, const Matrix& D) {
	int n = s.size();
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) {
			Dist v = D[s[i]][s[j]];
			if (v == MISSING) continue;
			for (int k = i; k <= j; ++k)
				for (int l = k + 1; l <= j; ++l) {
					if (k == i && l == j) continue;
					Dist w = D[s[k]][s[l]];
					if (w != MISSING && w > v) return false;
				}
		}
	return true;
}

Dist minKnown(const Matrix& D) {
	Dist m = -1;
	for (size_t i = 0; i < D.size(); ++i)
		for (size_t j = i + 1; j < D.size(); ++j)
			if (D[i][j] != MISSING && (m < 0 || D[i][j] < m)) m = D[i][j];
	return m;
}

Matrix leastCompletion(const std::vector<int>& s, const Matrix& D) {
	int n = s.size();
	Dist m = minKnown(D);
	Matrix H(n, std::vector<Dist>(n, 0));
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) {
			Dist v = m;
			for (int k = i; k <= j; ++k)
				for (int l = k + 1; l <= j; ++l)
					if (D[s[k]][s[l]] != MISSING) v = std::max(v, D[s[k]][s[l]]);
			H[s[i]][s[j]] = H[s[j]][s[i]] = v;
		}
	return H;
}

bool hasWitness(const std::vector<int>& s, const std::vector<int>& pos, const Matrix& D, int x, int y, Dist v) {
	int a = std::min(pos[x], pos[y]), b = std::max(pos[x], pos[y]);
	for (int k = a; k <= b; ++k)
		for (int l = k + 1; l <= b; ++l)
			if (D[s[k]][s[l]] == v) return true;
	return false;
}

// --- oracles -----------------------------------------------------------------------

struct Stats {
	long calls = 0, psRejected = 0, nodes = 0;
};

//! Composantes de l'oracle, pour l'ablation.
struct Opts {
	bool corner = true;    //!< lemme du coin : extrémités = plus grande valeur connue ou trou
	//! second seuil : 0 aucun ; 1 max sur [i,k] ≤ d′(σ_i, y) pour y restant (étape 7) ;
	//! 2 règle complète (resultB.tex, prop:prefix) : aussi d′(σ_j, y) ≤ d′(σ_i, y) pour
	//! i < j ≤ k (ligne de y sur le préfixe) et, pour l'extrémité b, toutes les paires
	//! connues entre éléments restants
	int lookahead = 2;
	bool twins = true;     //!< réduction des jumeaux
	bool pstree = true;    //!< filtre PSTree C++
};
Opts g_opts;

Matrix prescribed(const Matrix& D, const Pres& pres) {
	Matrix Dp = D;
	for (auto& [e, v] : pres) Dp[e.first][e.second] = Dp[e.second][e.first] = v;
	return Dp;
}

bool okWitnesses(const std::vector<int>& s, const Matrix& D, const Pres& pres, Dist m) {
	std::vector<int> pos(s.size());
	for (size_t i = 0; i < s.size(); ++i) pos[s[i]] = i;
	for (auto& [e, v] : pres)
		if (v != m && !hasWitness(s, pos, D, e.first, e.second, v)) return false;
	return true;
}

bool realizableBrute(const Matrix& D, const Pres& pres, Dist m) {
	Matrix Dp = prescribed(D, pres);
	std::vector<int> s(D.size());
	std::iota(s.begin(), s.end(), 0);
	do {
		if (critN(s, Dp) && okWitnesses(s, D, pres, m)) return true;
	} while (std::next_permutation(s.begin(), s.end()));
	return false;
}

// Oracle « coin d'abord » avec filtre PSTree, jumeaux, second seuil et témoins précoces.
bool realizableCorner(const Matrix& D, const Pres& pres, Dist m, Stats& st, long nodeLimit = -1) {
	Matrix Dp = prescribed(D, pres);
	int n = D.size();
	// Filtre PSTree C++ : pivot à ligne complète dans D′.
	for (int p = 0; p < n && g_opts.pstree; ++p) {
		if (std::none_of(Dp[p].begin(), Dp[p].end(), [](Dist d) { return d == MISSING; })) {
			PSTree T(Dp, p);
			bool ok = T.insertAllRows();
			if (ok) { T.inferLocal(true); ok = T.insertAllRows(); }
			if (!ok) {
				++st.psRejected;
				return false;
			}
			break;
		}
	}
	// Témoins par trou prescrit, indexés par extrémité.
	std::vector<std::vector<std::pair<int, Dist>>> holesOf(n);
	for (auto& [e, v] : pres)
		if (v != m) {
			holesOf[e.first].push_back({e.second, v});
			holesOf[e.second].push_back({e.first, v});
		}
	// Jumeaux : lignes identiques dans D et D′ (hors x, y).
	std::vector<int> twinPrev(n, -1);
	for (int y = 0; y < n; ++y)
		for (int x = 0; x < y; ++x) {
			bool same = true;
			for (int z = 0; z < n && same; ++z)
				if (z != x && z != y) same = D[x][z] == D[y][z] && Dp[x][z] == Dp[y][z];
			if (same && g_opts.twins) twinPrev[y] = x; // le plus grand jumeau précédent : chaîne x1 < x2 < …
		}
	Dist M = -1;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) M = std::max(M, Dp[i][j]);
	std::vector<int> s(n), pos(n, -1);
	std::vector<std::vector<Dist>> mx(n, std::vector<Dist>(n, -1)); // max connu sur [i,k] (positions)
	std::vector<char> used(n, 0);
	long nodes = 0;
	bool aborted = false;
	// Vérifie l'ajout de x en position k (gauche à droite), b = dernière extrémité.
	std::function<bool(int, int)> place = [&](int k, int b) -> bool {
		if (nodeLimit >= 0 && ++nodes > nodeLimit) { aborted = true; return false; }
		++st.nodes;
		if (k == n - 1) {
			// b en dernière position
			s[k] = b; pos[b] = k;
			bool ok = true;
			Dist colMax = -1; // max des d′(σ_j, b) connues, j > i
			for (int i = k - 1; i >= 0 && ok; --i) {
				Dist inner = std::max(mx[i][k - 1], colMax);
				Dist v = Dp[s[i]][b];
				if (v != MISSING && inner > v) ok = false;
				if (v != MISSING) colMax = std::max(colMax, v);
			}
			if (ok) ok = okWitnesses(s, D, pres, m);
			pos[b] = -1;
			return ok;
		}
		for (int x = 0; x < n; ++x) {
			if (used[x] || x == b) continue;
			if (twinPrev[x] >= 0 && !used[twinPrev[x]] && twinPrev[x] != b) continue;
			// Ligne de σ_0 = a : d′(a,x) ≥ tout ce qui précède (second seuil via mx)
			s[k] = x; pos[x] = k;
			bool ok = true;
			mx[k][k] = -1;
			for (int i = k - 1; i >= 0 && ok; --i) {
				Dist d = Dp[s[i]][x];
				Dist inner = std::max(mx[i][k - 1], i + 1 <= k ? mx[i + 1][k] : -1);
				if (d != MISSING && inner > d) ok = false; // (n) pour la paire (σ_i, x)
				mx[i][k] = std::max(inner, d);
			}
			// Second seuil : vers les éléments restants (et b), via les paires connues.
			if (g_opts.lookahead == 1)
				for (int i = 0; i <= k && ok; ++i)
					for (int y = 0; y < n && ok; ++y) {
						if (used[y] || y == x) continue;
						Dist d = Dp[s[i]][y];
						if (d != MISSING && mx[i][k] > d) ok = false;
					}
			if (g_opts.lookahead == 2) {
				// max des paires connues entre éléments restants (b compris), pour le coin b
				Dist rest = -1;
				for (int u = 0; u < n; ++u)
					if (!used[u] && u != x)
						for (int v = u + 1; v < n; ++v)
							if (!used[v] && v != x && Dp[u][v] != MISSING) rest = std::max(rest, Dp[u][v]);
				for (int y = 0; y < n && ok; ++y) {
					if (used[y] || y == x) continue;
					Dist c = -1; // max des d′(σ_j, y) connues, j > i
					Dist cy = -1; // pour b : max des d′(σ_j, u) connues, j > i, u restant
					for (int i = k; i >= 0 && ok; --i) {
						Dist d = Dp[s[i]][y];
						Dist bound = std::max(mx[i][k], c);
						if (y == b) bound = std::max({bound, cy, rest});
						if (d != MISSING && bound > d) ok = false;
						if (d != MISSING) c = std::max(c, d);
						if (y == b)
							for (int u = 0; u < n; ++u)
								if (!used[u] && u != x && Dp[s[i]][u] != MISSING) cy = std::max(cy, Dp[s[i]][u]);
					}
				}
			}
			// Témoins des trous refermés.
			for (auto& [y, v] : holesOf[x])
				if (ok && pos[y] >= 0 && pos[y] < k && !hasWitness(s, pos, D, x, y, v)) ok = false;
			if (ok) {
				used[x] = 1;
				if (place(k + 1, b)) return true;
				used[x] = 0;
			}
			pos[x] = -1;
			if (aborted) return false;
		}
		return false;
	};
	for (int a = 0; a < n; ++a)
		for (int b = a + 1; b < n; ++b) {
			if (g_opts.corner && Dp[a][b] != MISSING && Dp[a][b] != M) continue; // lemme du coin
			std::fill(used.begin(), used.end(), 0);
			std::fill(pos.begin(), pos.end(), -1);
			s[0] = a; pos[a] = 0; used[a] = 1;
			mx[0][0] = -1;
			if (place(1, b)) return true;
			if (aborted) return false;
		}
	return false;
}

// --- recherche lampe de poche -------------------------------------------------------

enum class Oracle { Brute, Corner };

struct Result {
	std::vector<Pres> leaves;
	long calls = 0;
	bool aborted = false;
};

Result flashlight(const Matrix& D, Oracle o, Stats& st, long nodeLimit = -1) {
	int n = D.size();
	std::vector<std::pair<int, int>> Z;
	std::set<Dist> Wset;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) {
			if (D[i][j] == MISSING) Z.push_back({i, j});
			else Wset.insert(D[i][j]);
		}
	std::vector<Dist> W(Wset.begin(), Wset.end());
	Dist m = W[0];
	Result R;
	Pres pres;
	auto check = [&]() {
		++R.calls;
		++st.calls;
		if (o == Oracle::Brute) return realizableBrute(D, pres, m);
		Stats loc;
		bool r = realizableCorner(D, pres, m, loc, nodeLimit);
		st.psRejected += loc.psRejected;
		st.nodes += loc.nodes;
		if (nodeLimit >= 0 && loc.nodes > nodeLimit) R.aborted = true;
		return r;
	};
	std::function<void(size_t)> dfs = [&](size_t k) {
		if (R.aborted) return;
		if (k == Z.size()) { R.leaves.push_back(pres); return; }
		for (Dist v : W) {
			pres[Z[k]] = v;
			if (check()) dfs(k + 1);
			pres.erase(Z[k]);
		}
	};
	if (check()) dfs(0);
	return R;
}

Matrix toMatrix(const Matrix& D, const Pres& pres) { return prescribed(D, pres); }

std::set<Matrix> truthByBrute(const Matrix& D) {
	std::set<Matrix> T;
	std::vector<int> s(D.size());
	std::iota(s.begin(), s.end(), 0);
	do {
		if (critN(s, D)) {
			Matrix H = leastCompletion(s, D);
			for (size_t i = 0; i < D.size(); ++i) H[i][i] = 0;
			T.insert(H);
		}
	} while (std::next_permutation(s.begin(), s.end()));
	return T;
}

struct Case { int fam, n, h, inst; };

int main(int argc, char** argv) {
	bool onlyAblation = argc > 1 && std::string(argv[1]) == "ablation";
	using clk = std::chrono::steady_clock;
	std::mt19937 rng(11);
	if (!onlyAblation) {
	std::printf("== validation : oracle coin d'abord + PSTree C++ contre force brute ==\n");
	std::printf("famille       n trous | inst | d̂ identiques | appels brute  appels coin | rejets PSTree | nœuds/appel\n");
	for (int fam = 0; fam < 2; ++fam)
		for (int n = 4; n <= 7; ++n)
			for (int h = 1; h <= 4; ++h) {
				int inst = 20, same = 0;
				long cb = 0, cc = 0;
				Stats sc;
				for (int t = 0; t < inst; ++t) {
					Matrix D = punch(fam == 0 ? randomRobinson(n, 2, rng) : randomUltrametric(n, rng), h, rng);
					Stats sb, s2;
					Result rb = flashlight(D, Oracle::Brute, sb);
					Result rc = flashlight(D, Oracle::Corner, s2);
					std::set<Matrix> truth = truthByBrute(D), fb, fc;
					for (auto& p : rb.leaves) fb.insert(toMatrix(D, p));
					for (auto& p : rc.leaves) fc.insert(toMatrix(D, p));
					same += (fb == truth && fc == truth && rc.leaves.size() == truth.size());
					cb += rb.calls; cc += rc.calls;
					sc.psRejected += s2.psRejected; sc.nodes += s2.nodes;
				}
				std::printf("%-12s %2d %5d | %4d | %12d | %12.1f %12.1f | %13ld | %10.1f\n",
						fam == 0 ? "Robinson" : "ultramétr.", n, h, inst, same, (double)cb / inst,
						(double)cc / inst, sc.psRejected, (double)sc.nodes / std::max(cc, 1L));
			}
	std::printf("\n== passage à l'échelle : oracle coin d'abord + PSTree C++ ==\n");
	std::printf("famille       n trous | inst | terminées | #d̂ moy  max | appels moy | rejets PSTree | nœuds/appel | temps moy (s)  max\n");
	const long LIMIT = 20'000'000;  // nœuds par appel d'oracle avant abandon
	std::vector<Case> cases = {
		{1, 10, 4, 5}, {1, 10, 8, 5}, {1, 12, 4, 5}, {1, 12, 8, 5}, {1, 16, 4, 5}, {1, 16, 8, 5}, {1, 20, 8, 3},
		{0, 20, 10, 3}, {0, 30, 20, 3}, {0, 40, 20, 3}};
	for (auto c : cases) {
		long nd = 0, mxd = 0, calls = 0, rej = 0, nodes = 0;
		int done = 0;
		double tsum = 0, tmax = 0;
		for (int t = 0; t < c.inst; ++t) {
			Matrix D = punch(c.fam == 0 ? randomRobinson(c.n, 2, rng) : randomUltrametric(c.n, rng), c.h, rng);
			Stats st;
			auto t0 = clk::now();
			Result r = flashlight(D, Oracle::Corner, st, LIMIT);
			double dt = std::chrono::duration<double>(clk::now() - t0).count();
			tsum += dt; tmax = std::max(tmax, dt);
			if (!r.aborted) {
				++done;
				nd += r.leaves.size();
				mxd = std::max<long>(mxd, r.leaves.size());
			}
			calls += st.calls; rej += st.psRejected; nodes += st.nodes;
		}
		std::printf("%-12s %2d %5d | %4d | %9d | %6.2f %4ld | %10.1f | %13ld | %11.1f | %13.3f %6.2f\n",
				c.fam == 0 ? "Robinson" : "ultramétr.", c.n, c.h, c.inst, done, (double)nd / std::max(done, 1), mxd,
				(double)calls / c.inst, rej, (double)nodes / std::max(calls, 1L), tsum / c.inst, tmax);
		std::fflush(stdout);
	}
	}
	std::printf("\n== ablation : nœuds par appel et temps, une composante retirée à la fois ==\n");
	std::printf("famille       n trous | variante              | terminées | nœuds/appel | temps moy (s)\n");
	struct Var { const char* name; Opts o; };
	std::vector<Var> vars = {{"complet", {}}, {"second seuil étape 7", {true, 1, true, true}},
			{"sans coin", {false, 2, true, true}}, {"sans second seuil", {true, 0, true, true}},
			{"sans jumeaux", {true, 2, false, true}}, {"sans PSTree", {true, 2, true, false}}};
	std::vector<Case> abl = {{1, 12, 8, 5}, {1, 14, 6, 5}, {0, 20, 10, 3}};
	for (auto c : abl) {
		std::vector<Matrix> Ds;
		for (int t = 0; t < c.inst; ++t)
			Ds.push_back(punch(c.fam == 0 ? randomRobinson(c.n, 2, rng) : randomUltrametric(c.n, rng), c.h, rng));
		for (auto& v : vars) {
			g_opts = v.o;
			long calls = 0, nodes = 0;
			int done = 0;
			double tsum = 0;
			for (auto& D : Ds) {
				Stats st;
				auto t0 = clk::now();
				Result r = flashlight(D, Oracle::Corner, st, 2'000'000);
				tsum += std::chrono::duration<double>(clk::now() - t0).count();
				done += !r.aborted;
				calls += st.calls; nodes += st.nodes;
			}
			std::printf("%-12s %2d %5d | %-21s | %6d/%-2d | %11.1f | %13.3f\n", c.fam == 0 ? "Robinson" : "ultramétr.",
					c.n, c.h, v.name, done, c.inst, (double)nodes / std::max(calls, 1L), tsum / c.inst);
			std::fflush(stdout);
		}
	}
	g_opts = Opts{};
	return 0;
}
