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
//   ./build/flashlight_ps count > experiments/cpp/flashlight_ps_count.out   (estimation de N, étape 9)
//   ./build/flashlight_ps compare > experiments/cpp/flashlight_ps_compare.out   (contre completion_union, étape 12)

#include <pctree/PCTree.h>
#include <pctree/PSTree.h>

#include <algorithm>
#include <chrono>
#include <cmath>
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

// --- comparaison avec l'approche combinatoire (étape 12) --------------------------
// Port C++ de completion_union (deps/robinson/experiments/pqtree/pqtrees.jl), la
// reconnaissance du papier précédent : chaque entrée manquante parcourt ses valeurs
// candidates (valeurs connues des lignes de sa composante et, dans chaque intervalle,
// autant de points que la composante a d'inconnues) ; les boules d'une ligne entrent
// dans le PQ-tree dès que la ligne est complète, une branche s'arrête quand l'arbre
// devient vide, et les arbres des feuilles sont dédoublonnés (identifiant canonique).

struct CUResult {
	long branches = 0;
	double log10product = 0;
	size_t trees = 0;
	bool aborted = false;
};

CUResult completionUnion(const Matrix& D, long branchLimit) {
	using pc_tree::PCNode;
	using pc_tree::PCTree;
	int n = D.size();
	std::vector<std::pair<int, int>> vars;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j)
			if (D[i][j] == MISSING) vars.push_back({i, j});
	int nv = vars.size();
	std::vector<std::vector<double>> E(n, std::vector<double>(n));
	for (int i = 0; i < n; ++i)
		for (int j = 0; j < n; ++j) E[i][j] = D[i][j] == MISSING ? NAN : (double)D[i][j];
	std::vector<int> lastrow(n, -1);
	for (int k = 0; k < nv; ++k) {
		lastrow[vars[k].first] = std::max(lastrow[vars[k].first], k);
		lastrow[vars[k].second] = std::max(lastrow[vars[k].second], k);
	}
	// candidate values (candidate_values of pqtrees.jl)
	std::vector<std::vector<double>> cands(nv);
	CUResult R;
	for (int v = 0; v < nv; ++v) {
		std::set<int> comp{v};
		bool grew = true;
		auto touches = [&](int a, int b) {
			return vars[a].first == vars[b].first || vars[a].first == vars[b].second ||
					vars[a].second == vars[b].first || vars[a].second == vars[b].second;
		};
		while (grew) {
			grew = false;
			for (int w = 0; w < nv; ++w)
				if (!comp.count(w))
					for (int u : comp)
						if (touches(w, u)) { comp.insert(w); grew = true; break; }
		}
		std::set<int> rows;
		for (int w : comp) { rows.insert(vars[w].first); rows.insert(vars[w].second); }
		std::set<double> known;
		for (int x : rows)
			for (int y = 0; y < n; ++y)
				if (D[x][y] != MISSING && x != y) known.insert(D[x][y]);
		std::vector<double> kv(known.begin(), known.end());
		if (kv.empty()) kv.push_back(0);
		int b = comp.size();
		std::vector<double> edges{kv.front() - 1};
		edges.insert(edges.end(), kv.begin(), kv.end());
		edges.push_back(kv.back() + 1);
		std::set<double> c(kv.begin(), kv.end());
		for (size_t g = 0; g + 1 < edges.size(); ++g)
			for (int t = 1; t <= b; ++t) c.insert(edges[g] + (edges[g + 1] - edges[g]) * t / (b + 1));
		cands[v].assign(c.begin(), c.end());
		R.log10product += std::log10((double)cands[v].size());
	}
	// linear orders of n elements = cyclic orders of n + 1 leaves (dummy n)
	auto rowBalls = [&](int x) {
		std::vector<std::vector<int>> B;
		std::set<double> vals;
		for (int y = 0; y < n; ++y) vals.insert(E[x][y]);
		for (double r : vals) {
			std::vector<int> S;
			for (int y = 0; y < n; ++y)
				if (E[x][y] <= r) S.push_back(y);
			if (S.size() >= 2 && (int)S.size() < n) B.push_back(S);
		}
		return B;
	};
	auto addBalls = [&](PCTree& T, std::vector<PCNode*>& leaf, int x) {
		for (auto& S : rowBalls(x)) {
			std::vector<PCNode*> L;
			for (int y : S) L.push_back(leaf[y]);
			if (!T.makeConsecutive(L)) return false;
		}
		return true;
	};
	std::vector<PCNode*> leaf0;
	PCTree base(n + 1, &leaf0);
	for (int x = 0; x < n; ++x)
		if (lastrow[x] < 0 && !addBalls(base, leaf0, x)) return R;   // not Robinson on the complete rows
	std::set<std::string> trees;
	std::function<void(int, PCTree&, std::vector<PCNode*>&)> explore = [&](int k, PCTree& T, std::vector<PCNode*>& leaf) {
		if (R.aborted) return;
		if (k == nv) { trees.insert(T.uniqueID()); return; }
		auto [i, j] = vars[k];
		for (double a : cands[k]) {
			if (++R.branches > branchLimit) { R.aborted = true; break; }
			E[i][j] = E[j][i] = a;
			pc_tree::PCTreeNodeArray<PCNode*> map(T);
			PCTree C(T, map, true);
			std::vector<PCNode*> leafC(n + 1);
			for (int x = 0; x <= n; ++x) leafC[x] = map[leaf[x]];
			bool ok = true;
			for (int x = 0; x < n && ok; ++x)
				if (lastrow[x] == k) ok = addBalls(C, leafC, x);
			if (ok) explore(k + 1, C, leafC);
		}
		E[i][j] = E[j][i] = NAN;
	};
	explore(0, base, leaf0);
	R.trees = trees.size();
	return R;
}

// Énumération des orientations des S-nodes (frontier de experiments/pstree.jl) :
// pivot p de ligne complète, PSTree (lignes insérées, inferLocal), puis pour chacune
// des 2^(s-1) orientations des secteurs, fusion par rang de d(p,·) de chaque côté,
// groupes d'égalité dans tous les ordres, filtre des boules des lignes complètes,
// et test (n) de chaque ordre obtenu. Inapplicable sans ligne complète.
struct SNResult {
	bool applicable = true, found = false, aborted = false;
	int sectors = 0;
	double orientations = 0;
	long orders = 0, completable = 0;
};

SNResult snodeEnumerate(const Matrix& D, long orderLimit) {
	SNResult R;
	int n = D.size(), p = -1;
	std::vector<int> complete;
	for (int x = 0; x < n; ++x) {
		bool c = true;
		for (int y = 0; y < n; ++y) c &= y == x || D[x][y] != MISSING;
		if (c) { complete.push_back(x); if (p < 0) p = x; }
	}
	if (p < 0) { R.applicable = false; return R; }
	PSTree T(D, p);
	bool ok = T.insertAllRows();
	if (ok) { T.inferLocal(true); ok = T.insertAllRows(); }
	if (!ok || T.contradiction()) return R;
	auto S = T.sectors();
	R.sectors = S.size();
	if (R.sectors > 40) { R.aborted = true; return R; }
	R.orientations = std::ldexp(1.0, std::max(R.sectors - 1, 0));
	auto ballsOk = [&](const std::vector<int>& s) {
		for (int q : complete)
			for (int i = 0; i < n; ++i)
				for (int k = i + 2; k < n; ++k) {
					Dist m = std::max(D[q][s[i]], D[q][s[k]]);
					for (int j = i + 1; j < k; ++j)
						if (D[q][s[j]] > m) return false;
				}
		return true;
	};
	auto groupsOf = [&](std::vector<int> side) {   // tie groups by d(p,·), nearest first
		std::sort(side.begin(), side.end(), [&](int a, int b) { return D[p][a] != D[p][b] ? D[p][a] < D[p][b] : a < b; });
		std::vector<std::vector<int>> G;
		for (int x : side) {
			if (G.empty() || D[p][G.back()[0]] != D[p][x]) G.push_back({});
			G.back().push_back(x);
		}
		return G;
	};
	long long nOr = 1LL << std::max(R.sectors - 1, 0);
	for (long long bits = 0; bits < nOr && !R.aborted; ++bits) {
		std::vector<int> L, Rr;
		for (int i = 0; i < R.sectors; ++i) {
			int o = i == 0 ? 0 : (bits >> (i - 1)) & 1;
			for (auto [x, side] : S[i]) ((side ^ o) == 0 ? Rr : L).push_back(x);
		}
		auto GL = groupsOf(L), GR = groupsOf(Rr);
		std::vector<std::vector<int>> G(GL);
		G.insert(G.end(), GR.begin(), GR.end());
		int nl = GL.size();
		std::function<void(size_t)> rec = [&](size_t g) {
			if (R.aborted) return;
			if (g == G.size()) {
				if (++R.orders > orderLimit) { R.aborted = true; return; }
				std::vector<int> s;
				for (int a = nl - 1; a >= 0; --a)
					for (int k = (int)G[a].size() - 1; k >= 0; --k) s.push_back(G[a][k]);
				s.push_back(p);
				for (size_t a = nl; a < G.size(); ++a)
					for (int x : G[a]) s.push_back(x);
				if (ballsOk(s) && critN(s, D)) { ++R.completable; R.found = true; }
				return;
			}
			std::sort(G[g].begin(), G[g].end());
			do { rec(g + 1); } while (!R.aborted && std::next_permutation(G[g].begin(), G[g].end()));
		};
		rec(0);
	}
	return R;
}

void compareMode() {
	std::mt19937 rng(2027);
	using clk = std::chrono::steady_clock;
	const long BR = 2'000'000;     // branches de completion_union avant abandon
	const long ND = 20'000'000;    // nœuds par appel d'oracle avant abandon
	const long SNL = 5'000'000;    // ordres de frontière testés par les S-nodes avant abandon
	std::printf("== mêmes instances : completion_union (PQ-trees, énumération des complétions), orientations des S-nodes, et lampe de poche (coin + second seuil + PSTree) ==\n");
	std::printf("(S-nodes : abandon au-delà de 5·10^6 ordres de frontière ; temps moyen sur les instances avec une ligne complète, abandons compris)\n");
	std::printf("(lg = log10 ; « finies » = terminées par les deux ; abandons CU au-delà de 2·10^6 branches, FL au-delà de 2·10^7 nœuds par appel ;\n");
	std::printf(" colonnes du milieu : moyennes sur les instances finies ; deux dernières : temps moyens sur toutes les instances, abandons compris)\n");
	std::printf("famille       n trous | inst finies accord | ab.CU ab.FL | lg cand.  branches CU  arbres CU  temps CU (s) | #d̂   appels  nœuds/appel  temps FL (s) | rapport temps | CU tout (s) FL tout (s)\n");
	struct C { int fam, n, h, inst; };
	std::vector<C> cs = {
		{2, 6, 3, 20}, {2, 6, 6, 20}, {2, 7, 6, 20},
		{0, 8, 2, 10}, {0, 8, 4, 10}, {0, 12, 4, 10}, {0, 12, 6, 10}, {0, 16, 6, 5}, {0, 20, 6, 5}, {0, 20, 8, 5},
		{1, 8, 2, 10}, {1, 8, 4, 10}, {1, 12, 4, 10}, {1, 12, 6, 10}, {1, 16, 4, 5}, {1, 16, 6, 5}};
	for (auto c : cs) {
		int done = 0, agree = 0, cuAb = 0, flAb = 0, snNA = 0, snAb = 0, snAgree = 0, snDone = 0;
		double tSNall = 0, snOrders = 0, snSect = 0, tRec = 0;
		int recAgree = 0;
		double lc = 0, tCU = 0, tFL = 0, br = 0, tr = 0, nd = 0, calls = 0, nodes = 0, tFLall = 0, tCUall = 0;
		for (int t = 0; t < c.inst; ++t) {
			Matrix D0;
			if (c.fam == 0) D0 = randomRobinson(c.n, 2, rng);
			else if (c.fam == 1) D0 = randomUltrametric(c.n, rng);
			else {
				D0.assign(c.n, std::vector<Dist>(c.n, 0));
				for (int i = 0; i < c.n; ++i)
					for (int j = i + 1; j < c.n; ++j) D0[i][j] = D0[j][i] = std::uniform_int_distribution<int>(1, 4)(rng);
			}
			Matrix D = punch(D0, c.h, rng);
			auto t0 = clk::now();
			CUResult cu = completionUnion(D, BR);
			double dcu = std::chrono::duration<double>(clk::now() - t0).count();
			Stats st;
			t0 = clk::now();
			Result fl = flashlight(D, Oracle::Corner, st, ND);
			double dfl = std::chrono::duration<double>(clk::now() - t0).count();
			t0 = clk::now();
			Stats sr;
			bool rec = realizableCorner(D, Pres{}, minKnown(D), sr, ND);   // reconnaissance seule : un appel d'oracle
			tRec += std::chrono::duration<double>(clk::now() - t0).count();
			if (!fl.aborted) recAgree += rec == !fl.leaves.empty();
			t0 = clk::now();
			SNResult sn = snodeEnumerate(D, SNL);
			double dsn = std::chrono::duration<double>(clk::now() - t0).count();
			if (!sn.applicable) ++snNA;
			else {
				tSNall += dsn; snAb += sn.aborted;
				if (!sn.aborted) {
					++snDone; snOrders += sn.orders; snSect += sn.sectors;
					if (!fl.aborted) snAgree += sn.found == !fl.leaves.empty();
				}
			}
			cuAb += cu.aborted; flAb += fl.aborted; tFLall += dfl; tCUall += dcu;
			if (cu.aborted || fl.aborted) continue;
			++done;
			agree += (cu.trees > 0) == !fl.leaves.empty();
			lc += cu.log10product; br += cu.branches; tr += cu.trees; tCU += dcu;
			nd += fl.leaves.size(); calls += st.calls; nodes += st.nodes; tFL += dfl;
		}
		const char* fam = c.fam == 0 ? "Robinson" : c.fam == 1 ? "ultramétr." : "quelconque";
		double d = std::max(done, 1);
		std::printf("%-12s %2d %5d | %4d %6d %6d | %4d %4d | %8.2f %12.0f %10.2f %13.4f | %5.2f %7.1f %12.1f %13.4f | %8.1f | %10.3f %10.4f\n",
				fam, c.n, c.h, c.inst, done, agree, cuAb, flAb, lc / d, br / d, tr / d, tCU / d, nd / d, calls / d,
				nodes / std::max(calls, 1.0), tFL / d, tCU / std::max(tFL, 1e-9), tCUall / c.inst, tFLall / c.inst);
		int snApp = c.inst - snNA;
		std::printf("%-12s %2d %5d |   S-nodes : sans ligne complète %d/%d ; abandons %d/%d ; accord %d/%d ; secteurs %.1f ; ordres testés %.0f ; temps %.4f s\n",
				fam, c.n, c.h, snNA, c.inst, snAb, snApp, snAgree, snDone, snSect / std::max(snDone, 1),
				snOrders / std::max(snDone, 1), tSNall / std::max(snApp, 1));
		std::printf("%-12s %2d %5d |   reconnaissance seule (un appel d'oracle coin + second seuil) : accord %d/%d ; temps %.5f s\n",
				fam, c.n, c.h, recAgree, c.inst - flAb, tRec / c.inst);
		std::fflush(stdout);
	}
}

// Estimation de N = #d̂ (étape 9) : comparaison de 1 + b|W|N appels avec |W|^b.
// r_p = nombre de valeurs prises par d̂(p) sur les feuilles ; N ≤ ∏ r_p.
// ρ = nombre moyen de valeurs distinctes connues par ligne (paliers d'une ligne).
void countMode() {
	std::mt19937 rng(2026);
	std::printf("== estimation de N = #d̂ : 1 + b|W|N appels contre |W|^b complétions ==\n");
	std::printf("(moyennes géométriques sur les instances terminées ; lg = log10)\n");
	std::printf("famille       n trous | inst | |W|  ρ ligne | N moy   max  N géo | ∏r_p géo  r_p moy | lg|W|^b  lg(1+b|W|N)  lg appels | gain lg\n");
	struct C { int fam, n, h, inst, inc; };
	std::vector<C> cs = {
		{1, 10, 2, 10, 0}, {1, 10, 4, 10, 0}, {1, 10, 6, 10, 0}, {1, 10, 8, 10, 0}, {1, 10, 10, 10, 0}, {1, 10, 12, 10, 0},
		{1, 12, 4, 10, 0}, {1, 12, 8, 10, 0}, {1, 12, 12, 6, 0},
		{0, 12, 4, 10, 1}, {0, 12, 8, 10, 1}, {0, 12, 12, 10, 1}, {0, 12, 16, 10, 1},
		{0, 20, 5, 10, 2}, {0, 20, 10, 10, 2}, {0, 20, 20, 10, 2}, {0, 20, 40, 5, 2},
		{0, 20, 10, 10, 1}, {0, 20, 20, 10, 1}, {0, 20, 40, 5, 1}};
	for (auto c : cs) {
		int done = 0;
		double sW = 0, sRho = 0, lN = 0, lProd = 0, sR = 0, lWb = 0, lBd = 0, lCalls = 0, sN = 0;
		long mxN = 0;
		int nR = 0;
		for (int t = 0; t < c.inst; ++t) {
			Matrix D0 = c.fam == 0 ? randomRobinson(c.n, c.inc, rng) : randomUltrametric(c.n, rng);
			Matrix D = punch(D0, c.h, rng);
			Stats st;
			Result r = flashlight(D, Oracle::Corner, st, 2'000'000);
			if (r.aborted || r.leaves.empty()) continue;
			++done;
			std::set<Dist> Wset;
			double rho = 0;
			for (int i = 0; i < c.n; ++i) {
				std::set<Dist> row;
				for (int j = 0; j < c.n; ++j)
					if (j != i && D[i][j] != MISSING) { row.insert(D[i][j]); Wset.insert(D[i][j]); }
				rho += row.size();
			}
			double W = Wset.size(), N = r.leaves.size();
			std::map<std::pair<int, int>, std::set<Dist>> vals;
			for (auto& L : r.leaves)
				for (auto& [p, v] : L) vals[p].insert(v);
			double prod = 1;
			for (auto& [p, vs] : vals) { prod *= vs.size(); sR += vs.size(); ++nR; }
			sW += W; sRho += rho / c.n; sN += N; mxN = std::max<long>(mxN, (long)N);
			lN += std::log10(N); lProd += std::log10(prod);
			lWb += c.h * std::log10(W); lBd += std::log10(1 + c.h * W * N); lCalls += std::log10((double)r.calls);
		}
		if (!done) { std::printf("%-12s %2d %5d | aucune instance terminée\n", c.fam == 0 ? "Robinson" : "ultramétr.", c.n, c.h); continue; }
		double d = done;
		char fam[32];
		std::snprintf(fam, sizeof fam, "%s", c.fam == 0 ? (c.inc == 1 ? "Robinson+1" : "Robinson+2") : "ultramétr.");
		std::printf("%-12s %2d %5d | %4d | %4.1f %7.1f | %5.1f %5ld %6.2f | %8.2f %8.2f | %7.2f %12.2f %10.2f | %7.2f\n",
				fam, c.n, c.h, done, sW / d, sRho / d, sN / d, mxN, std::pow(10, lN / d), std::pow(10, lProd / d),
				sR / std::max(nR, 1), lWb / d, lBd / d, lCalls / d, (lWb - lCalls) / d);
		std::fflush(stdout);
	}
}

int main(int argc, char** argv) {
	if (argc > 1 && std::string(argv[1]) == "count") { countMode(); return 0; }
	if (argc > 1 && std::string(argv[1]) == "compare") { compareMode(); return 0; }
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
