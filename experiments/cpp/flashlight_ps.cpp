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
//   ./build/flashlight_ps lift > experiments/cpp/flashlight_ps_lift.out   (motifs relevés, étape 18)
//   ./build/flashlight_ps fiedler > experiments/cpp/flashlight_ps_fiedler.out   (Fiedler + relevé, étape 19)
//   ./build/flashlight_ps versus > experiments/cpp/flashlight_ps_versus.out   (tableau avant / relevé, étape 21)
//   ./build/flashlight_ps versus matrice.txt [sim]   (même comparaison sur une matrice ; m ou NA = trou)
//   ./build/flashlight_ps compare > experiments/cpp/flashlight_ps_compare.out   (contre completion_union, étape 12)

#include <pctree/PCTree.h>
#include <pctree/PSTree.h>

#include "fiedler_order.h"
#include "lifted_patterns.h"
#include "tree_certificate.h"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <functional>
#include <map>
#include <memory>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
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
// B (facultatif) : B[x][y] = éléments encore possibles entre x et y (lifted_patterns.h), qui
// restreignent le placement ; found (facultatif) reçoit l'ordre trouvé.
using Between = std::vector<std::vector<uint64_t>>;
bool realizableCorner(const Matrix& D, const Pres& pres, Dist m, Stats& st, long nodeLimit = -1,
		const Between* B = nullptr, std::vector<int>* found = nullptr) {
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
			if (ok && found) *found = s;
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
			// Motifs relevés : ce qui est placé après σ_i doit pouvoir être entre σ_i et y,
			// pour y = x et pour tout y restant ; les restants, entre σ_i et b.
			if (B && ok) {
				uint64_t after = 0, rem = 0;
				for (int y = 0; y < n; ++y)
					if (!used[y] && y != x && y != b) rem |= 1ULL << y;
				for (int i = k; i >= 0 && ok; --i) {
					const auto& Bi = (*B)[s[i]];
					if ((after | rem) & ~Bi[b]) ok = false;
					if (i < k && ((after & ~(1ULL << x)) & ~Bi[x])) ok = false;
					for (uint64_t r = rem; r && ok; r &= r - 1)
						if (after & ~Bi[__builtin_ctzll(r)]) ok = false;
					after |= 1ULL << s[i];
				}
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
			if (B && __builtin_popcountll((*B)[a][b]) != n - 2) continue;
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

// --- recherche relevée (étape 18) -----------------------------------------------------
// Même arbre que flashlight (mêmes trous, mêmes valeurs, donc mêmes feuilles), mais une
// prescription n'arrive à l'oracle que si elle n'est tranchée ni par un certificat relevé
// (« non », valable pour tous les ordres), ni par un ordre déjà trouvé (« oui »).

struct LiftOpts {
	bool cache = true;   //!< « oui » sans oracle : un ordre déjà trouvé réalise la prescription
	bool lift = true;    //!< certificats relevés, bornes de d̂(p), ordre unique
	bool guide = true;   //!< les motifs restants restreignent aussi le placement de l'oracle
};

struct LiftStats {
	long candidates = 0;  //!< prescriptions que flashlight soumettrait à l'oracle (racine comprise)
	long cut = 0;         //!< dont : coupées par un certificat relevé
	long cached = 0;      //!< dont : réalisées par un ordre connu
	long unique = 0;      //!< nœuds où il ne reste qu'un ordre
	long orderNo = 0;     //!< « non » lus sur l'unique ordre restant
	std::vector<std::vector<Dist>> missed; //!< ces prescriptions, dans l'ordre des trous
	long oracleNo = 0;    //!< « non » de l'oracle : certificats manqués par le relevé
};

//! Plus petite complétion le long de s sur les trous Z, en O(n²) ; ok = false si (n) échoue
//! (un résultat vide veut seulement dire qu'il n'y a pas de trou).
std::vector<Dist> leastOnHoles(const std::vector<int>& s, const Matrix& D, Dist m,
		const std::vector<std::pair<int, int>>& Z, bool* ok = nullptr) {
	if (ok) *ok = true;
	int n = s.size();
	Matrix mx(n, std::vector<Dist>(n, m));
	std::vector<int> pos(n);
	for (int i = 0; i < n; ++i) pos[s[i]] = i;
	for (int len = 1; len < n; ++len)
		for (int i = 0; i + len < n; ++i) {
			int j = i + len;
			Dist in = len > 1 ? std::max(mx[i][j - 1], mx[i + 1][j]) : m;
			Dist v = D[s[i]][s[j]];
			if (v != MISSING && v < in) { if (ok) *ok = false; return {}; }
			mx[i][j] = v != MISSING ? v : in;
		}
	std::vector<Dist> r;
	for (auto [x, y] : Z) r.push_back(mx[std::min(pos[x], pos[y])][std::max(pos[x], pos[y])]);
	return r;
}

Result flashlightLifted(const Matrix& D, Stats& st, LiftStats& ls, LiftOpts o = {}, long nodeLimit = -1) {
	int n = D.size();
	std::vector<std::pair<int, int>> Z;
	std::set<Dist> Wset;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) {
			if (D[i][j] == MISSING) Z.push_back({i, j});
			else Wset.insert(D[i][j]);
		}
	std::vector<Dist> W(Wset.begin(), Wset.end());
	Dist m = W[0], M = W.back();
	Result R;
	Pres pres;
	std::vector<Dist> cur;                  // valeurs prescrites, dans l'ordre de Z
	std::vector<std::vector<Dist>> known;   // d̂_σ des ordres trouvés
	std::unique_ptr<lifted::Lift<Dist>> L;
	if (o.lift && n >= 4) L = std::make_unique<lifted::Lift<Dist>>(D, MISSING);
	auto agrees = [&](const std::vector<Dist>& h) { return std::equal(cur.begin(), cur.end(), h.begin()); };
	auto realizable = [&]() {
		if (o.cache)
			for (auto it = known.rbegin(); it != known.rend(); ++it)
				if (agrees(*it)) { ++ls.cached; return true; }
		++R.calls; ++st.calls;
		Stats loc;
		std::vector<int> s;
		bool r = realizableCorner(D, pres, m, loc, nodeLimit, L && o.guide ? &L->between() : nullptr, &s);
		st.psRejected += loc.psRejected; st.nodes += loc.nodes;
		if (nodeLimit >= 0 && loc.nodes > nodeLimit) R.aborted = true;
		if (r && o.cache) known.push_back(leastOnHoles(s, D, m, Z));
		if (!r) { ++ls.oracleNo; ls.missed.push_back(cur); }
		return r;
	};
	// Le nœud courant n'est pas réfuté par le relevé : explore son sous-arbre.
	std::function<void()> visit = [&]() {
		if (R.aborted) return;
		if (L && L->decided()) { // un seul ordre possible : au plus une feuille, lue directement
			++ls.unique;
			bool ok;
			auto h = leastOnHoles(L->order(), D, m, Z, &ok);
			if (!ok || !agrees(h)) { ++ls.orderNo; return; }
			Pres leaf;
			for (size_t i = 0; i < Z.size(); ++i) leaf[Z[i]] = h[i];
			R.leaves.push_back(leaf);
			return;
		}
		if (!realizable()) return;
		size_t k = cur.size();
		if (k == Z.size()) { R.leaves.push_back(pres); return; }
		auto [x, y] = Z[k];
		auto [lo, hi] = L ? L->range(x, y, m, M) : std::pair<Dist, Dist>{m, M};
		for (Dist v : W) {
			++ls.candidates;
			if (L && (v < lo || v > hi || (v != m && !L->witnessPossible(x, y, v)))) { ++ls.cut; continue; }
			size_t mark = L ? L->mark() : 0;
			pres[Z[k]] = v; cur.push_back(v);
			if (!L || L->prescribe(x, y, v, m)) visit();
			else ++ls.cut;
			if (L) L->undo(mark, x, y);
			pres.erase(Z[k]); cur.pop_back();
		}
	};
	++ls.candidates;
	if (L && L->contradiction()) ++ls.cut;
	else visit();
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

// Paires connues échangées au hasard : instances en général non Robinson (« non » à la racine).
Matrix perturb(Matrix D, int swaps, std::mt19937& rng) {
	int n = D.size();
	std::uniform_int_distribution<int> u(0, n - 1);
	for (int t = 0, tries = 0; t < swaps && tries < 1000; ++tries) { // borné : valeurs toutes égales
		int a = u(rng), b = u(rng), c = u(rng), d = u(rng);
		if (a == b || c == d || D[a][b] == MISSING || D[c][d] == MISSING || D[a][b] == D[c][d]) continue;
		std::swap(D[a][b], D[c][d]);
		D[b][a] = D[a][b]; D[d][c] = D[c][d];
		++t;
	}
	return D;
}

const char* famName(int f) {
	const char* names[] = {"Robinson+2", "ultramétr.", "quelconque", "Robinson+1", "perturbée"};
	return names[f];
}

Matrix instance(int fam, int n, int h, std::mt19937& rng) {
	if (fam == 1) return punch(randomUltrametric(n, rng), h, rng);
	if (fam == 3) return punch(randomRobinson(n, 1, rng), h, rng);
	if (fam == 4) return perturb(punch(randomRobinson(n, 2, rng), h, rng), 1, rng);
	if (fam == 0) return punch(randomRobinson(n, 2, rng), h, rng);
	Matrix D(n, std::vector<Dist>(n, 0));
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) D[i][j] = D[j][i] = std::uniform_int_distribution<int>(1, 4)(rng);
	return punch(D, h, rng);
}

std::set<Matrix> leafSet(const Matrix& D, const Result& r) {
	std::set<Matrix> S;
	for (auto& p : r.leaves) S.insert(toMatrix(D, p));
	return S;
}

// Reconnaissance seule (un ordre existe-t-il ?), jusqu'à des taux de trous où le relevé ne
// tranche plus à la racine : appel racine de l'étape 8 contre relevé puis oracle guidé.
void recognitionMode(int only = -1) {
	using clk = std::chrono::steady_clock;
	std::printf("\n== reconnaissance seule : appel racine de l'étape 8 (A) contre relevé à la racine puis oracle guidé (D) ==\n");
	std::printf("(coupées / ordre unique : instances tranchées sans oracle ; indécis = %% de triplets non décidés après propagation ;\n");
	std::printf(" abandon au-delà de 10^5 nœuds, temps d'abandon compris ; relevé = temps de la propagation racine)\n");
	std::printf("famille       n trous  %%trous inst | oui/fin A  oui/fin D accord | coupées  unique  indécis | nœuds A    nœuds D | temps A (ms)   relevé        D |   A/D\n");
	struct C { int fam, n, h, inst; };
	std::vector<C> cs;
	for (int fam : {0, 4})
		for (int n : {20, 30})
			for (int pct : {20, 40, 60, 70, 80, 90}) cs.push_back({fam, n, n * (n - 1) / 2 * pct / 100, 10});
	const long LIMIT = 100'000;
	for (auto c : cs) {
		if (only >= 0 && c.fam != only) continue;
		std::mt19937 rng(7000 * c.n + 10 * c.h + c.fam);
		int yA = 0, fA = 0, yD = 0, fD = 0, agree = 0, both = 0, cut = 0, uniq = 0;
		double tA = 0, tL = 0, tD = 0, nA = 0, nD = 0, und = 0;
		for (int i = 0; i < c.inst; ++i) {
			Matrix D = instance(c.fam, c.n, c.h, rng);
			Dist m = minKnown(D);
			Stats sa, sd;
			auto t0 = clk::now();
			bool a = realizableCorner(D, Pres{}, m, sa, LIMIT);
			tA += std::chrono::duration<double>(clk::now() - t0).count();
			bool endA = a || sa.nodes <= LIMIT - 1;
			t0 = clk::now();
			lifted::Lift<Dist> L(D, MISSING);
			tL += std::chrono::duration<double>(clk::now() - t0).count();
			bool d = false;
			if (L.contradiction()) ++cut;
			else if (L.decided()) { ++uniq; d = critN(L.order(), D); }
			else d = realizableCorner(D, Pres{}, m, sd, LIMIT, &L.between());
			tD += std::chrono::duration<double>(clk::now() - t0).count();
			bool endD = d || sd.nodes <= LIMIT - 1;
			und += L.contradiction() ? 0 : 600.0 * L.undecided() / (c.n * (c.n - 1) * (c.n - 2));
			fA += endA; fD += endD; yA += a; yD += d; nA += sa.nodes; nD += sd.nodes;
			if (endA && endD) { ++both; agree += a == d; }
		}
		double k = c.inst;
		std::printf("%-12s %2d %5d %6d%% %4d | %4d/%-4d %4d/%-4d %3d/%-3d | %7d %7d %7.1f%% | %8.0f %9.0f | %11.2f %8.2f %8.2f | %6.1f\n",
				famName(c.fam), c.n, c.h, (int)std::lround(200.0 * c.h / (c.n * (c.n - 1))), c.inst, yA, fA, yD, fD, agree, both,
				cut, uniq, und / k, nA / k, nD / k, 1000 * tA / k, 1000 * tL / k, 1000 * tD / k, tA / tD);
		std::fflush(stdout);
	}
}

// Étape 18 : la recherche relevée contre la recherche de l'étape 8, mêmes instances.
// only : -1 tout, 9 validation, 8 reconnaissance seule, sinon une famille (pour lancer les familles séparément ; sub : famille pour 8).
void liftMode(int only, int sub) {
	using clk = std::chrono::steady_clock;
	std::mt19937 rng(18);
	if (only == -1 || only == 9) {
	std::printf("== validation : recherche relevée contre force brute (toutes les variantes) ==\n");
	std::printf("famille       n | inst | d̂ identiques, sans doublon | coupées à tort\n");
	std::vector<LiftOpts> all = {{true, true, true}, {true, true, false}, {false, true, true}, {true, false, false}};
	for (int fam : {0, 3, 1, 2, 4})
		for (int n = 4; n <= 7; ++n) {
			int inst = 0, same = 0, wrong = 0;
			for (int h : {1, 2, 3, 4, 5, 6, 0})
				for (int t = 0; t < 20; ++t) {
					if (h > n * (n - 1) / 2 - 3) continue;
					Matrix D = instance(fam, n, h, rng);
					auto truth = truthByBrute(D);
					bool ok = true;
					for (auto o : all) {
						Stats s; LiftStats l;
						Result r = flashlightLifted(D, s, l, o);
						auto S = leafSet(D, r);
						ok &= S == truth && r.leaves.size() == truth.size();
						for (auto& x : truth) wrong += !S.count(x);
					}
					++inst; same += ok;
				}
			std::printf("%-12s %2d | %4d | %27d | %14d\n", famName(fam), n, inst, same, wrong);
			std::fflush(stdout);
		}

	}
	if (only == 9) return;
	if (only == 8) { recognitionMode(sub); return; }
	std::printf("\n== mêmes instances : A = étape 8, B = A + ordres trouvés, C = B + certificats relevés, D = C + placement guidé ==\n");
	std::printf("(moyennes par instance ; prescr. = prescriptions examinées par C et D, coupées = %% réfutées par un certificat relevé ;\n");
	std::printf(" manqués = « non » restés à l'oracle dans D ; fin = instances terminées par A/D, abandon au-delà de 2·10^7 nœuds par appel ;\n");
	std::printf(" A/D = rapport des temps totaux ; accord = mêmes d̂ quand A et D terminent)\n");
	std::printf("famille       n trous inst | fin A/D accord |  #d̂ | prescr. coupées manqués | appels A       B      C      D | nœuds A          D | temps A (ms)       B        C        D  max D |   A/D\n");
	struct C { int fam, n, h, inst; };
	std::vector<C> cs = {
		{0, 20, 10, 10}, {0, 20, 40, 10}, {0, 20, 80, 10}, {0, 20, 114, 5}, {0, 30, 20, 10}, {0, 30, 90, 10}, {0, 40, 20, 5}, {0, 40, 80, 5}, {0, 60, 60, 3},
		{3, 12, 16, 10}, {3, 20, 20, 10}, {3, 20, 40, 10}, {3, 30, 40, 5},
		{4, 20, 10, 10}, {4, 20, 40, 10}, {4, 30, 40, 10}, {4, 40, 80, 5},
		{2, 10, 15, 10}, {2, 12, 30, 10},
		{1, 10, 8, 5}, {1, 12, 8, 5}, {1, 16, 4, 5}, {1, 16, 8, 5}, {1, 20, 8, 3}};
	const long LIMIT = 20'000'000;
	for (auto c : cs) {
		if (only >= 0 && c.fam != only) continue;
		rng.seed(1000 * c.n + 10 * c.h + c.fam); // instances indépendantes des autres lignes
		double t[4] = {}, calls[4] = {}, nodes[4] = {}, nd = 0, cand = 0, cut = 0, miss = 0, mx = 0;
		int done[4] = {}, both = 0, agree = 0;
		for (int i = 0; i < c.inst; ++i) {
			Matrix D = instance(c.fam, c.n, c.h, rng);
			Result r[4];
			for (int v = 0; v < 4; ++v) {
				Stats s; LiftStats l;
				auto t0 = clk::now();
				if (v == 0) r[v] = flashlight(D, Oracle::Corner, s, LIMIT);
				else r[v] = flashlightLifted(D, s, l, LiftOpts{true, v >= 2, v == 3}, LIMIT);
				double dt = 1000 * std::chrono::duration<double>(clk::now() - t0).count();
				t[v] += dt; calls[v] += s.calls; nodes[v] += s.nodes; done[v] += !r[v].aborted;
				if (v == 3) { mx = std::max(mx, dt); cand += l.candidates; cut += l.cut; miss += l.oracleNo; nd += r[v].leaves.size(); }
			}
			if (!r[0].aborted && !r[3].aborted) {
				++both;
				bool same = true;
				for (int v = 1; v < 4; ++v) same &= r[v].aborted || leafSet(D, r[v]) == leafSet(D, r[0]);
				agree += same;
			}
		}
		double k = c.inst;
		std::printf("%-12s %2d %5d %4d | %3d/%-3d %3d/%-3d | %4.1f | %7.1f %6.1f%% %7.1f | %8.1f %7.1f %6.1f %6.1f | %9.0f %9.0f | %11.2f %9.2f %8.2f %8.2f %6.1f | %6.1f\n",
				famName(c.fam), c.n, c.h, c.inst, done[0], done[3], agree, both, nd / k, cand / k, 100 * cut / std::max(cand, 1.0), miss / k,
				calls[0] / k, calls[1] / k, calls[2] / k, calls[3] / k, nodes[0] / k, nodes[3] / k,
				t[0] / k, t[1] / k, t[2] / k, t[3] / k, mx, t[0] / std::max(t[3], 1e-9));
		std::fflush(stdout);
	}
	if (only == -1) recognitionMode();
}

// --- étape 19 : Fiedler propose, le relevé réfute ----------------------------------------

std::vector<std::pair<int, int>> holesOfMatrix(const Matrix& D) {
	std::vector<std::pair<int, int>> Z;
	for (int i = 0; i < (int)D.size(); ++i)
		for (int j = i + 1; j < (int)D.size(); ++j)
			if (D[i][j] == MISSING) Z.push_back({i, j});
	return Z;
}

enum class Proposer { Fiedler, CertifiedSort };

//! Toutes les d̂. Fiedler : ordre spectral réparé + n−2 certificats d'unicité. CertifiedSort : tri
//! dont chaque comparaison est un certificat. Sinon (shortcut = false) recherche relevée complète.
Result enumerateShortcut(const Matrix& D, Proposer p, bool& shortcut) {
	std::vector<int> s;
	Result R;
	if (p == Proposer::Fiedler) {
		s = fiedler::spectralOrder(D, MISSING);
		shortcut = fiedler::repair(s, D, MISSING) == 0 && fiedler::uncertified(s, D, MISSING, true) == 0;
	} else {
		auto st = fiedler::certifiedSort(D, MISSING, s);
		shortcut = st != fiedler::Sort::Undecided;
		if (st == fiedler::Sort::None) return R;
	}
	if (!shortcut) { Stats st; LiftStats ls; return flashlightLifted(D, st, ls, {}, 20'000'000); }
	auto Z = holesOfMatrix(D);
	auto h = leastOnHoles(s, D, minKnown(D), Z);
	Pres leaf;
	for (size_t i = 0; i < Z.size(); ++i) leaf[Z[i]] = h[i];
	R.leaves.push_back(leaf);
	return R;
}

//! Part des inversions entre deux ordres, à renversement près.
double kendall(const std::vector<int>& s, const std::vector<int>& t) {
	int n = s.size(), inv = 0;
	std::vector<int> pos(n);
	for (int i = 0; i < n; ++i) pos[t[i]] = i;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) inv += pos[s[i]] > pos[s[j]];
	int tot = n * (n - 1) / 2;
	return (double)std::min(inv, tot - inv) / tot;
}

// part : -1 tout, 0 validation, 1 d'où vient la décision, 2 ordres de départ, 3 temps.
void fiedlerMode(int part) {
	using clk = std::chrono::steady_clock;
	auto ms = [](clk::time_point a) { return 1000 * std::chrono::duration<double>(clk::now() - a).count(); };
	auto holes = [](int n, int pct) { return (int)std::lround(n * (n - 1) / 2.0 * pct / 100); };
	if (part == -1 || part == 0) {
		std::printf("== validation : Fiedler + certificats d'unicité, et tri certifié, contre force brute ==\n");
		std::printf("famille       n | inst | d̂ identiques | raccourci Fiedler  tri | dont plusieurs ordres vérifiant (n) (doit être 0)\n");
		std::mt19937 rng(19);
		for (int fam : {0, 3, 1, 2, 4})
			for (int n = 4; n <= 7; ++n) {
				int inst = 0, same = 0, sc = 0, sc2 = 0, multi = 0;
				for (int h = 0; h <= 5; ++h)
					for (int t = 0; t < 20; ++t) {
						if (h > n * (n - 1) / 2 - 3) continue;
						Matrix D = instance(fam, n, h, rng);
						bool cut, cut2;
						Result r = enumerateShortcut(D, Proposer::Fiedler, cut);
						Result r2 = enumerateShortcut(D, Proposer::CertifiedSort, cut2);
						auto truth = truthByBrute(D);
						++inst; same += leafSet(D, r) == truth && leafSet(D, r2) == truth; sc += cut; sc2 += cut2;
						if (cut || (cut2 && !r2.leaves.empty())) {
							std::vector<int> s(n);
							std::iota(s.begin(), s.end(), 0);
							int c = 0;
							do c += critN(s, D); while (std::next_permutation(s.begin(), s.end()));
							multi += c != 2;
						}
					}
				std::printf("%-12s %2d | %4d | %12d | %7d %4d | %d\n", famName(fam), n, inst, same, sc, sc2, multi);
			}
	}
	struct C { int fam, n; };
	std::vector<C> cs = {{0, 12}, {0, 20}, {0, 30}, {0, 40}, {3, 20}, {3, 30}, {1, 20}};
	if (part == -1 || part == 1) {
		const int inst = 10;
		std::printf("\n== d'où vient la décision ? (%% moyens, %d instances) ==\n", inst);
		std::printf("(triplets au milieu décidé : 0 = par ses 3 valeurs connues ; 1 = par un quadruplet au moins, sans propagation ; 2 = au point fixe ;\n");
		std::printf(" témoins = quadruplets décidant à eux seuls un triplet consécutif de l'ordre, moyenne et minimum sur les n−2 triplets ;\n");
		std::printf(" mauvaises valeurs d'un trou (≠ d̂) réfutées : 1Q = par un seul quadruplet, prop = relevé complet ; sur les instances à ordre unique)\n");
		std::printf("famille       n %%trous | triplets 0      1      2 | ordre unique | n−2 certificats | témoins moy  min | mauvaises val.   1Q    prop\n");
		for (auto c : cs)
			for (int pct : {0, 2, 5, 10, 20, 40, 60}) {
				std::mt19937 rng(100 * c.n + pct + 7 * c.fam);
				double l0 = 0, l1 = 0, l2 = 0, wm = 0, wmin = 0, bad = 0, q1 = 0, pr = 0;
				int uni = 0, cert = 0;
				for (int t = 0; t < inst; ++t) {
					Matrix D = instance(c.fam, c.n, holes(c.n, pct), rng);
					int n = c.n, tot = 0, a0 = 0, a1 = 0;
					for (int i = 0; i < n; ++i)
						for (int j = i + 1; j < n; ++j)
							for (int k = j + 1; k < n; ++k) {
								++tot;
								Dist x = D[i][j], y = D[i][k], z = D[j][k];
								if (x != MISSING && y != MISSING && z != MISSING)
									a0 += (x > std::max(y, z)) + (y > std::max(x, z)) + (z > std::max(x, y));
								int m = 7;
								for (int u = 0; u < n && __builtin_popcount(m) > 1; ++u)
									if (u != i && u != j && u != k) m &= fiedler::middles(D, MISSING, i, j, k, u);
								a1 += __builtin_popcount(m) == 1;
							}
					lifted::Lift<Dist> L(D, MISSING);
					l0 += 100.0 * a0 / tot; l1 += 100.0 * a1 / tot; l2 += 100.0 - 100.0 * L.undecided() / tot;
					if (!L.decided()) continue;
					++uni;
					auto s = L.order();
					cert += fiedler::uncertified(s, D, MISSING, true) == 0;
					double sum = 0; int mn = n;
					for (int i = 0; i + 2 < n; ++i) {
						int w = 0;
						for (int z = 0; z < n; ++z)
							if (z != s[i] && z != s[i + 1] && z != s[i + 2])
								w += fiedler::middles(D, MISSING, s[i], s[i + 1], s[i + 2], z) == 2;
						sum += w; mn = std::min(mn, w);
					}
					wm += sum / (n - 2); wmin += mn;
					std::vector<std::pair<int, int>> Z;
					std::set<Dist> W;
					for (int i = 0; i < n; ++i)
						for (int j = i + 1; j < n; ++j)
							if (D[i][j] == MISSING) Z.push_back({i, j}); else W.insert(D[i][j]);
					Dist m = *W.begin();
					auto h = leastOnHoles(s, D, m, Z);
					Matrix E = D;
					for (size_t p = 0; p < Z.size(); ++p) {
						auto [x, y] = Z[p];
						for (Dist v : W) {
							if (v == h[p]) continue;
							++bad;
							E[x][y] = E[y][x] = v;
							bool one = false;
							for (int u = 0; u < n && !one; ++u)
								for (int w = u + 1; w < n && !one; ++w)
									if (u != x && u != y && w != x && w != y) one = !lifted::allowedPatterns(E, MISSING, x, y, u, w);
							E[x][y] = E[y][x] = MISSING;
							q1 += one;
							size_t mk = L.mark();
							pr += !L.prescribe(x, y, v, m);
							L.undo(mk, x, y);
						}
					}
				}
				double k = inst, u = std::max(uni, 1), b = std::max(bad, 1.0);
				std::printf("%-12s %2d %5d%% | %8.1f %6.1f %6.1f | %9d/%-2d | %12d/%-2d | %11.1f %4.1f | %14.0f %5.1f%% %6.1f%%\n", famName(c.fam), c.n, pct,
						l0 / k, l1 / k, l2 / k, uni, inst, cert, uni, wm / u, wmin / u, bad, 100 * q1 / b, 100 * pr / b);
				std::fflush(stdout);
			}
	}
	if (part == -1 || part == 2) {
		const int inst = 50;
		std::printf("\n== rôle propre de Fiedler : ordre proposé vérifiant (n), brut puis réparé (%% de %d instances) ==\n", inst);
		std::printf("(ligne = tri par la ligne d'une extrémité de la plus grande paire connue, trous au milieu ; hasard = ordre aléatoire ;\n");
		std::printf(" inversions = distance de Kendall du Fiedler brut à l'ordre unique, quand il l'est)\n");
		std::printf("famille       n %%trous | Fiedler brut  réparé | ligne brut  réparé | hasard réparé | inversions Fiedler  ligne\n");
		for (auto c : cs)
			for (int pct : {0, 5, 10, 20, 40, 60}) {
				std::mt19937 rng(200 * c.n + pct + 7 * c.fam);
				int f = 0, fr = 0, l = 0, lr = 0, rr = 0, u = 0;
				double kf = 0, kl = 0;
				for (int t = 0; t < inst; ++t) {
					Matrix D = instance(c.fam, c.n, holes(c.n, pct), rng);
					auto a = fiedler::spectralOrder(D, MISSING);
					int e = 0; Dist M = -1;
					for (int i = 0; i < c.n; ++i)
						for (int j = 0; j < c.n; ++j)
							if (D[i][j] > M) { M = D[i][j]; e = i; }
					std::vector<int> b(c.n), r;
					std::iota(b.begin(), b.end(), 0);
					r = b;
					std::shuffle(r.begin(), r.end(), rng);
					auto key = [&](int x) { return x == e ? -1.0 : D[e][x] == MISSING ? M / 2.0 : (double)D[e][x]; };
					std::stable_sort(b.begin(), b.end(), [&](int x, int y) { return key(x) < key(y); });
					lifted::Lift<Dist> L(D, MISSING);
					if (L.decided()) { ++u; auto s = L.order(); kf += kendall(a, s); kl += kendall(b, s); }
					f += !fiedler::defects(a, D, MISSING); fr += !fiedler::repair(a, D, MISSING);
					l += !fiedler::defects(b, D, MISSING); lr += !fiedler::repair(b, D, MISSING);
					rr += !fiedler::repair(r, D, MISSING);
				}
				double q = 100.0 / inst;
				std::printf("%-12s %2d %5d%% | %12.0f %7.0f | %10.0f %7.0f | %13.0f | %17.2f%% %5.1f%%\n", famName(c.fam), c.n, pct,
						f * q, fr * q, l * q, lr * q, rr * q, 100 * kf / std::max(u, 1), 100 * kl / std::max(u, 1));
				std::fflush(stdout);
			}
	}
	if (part == -1 || part == 3) {
		std::printf("\n== temps (ms) ==\n");
		std::printf("(reconnaissance : A = appel racine étape 8, L = relevé racine puis oracle ;\n");
		std::printf(" énumération des d̂ : A = étape 8, D = étape 18, F = Fiedler + n−2 certificats, T = tri certifié sans Fiedler ;\n");
		std::printf(" F et T passent la main à D s'ils ne concluent pas ; conclus = instances finies sans D ; moyennes par instance)\n");
		std::printf("famille       n %%trous inst | reconn. A        L | énum. A        D        F        T | conclus F    T | accord\n");
		std::vector<C> ct = {{0, 20}, {0, 30}, {0, 40}, {0, 60}, {3, 30}, {4, 30}, {1, 16}};
		for (auto c : ct)
			for (int pct : {2, 5, 10, 20, 30, 40}) {
				const int inst = 20;
				const bool runA = (c.n <= 20 && c.fam != 1) || (c.fam == 0 && c.n == 30 && pct <= 5);
				if (c.fam == 1 && pct > 5) continue; // trop de d̂
				std::mt19937 rng(300 * c.n + pct + 7 * c.fam);
				double ra = 0, rl = 0, ea = 0, ed = 0, ef = 0, et = 0;
				int cf = 0, ct2 = 0, ok = 0;
				for (int t = 0; t < inst; ++t) {
					Matrix D = instance(c.fam, c.n, holes(c.n, pct), rng);
					Stats s1, s2, s3, s4; LiftStats l;
					auto t0 = clk::now(); bool a = realizableCorner(D, Pres{}, minKnown(D), s1); ra += ms(t0);
					t0 = clk::now();
					bool b = false;
					{
						lifted::Lift<Dist> L(D, MISSING);
						if (L.contradiction()) b = false;
						else if (L.decided()) b = fiedler::defects(L.order(), D, MISSING) == 0;
						else b = realizableCorner(D, Pres{}, minKnown(D), s4, -1, &L.between());
					}
					rl += ms(t0);
					Result A;
					if (runA) { t0 = clk::now(); A = flashlight(D, Oracle::Corner, s2, 20'000'000); ea += ms(t0); }
					t0 = clk::now(); Result d = flashlightLifted(D, s3, l, {}, 20'000'000); ed += ms(t0);
					bool c1, c2;
					t0 = clk::now(); Result f = enumerateShortcut(D, Proposer::Fiedler, c1); ef += ms(t0);
					t0 = clk::now(); Result g = enumerateShortcut(D, Proposer::CertifiedSort, c2); et += ms(t0);
					cf += c1; ct2 += c2;
					auto S = leafSet(D, d);
					ok += a == b && b == !S.empty() && leafSet(D, f) == S && leafSet(D, g) == S && (!runA || leafSet(D, A) == S);
				}
				double k = inst;
				char sa[32] = "       -";
				if (runA) std::snprintf(sa, sizeof sa, "%8.2f", ea / k);
				std::printf("%-12s %2d %5d%% %4d | %9.3f %8.3f | %s %8.3f %8.3f %8.3f | %7d %4d | %d/%d\n", famName(c.fam), c.n, pct, inst,
						ra / k, rl / k, sa, ed / k, ef / k, et / k, cf, ct2, ok, inst);
				std::fflush(stdout);
			}
	}
}

// --- étape 21 : tableau comparatif avant / relevé / tri certifié ---------------------------

struct Measure {
	double tEnum[3] = {}, tRec[3] = {}; // ms : 0 = étape 8, 1 = relevé (étape 18), 2 = tri certifié puis relevé
	long calls[2] = {}, nodes[2] = {};
	bool sorted = false, agree = true, exists = false;
	size_t leaves = 0;
	Result lifted;
	std::vector<int> order;
};

//! Reconnaissance relevée : propagation à la racine, puis oracle guidé si elle ne tranche pas.
bool recognizeLifted(const Matrix& D, std::vector<int>& s) {
	lifted::Lift<Dist> L(D, MISSING);
	if (L.contradiction()) return false;
	if (L.decided()) { s = L.order(); return fiedler::defects(s, D, MISSING) == 0; }
	Stats st;
	return realizableCorner(D, Pres{}, minKnown(D), st, -1, &L.between(), &s);
}

//! Meilleur temps (ms) sur plusieurs répétitions, pour les durées de l'ordre de la microseconde.
template<class F>
double bestTime(F f) {
	using clk = std::chrono::steady_clock;
	double best = 1e300, total = 0;
	for (int r = 0; r < 15 && (r == 0 || total < 20); ++r) {
		auto t0 = clk::now();
		f();
		double t = 1000 * std::chrono::duration<double>(clk::now() - t0).count();
		best = std::min(best, t); total += t;
	}
	return best;
}

Measure measure(const Matrix& D) {
	Measure m;
	const Dist lo = minKnown(D);
	Result a, c;
	Stats sa, sb;
	m.tEnum[0] = bestTime([&] { sa = Stats{}; a = flashlight(D, Oracle::Corner, sa); });
	m.tEnum[1] = bestTime([&] { sb = Stats{}; LiftStats l; m.lifted = flashlightLifted(D, sb, l); });
	m.tEnum[2] = bestTime([&] { c = enumerateShortcut(D, Proposer::CertifiedSort, m.sorted); });
	m.calls[0] = sa.calls; m.calls[1] = sb.calls; m.nodes[0] = sa.nodes; m.nodes[1] = sb.nodes;
	bool r[3];
	m.tRec[0] = bestTime([&] { Stats s; r[0] = realizableCorner(D, Pres{}, lo, s); });
	m.tRec[1] = bestTime([&] { r[1] = recognizeLifted(D, m.order); });
	m.tRec[2] = bestTime([&] {
		std::vector<int> s;
		auto t = fiedler::certifiedSort(D, MISSING, s);
		r[2] = t == fiedler::Sort::Undecided ? recognizeLifted(D, s) : t == fiedler::Sort::Unique;
	});
	m.leaves = m.lifted.leaves.size();
	m.exists = r[1];
	auto S = leafSet(D, m.lifted);
	m.agree = r[0] == r[1] && r[1] == r[2] && r[0] == !S.empty() && leafSet(D, a) == S && leafSet(D, c) == S;
	return m;
}

void versusMode() {
	std::printf("== pruning par signchange : avant (étape 8, seuils), relevé (étape 18), tri certifié puis relevé (étape 19) ==\n");
	std::printf("(mêmes instances ; ms, meilleur de plusieurs répétitions puis moyenne sur les instances ; gain = avant / autre)\n");
	std::printf("famille       n trous (%%) inst |  #d̂ | appels avant  relevé | nœuds avant  relevé | ÉNUM. avant    relevé       tri |  gain relevé   tri | RECONN. avant  relevé     tri | gain relevé  tri | tri conclut | accord\n");
	struct C { int fam, n, pct, inst; };
	std::vector<C> cs;
	for (int n : {8, 10, 12, 15, 20, 30})
		for (int pct : {5, 10, 20, 30}) cs.push_back({0, n, pct, n <= 12 ? 50 : n <= 20 ? 20 : 5});
	for (int fam : {3, 4, 1})
		for (int pct : {5, 10, 20, 30})
			if (fam != 1 || pct <= 20) cs.push_back({fam, 10, pct, 50});
	for (auto c : cs) {
		std::mt19937 rng(21000 + 100 * c.n + c.pct + 7 * c.fam);
		int h = std::max(1, (int)std::lround(c.n * (c.n - 1) / 2.0 * c.pct / 100));
		double e[3] = {}, r[3] = {}, calls[2] = {}, nodes[2] = {}, nd = 0;
		int so = 0, ok = 0;
		for (int t = 0; t < c.inst; ++t) {
			Measure m = measure(instance(c.fam, c.n, h, rng));
			for (int v = 0; v < 3; ++v) { e[v] += m.tEnum[v] / c.inst; r[v] += m.tRec[v] / c.inst; }
			for (int v = 0; v < 2; ++v) { calls[v] += (double)m.calls[v] / c.inst; nodes[v] += (double)m.nodes[v] / c.inst; }
			nd += (double)m.leaves / c.inst; so += m.sorted; ok += m.agree;
		}
		std::printf("%-12s %2d %5d %3d%% %4d | %4.1f | %12.1f %7.2f | %11.0f %7.1f | %11.4f %9.4f %9.4f | %12.1f %5.0f | %13.4f %7.4f %7.4f | %11.2f %4.1f | %8d/%-2d | %d/%d\n",
				famName(c.fam), c.n, h, c.pct, c.inst, nd, calls[0], calls[1], nodes[0], nodes[1], e[0], e[1], e[2], e[0] / e[1], e[0] / e[2],
				r[0], r[1], r[2], r[0] / r[1], r[0] / r[2], so, c.inst, ok, c.inst);
		std::fflush(stdout);
	}
}

//! Tous les ordres vérifiant (n), à renversement près : préfixes (n), guidés par les milieux
//! que laisse la propagation à la racine. S'arrête à `cap` ordres (false).
bool allOrders(const Matrix& D, size_t cap, std::vector<std::vector<int>>& out) {
	const int n = D.size();
	lifted::Lift<Dist> L(D, MISSING);
	if (L.contradiction()) return true;
	const auto& B = L.between();
	std::vector<int> s;
	std::vector<std::vector<Dist>> mx(n, std::vector<Dist>(n, -1)); // max connu sur [i, k]
	const uint64_t all = n == 64 ? ~0ULL : (1ULL << n) - 1;
	std::function<bool(uint64_t)> rec = [&](uint64_t used) {
		const int k = s.size();
		if (k == n) {
			if (s[0] < s[n - 1]) out.push_back(s);
			return out.size() < cap;
		}
		for (int x = 0; x < n; ++x) {
			if (used >> x & 1) continue;
			const uint64_t rest = all & ~used & ~(1ULL << x);
			bool ok = true;
			mx[k][k] = -1;
			uint64_t after = 0; // placés strictement entre σ_i et x
			for (int i = k - 1; i >= 0 && ok; --i) {
				Dist in = std::max(mx[i][k - 1], mx[i + 1][k]), d = D[s[i]][x];
				ok = !(d != MISSING && in > d) && !(after & ~B[s[i]][x]);
				mx[i][k] = std::max(in, d);
				for (uint64_t r = rest; r && ok; r &= r - 1) {
					int y = __builtin_ctzll(r);
					ok = (B[s[i]][y] >> x & 1) && !(D[s[i]][y] != MISSING && mx[i][k] > D[s[i]][y]);
				}
				after |= 1ULL << s[i];
			}
			if (!ok) continue;
			s.push_back(x);
			bool go = rec(used | 1ULL << x);
			s.pop_back();
			if (!go) return false;
		}
		return true;
	};
	return rec(0);
}

//! Plus petit PQ-arbre contenant tous les ordres (intervalles communs forts) ; count = nombre de
//! ses frontières, renversements compris. Les ordres forment un seul PQ-arbre ssi
//! count = 2 × (nombre d'ordres à renversement près).
//! Écriture : [ … ] nœud Q (à renverser), { … } nœud P (enfants dans tous les ordres).
std::string pqTree(const std::vector<std::vector<int>>& O, const std::vector<std::string>& name, double& count) {
	const std::vector<int>& s = O[0];
	const int n = s.size();
	std::vector<std::vector<char>> com(n, std::vector<char>(n, 1));
	std::vector<int> pos(n);
	for (auto& o : O) {
		for (int i = 0; i < n; ++i) pos[o[i]] = i;
		for (int i = 0; i < n; ++i)
			for (int j = i, lo = n, hi = -1; j < n; ++j) {
				lo = std::min(lo, pos[s[j]]); hi = std::max(hi, pos[s[j]]);
				if (hi - lo != j - i) com[i][j] = 0;
			}
	}
	return treecert::write(s, com, name, count);
}

//! Arbre certifié de tous les ordres complétables : propagation, un ordre, blocs. false = aucun ordre.
bool treeOf(const Matrix& D, treecert::Blocks& T) {
	lifted::Lift<Dist> L(D, MISSING);
	if (L.contradiction()) return false;
	std::vector<int> s;
	if (L.decided()) {
		s = L.order();
		if (fiedler::defects(s, D, MISSING)) return false;
	} else {
		Stats st;
		if (!realizableCorner(D, Pres{}, minKnown(D), st, -1, &L.between(), &s)) return false;
	}
	T = treecert::build(D, MISSING, L.between(), s);
	return true;
}

//! Les prescriptions manquées sont-elles réfutées en ne branchant que sur les témoins ?
//! [d] = nombre réfuté avec d choix de témoin (1 ou 2), [0] = le reste.
std::array<long, 3> explainMissed(const Matrix& D, const LiftStats& ls) {
	std::array<long, 3> r{};
	const Dist m = minKnown(D);
	std::vector<std::pair<int, int>> Z;
	for (size_t i = 0; i < D.size(); ++i)
		for (size_t j = i + 1; j < D.size(); ++j)
			if (D[i][j] == MISSING) Z.push_back({i, j});
	for (auto& v : ls.missed) {
		lifted::Lift<Dist> L(D, MISSING);
		for (size_t i = 0; i < v.size(); ++i) L.prescribe(Z[i].first, Z[i].second, v[i], m);
		++r[L.refutedByWitnesses(1) ? 1 : L.refutedByWitnesses(2) ? 2 : 0];
	}
	return r;
}

//! Même comparaison sur une matrice lue dans un fichier : n lignes de n valeurs (espaces, virgules,
//! points-virgules ou tabulations), trou = m, NA, NaN, ?, -, . ou *. Une étiquette peut précéder chaque
//! ligne ; la notation Julia (nom=[ … ; … ], une ligne par rang) est acceptée. Seul l'ordre des valeurs compte : elles sont remplacées par leurs rangs. similarity :
//! grandes valeurs = proches.
int versusFile(const std::string& path, bool similarity, bool treeOnly = false) {
	std::ifstream in(path);
	if (!in) { std::fprintf(stderr, "fichier illisible : %s\n", path.c_str()); return 1; }
	std::vector<std::vector<std::string>> rows;
	for (std::string line; std::getline(in, line);) {
		if (auto b = line.find('['); b != std::string::npos) line.erase(0, b + 1); // notation Julia : nom=[
		for (char& ch : line)
			if (ch == ']' || ch == ',' || ch == ';' || ch == '\t' || ch == '\r') ch = ' ';
		std::istringstream is(line);
		std::vector<std::string> r;
		for (std::string w; is >> w;) r.push_back(w);
		if (!r.empty() && r[0][0] != '#') rows.push_back(r);
	}
	const int n = rows.size();
	if (n < 4 || n > 64) { std::fprintf(stderr, "il faut entre 4 et 64 lignes (lues : %d)\n", n); return 1; }
	std::vector<std::string> name(n);
	std::vector<std::vector<double>> X(n, std::vector<double>(n, NAN));
	for (int i = 0; i < n; ++i) {
		int off = (int)rows[i].size() - n;
		if (off != 0 && off != 1) { std::fprintf(stderr, "ligne %d : %zu champs au lieu de %d\n", i + 1, rows[i].size(), n); return 1; }
		name[i] = off ? rows[i][0] : std::to_string(i + 1);
		for (int j = 0; j < n; ++j) {
			const std::string& w = rows[i][j + off];
			if (i == j || w == "m" || w == "NA" || w == "NaN" || w == "nan" || w == "?" || w == "-" || w == "." || w == "*") continue;
			char* end;
			double v = std::strtod(w.c_str(), &end);
			if (*end || !std::isfinite(v)) { std::fprintf(stderr, "ligne %d, colonne %d : « %s » n'est pas un nombre\n", i + 1, j + 1, w.c_str()); return 1; }
			X[i][j] = similarity ? -v : v;
		}
	}
	std::set<double> vals;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) {
			if (std::isnan(X[i][j])) X[i][j] = X[j][i]; // valeur donnée d'un seul côté
			else if (!std::isnan(X[j][i]) && X[i][j] != X[j][i]) {
				std::fprintf(stderr, "matrice non symétrique en (%d,%d)\n", i + 1, j + 1);
				return 1;
			}
			if (!std::isnan(X[i][j])) vals.insert(X[i][j]);
		}
	if (vals.empty()) { std::fprintf(stderr, "aucune valeur connue\n"); return 1; }
	std::vector<double> rank(vals.begin(), vals.end());
	Matrix D(n, std::vector<Dist>(n, 0));
	int h = 0;
	for (int i = 0; i < n; ++i)
		for (int j = i + 1; j < n; ++j) {
			bool miss = std::isnan(X[i][j]);
			h += miss;
			D[i][j] = D[j][i] = miss ? MISSING : 1 + (std::lower_bound(rank.begin(), rank.end(), X[i][j]) - rank.begin());
		}
	if (treeOnly) {
		treecert::Blocks T;
		if (!treeOf(D, T)) { std::printf("aucun ordre compatible\n"); return 0; }
		double c;
		std::string t = treecert::write(T.s, T.com, name, c);
		std::printf("arbre par blocs locaux : %s\n  %s\n", t.c_str(), T.certified() ? "certifié : ses ordres sont exactement les ordres compatibles"
				: "non certifié : il contient les ordres compatibles, et d'autres");
		return 0;
	}
	Measure m = measure(D);
	std::printf("%s : n = %d, %d trous sur %d paires (%.0f %%), %zu valeurs distinctes\n", path.c_str(), n, h, n * (n - 1) / 2,
			200.0 * h / (n * (n - 1)), vals.size());
	if (!m.exists) std::printf("aucun ordre compatible : la matrice n'est complétable en Robinson pour aucun ordre\n");
	else {
		std::printf("ordre compatible :");
		for (int x : m.order) std::printf(" %s", name[x].c_str());
		std::printf("\ncomplétions minimales : %zu\n", m.leaves);
		std::vector<std::vector<int>> O;
		const size_t CAP = 200'000;
		if (!allOrders(D, CAP, O)) std::printf("ordres compatibles : plus de %zu\n", CAP);
		else {
			double c;
			std::string t = pqTree(O, name, c);
			std::printf("ordres compatibles, à renversement près : %zu\nplus petit PQ-arbre qui les contient ([ ] nœud Q, { } nœud P) : %s\n", O.size(), t.c_str());
			if (c == 2.0 * O.size()) std::printf("ces ordres sont exactement ceux de cet arbre\n");
			else std::printf("cet arbre a %.0f ordres à renversement près : les ordres compatibles ne forment pas un seul PQ-arbre\n", c / 2);
		}
		treecert::Blocks T;
		double c, tt = bestTime([&] { treeOf(D, T); });
		std::string t = treecert::write(T.s, T.com, name, c);
		std::printf("arbre par blocs locaux, sans énumération (%.4f ms) : %s\n  %s\n", tt, t.c_str(),
				T.certified() ? "certifié : ses ordres sont exactement les ordres compatibles" : "non certifié : il contient les ordres compatibles, et d'autres");
		Stats st; LiftStats ls;
		flashlightLifted(D, st, ls);
		std::printf("valeurs impossibles : %ld réfutées par motifs, %ld lues sur l'unique ordre restant, %ld laissées à l'oracle\n", ls.cut, ls.orderNo, ls.oracleNo);
		if (auto e = explainMissed(D, ls); ls.oracleNo) std::printf("   dont réfutées en branchant sur un témoin : %ld, sur deux : %ld, sinon : %ld\n", e[1], e[2], e[0]);
		std::vector<std::pair<int, int>> Z;
		for (int i = 0; i < n; ++i)
			for (int j = i + 1; j < n; ++j)
				if (D[i][j] == MISSING) Z.push_back({i, j});
		for (size_t q = 0; q < ls.missed.size() && q < 10; ++q) {
			std::printf("   manquée :");
			for (size_t i = 0; i < ls.missed[q].size(); ++i) std::printf(" d(%s,%s)=%g", name[Z[i].first].c_str(), name[Z[i].second].c_str(), similarity ? -rank[ls.missed[q][i] - 1] : rank[ls.missed[q][i] - 1]);
			std::printf("\n");
		}
		int shown = 0;
		for (auto& leaf : m.lifted.leaves) {
			if (!h || ++shown > 5) break;
			std::printf("  ");
			for (auto& [p, v] : leaf) std::printf(" d(%s,%s)=%g", name[p.first].c_str(), name[p.second].c_str(), similarity ? -rank[v - 1] : rank[v - 1]);
			std::printf("\n");
		}
	}
	std::printf("\n%-34s %12s %12s %12s\n", "", "avant", "relevé", "tri certifié");
	std::printf("%-35s %12.4f %12.4f %12.4f\n", "énumération des complétions (ms)", m.tEnum[0], m.tEnum[1], m.tEnum[2]);
	std::printf("%-34s %12.4f %12.4f %12.4f\n", "existence d'un ordre (ms)", m.tRec[0], m.tRec[1], m.tRec[2]);
	std::printf("%-35s %12ld %12ld %12s\n", "appels d'oracle (énumération)", m.calls[0], m.calls[1], m.sorted ? "0" : "= relevé");
	std::printf("%-35s %12ld %12ld %12s\n", "nœuds de recherche (énumération)", m.nodes[0], m.nodes[1], m.sorted ? "0" : "= relevé");
	std::printf("tri certifié : %s ; accord des trois méthodes : %s\n", m.sorted ? "conclut seul" : "ne conclut pas, le relevé termine", m.agree ? "oui" : "NON");
	if (n > 20) return 0;
	// le coût dépend de la numérotation donnée (souvent déjà l'ordre cherché) : on la tire au hasard
	const int T = 100;
	std::mt19937 rng(2030);
	std::vector<double> g, nd[2], ca[2];
	bool agree = true;
	for (int t = 0; t < T; ++t) {
		std::vector<int> q(n);
		std::iota(q.begin(), q.end(), 0);
		std::shuffle(q.begin(), q.end(), rng);
		Matrix E(D);
		for (int i = 0; i < n; ++i)
			for (int j = 0; j < n; ++j) E[i][j] = D[q[i]][q[j]];
		Measure e = measure(E);
		agree = agree && e.agree && e.leaves == m.leaves;
		g.push_back(e.tEnum[0] / e.tEnum[1]);
		for (int k = 0; k < 2; ++k) { nd[k].push_back(e.nodes[k]); ca[k].push_back(e.calls[k]); }
	}
	auto show = [&](const char* what, std::vector<double> v) {
		std::sort(v.begin(), v.end());
		std::printf("   %s : %.0f / %.0f / %.0f\n", what, v.front(), v[T / 2], v.back());
	};
	std::printf("%d renumérotations au hasard (min / médiane / max), accord : %s\n", T, agree ? "oui" : "NON");
	show("gain, énumération", g);
	show("appels d'oracle avant", ca[0]);
	show("appels d'oracle relevé", ca[1]);
	show("nœuds avant", nd[0]);
	show("nœuds relevé", nd[1]);
	return 0;
}

// --- étape 22 : pourquoi les quadruplets suffisent ------------------------------------

//! Condition du théorème : D vient de la Robinson complète D0 par suppression d'entrées ; pour chaque
//! boule S de D0 et chaque z hors de S, le graphe des couples {y,y'} de S dont UN quadruplet de D
//! interdit z au milieu est connexe. Rend le nombre de (S, z) en défaut, et leur nombre total.
std::pair<long, long> looseBalls(const Matrix& D, const Matrix& D0) {
	const int n = D.size();
	const auto& tb = lifted::tables();
	// not_[z][y] : les y' tels que « z entre y et y' » est exclu par un seul quadruplet
	std::vector<std::vector<uint64_t>> no(n, std::vector<uint64_t>(n, 0));
	for (int l = 3; l < n; ++l)
		for (int k = 2; k < l; ++k)
			for (int j = 1; j < k; ++j)
				for (int i = 0; i < j; ++i) {
					int e[4] = {i, j, k, l}, p = tb.proj[lifted::allowedPatterns(D, MISSING, i, j, k, l)];
					for (int o = 0; o < 4; ++o) {
						int t[3], c = 0;
						for (int q = 0; q < 4; ++q)
							if (q != o) t[c++] = e[q];
						for (int q = 0; q < 3; ++q)
							if (!(p >> (3 * o + q) & 1)) {
								int y = t[(q + 1) % 3], w = t[(q + 2) % 3];
								no[t[q]][y] |= 1ULL << w; no[t[q]][w] |= 1ULL << y;
							}
					}
				}
	std::set<uint64_t> balls;
	for (int x = 0; x < n; ++x)
		for (int y = 0; y < n; ++y) {
			uint64_t S = 1ULL << x;
			for (int z = 0; z < n; ++z)
				if (z != x && x != y && D0[x][z] <= D0[x][y]) S |= 1ULL << z;
			if (__builtin_popcountll(S) > 1 && __builtin_popcountll(S) < n) balls.insert(S);
		}
	long bad = 0, all = 0;
	for (uint64_t S : balls)
		for (int z = 0; z < n; ++z) {
			if (S >> z & 1) continue;
			uint64_t seen = S & -S, todo = seen;
			while (todo) {
				int y = __builtin_ctzll(todo);
				todo &= todo - 1;
				uint64_t nw = no[z][y] & S & ~seen;
				seen |= nw; todo |= nw;
			}
			++all; bad += seen != S;
		}
	return {bad, all};
}

void certifyMode(int part) {
	std::vector<std::string> name(64);
	for (int i = 0; i < 64; ++i) name[i] = std::to_string(i + 1);
	if (part < 0 || part == 0) {
		std::printf("== 0. d'où viennent les appels d'oracle ==\n");
		std::printf("avant = 1 + |W|·Σ_{k<b} R_k (R_k : préfixes réalisables de longueur k) ; relevé ≤ #d̂ + valeurs impossibles non réfutées\n");
		std::printf("famille       n trous inst |    #d̂ | appels avant  relevé | formule avant, borne relevé | impossibles   réfutées par motifs   lues sur l'ordre unique   laissées à l'oracle (%%) | celles-ci : 1 témoin, 2 témoins, reste\n");
		struct C { int fam, n, h, inst; };
		for (auto c : std::vector<C>{{0, 10, 5, 100}, {0, 10, 14, 100}, {0, 10, 23, 100}, {0, 10, 32, 60}, {3, 10, 14, 100}, {3, 10, 23, 60}, {1, 8, 6, 60}, {1, 10, 5, 60}, {1, 10, 9, 20}, {4, 10, 14, 100}, {0, 20, 40, 10}}) {
			std::mt19937 rng(22000 + 100 * c.n + c.h + 7 * c.fam);
			double N = 0, before = 0, after = 0, imp = 0, cut = 0, one = 0, orc = 0;
			int f1 = 0, f2 = 0, done = 0;
			std::array<long, 3> ex{};
			for (int t = 0; t < c.inst; ++t) {
				Matrix D = instance(c.fam, c.n, c.h, rng);
				Stats a, b; LiftStats l;
				Result r = flashlightLifted(D, b, l), q = flashlight(D, Oracle::Corner, a);
				std::set<Dist> W;
				std::vector<std::pair<int, int>> Z;
				for (int i = 0; i < c.n; ++i)
					for (int j = i + 1; j < c.n; ++j)
						if (D[i][j] == MISSING) Z.push_back({i, j}); else W.insert(D[i][j]);
				long R = 0;
				for (size_t k = 0; k < Z.size(); ++k) {
					std::set<std::vector<Dist>> P;
					for (auto& p : r.leaves) {
						std::vector<Dist> v;
						for (size_t i = 0; i < k; ++i) v.push_back(p.at(Z[i]));
						P.insert(v);
					}
					R += P.size();
				}
				++done;
				f1 += a.calls == 1 + (long)W.size() * R;
				f2 += b.calls - l.oracleNo <= (long)r.leaves.size() && b.calls <= (long)r.leaves.size() + l.oracleNo;
				N += r.leaves.size(); before += a.calls; after += b.calls;
				imp += l.cut + l.orderNo + l.oracleNo; cut += l.cut; one += l.orderNo; orc += l.oracleNo;
				auto e = explainMissed(D, l);
				for (int q = 0; q < 3; ++q) ex[q] += e[q];
			}
			std::printf("%-12s %2d %5d %4d | %6.1f | %12.1f %7.2f | %6d/%d %9d/%d | %11.0f %21.0f %25.0f %14.0f (%.3f) | %ld, %ld, %ld\n", famName(c.fam), c.n, c.h, done, N / done, before / done, after / done, f1, done, f2, done, imp, cut, one, orc, imp ? 100 * orc / imp : 0.0, ex[1], ex[2], ex[0]);
			std::fflush(stdout);
		}
	}
	if (part < 0 || part == 1) {
		std::printf("== 1. arbre certifié contre tous les ordres ==\n");
		std::printf("(complétables : au moins un ordre ; un arbre : les ordres forment un seul PQ-arbre ; faux = certificat contredit par l'énumération)\n");
		std::printf("famille       n trous inst | complétables | un arbre | certifiés | un arbre non certifié | faux | ordres (médiane, max)\n");
		struct C { int fam, n, h; };
		std::vector<C> cs;
		for (int fam : {0, 3, 4, 1, 2})
			for (int h : {0, 3, 6, 9, 12, 15}) cs.push_back({fam, 8, h});
		for (int h : {3, 7, 14, 20, 26}) cs.push_back({0, 12, h});
		for (auto c : cs) {
			std::mt19937 rng(23000 + 100 * c.n + c.h + 7 * c.fam);
			int inst = c.n == 8 ? 300 : 100, ex = 0, one = 0, cert = 0, miss = 0, wrong = 0;
			std::vector<double> size;
			for (int t = 0; t < inst; ++t) {
				Matrix D = instance(c.fam, c.n, c.h, rng);
				std::vector<std::vector<int>> O;
				if (!allOrders(D, 100'000, O)) continue;
				treecert::Blocks T;
				bool any = treeOf(D, T);
				if (any == O.empty()) ++wrong;
				if (O.empty() || !any) continue;
				++ex; size.push_back(O.size());
				double k, kt;
				std::string w = pqTree(O, name, k);
				treecert::write(T.s, T.com, name, kt);
				bool single = k == 2.0 * O.size();
				one += single; cert += T.certified(); miss += single && !T.certified();
				wrong += T.certified() ? kt != 2.0 * O.size() : kt <= 2.0 * O.size();
			}
			std::sort(size.begin(), size.end());
			std::printf("%-12s %2d %5d %4d | %12d | %8d | %9d | %21d | %4d | %.0f, %.0f\n", famName(c.fam), c.n, c.h, inst, ex, one, cert, miss, wrong,
					size.empty() ? 0 : size[size.size() / 2], size.empty() ? 0 : size.back());
			std::fflush(stdout);
		}
	}
	if (part < 0 || part == 3) {
		std::printf("== 3. temps (ms) : arbre certifié contre énumération relevée des #d̂ complétions ==\n");
		std::printf("(moyennes ; plafond : énumérations arrêtées à 2 000 000 nœuds d'oracle, exclues de leurs moyennes)\n");
		std::printf("famille       n trous inst | certifiés |     #d̂ | énumération      arbre | plafond\n");
		struct C { int fam, n, h, inst; };
		for (auto c : std::vector<C>{{0, 20, 38, 20}, {0, 20, 76, 20}, {0, 30, 87, 10}, {0, 40, 156, 5}, {3, 20, 57, 20}, {3, 30, 130, 10}, {1, 12, 8, 20}, {1, 16, 8, 20}, {1, 20, 8, 20}}) {
			std::mt19937 rng(25000 + 100 * c.n + c.h + 7 * c.fam);
			double N = 0, te = 0, ta = 0;
			int cert = 0, cap = 0;
			for (int t = 0; t < c.inst; ++t) {
				Matrix D = instance(c.fam, c.n, c.h, rng);
				treecert::Blocks T;
				ta += bestTime([&] { treeOf(D, T); });
				cert += T.certified();
				Result r;
				double e = bestTime([&] { Stats st; LiftStats l; r = flashlightLifted(D, st, l, {}, 2'000'000); });
				if (r.aborted) ++cap; else { N += r.leaves.size(); te += e; }
			}
			int k = std::max(1, c.inst - cap);
			std::printf("%-12s %2d %5d %4d | %9d | %7.1f | %11.3f %10.3f | %d\n", famName(c.fam), c.n, c.h, c.inst, cert, N / k, te / k, ta / c.inst, cap);
			std::fflush(stdout);
		}
	}
	if (part < 0 || part == 2) {
		std::printf("== 2. condition suffisante : boules de D0 reliées par des quadruplets de D ==\n");
		std::printf("(D = D0 moins des entrées ; reliées : toutes les boules le sont ; même arbre : arbre certifié et égal à celui de D0)\n");
		std::printf("famille       n trous  (%%) inst | (boule, z) non reliés %% | reliées | même arbre | reliées sans même arbre (doit être 0)\n");
		for (int fam : {0, 3, 1})
			for (int n : {10, 20, 30})
				for (int pct : {0, 5, 10, 20, 30, 40}) {
					std::mt19937 rng(24000 + 100 * n + pct + 7 * fam);
					int h = std::lround(n * (n - 1) / 200.0 * pct), inst = n == 30 ? 30 : 100, ok = 0, same = 0, wrong = 0;
					double bad = 0, all = 0;
					for (int t = 0; t < inst; ++t) {
						Matrix D0 = instance(fam, n, 0, rng), D = D0;
						std::vector<std::pair<int, int>> P;
						for (int i = 0; i < n; ++i)
							for (int j = i + 1; j < n; ++j) P.push_back({i, j});
						std::shuffle(P.begin(), P.end(), rng);
						for (int q = 0; q < h; ++q) D[P[q].first][P[q].second] = D[P[q].second][P[q].first] = MISSING;
						auto [b, a] = looseBalls(D, D0);
						bad += b; all += a;
						treecert::Blocks T0, T;
						bool e = treeOf(D0, T0) && T0.certified() && treeOf(D, T) && T.certified() && T.hull == T0.hull;
						ok += b == 0; same += e; wrong += b == 0 && !e;
					}
					std::printf("%-12s %2d %5d %4d %4d | %22.3f | %7d | %10d | %d\n", famName(fam), n, h, pct, inst, 100 * bad / all, ok, same, wrong);
					std::fflush(stdout);
				}
	}
}

int main(int argc, char** argv) {
	if (argc > 1 && std::string(argv[1]) == "certify") { certifyMode(argc > 2 ? std::atoi(argv[2]) : -1); return 0; }
	if (argc > 2 && std::string(argv[1]) == "tree") return versusFile(argv[2], argc > 3 && std::string(argv[3]) == "sim", true);
	if (argc > 1 && std::string(argv[1]) == "versus") {
		if (argc > 2) return versusFile(argv[2], argc > 3 && std::string(argv[3]) == "sim");
		versusMode();
		return 0;
	}
	if (argc > 1 && std::string(argv[1]) == "fiedler") { fiedlerMode(argc > 2 ? std::atoi(argv[2]) : -1); return 0; }
	if (argc > 1 && std::string(argv[1]) == "lift") { liftMode(argc > 2 ? std::atoi(argv[2]) : -1, argc > 3 ? std::atoi(argv[3]) : -1); return 0; }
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
