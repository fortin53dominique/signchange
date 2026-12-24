// fiedler_order.h — étape 19 : Fiedler propose un ordre, des certificats locaux prouvent
// qu'il est le seul.
//
// Lemme (unicité). Si σ vérifie (n) et si, pour i = 1..n-2, un quadruplet
// {σ_i, σ_{i+1}, σ_{i+2}, z} (ou l'intersection de plusieurs) impose σ_{i+1} au milieu des deux
// autres, alors σ est, à renversement près, le seul ordre vérifiant (n). En effet « b entre a
// et c » et « c entre b et e » donnent a, b, c, e dans cet ordre, et on enchaîne. Il suffit donc
// de n-2 certificats, chacun cherché parmi n-3 quadruplets : O(n²) au lieu de O(n⁴).
// L'unicité donne aussitôt l'unique d̂ : l'énumération est finie.

#pragma once

#include "lifted_patterns.h"

#include <cmath>
#include <numeric>
#include <random>
#include <vector>

namespace fiedler {

template<class Dist>
using Mat = std::vector<std::vector<Dist>>;

//! Tri par le deuxième vecteur propre du laplacien des similarités connues (trou = arête absente).
template<class Dist>
std::vector<int> spectralOrder(const Mat<Dist>& D, Dist missing, int maxit = 3000) {
	int n = D.size();
	double M = 0;
	for (auto& r : D)
		for (Dist d : r)
			if (d != missing) M = std::max(M, (double)d);
	Mat<double> S(n, std::vector<double>(n, 0));
	std::vector<double> deg(n, 0);
	for (int i = 0; i < n; ++i)
		for (int j = 0; j < n; ++j)
			if (i != j && D[i][j] != missing) deg[i] += S[i][j] = M + 1 - D[i][j];
	double c = 2 * *std::max_element(deg.begin(), deg.end());
	std::mt19937 rng(1);
	std::normal_distribution<double> g;
	std::vector<double> x(n), y(n);
	for (auto& v : x) v = g(rng);
	for (int it = 0; it < maxit; ++it) { // puissance itérée sur cI − L, orthogonalement à 1
		double mean = std::accumulate(x.begin(), x.end(), 0.0) / n, nrm = 0;
		for (auto& v : x) { v -= mean; nrm += v * v; }
		nrm = std::sqrt(nrm);
		for (auto& v : x) v /= nrm;
		double lam = 0, res = 0;
		for (int i = 0; i < n; ++i) {
			double t = (c - deg[i]) * x[i];
			for (int j = 0; j < n; ++j) t += S[i][j] * x[j];
			y[i] = t; lam += t * x[i];
		}
		for (int i = 0; i < n; ++i) res += (y[i] - lam * x[i]) * (y[i] - lam * x[i]);
		x.swap(y);
		if (res < 1e-16 * c * c) break;
	}
	std::vector<int> s(n);
	std::iota(s.begin(), s.end(), 0);
	std::sort(s.begin(), s.end(), [&](int a, int b) { return x[a] < x[b]; });
	return s;
}

//! Nombre de paires connues dépassées par une paire connue emboîtée ; 0 ssi (n). O(n²).
template<class Dist>
int defects(const std::vector<int>& s, const Mat<Dist>& D, Dist missing) {
	int n = s.size(), bad = 0;
	std::vector<Dist> prev(n, 0), cur(n, 0); // max connu sur [i, i+len]
	for (int len = 1; len < n; ++len) {
		for (int i = 0; i + len < n; ++i) {
			Dist in = std::max(prev[i], prev[i + 1]), v = D[s[i]][s[i + len]];
			if (v != missing && v < in) ++bad;
			cur[i] = v != missing ? std::max(v, in) : in;
		}
		prev.swap(cur);
	}
	return bad;
}

//! Transpositions adjacentes tant que le nombre de défauts baisse ; renvoie les défauts restants.
template<class Dist>
int repair(std::vector<int>& s, const Mat<Dist>& D, Dist missing, int maxrounds = 50) {
	int v = defects(s, D, missing);
	for (int r = 0; r < maxrounds && v; ++r) {
		int best = v, bi = -1;
		for (size_t i = 0; i + 1 < s.size(); ++i) {
			std::swap(s[i], s[i + 1]);
			int w = defects(s, D, missing);
			if (w < best) { best = w; bi = i; }
			std::swap(s[i], s[i + 1]);
		}
		if (bi < 0) break;
		std::swap(s[bi], s[bi + 1]);
		v = best;
	}
	return v;
}

//! Milieux possibles du triplet (a,b,c) vus par le quadruplet {a,b,c,z} seul, sans propagation :
//! bit 0 : a, bit 1 : b, bit 2 : c.
template<class Dist>
int middles(const Mat<Dist>& D, Dist missing, int a, int b, int c, int z,
		lifted::Rule<Dist> rule = lifted::allowedPatterns<Dist>) {
	uint16_t p = rule(D, missing, a, b, c, z);
	return lifted::tables().proj[p] >> 9 & 7; // triplet sans le quatrième élément
}

//! Nombre de triplets consécutifs de s non certifiés (0 = s est le seul ordre) ; arrêt au premier
//! échec si stopFirst.
template<class Dist>
int uncertified(const std::vector<int>& s, const Mat<Dist>& D, Dist missing, bool stopFirst) {
	int n = s.size(), bad = 0;
	for (int i = 0; i + 2 < n; ++i) {
		int m = 7;
		for (int z = 0; z < n && m != 2; ++z)
			if (z != s[i] && z != s[i + 1] && z != s[i + 2]) m &= middles(D, missing, s[i], s[i + 1], s[i + 2], z);
		if (m != 2 && (++bad, stopFirst)) return bad;
	}
	return bad;
}

enum class Sort { Unique, None, Undecided };

//! Tri certifié : aucun ordre proposé. Pivot e = élément le moins troué ; « e est-il entre x et
//! r ? » donne le côté de x, « x est-il entre e et y ? » compare deux éléments d'un même côté.
//! Chaque réponse est un certificat (intersection de quadruplets, sans propagation), donc vaut
//! dans tout ordre vérifiant (n) : si toutes les comparaisons concluent, l'ordre obtenu est le
//! seul possible (Unique s'il vérifie (n), ou `valid` pour une autre règle, None sinon). O(n log n) comparaisons, O(n² log n).
template<class Dist>
Sort certifiedSort(const Mat<Dist>& D, Dist missing, std::vector<int>& out,
		lifted::Rule<Dist> rule = lifted::allowedPatterns<Dist>,
		bool (*valid)(const std::vector<int>&, const Mat<Dist>&, Dist) = nullptr) {
	int n = D.size(), e = 0, best = n + 1;
	if (n < 4) return Sort::Undecided;
	for (int x = 0; x < n; ++x) {
		int h = std::count(D[x].begin(), D[x].end(), missing);
		if (h < best) { best = h; e = x; }
	}
	auto mid = [&](int a, int b, int c) { // bits des milieux possibles de {a,b,c}
		int m = 7;
		for (int z = 0; z < n && (m & (m - 1)); ++z)
			if (z != a && z != b && z != c) m &= middles(D, missing, a, b, c, z, rule);
		return m;
	};
	std::vector<int> side[2]; // du plus proche au plus loin de e
	int r = e == 0 ? 1 : 0;
	side[0].push_back(r);
	for (int x = 0; x < n; ++x) {
		if (x == e || x == r) continue;
		int m = mid(e, r, x), k;
		if (!m) return Sort::None;
		if (m & (m - 1)) {
			if (m & 1) return Sort::Undecided;
			k = 0; // e exclu du milieu : même côté que r
		} else k = m == 1;
		auto& S = side[k];
		size_t lo = 0, hi = S.size();
		while (lo < hi) {
			size_t q = (lo + hi) / 2;
			int c = mid(e, x, S[q]);
			if (!c || c == 1) return Sort::None; // e entre deux éléments du même côté
			if (c & (c - 1)) return Sort::Undecided;
			if (c == 2) hi = q; else lo = q + 1;
		}
		S.insert(S.begin() + lo, x);
	}
	out.assign(side[1].rbegin(), side[1].rend());
	out.push_back(e);
	out.insert(out.end(), side[0].begin(), side[0].end());
	return (valid ? valid(out, D, missing) : defects(out, D, missing) == 0) ? Sort::Unique : Sort::None;
}

} // namespace fiedler
