// tree_certificate.h — étape 22 : le PQ-arbre de TOUS les ordres complétables, sans énumération.
//
// B[x][y] = éléments encore possibles entre x et y après la propagation des motifs (lifted_patterns.h).
// Bloc : ensemble S tel qu'aucun z hors de S n'est possible entre deux éléments de S ; S est alors un
// intervalle de tout ordre complétable. Soit σ un ordre vérifiant (n) : les blocs sont des intervalles
// de σ, et leur PQ-arbre T contient tous les ordres complétables. Les motifs que T induit sur les
// quadruplets se lisent sur les enveloppes (plus petit bloc contenant deux éléments) ; si aucun n'est
// interdit par D, tout ordre de T vérifie (n) : T est exactement l'ensemble des ordres complétables.
// Coût O(n^4) une fois σ connu. Échec = plusieurs arbres, ou propagation incomplète.

#pragma once

#include "lifted_patterns.h"

#include <functional>
#include <string>
#include <vector>

namespace treecert {

struct Blocks {
	std::vector<int> s;                   // un ordre vérifiant (n)
	std::vector<std::vector<char>> com;   // com[i][j] : σ_i … σ_j est un bloc
	std::vector<std::vector<uint64_t>> hull; // hull[x][y] : plus petit bloc contenant x et y
	long forbidden = 0;                   // quadruplets où T induit un motif interdit (0 = certifié)
	bool certified() const { return forbidden == 0; }
};

template<class Dist>
Blocks build(const std::vector<std::vector<Dist>>& D, Dist missing, const std::vector<std::vector<uint64_t>>& B, const std::vector<int>& s,
		lifted::Rule<Dist> rule = lifted::allowedPatterns<Dist>) {
	const int n = s.size();
	Blocks R;
	R.s = s;
	R.com.assign(n, std::vector<char>(n, 1));
	R.hull.assign(n, std::vector<uint64_t>(n, 0));
	std::vector<std::vector<uint64_t>> U(n, std::vector<uint64_t>(n, 0)), I = U;
	for (int i = 0; i < n; ++i) I[i][i] = 1ULL << s[i];
	for (int len = 1; len < n; ++len)
		for (int i = 0; i + len < n; ++i) {
			int j = i + len;
			I[i][j] = I[i][j - 1] | I[j][j];
			U[i][j] = (len > 1 ? U[i][j - 1] | U[i + 1][j] : 0) | B[s[i]][s[j]];
			R.com[i][j] = !(U[i][j] & ~I[i][j]);
		}
	std::vector<std::vector<std::pair<int, int>>> h(n, std::vector<std::pair<int, int>>(n));
	for (int len = n - 1; len >= 1; --len)
		for (int i = 0; i + len < n; ++i) {
			int j = i + len;
			if (R.com[i][j]) h[i][j] = {i, j};
			else if (i == 0) h[i][j] = h[i][j + 1];
			else if (j == n - 1) h[i][j] = h[i - 1][j];
			else {
				auto a = h[i - 1][j], b = h[i][j + 1];
				h[i][j] = a.second - a.first < b.second - b.first ? a : b;
			}
			R.hull[s[i]][s[j]] = R.hull[s[j]][s[i]] = I[h[i][j].first][h[i][j].second];
		}
	const auto& H = R.hull;
	auto mask = [&](int a, int b, int c) { // milieux que T permet dans {a,b,c}
		return int(H[b][c] >> a & 1) | int(H[a][c] >> b & 1) << 1 | int(H[a][b] >> c & 1) << 2;
	};
	const auto& tb = lifted::tables();
	for (int l = 3; l < n; ++l)
		for (int k = 2; k < l; ++k)
			for (int j = 1; j < k; ++j)
				for (int i = 0; i < j; ++i) {
					int c = mask(j, k, l) | mask(i, k, l) << 3 | mask(i, j, l) << 6 | mask(i, j, k) << 9;
					if (tb.compat[c] & ~rule(D, missing, i, j, k, l)) ++R.forbidden;
				}
	return R;
}

//! PQ-arbre d'une famille d'intervalles de s : [ … ] nœud Q, { … } nœud P. count = nombre de ses
//! ordres, renversements compris.
inline std::string write(const std::vector<int>& s, const std::vector<std::vector<char>>& com, const std::vector<std::string>& name, double& count) {
	const int n = s.size();
	auto strong = [&](int i, int j) { // ne chevauche aucun autre intervalle de la famille
		if (!com[i][j]) return false;
		for (int a = 0; a < n; ++a)
			for (int b = a; b < n; ++b)
				if (com[a][b] && ((a < i && i <= b && b < j) || (i < a && a <= j && j < b))) return false;
		return true;
	};
	count = 1;
	std::function<std::string(int, int)> rec = [&](int i, int j) -> std::string {
		if (i == j) return name[s[i]];
		std::vector<std::pair<int, int>> ch;
		for (int a = i; a <= j;) {
			int b = j;
			while (!(strong(a, b) && !(a == i && b == j))) --b; // les singletons sont forts
			ch.push_back({a, b});
			a = b + 1;
		}
		bool linear = ch.size() >= 3 && com[ch[0].first][ch[1].second];
		if (linear) count *= 2;
		else for (size_t q = 2; q <= ch.size(); ++q) count *= q;
		std::string t = linear ? "[" : "{";
		for (auto& c : ch) t += " " + rec(c.first, c.second);
		return t + (linear ? " ]" : " }");
	};
	return rec(0, n - 1);
}

} // namespace treecert
