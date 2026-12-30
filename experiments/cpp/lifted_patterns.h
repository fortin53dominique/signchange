// lifted_patterns.h — étape 18 : relevé de l'ordre par motifs de quadruplets, et
// certificat linéaire (Q-sous-gradient constant) valable pour tous les ordres à la fois.
//
// Pour un ordre σ fixé, le relevé de prop:lifted (une copie de chaque trou par ligne) n'a
// que des certificats de Farkas à une ligne ou à deux lignes et un couplage : un
// emboîtement inversé {c,d} ⊑ {a,b}, d′(c,d) > d′(a,b), donc au plus QUATRE éléments. On
// relève donc σ (à renversement près) en T(σ) = (y_{Q,π}), y_{Q,π} = 1 si σ induit le
// motif π (12 ordres modulo renversement) sur le quadruplet Q. Le nombre de quadruplets
// en défaut V(σ) = Σ y_{Q,π}, π interdit sur Q, y est linéaire ; T(σ) vérifie
//      y ≥ 0,   Σ_π y_{Q,π} = 1,   marges égales sur les triplets communs.
// Si ce système avec y = 0 sur les motifs interdits est vide, ses multiplicateurs donnent
// une constante c > 0 avec V(σ) ≥ c pour TOUT σ : toute la prescription est coupée. Ici on
// n'utilise que les certificats trouvés par propagation des supports (sans PL) : un motif
// sans support sur un triplet est nul, jusqu'au point fixe ; un domaine vide est un
// certificat. Le test est sain, et incomplet (le problème est NP-complet).
//
// S'y ajoutent les témoins : un trou prescrit v > m doit pouvoir emboîter une paire connue
// de valeur v ; s'il n'en reste qu'une, elle est imposée.

#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <vector>

namespace lifted {

struct Tables {
	std::array<std::array<int, 4>, 12> pat;    // motifs modulo renversement
	std::array<uint64_t, 12> forbid{};         // couples (paire intérieure, paire extérieure)
	std::array<uint16_t, 4096> compat{};       // masques des 4 triplets → motifs possibles
	std::array<uint16_t, 4096> proj{};         // motifs possibles → masques des 4 triplets
	int pid[4][4];

	Tables() {
		int id = 0;
		for (int a = 0; a < 4; ++a)
			for (int b = a + 1; b < 4; ++b) pid[a][b] = pid[b][a] = id++;
		std::array<int, 4> s{0, 1, 2, 3};
		int k = 0;
		std::array<uint16_t, 12> trip{};
		do {
			if (s[0] > s[3]) continue;
			pat[k] = s;
			for (int i = 0; i < 4; ++i)
				for (int j = i + 1; j < 4; ++j)
					for (int u = i; u <= j; ++u)
						for (int v = u + 1; v <= j; ++v)
							if (u != i || v != j) forbid[k] |= 1ULL << (6 * pid[s[u]][s[v]] + pid[s[i]][s[j]]);
			for (int e = 0; e < 4; ++e) { // triplet sans e : quel élément est au milieu ?
				int seen = 0, mid = -1;
				for (int x : s)
					if (x != e && ++seen == 2) mid = x;
				trip[k] |= 1 << (3 * e + mid - (mid > e));
			}
			++k;
		} while (std::next_permutation(s.begin(), s.end()));
		for (int c = 0; c < 4096; ++c)
			for (int p = 0; p < 12; ++p) {
				if ((trip[p] & c) == trip[p]) compat[c] |= 1 << p;
				if (c >> p & 1) proj[c] |= trip[p];
			}
	}
};

inline const Tables& tables() {
	static const Tables t;
	return t;
}

//! Motifs du quadruplet (e0,e1,e2,e3) sans emboîtement inversé entre paires connues de D.
template<class Dist>
uint16_t allowedPatterns(const std::vector<std::vector<Dist>>& D, Dist missing, int e0, int e1, int e2, int e3) {
	const Tables& tb = tables();
	const int e[4] = {e0, e1, e2, e3};
	Dist d[6];
	for (int a = 0; a < 4; ++a)
		for (int b = a + 1; b < 4; ++b) d[tb.pid[a][b]] = D[e[a]][e[b]];
	uint64_t gt = 0; // bit (p,q) : d(p) > d(q), connues toutes deux
	for (int p = 0; p < 6; ++p)
		if (d[p] != missing)
			for (int q = 0; q < 6; ++q)
				if (d[q] != missing && d[p] > d[q]) gt |= 1ULL << (6 * p + q);
	uint16_t a = 0;
	for (int p = 0; p < 12; ++p)
		if (!(gt & tb.forbid[p])) a |= 1 << p;
	return a;
}

//! Même chose pour la condition à quatre points R4 : a < b < c < e exige
//! max(ab,ce) ≤ max(ac,be) ≤ max(ae,bc). Un motif n'est interdit que si une paire connue de
//! gauche dépasse les DEUX paires connues de droite : sinon les trous du quadruplet se
//! remplissent (la première paire se compare aussi à la dernière, par transitivité) : la règle est
//! exacte sur quatre éléments. Contrairement à (n), l'absence de motif interdit ne suffit pas à compléter.
template<class Dist>
uint16_t allowedPatternsR4(const std::vector<std::vector<Dist>>& D, Dist missing, int e0, int e1, int e2, int e3) {
	const Tables& tb = tables();
	const int e[4] = {e0, e1, e2, e3};
	auto above = [&](int a, int b, int c, int d, int f, int g) { // ab > max(cd, fg), toutes connues
		Dist x = D[a][b], y = D[c][d], z = D[f][g];
		return x != missing && y != missing && z != missing && x > std::max(y, z);
	};
	uint16_t r = 0;
	for (int p = 0; p < 12; ++p) {
		int a = e[tb.pat[p][0]], b = e[tb.pat[p][1]], c = e[tb.pat[p][2]], f = e[tb.pat[p][3]];
		if (!(above(a, b, a, c, b, f) || above(c, f, a, c, b, f) || above(a, c, a, f, b, c) || above(b, f, a, f, b, c) ||
				above(a, b, a, f, b, c) || above(c, f, a, f, b, c))) // à travers un trou de ac, bf (étape 22)
			r |= 1 << p;
	}
	return r;
}

template<class Dist>
using Rule = uint16_t (*)(const std::vector<std::vector<Dist>>&, Dist, int, int, int, int);

template<class Dist>
class Lift {
public:
	using Mat = std::vector<std::vector<Dist>>;

	//! n ≤ 64. `missing` est la valeur des trous.
	Lift(const Mat& D, Dist missing, Rule<Dist> rule = allowedPatterns<Dist>) : rule_(rule), Dp_(D), miss_(missing), n_(D.size()) {
		const int n = n_;
		full_ = n == 64 ? ~0ULL : (1ULL << n) - 1;
		for (int i = 0; i < n; ++i)
			for (int j = i + 1; j < n; ++j)
				if (D[i][j] != missing) byValue_[D[i][j]].push_back({i, j});
		T_.assign(c3(n), 7);
		Q_.assign(c4(n), 0xFFF);
		inq_.assign(c4(n), 0);
		undecided_ = T_.size();
		B_.assign(n, std::vector<uint64_t>(n, 0));
		for (int i = 0; i < n; ++i)
			for (int j = 0; j < n; ++j)
				if (i != j) B_[i][j] = full_ & ~(1ULL << i) & ~(1ULL << j);
		for (int l = 3; l < n; ++l)
			for (int k = 2; k < l; ++k)
				for (int j = 1; j < k; ++j)
					for (int i = 0; i < j; ++i)
						if (!bad_ && !refresh(i, j, k, l)) bad_ = true;
		// Les triplets de n = 3 ne sont vus par aucun quadruplet : l'oracle s'en charge.
		if (!bad_) bad_ = !propagate();
		trail_.clear();
	}

	bool contradiction() const { return bad_; }
	bool decided() const { return n_ >= 4 && undecided_ == 0; }
	size_t undecided() const { return undecided_; }
	size_t mark() const { return trail_.size(); }
	const std::vector<std::vector<uint64_t>>& between() const { return B_; }

	//! Prescrit v au trou {x,y} et propage ; false = certificat (aucun ordre ne la réalise).
	//! Toujours suivi de undo(marque prise avant l'appel, x, y).
	bool prescribe(int x, int y, Dist v, Dist m) {
		Dp_[x][y] = Dp_[y][x] = v;
		if (v != m) wit_.push_back({x, y, v});
		else wit_.push_back({x, y, miss_});
		for (int u = 0; u < n_; ++u)
			for (int w = u + 1; w < n_; ++w)
				if (u != x && u != y && w != x && w != y) {
					std::array<int, 4> q{x, y, u, w};
					std::sort(q.begin(), q.end());
					if (!refresh(q[0], q[1], q[2], q[3])) return clearQueue();
				}
		return propagate();
	}

	void undo(size_t mark, int x, int y) {
		rewind(mark);
		Dp_[x][y] = Dp_[y][x] = miss_;
		wit_.pop_back();
	}

	//! Diagnostic (étape 22) : pour un trou prescrit v > m, l'une des paires connues de valeur v doit
	//! être emboîtée ; true si, pour un même trou, chaque choix est réfuté (en `depth` choix au plus).
	bool refutedByWitnesses(int depth) {
		if (depth == 0) return false;
		for (size_t i = 0; i < wit_.size(); ++i) {
			auto w = wit_[i];
			if (w.v == miss_) continue;
			uint64_t in = B_[w.x][w.y] | 1ULL << w.x | 1ULL << w.y;
			bool all = true;
			for (auto& q : byValue_[w.v]) {
				if (!(in >> q.first & 1) || !(in >> q.second & 1)) continue;
				size_t mark = trail_.size();
				bool ok = forceMiddle(w.x, q.first, w.y) && forceMiddle(w.x, q.second, w.y);
				if (!ok) clearQueue();
				ok = ok && propagate() && !refutedByWitnesses(depth - 1);
				rewind(mark);
				if (ok) { all = false; break; }
			}
			if (all) return true;
		}
		return false;
	}

	void rewind(size_t mark) {
		while (trail_.size() > mark) {
			auto& c = trail_.back();
			if (c.quad) Q_[c.idx] = c.old;
			else {
				undecided_ += (popc(c.old) > 1) - (popc(T_[c.idx]) > 1);
				T_[c.idx] = c.old;
				setB(c.a, c.b, c.c, c.old);
			}
			trail_.pop_back();
		}
	}

	//! Bornes de d̂(x,y) valables pour tous les ordres restants : lo = plus grande paire
	//! connue sûrement emboîtée dans {x,y}, hi = plus petite paire connue qui l'emboîte.
	std::pair<Dist, Dist> range(int x, int y, Dist m, Dist M) const {
		Dist lo = m, hi = M;
		uint64_t in = sure(x, y) | 1ULL << x | 1ULL << y;
		for (int c = 0; c < n_; ++c)
			for (int d = c + 1; d < n_; ++d) {
				if (Dp_[c][d] == miss_) continue;
				if ((in >> c & 1) && (in >> d & 1)) lo = std::max(lo, Dp_[c][d]);
				if (Dp_[c][d] < hi && inside(c, d, x) && inside(c, d, y)) hi = Dp_[c][d];
			}
		return {lo, hi};
	}

	//! Une paire connue de valeur v peut-elle encore être emboîtée dans {x,y} ?
	bool witnessPossible(int x, int y, Dist v) const { return candidates(x, y, v).first > 0; }

	//! L'unique ordre (à renversement près) quand tous les triplets sont décidés.
	std::vector<int> order() const {
		int a = 0;
		for (int x = 0; x < n_; ++x) { // une extrémité n'est jamais au milieu
			bool mid = false;
			for (int u = 0; u < n_ && !mid; ++u)
				for (int w = u + 1; w < n_ && !mid; ++w)
					if (u != x && w != x) mid = B_[u][w] >> x & 1;
			if (!mid) { a = x; break; }
		}
		std::vector<int> s(n_);
		for (int x = 0; x < n_; ++x) s[x] = x;
		auto rank = [&](int x) { return x == a ? -1 : popc(B_[a][x]); };
		std::sort(s.begin(), s.end(), [&](int x, int y) { return rank(x) < rank(y); });
		return s;
	}

private:
	struct Change { bool quad; uint32_t idx; uint16_t old; uint8_t a, b, c; };
	struct Wit { int x, y; Dist v; };

	static int popc(uint64_t x) { return __builtin_popcountll(x); }
	static size_t c2(size_t j) { return j * (j - 1) / 2; }
	static size_t c3(size_t k) { return k * (k - 1) * (k - 2) / 6; }
	static size_t c4(size_t l) { return l < 4 ? 0 : l * (l - 1) * (l - 2) * (l - 3) / 24; }
	static size_t ti(int i, int j, int k) { return c3(k) + c2(j) + i; }
	static size_t qi(int i, int j, int k, int l) { return c4(l) + c3(k) + c2(j) + i; }

	void setBit(int x, int y, int z, bool on) {
		if (on) { B_[x][y] |= 1ULL << z; B_[y][x] |= 1ULL << z; }
		else { B_[x][y] &= ~(1ULL << z); B_[y][x] &= ~(1ULL << z); }
	}
	void setB(int i, int j, int k, int mask) {
		setBit(j, k, i, mask & 1); setBit(i, k, j, mask & 2); setBit(i, j, k, mask & 4);
	}

	bool isSure(int c, int x, int d) const { // x sûrement entre c et d
		return (B_[c][d] >> x & 1) && !(B_[x][d] >> c & 1) && !(B_[c][x] >> d & 1);
	}
	bool inside(int c, int d, int x) const { return x == c || x == d || isSure(c, x, d); }
	uint64_t sure(int x, int y) const {
		uint64_t s = 0;
		for (int c = 0; c < n_; ++c)
			if (c != x && c != y && isSure(x, c, y)) s |= 1ULL << c;
		return s;
	}

	//! Retire du quadruplet les motifs interdits par D′ (emboîtements inversés).
	bool refresh(int i, int j, int k, int l) {
		uint16_t a = rule_(Dp_, miss_, i, j, k, l);
		size_t q = qi(i, j, k, l);
		a &= Q_[q];
		if (!a) return false;
		if (a != Q_[q]) {
			trail_.push_back({true, (uint32_t)q, Q_[q], 0, 0, 0});
			Q_[q] = a;
			push(i, j, k, l, q);
		}
		return true;
	}

	void push(int i, int j, int k, int l, size_t q) {
		if (inq_[q]) return;
		inq_[q] = 1;
		queue_.push_back({(uint8_t)i, (uint8_t)j, (uint8_t)k, (uint8_t)l});
	}

	bool clearQueue() {
		for (; head_ < queue_.size(); ++head_) {
			auto& e = queue_[head_];
			inq_[qi(e[0], e[1], e[2], e[3])] = 0;
		}
		queue_.clear(); head_ = 0;
		return false;
	}

	bool restrict3(int i, int j, int k, int mask) {
		size_t t = ti(i, j, k);
		int now = T_[t] & mask;
		if (now == T_[t]) return true;
		if (!now) return false;
		trail_.push_back({false, (uint32_t)t, T_[t], (uint8_t)i, (uint8_t)j, (uint8_t)k});
		undecided_ -= (popc(T_[t]) > 1) - (popc(now) > 1);
		T_[t] = now;
		setB(i, j, k, now);
		for (int z = 0; z < n_; ++z) {
			if (z == i || z == j || z == k) continue;
			int a = i, b = j, c = k, d = z;
			if (d < c) std::swap(c, d);
			if (c < b) std::swap(b, c);
			if (b < a) std::swap(a, b);
			push(a, b, c, d, qi(a, b, c, d));
		}
		return true;
	}

	bool quads() {
		const Tables& tb = tables();
		while (head_ < queue_.size()) {
			auto e = queue_[head_++];
			int i = e[0], j = e[1], k = e[2], l = e[3];
			size_t q = qi(i, j, k, l);
			inq_[q] = 0;
			int c = T_[ti(j, k, l)] | T_[ti(i, k, l)] << 3 | T_[ti(i, j, l)] << 6 | T_[ti(i, j, k)] << 9;
			uint16_t a = Q_[q] & tb.compat[c];
			if (!a) return clearQueue();
			if (a != Q_[q]) {
				trail_.push_back({true, (uint32_t)q, Q_[q], 0, 0, 0});
				Q_[q] = a;
			}
			int p = tb.proj[a];
			if (p != c && !(restrict3(j, k, l, p & 7) && restrict3(i, k, l, p >> 3 & 7) &&
							restrict3(i, j, l, p >> 6 & 7) && restrict3(i, j, k, p >> 9 & 7)))
				return clearQueue();
		}
		queue_.clear(); head_ = 0;
		return true;
	}

	//! (nombre de candidats, borné à 2 ; le premier)
	std::pair<int, std::pair<int, int>> candidates(int x, int y, Dist v) const {
		std::pair<int, std::pair<int, int>> r{0, {-1, -1}};
		uint64_t in = B_[x][y] | 1ULL << x | 1ULL << y;
		auto it = byValue_.find(v);
		if (it == byValue_.end()) return r;
		for (auto& p : it->second)
			if ((in >> p.first & 1) && (in >> p.second & 1)) {
				if (++r.first == 1) r.second = p;
				else break;
			}
		return r;
	}

	bool forceMiddle(int x, int c, int y) {
		if (c == x || c == y) return true;
		std::array<int, 3> t{x, c, y};
		std::sort(t.begin(), t.end());
		return restrict3(t[0], t[1], t[2], 1 << (std::find(t.begin(), t.end(), c) - t.begin()));
	}

	bool propagate() {
		for (;;) {
			if (!quads()) return false;
			for (auto& w : wit_) {
				if (w.v == miss_) continue;
				auto c = candidates(w.x, w.y, w.v);
				if (c.first == 0) return clearQueue();
				if (c.first == 1 && !(forceMiddle(w.x, c.second.first, w.y) && forceMiddle(w.x, c.second.second, w.y)))
					return clearQueue();
			}
			if (queue_.empty()) return true;
		}
	}

	Rule<Dist> rule_;
	Mat Dp_;
	Dist miss_;
	int n_;
	uint64_t full_;
	bool bad_ = false;
	std::map<Dist, std::vector<std::pair<int, int>>> byValue_;
	std::vector<uint8_t> T_;       // milieux possibles de chaque triplet
	std::vector<uint16_t> Q_;      // motifs possibles de chaque quadruplet
	std::vector<char> inq_;
	std::vector<std::vector<uint64_t>> B_; // B[x][y] : éléments possibles entre x et y
	size_t undecided_ = 0, head_ = 0;
	std::vector<std::array<uint8_t, 4>> queue_;
	std::vector<Change> trail_;
	std::vector<Wit> wit_;
};

} // namespace lifted
