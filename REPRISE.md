# Mémo de reprise — projet signchange (état au 2026-12-14)

À lire en premier dans toute nouvelle session du projet signchange.

## Périmètre

- Ce dépôt étudie le **comptage de changements de signe** sur des vecteurs et
  matrices {-1, 0, +1} (zéros = entrées manquantes) et son usage pour les
  **dissimilarités de Robinson avec missing entries** (D. Fortin, I. Tseveendorj).
- Il est **organisé à part du projet Extended PC Trees** (S-nodes, ~X,
  Kalmanson, companion `sector_nodes.tex`, diagramme Stiefel / SPD), qui reste
  dans le dépôt `robinson`. Ici, `robinson` et `pc-tree` ne sont que des
  sous-modules (`deps/robinson`, `deps/pc-tree`) utilisés en lecture : le
  paquet Julia `Antimatroid` vient de `deps/robinson`.
- **Les deux projets sont liés, et formaliser ce lien fait partie de l'étude.**
  L'approche par changement de signe vise les mêmes objets que les S-nodes :
  les missing entries de Robinson. L'indice le plus concret est le critère
  d'emboîtement (n) de B2 (paires connues emboîtées dans σ, valeurs dans le
  même ordre), qui pourrait se lire sur les PQ-trees / PS-trees de
  `deps/robinson`. Les notes du projet Extended PC Trees sur signchange
  restent donc pertinentes.
- `qap_sign` (« Minimizing sign changes rowwise ») est publié : hors du champ
  de l'étude. Le résultat A est gardé dans `paper/resultA.tex`.
- Expériences en **Julia** (préférence de l'auteur) ; git en SSH sur le PC.

## Résultats acquis

### Piste A — `experiments/checkA.jl`
τ° = nombre d'alternances ± une fois les zéros retirés. Sur {-1,0,1}^n
(circulaire et linéaire) : τ° ≤ τ ; τ° = min τ sur les complétions ±1 ;
τ° = min ½‖Dy‖₁ sur la boîte (relaxation TV exacte, PL) ; la relaxation
quadratique n'est pas exacte ; τ° n'est pas quadratique en (x, x∘x).

### Piste B, étape 1 — `experiments/checkB1.jl`, `checkB1.out`
Pour un ordre σ et une dissimilarité incomplète D :
(a) signes par ligne (un seul bloc de +1 une fois les zéros retirés, pour
toute ligne et tout seuil), (b) `is_compatible` (Aracena–Thraves Caro),
(c) `completable`. Résultat : (a) = (b) partout ; (c) ⊆ (b) ; écarts
(b) ∖ (c) rares, par paires (σ et son renversé). Identité :
blocs de +1 = (τ°_lin + [premier = +1] + [dernier = +1]) / 2.

### Piste B, étape 2 — `experiments/checkB2.jl`, `checkB2.out`
Matrice de signes symétrique S_t (seuil t parmi les valeurs connues). Dans la
ligne x lue selon σ, un zéro en y est forcé à +1 par un +1 au-delà de y, à −1
par un −1 entre x et y. Critères : (a2) aucun conflit direct (entrée manquante
forcée à +1 par une de ses deux lignes et à −1 par l'autre) ; (a3) idem après
propagation jusqu'au point fixe ; (n) emboîtement : paires connues
{c,d} ⊆ [a,b] dans σ ⇒ d(c,d) ≤ d(a,b).

**Résultat : (a2) = (a3) = (n) = (c) sur tous les ordres compatibles**
(Robinson à trous n = 4…7 ; matrices quelconques à trous n = 4…6, ≈ 300 000
ordres). La propagation n'apporte rien : un conflit direct suffit toujours.

Argument (à rédiger en preuve) : les inégalités de Robinson engendrent par
transitivité exactement l'emboîtement des intervalles de σ. Si
[c,d] ⊆ [a,b] avec d(c,d) > d(a,b), les paires intermédiaires {a,d}, {c,b}
sont connues (alors (b) échoue) ou manquantes ; au seuil t = d(a,b), d(a,d)
est forcé à +1 par la ligne a (+1 en b) et à −1 par la ligne d (−1 en c).
Exemple minimal (n = 4, σ = 1 2 4 3) dans `checkB2.out`.

### Piste B, étape 3 — `paper/resultB.tex`
Preuve rédigée de **(b) ∧ (a2) ⇔ (c) ⇔ (n)** (théorème `thm:resultB`), avec
(a) ⇔ (b) (lemme `lem:avsb`). Points clés : les inégalités de Robinson sont
les emboîtements à extrémité commune, tout emboîtement en est une chaîne de
longueur ≤ 2 (lemme `lem:nesting`) ; sous (n), d̂(p) = max des valeurs
connues emboîtées dans p est la plus petite complétion compatible ; un
emboîtement inversé {c,d} ⊆ [a,b] se lit soit sur un triplet ((b)), soit sur
un conflit direct en {a,d} au seuil d(a,b) ((a2)) ; les remplissages forcés
sont vrais pour toute complétion compatible, d'où l'inutilité de la
propagation. Lecture τ° : un zéro est forcé ssi toutes les complétions de la
demi-ligne à au plus un changement de signe y prennent la même valeur ;
(a2) = accord deux à deux des lignes qui partagent l'entrée manquante, et le
théorème dit que ces accords locaux suffisent (local → global). Nuance
notée : sur une demi-ligne sans −1, la relaxation TV fixe à +1 des zéros de
queue qui ne sont pas forcés au sens de (a2).

### Piste B, étape 4 — `experiments/checkB3.jl`, `checkB3.out`
Recherche d'un ordre. Par le théorème, (c) = ∪_σ F(d̂_σ), où F(d̂_σ) est
l'ensemble des ordres compatibles de la plus petite complétion d̂_σ : une
union exacte de PQ-trees (d̂_σ est complète), obtenue sans brancher sur les
valeurs des entrées manquantes. Monotonie (prouvée, vérifiée) :
τ ∈ F(d̂_σ) ⇒ d̂_τ ≤ d̂_σ. Résultats négatifs : les classes « même d̂ » ne
sont pas des frontières de PQ-trees (la partition échoue souvent) ; les d̂
minimaux pour ≤ ne couvrent pas (c) ; (c) n'est souvent pas une seule
frontière de PQ-tree. Comparaison avec les classes de complétion maximales
(`completion_union` de deps/robinson, ici par force brute) : mêmes familles
dans 65 à 100 % des instances, un peu plus d'arbres côté d̂ (ex. 1,72 contre
1,5 pour n = 5, 3 trous) et parfois un F(d̂) maximal strictement contenu dans
une classe de complétion. Limite : il faut encore énumérer les σ pour obtenir
les d̂ ; question ouverte : énumérer les d̂_σ directement (les secteurs des
PS-trees donnent-ils les emboîtements possibles ?).

### Piste B, étape 5 — `experiments/checkB4.jl`, `checkB4.out`
Énumérer les d̂ sans énumérer σ. **Obstacle** : reconnaître une matrice de
Robinson incomplète (existence d'une complétion) est NP-complet (Cygan et
al., cité dans arXiv:2101.03033, sans algorithme sous-exponentiel sous ETH ;
O(|w|^b n²) pour b trous) : aucune énumération polynomiale en général. Une
marche par transpositions adjacentes échoue aussi (ordres complétables non
connexes, jusqu'à 9 composantes). **Choix retenu (FPT, branchement sur les
témoins)** : recherche « lampe de poche » trou par trou, valeur v(p) ∈ W
(valeurs connues, m comprise) ; une prescription partielle est réalisable
s'il existe σ avec (n) pour D complétée sur les trous prescrits et, pour
v(p) > m, une paire connue de valeur v(p) emboîtée dans p (témoin). Les
feuilles sont en bijection avec les d̂ (sans doublon, vérifié partout) et la
recherche fait au plus 1 + b·|W|·#d̂ appels à l'oracle (vérifié), contre |W|^b
prescriptions (ex. n = 7, 5 trous : 44 appels contre 30 827). L'oracle reste
NP-difficile ; ici par force brute. À faire : l'implémenter avec les PQ-trees
/ PS-trees (test de `completion_union` + contraintes de témoin), ce qui
remplacerait les 2^(secteurs−1) orientations des S-nodes par un nombre
d'appels proportionnel au nombre de d̂.

### Piste B, étape 6 — `experiments/checkB5.jl`, `checkB5.out`
Oracle de la recherche lampe de poche avec le prototype PSTree
(`deps/robinson/experiments/pstree.jl`) : pivot p = ligne la moins trouée,
ses trous prescrits d'abord (sans oracle tant qu'elle est incomplète), puis
PSTree de D′ (insertion des lignes, `infer_local!` avec lignes incomplètes,
`frontier`) et test de (n) + témoins sur la frontière. **Exact** : mêmes d̂
que la force brute sur 480/480 instances (n = 4…7, 1 à 4 trous). Frontière
parcourue < 2 ordres par appel en moyenne (souvent 0 : contradiction des
secteurs). Robinson à trous : n = 30 avec 20 trous en ~1 s (≈ 930 appels,
1 d̂). **Limite** : `frontier` énumère les permutations des groupes
d'égalité ; sur les ultramétriques, n = 10 avec 8 trous ~25 s, n = 12 ne
termine pas. Suite : tester (n) et les témoins sur l'arbre normalisé
(P-nœuds factorisés) ou dans le PSTree C++ de `deps/pc-tree`.

### Piste B, étape 7 — `experiments/cpp/flashlight_ps.cpp`, `flashlight_ps.out`
Même recherche lampe de poche, en C++, oracle exact « coin d'abord » (idée de
Dominique : la plus grande entrée dans le coin supérieur droit, couplée à un
second seuil). (1) Lemme du coin : les extrémités {a,b} portent la plus grande
valeur connue de D′ ou un trou. (2) Second seuil : on place les éléments de
gauche à droite ; pour σ_i placé et y restant avec d′(σ_i,y) connue, le
maximum des paires connues de [i,k] doit rester ≤ d′(σ_i,y) (la ligne de a
croît, celle de b décroît). (3) Jumeaux (lignes identiques dans D et D′)
ordonnés. (4) Filtre PSTree C++ (`deps/pc-tree`, contradiction des secteurs
pour un pivot à ligne complète). **Exact** : mêmes d̂ que la force brute sur
640/640 instances (Robinson et ultramétriques, n = 4…7). **Ultramétriques
terminées** : n = 16 avec 8 trous en ~8 s, n = 20 en ~2 min (le prototype
Julia ne finissait pas à n = 12). Robinson : n = 40 avec 20 trous en ~1 s.
**Ablation** : le second seuil fait presque tout (nœuds divisés par 100 à
7 000) ; le coin réduit de ×1,2 à ×16, les jumeaux jusqu'à ×1,7 ; le filtre
PSTree réduit les nœuds (×1,1 à ×6,5) mais coûte plus qu'il ne rapporte en
temps sur Robinson.
Construction : voir l'en-tête du fichier (lib `libPCTree.a` puis g++).

## Pistes de suite (non décidées)

1. ~~Rédiger la preuve~~ fait (étape 3, `paper/resultB.tex`) ; reste à
   l'insérer dans un article et à la faire relire.
2. Relier au sous-différentiel de la fonction sign change counting
   (`paper/sign_diff.tex`) : le conflit direct comme obstruction locale.
3. Recherche d'un ordre : étape 4 faite (union de PQ-trees indexée par les
   complétions minimales d̂_σ) ; reste à énumérer les d̂_σ sans énumérer σ,
   par exemple à partir des secteurs des PS-trees.

## Environnement d'exécution (session Claude)

- Julia s'installe dans l'espace temporaire depuis julialang-s3.julialang.org
  (`julia-1.11.7-linux-x86_64.tar.gz`).
- `storage.julialang.net` (serveur de paquets) est bloqué : JuMP/HiGHS
  (checkA) ne s'installent pas. Pour B1/B2, environnement minimal :
  `JULIA_PKG_SERVER="" julia --project=/tmp/env -e 'using Pkg; Pkg.develop(path="deps/robinson")'`
  puis `julia --project=/tmp/env experiments/checkB2.jl`.
- `git submodule update --init deps/robinson` fonctionne (robinson est lisible).
- Sur le PC : `cd experiments && julia --project=. checkB2.jl 2>&1 | tee checkB2.out`
  (le `2>&1` garde les erreurs dans la sortie).
