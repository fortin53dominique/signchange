# Mémo de reprise — projet signchange (état au 2026-12-30)

À lire en premier dans toute nouvelle session du projet signchange.

## Pour reprendre : bilan du 2026-12-30 (fin de session)

**Point d'arrêt.** Dominique arrête le 2026-12-30, après les étapes 21 et 22 (exemples s12, u19, r19 ;
explication du gain de la version liftée). Tout le travail scientifique est fusionné sur `main` (PR 1 à 27).

**À faire en premier : la relecture de la section 8.1** de `paper/pruning_threshold.pdf`, fusionnée avant
relecture. Dans l'ordre :
- étapes 18 et 19 : `prop:patterns` (8.2), `lem:unique` (8.3), `prop:certsort` (8.4) ;
- étape 21 : exemples, figure 1 et tableau 8 ;
- étape 22, pages 21 à 23 : `prop:pay` (8.5), `prop:rigid` (8.6), `thm:tree` (8.7), `thm:balls` (8.8),
  `cor:complete` (8.9), `rem:r4open` (8.10). Point à vérifier de près : dans `thm:tree`, le passage de la
  famille de blocs, fermée par union, intersection et différence, au PQ-arbre (cité de Booth et Lueker).

**Pour redémarrer.**
1. Sur le PC : `cd ~/TeX/SignChange && git pull && git submodule update --init deps/robinson`.
2. Lire ce bilan, puis choisir dans « Suites ouvertes ». Le détail est plus bas, par étape.
3. Pour essayer une matrice (compilation : en-tête de `experiments/cpp/flashlight_ps.cpp`, sous-modules C++ : section « Environnement ») :
   `./build/flashlight_ps tree matrice.txt` donne l'arbre de tous les ordres compatibles et dit s'il est
   certifié ; `versus matrice.txt` compare les deux versions. Notation Julia acceptée, `m` = trou, n ≤ 64.

**Où en est-on, en quatre phrases.**
- La version originelle paie chaque valeur de chaque trou ; la liftée paie au plus un appel par complétion
  minimale, plus un par valeur impossible que les quadruplets laissent passer (démontré, R3).
- Pour la sériation, l'objet utile est l'arbre de tous les ordres compatibles (Dominique) ; il se certifie
  par des blocs locaux sans énumération, et les trous ne font rien perdre si chaque boule reste reliée (démontré, R3).
- Presque aucune valeur n'échappe aux quadruplets en R3 : au plus 0,35 % (observé, pas démontré).
- En R4, les quadruplets sont plus faibles, et la condition suffisante reste ouverte.

**État des articles.**
- `paper/pruning_threshold.tex` (25 pages, D. Fortin seul auteur) : à jour jusqu'à l'étape 22, sauf R4 : l'essai
  de l'étape 20 et le détail R4 de l'étape 22 n'y figurent pas, seulement la question ouverte. Attend la relecture de
  Dominique avant d'être rendu public ; titre à valider. Les essais checkL2 et checkL3 n'y figurent pas.
- `paper/quadruples_note.tex` (3 pages, note de travail) : mêmes preuves pour R3, plus le détail R4 (condition
  suffisante d'unicité, conflit à cinq éléments, tableau des manques).
- `paper/sign_diff.tex` (22 pages, D. Fortin et I. Tseveendorj) : contient `sec:lift`. Énoncés
  numérotés par section depuis la PR 21 (option svmult `envcountsect` ; ne pas revenir à
  `envcountchap`, qui donne 0.x faute de chapitre).

**Suites ouvertes (par priorité ; cette liste fait foi)**
1. **R4 : une condition suffisante qui porte sur les seuls trous** (`rem:r4open`), l'analogue de `thm:balls`.
   Départ : un quadruplet R4 garde toujours au moins deux motifs (a,b,c,e et b,a,e,c), il faut donc en croiser au moins deux.
   La condition d'unicité de la note (quadruplets consécutifs stricts) est démontrée mais rarement remplie, alors que la
   propagation conclut presque toujours pour n ≥ 20 et au plus 20 % de trous : chercher une condition sur
   des chaînes de quadruplets. Mesures : `r4_lift`, parties 4 à 7.
2. R3, supprimer les derniers manques : toutes les valeurs manquées observées sont réfutées en essayant aussi les
   témoins possibles d'un ou deux trous prescrits. L'ajouter à la recherche, et voir si cela se démontre.
3. R3, plusieurs arbres : quand les ordres ne forment pas un seul PQ-arbre, `thm:tree` ne certifie rien.
   Brancher jusqu'à obtenir une petite liste d'arbres certifiés, plutôt qu'un arbre par complétion minimale.
4. Le certificat de quadruplets pour un **préfixe** : partir des milieux imposés par P et comparer à
   (P1)–(P3) et aux motifs 2×2 (fin de la section 8.1).
5. Ordre sur le cercle pour les structures circulaires (Kalmanson, dépôt robinson).
6. Côté `sign_diff.tex` : Fréchet et Clarke de τ_N sur C^n (analogue de `lem:changecountfrechet`) ;
   version « secteurs de μ_6 » de `thm:winding` sur la sextique.

## Session du 2026-12-24 : relèvement du signe et ordre de Fiedler

**Origine de la session du 2026-12-24.**
Cette session est née d'une fertilisation croisée avec le projet Collatz (dépôt
collatz_geometry, sextique de Fermat x^6 + y^6 = 1) : le signe relevé sur la sextique a donné
une section de `sign_diff.tex`, puis un essai sur les Robinson à trous.

**1. Relèvement du signe (`sec:lift` de `paper/sign_diff.tex`, `experiments/checkL1.jl`).**
- Signe relevé σ_N = ζ_N^m (secteurs centrés), σ_2 = sgn ; sur la sextique, σ_6 = feuillet de z
  au-dessus de z^6, et les zéros du signe sont les points de ramification (`rem:sextic`).
- Comptages relevés polynomiaux par les caractères de μ_N (`lem:characters`, généralise
  `lem:changecomp`) ; Crofton : V/π = moyenne des comptages réels sur les projections.
- Chaîne 2|W| ≤ V/π ≤ τ_N ≤ ‖Du‖², la dernière ssi N ≤ 6 (`prop:liftchain`) ; pinceau relevé
  comme Q-sous-gradient (`prop:liftpencil`).
- **`thm:winding` / `cor:windingQ`** (preuve complète) : avec l'application relevée
  Re : C^n → R^n (p = 2n), q(x, d) = 2|W(x + d)| est un Q-sous-gradient de τ, et
  max_y 2|W(x + iy)| = τ(x) − 2·[τ(x) = n]. Le nombre de changements de signe est l'enroulement
  maximal d'un relèvement complexe. Première réponse à la question des conclusions
  (applications relevées p > n).

**2. Robinson à trous : relever l'ordre (`checkL2.jl`, `checkL3.jl`).**
- Le relèvement du signe agit à ordre fixé, où tout est déjà polynomial : il ne change pas la
  complexité (NP-complet, pas de sous-exponentiel sous ETH).
- Relever l'**ordre** (vecteur de Fiedler, puis réparation par transpositions adjacentes) certifie
  « oui » par le critère (n) sur 88 à 100 % des Robinson à trous mélangés, n = 20–30, jusqu'à 2n
  trous. Le cercle (vecteurs propres 2 et 3) est moins bon sur ces instances linéaires ; les
  égalités (ultramétriques) dégradent tout.
- Lampe de poche de checkB5 démarrée avec cet ordre : **reconnaissance** sans appel à l'oracle dès
  que l'ordre vérifie (n), temps ÷25–30 ; **énumération complète** sans gain notable, car le coût est
  dans les prescriptions irréalisables, qu'aucun ordre ne certifie. Le cache de témoins seul retire
  1/3 des appels sur les ultramétriques.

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
temps sur Robinson. **Décision (Dominique)** : on garde le filtre PSTree
malgré ce coût, car les S-nodes généralisent au-delà de 3 points.
Construction : voir l'en-tête du fichier (lib `libPCTree.a` puis g++).

### Piste B, étape 8 — `paper/resultB.tex` (section `sec:secondthreshold`)
Formalisation du second seuil. Lemme du coin (`lem:corner`) : dans un ordre
(n), toute paire connue d'un bloc [σ_i,σ_j] vaut au plus d̂(σ_i,σ_j) ; les
extrémités portent la plus grande valeur connue ou un trou. Proposition
`prop:prefix` : pour un préfixe P = σ_1…σ_k, la dernière extrémité b et les
restants R, (n) implique (P1) d′(σ_i,u) ≥ μ_i = valeur de coin du bloc placé
[σ_i,σ_k] (le second seuil), (P2) d′(σ_i,u) ≥ d′(σ_j,u) pour i < j ≤ k
(ligne de u sur P), (P3) pour b, d′(σ_i,b) ≥ toute paire connue entre σ_i…
et R ∪ {b} ; et réciproquement ce sont exactement les inégalités de (n) dont
l'emboîtement est décidé par (P, R, b). Lecture en signes : (P2) = critère (a)
sur la demi-ligne de u ; (P1) = critère (a) sur la ligne de σ_i dans la
complétion minimale du bloc, au seuil t < μ_i. Lien S-nodes : (P2) = règle
des couches d'un S-node de pivot u ; (P1), (P3) = lemme du coin des pivots
`Corner`/`End`. (P2)–(P3) ajoutés à l'oracle C++ (`lookahead = 2`) : nœuds
encore divisés par 2 à 3,5 ; exact sur 640/640 instances ; ultramétriques
n = 16 avec 8 trous ~4 s (contre ~8 s), n = 20 ~1 min (contre ~2 min).

### Draft — `paper/pruning_threshold.tex`, `pruning_threshold.bib`, `pruning_threshold.pdf`
« Thresholded sign changes prune the search for Robinson orders with missing
entries » (D. Fortin seul auteur ; titre à valider). Compile
(`pdflatex`, `bibtex`), 11 pages. Encapsule resultA (`\input{resultA}`,
section 2) et resultB (`\input{resultB}`, section 3, avec le second seuil),
puis établit : `prop:union` (ordres complétables = ∪ F(d̂_σ), monotonie),
`def:realizable` + `prop:flashlight` (prescription réalisée par σ ⇔ σ
complétable et v = d̂_σ ; feuilles en bijection avec les d̂ ; au plus
1 + b|W|N appels), `thm:oracle` (oracle coin + PSTree + (P1)–(P3) exact, et
rejet au plus tôt), tableaux d'expériences (checkB4, flashlight_ps : passage
à l'échelle, ablation), perspectives Q-sous-différentiel (`sec:signchange`).
Honnêteté : le gain est sensible à la sortie (N), pas un FPT au sens strict en
b ; QapSign = Fortin & Tseveendorj, ICAMI 2013, Springer PROMS 121 (2015), vérifié.

### Piste B, étape 9 — estimation de N (`flashlight_ps count`, `flashlight_ps_count.out`)
Question de Dominique : comparer 1 + b|W|N appels et |W|^b complétions. Dans le
draft (`sec:countN`, `prop:slot`, `tab:countN`) : appels ≤ 1 + |W|Σ_k min(N, |W|^k)
(jamais pire que l'arbre complet) ; N ≤ ∏ r_p et d̂_σ(x,y) est coincé entre
deux paliers consécutifs des lignes de x et y. Mesures : Robinson à trous
N = 1 presque toujours (n = 20, b = 40 : 10^3 appels contre 10^58 complétions) ;
ultramétriques r_p ≈ 2, N ≈ 1,5^b, |W| ≈ 4, gain jusqu'à 10^4 (b = 12).
Référence qap_sign complétée (ICAMI 2013, San Andrés ; Springer PROMS 121, 2015).

### Piste B, étape 10 — relaxation par le comptage (`sec:relaxation` du draft)
Demande de Dominique : le comptage agit-il comme une relaxation qui facilite
l'élagage ? Oui : `lem:taumono` (τ° décroît par suppression de composantes,
croît par remplissage des zéros) ; Π(σ) = Σ max(0, τ°(demi-ligne) − 1) s'annule
ssi (a) ⇔ (b), relaxation de (c) dont le saut est exactement les conflits
directs (a2) ; `prop:prefixbound` : (P1)–(P3) ⇔ τ° ≤ 1 sur les suites partielles
(H1)–(H3), donc l'oracle est un branch and bound sur Π, le second seuil μ_i
étant le remplissage du coin du bloc. Suite décidée : tester sur l'exemple
n = 4 de sign_diff une condition CS1 relevée (entrées manquantes dupliquées
par ligne, q explicites par dualité PL).

### Piste B, étape 11 — relevé du Q-sous-différentiel (`experiments/checkB6.jl`, `prop:lifted`)
Ordre σ et seuil t fixés, chaque entrée manquante dupliquée en une copie par
ligne (relevé ℝᵖ → ℝⁿ), système linéaire L_t(σ) : demi-lignes non croissantes
+ égalités de couplage. Prouvé et vérifié (n ≤ 7, toutes les paires
instance/ordre ; résolution exacte par propagation des bornes, sans PL, ~10 s) : sans couplage réalisable ∀t ⇔ (b) ; couplé réalisable ∀t ⇔ (c),
sans saut fractionnaire (arrondi par le signe) ; si irréalisable, un
sous-système d'une ligne ou de deux lignes + une égalité l'est déjà (certificat
de Farkas = conflit direct). Les copies contradictoires de la propagation
contiennent toujours un conflit direct. L'exemple n = 4 de sign_diff (contraintes non
convexes x(1−x²) = 0) n'est pas refait : le relevé contourne l'intégrité.
Reste ouvert : un seul Q-sous-gradient certifiant tout un sous-arbre (préfixe).

### Piste B, étape 12 — comparaison avec l'approche combinatoire (`flashlight_ps compare`, `flashlight_ps_compare.out`)
Port C++ de `completion_union` (deps/robinson/experiments/pqtree/pqtrees.jl :
énumération des valeurs candidates des trous, boules des lignes complètes dans
le PQ-tree, classes de complétion) contre la lampe de poche (coin + second
seuil + PSTree), mêmes instances. Accord partout. completion_union abandonne
(> 2·10⁶ branches) sur une bonne part des instances à 6–8 trous (jusqu'à 4 sur 5) ;
la lampe de poche finit tout, 3·10² à plus de 10³ fois plus vite sur les Robinson à ≥ 4 trous. Sur les ultramétriques
l'écart se réduit et s'inverse pour n = 16, 4 trous (0,09 s contre 0,36 s) :
peu de candidats, beaucoup d'égalités pour l'oracle. Tableau `tab:compare`.

### Piste B, étape 13 — orientations des S-nodes ajoutées à la comparaison
`snodeEnumerate` (frontier de experiments/pstree.jl en C++ : PSTree d'un pivot
de ligne complète, 2^(s−1) orientations, fusion par rang, groupes d'égalité,
boules des lignes complètes, test (n)) et la reconnaissance seule (appel racine
de l'oracle) ajoutées à `flashlight_ps compare`. Accord partout. S-nodes : un
seul secteur sur les Robinson, reconnaissance en ~10⁻⁴ s comme l'appel racine ;
inapplicable sans ligne complète (9/20 à 15/20 des quelconques à 6 trous) ;
explose sur les ultramétriques (abandon > 5·10⁶ ordres sur 4/5 et 5/5 à n = 16)
alors que l'appel racine reste < 10⁻⁴ s. Dominique : le côté défavorable sur les
ultramétriques n'est pas gênant, la cible est la sériation.

### Piste B, étape 14 — comptage par paires de lignes pour R4 (`experiments/checkB7.jl`)
Question de Dominique : le comptage reste-t-il une relaxation pour R4 ou K4 ?
Pas ligne par ligne (R4 n'impose pas la monotonie des lignes ; K4 est
incomparable avec le Robinson circulaire). Mais R4 se lit exactement sur des
paires de lignes de S_t : pour les lignes x < y et un côté extérieur (colonnes
après y ou avant x), (W) v_k=+ et u_l=+ ⇒ u_k=+ et v_l=+ (fenêtre : u et v
coïncident entre le premier + de v et le dernier + de u) et (S) u_k=+ et v_l=+ ⇒
S_t[x,y]=+. Vérifié : comptage nul ⇔ R4 sur toutes les paires instance/ordre
(n ≤ 7, matrices complètes) ; avec trous (zéros transparents), relaxation de la
complétion R4 (jamais en défaut, écart mesuré) ; élagage : l'anticipation (motifs
à un seul élément restant, placé en dernier, analogue du second seuil) divise les
nœuds par 8 à 20 (n = 7 à 9), mêmes ordres trouvés. K4 pas traité.

## Piste B, étape 15 — R4 dans le draft

- `paper/pruning_threshold.tex`, nouvelle section `sec:r4` (avant les perspectives) :
  définition de R4 (cite FortinSectorNodes), comptage Π⁴ sur paires de lignes
  (motifs (W) fenêtre et (S) entrée partagée), `prop:r4pairs` : exact sur les
  matrices complètes, relaxation avec trous ; anticipation par préfixe
  (analogue du second seuil) ; résultats de checkB7.
- `rem:kalmanson` : K4 (cyclique) dit que deux paires croisées de G_t forment
  une clique ; le comptage circulaire par lignes (Robinson circulaire) est
  incomparable à K4, il faudrait compter des motifs de cordes croisées.
- Puce ajoutée dans l'introduction.

## Étape 16 — QAP de qap_sign, ordre ternaire et comptage comme relaxation (`experiments/checkQ1.jl`)

Question de Dominique (2026-12-15) : le QAP de qap_sign a-t-il une alternative
avec l'ordre ternaire -1 < 0 < +1, dont le comptage des changements de signe
serait une relaxation donnant une permutation presque équivalente à celle du
B&B du QAP (validation du nom Q-sous-différentiel, gain en complexité) ?

- **Faisceau** (vérifié, 0 écart sur {0,±1}^n, n ≤ 7, linéaire et circulaire) :
  ‖l(x;k)‖² (lem:changecomp de sign_diff) = τ_s(x) = s‖Dx‖² + (1-s)‖D(x∘x)‖²,
  s = k², avec c_s(0,±1) = 1 et c_s(+1,-1) = 4s. Pour une matrice : un
  QAP(X; T_n, s AA^t + (1-s)(A∘A)(A∘A)^t) par valeur de s. Membres : s = 0
  support ; s = 1/4 comptage τ (= qap_sign, moyenne des trois relabellings) ;
  **s = 1/2 ordre ternaire, τ_{1/2} = ‖Dx‖₁** ; s = 1 AA^t sur les valeurs.
  Le Q-sous-gradient q(x,y;k_x,k_y), k_y ≤ 1/2 ≤ k_x, est la différence de deux
  objectifs QAP du faisceau : τ_{k_y²} ≤ τ ≤ τ_{k_x²}. C'est ce qui justifie le
  « Q » ; avec zéros transparents (τ°) ce n'est plus quadratique (résultat A).
- **Quasi-équivalence** (n = 10, m = 20, 40 instances, optima exacts) : la
  permutation τ-optimale évaluée sur le QAP ternaire s = 1/2 : écart moyen
  0,65 % (78 % exactement optimale) en sériation plantée ε = 0,05 ; 2,4 %
  avec ε = 0,15 ; 3,1 % sur données aléatoires. Plus faible pour s = 1
  (2,6 % à 11 %). τ°, τ_0 et τ_{1/8} sont de mauvais substituts (7 à 21 %).
  min τ_{1/2} / min τ ≈ 1,2–1,3.
- **Complexité : non validée en l'état.** τ est lui-même un QAP de même taille,
  donc la relaxation ne baisse pas la classe. Le gain vient de T_n : le QAP de
  qap_sign est un chemin hamiltonien (TSP) sur la distance de Hamming pondérée
  c_s, résolu par Held–Karp O(n²2ⁿ) plus vite que tout B&B ici. Dans un B&B
  sur préfixes, la borne par colonne (valeurs restantes, O(m) par nœud) fait
  100 à 3 000 fois plus de nœuds que Gilmore–Lawler (n = 8–11) ; elle ne gagne
  pas en temps sauf à n = 8 aléatoire.
- Parenthèse ajoutée au draft : `sec:qappencil` (fin de sec:signchange), puce dans l'introduction, biblio Held–Karp, Gilmore, Lawler.
- **Conséquence pour l'étape suivante** (Q-sous-gradient certifiant un
  préfixe) : un certificat qui lit chaque colonne séparément est trop faible ;
  il doit coupler les paires de lignes restantes comme Gilmore–Lawler, i.e.
  un dual d'affectation linéaire, ce qui rejoint la piste du dual linéaire.

## Étape 17 — certifier un préfixe par des précédences (`experiments/checkB8.jl`)

Choix de Dominique (2026-12-15) : pistes A (graphe de précédence sur R) et B
(R4 à deux lignes étendu en arbre) ensemble ; pas de borne Gilmore–Lawler
(« simple mais peu structurelle pour la sériation »).

- Principe : prop:prefix ⇒ un certificat de sous-arbre doit être une
  disjonction. Arc u → v (u, v ∈ R) si v avant u violerait (n) :
  d(σ_j,v) > d(σ_i,u), i ≤ j ≤ k. Cycle ⇒ aucun prolongement ; certificat de
  Farkas du système de positions p_u + 1 ≤ p_v.
- R4 : deux lignes de P et deux colonnes de R (motifs (W), (S) selon l'ordre
  des colonnes), et deux lignes de R sur les colonnes de P.
- Résultats (mêmes ordres trouvés partout) : R3, n ≤ 60, jusqu'à 50 % de trous :
  l'anticipation P1–P2 est déjà presque exacte (nœuds ≈ 3–5 n), jusqu'à ¼ des nœuds en moins.
  R4, n ≤ 20 : nœuds ÷ 3–11 (Robinson), ÷ 5–18 (bruitée), ÷ 7–88
  (quelconque) ; temps ÷ 1–9.
- **Aucun cycle long** : toutes les coupes viennent de 2-cycles. Prouvé pour R3
  sur données complètes (prop:precedence : après P2, arcs ⊆ dominance stricte).
  Le certificat d'un préfixe est donc un motif 2×2 (deux lignes placées, deux
  éléments restants). Draft : sous-section sec:twobytwo (après prop:prefixbound), puce d'introduction et phrase du résumé ; Dominique y voit l'algorithme le plus performant à ce jour pour R3 avec trous. R4 étant un affaiblissement de R3, son gain n'est pas surprenant.
- Suites possibles : disjonctions à trois éléments ({u,w} ⊆ R avant v) ; porter
  le test 2×2 dans l'oracle C++ (flashlight_ps) ; R3 difficile = ultramétriques.

## Étape 18 — relever l'ordre en motifs de quadruplets (`experiments/cpp/lifted_patterns.h`, `flashlight_ps lift`)

Demande de Dominique (2026-12-24) : reporter le relevé et le Q-sous-différentiel dans
l'expérimentation de `pruning_threshold` pour accélérer la recherche d'ordres compatibles.

- Les certificats de prop:lifted portent sur au plus 4 éléments. On relève donc σ en ses motifs
  sur les quadruplets ; le nombre de défauts V y est convexe, et un **seul** certificat dual
  V ≥ c > 0 vaut pour tous les ordres (`prop:patterns`, section `sec:patterns` du draft).
  Obtenu par propagation, sans PL. C'est un minorant affine de V, pas un Q-sous-gradient au
  sens strict sauf si c est atteint. Le relevé par enroulement (`thm:winding`) ne sert pas ici :
  il est exact à ordre fixé, où tout est déjà polynomial.
- Exact : 2500/2500 instances contre la force brute (n ≤ 7, 5 familles, 4 variantes).
- Énumération des d̂, temps ÷ 47 à 2000 sur Robinson (n ≥ 12), souvent sans aucun appel
  d'oracle ; ultramétriques ÷ 17 à 1200 (n = 20, 8 trous : 38 s → 0,03 s).
- Le cache d'ordres seul (variante B) ne gagne que ~10 % : le gain vient des certificats.
- Reconnaissance seule : **plus lent** sous 40 % de trous, ÷ 20–27 à 70 %, ÷ 500 et plus à
  80 % ; à 90 % presque aucun triplet n'est décidé et la difficulté revient. n ≤ 64.

## Étape 19 — pourquoi si vite avec peu de trous ? (`flashlight_ps fiedler`, `fiedler_order.h`)

Question de Dominique (2026-12-24) : Fiedler condense-t-il l'information, comme Fourier ? Cadre
pratique : peu de trous (sériation).

- **Ce n'est pas Fiedler, c'est la rigidité.** Avec peu de trous, une Robinson n'a qu'un ordre, et
  n−2 certificats locaux (« σ_{i+1} entre σ_i et σ_{i+2} ») le prouvent. À n = 30 et 10 % de trous,
  chacun a en moyenne 20 quadruplets témoins sur 27 : retirer quelques entrées ne les détruit pas.
  L'ancienne recherche payait b·|W| réfutations pour retrouver cette unicité.
- Les contradictions sont locales : un seul quadruplet réfute 84 à 97 % des mauvaises valeurs
  jusqu'à 20 % de trous, la propagation toutes.
- Témoin négatif : sur les ultramétriques, aucun triplet n'est décidé, même **sans** trou.
- Fiedler brut est exact sans trou (100 %), mais tombe à 0–14 % dès 5 % ; réparé, 82–96 % à 5 % et
  0–36 % à 20 %.
- **Tri certifié** (`certifiedSort`, sans Fiedler, O(n² log n)) : conclut sur presque toutes les Robinson
  jusqu'à 20 % de trous. n = 30, 5 % : 567 ms (étape 8), 4,1 ms (étape 18), 0,03 ms (tri) ; plus rapide
  aussi pour la reconnaissance. Il rend « seul ordre » ou « aucun », sinon passe la main au relevé.
- Correction : `flashlightLifted` rendait 0 feuille au lieu d'une sur certaines matrices sans trou
  (PR 23) ; sans effet sur les tableaux, qui ont tous des trous.
- Dans le draft, section 8.1 : lemme d'unicité (`lem:unique`) et tri certifié (`prop:certsort`).

## Étape 20 — au-delà de R3 : R4 (`experiments/cpp/r4_lift.cpp`)

- À ordre fixé, R4 est un système x ≤ max(y,z) : la plus **grande** complétion se calcule par point
  fixe (7200/7200 contre force brute). La borne de quatre éléments tombe avec les trous, mais
  rarement : ≥ 99,7 % des ordres non complétables ont encore un certificat à 4 éléments (n = 7, ≤ 10 trous).
- **Un quadruplet seul ne décide jamais un milieu en R4** : les ordres a,b,c,e et b,a,e,c y
  vérifient la même condition. Il faut croiser plusieurs quadruplets ; le tri certifié
  ne conclut donc presque jamais, mais la propagation décide tout jusqu'à 20 % de trous (n ≥ 20).
- Même explication (rigidité), gain bien moindre : temps ÷ 3 à 7 contre l'étape 17, dont la recherche
  n'avait déjà besoin que d'environ 3n nœuds. Exact : 1000/1000 instances. (Règle des quadruplets corrigée à l'étape 22.)

## Étape 21 — tableau avant / relevé, exemple s12 (`flashlight_ps versus`, `experiments/data/s12.txt`)

Demande de Dominique (2026-12-30). « Avant » = seuils de l'étape 8, « relevé » = étape 18.

- **Énumération des d̂** : n = 10, Robinson, ÷ 24 à 117 (5 à 30 % de trous) ; n = 30, ÷ 130 à 1000.
- **Existence d'un ordre** : à peu près à égalité pour n ≤ 12 et peu de trous, puis le relevé est plus
  lent (n = 30 : 3 à 7 fois). Le tri certifié est devant jusqu'à 10 % de trous, et souvent à 20 %.
- **s12** (n = 12, 23 trous sur 66) : énumération ≈ 83 ms contre 2,7 ms (÷ 30), appels d'oracle 1399
  contre 20 ; existence 0,030 ms contre 0,063 ms (relevé 2 fois plus lent) ; le tri ne conclut pas,
  car l'ordre n'est pas unique. Contrôle indépendant : 32 ordres à renversement près, 16 d̂. Ce sont
  1 2 {3,4} {5,6} 7 {8,9} 10, chaque paire dans les deux sens, avec {11,12} après 10 ou avant 1 :
  exactement un seul PQ-arbre, `{ [ 1 2 {3 4} {5 6} 7 {8 9} 10 ] {11 12} }`.
- **u19** (second exemple de Dominique, n = 19, 17 trous sur 171) : ≈ 22,5 ms contre 0,39 ms (÷ 58),
  appels d'oracle 188 contre 0, nœuds 2990 contre 0. Un seul ordre (l'identité) ; le tri certifié conclut (0,006 ms).
- **r19** (`missingrob.jl` de pc-tree, 12 paires différentes de u19, 14 trous) : ÷ 25, 155 appels contre 1 ;
  2 ordres, 2 et 3 échangeables.
- Le gain dépend de la numérotation. Sur 100 renumérotations (min / médiane / max) : s12 18 / 26 / 60,
  u19 26 / 38 / 91, r19 7 / 14 / 35.
- Ce qui compte pour la sériation (Dominique) : l'arbre de tous les ordres compatibles, pas l'existence d'un
  ordre. Exemples, arbre de s12 et tableau sont dans la section 8.1 du papier. En général l'union n'est pas un seul arbre.

## Étape 22 — pourquoi les quadruplets suffisent presque toujours (`paper/quadruples_note.tex`)

Étude acceptée par Dominique le 2026-12-30, qui l'a ensuite orientée vers R4. Énoncés et preuves dans la note (3 pages,
en anglais). À la demande de Dominique, la partie R3 est dans la section 8.1 du papier (`prop:pay`, `prop:rigid`, `thm:tree`,
`thm:balls`, `cor:complete`) ; la condition suffisante pour R4 y est laissée ouverte (`rem:r4open`). La note garde le détail R4.

- **Démontré, R3.** Appels avant = 1 + |W|·Σ R_k exactement (188 pour u19, 155 pour r19) ; appels relevés ≤ N + E, E =
  valeurs impossibles non réfutées. Un seul ordre laissé par la propagation ⇒ E = 0. Plusieurs ordres : les « blocs »
  (aucun élément extérieur possible entre deux éléments) forment un PQ-arbre qui contient tous les ordres, et qui
  est exact ssi il n'induit aucun motif interdit. Condition sur les trous : boules de D0 reliées par des quadruplets ⇒
  mêmes ordres que sans trou. Sans trou, toujours exact.
- **Conséquence pratique** : l'arbre de tous les ordres s'obtient sans énumération (`flashlight_ps tree`). s12 certifié en
  0,14 ms, contre 3,8 ms (relevé) et 111 ms (seuils) dans la même exécution.
- **Observé, R3.** E ≤ 0,35 % des valeurs impossibles ; toutes les valeurs manquées viennent du choix entre plusieurs
  témoins, pas des quadruplets. Un arbre unique est certifié 4629 fois sur 4630. Contrôle Python indépendant : 800/800.
- **R4.** Un quadruplet y garde toujours au moins 2 motifs (démontré) : moins de configurations contradictoires, donc
  des certificats plus faibles. Condition suffisante d'unicité démontrée (quadruplets consécutifs stricts), rarement remplie. Un conflit à ordre
  fixé peut demander 5 éléments dès 2 trous (exemple dans la note). Manques n = 7 : < 1,1 % jusqu'à 6 trous
  sur 21 paires ; à 12 trous, 12 à 22 % des valeurs et 30 à 38 % des positions.
- **Correction** : `allowedPatternsR4` oubliait max(ab,ce) ≤ max(ae,bc) à travers un trou ; corrigé, les résultats restaient exacts
  mais l'élagage était plus faible. `r4_lift.out` refait.
- `flashlight_ps_{s12,u19,r19}.out` ont été refaits sur une machine plus chargée que pour le tableau 8 du papier : comparer
  les rapports, pas les millisecondes.
- Ouvert : une condition R4 qui porte sur les seuls trous ; brancher sur les témoins pour supprimer E ; plusieurs arbres.

## Pistes de suite : historique

Les suites à jour sont dans le bilan en tête de fichier ; cette liste garde la trace des
pistes d'origine et de ce qu'elles sont devenues.

1. ~~Rédiger la preuve~~ fait (étape 3) ; ~~l'insérer dans un article~~ fait
   (`paper/pruning_threshold.tex`) ; reste la relecture par Dominique.
2. Relier au sous-différentiel de la fonction sign change counting
   (`paper/sign_diff.tex`) : le conflit direct comme obstruction locale ;
   piste : dupliquer chaque entrée manquante par ligne (application relevée
   ℝᵖ → ℝⁿ, p > n, évoquée en conclusion de l'article) pour contourner
   l'échec de la condition suffisante à n = 4. Fait à l'étape 11 pour un ordre
   donné (`prop:lifted`) ; côté `sign_diff.tex`, une autre application relevée
   donne `thm:winding` (`sec:lift`). L'exemple n = 4 lui-même n'est pas refait.
3. Recherche d'un ordre : faite jusqu'à l'étape 8 (second seuil formalisé,
   prop:prefix). Restes possibles : exploiter les S-nodes dans l'oracle C++ au-delà du simple filtre
   (contraintes de côté pendant le placement) ; ultramétriques n > 20.
4. **Traité à l'étape 17** (piste décidée le 2026-12-14 par Dominique) : chercher un
   Q-sous-différentiel qui *certifie un préfixe* (et donc tout le sous-arbre
   de recherche), pour améliorer l'élagage. Partir de la caractérisation d'un
   préfixe : ce que le préfixe décide déjà (coin, second seuil, prop:prefix
   P1–P3, prop:prefixbound ; pour R4, les quadruplets à un seul élément
   restant, sec:r4) et ce qui reste libre (paires d'éléments restants). Piste
   de Dominique : le Q-sous-différentiel a conduit à un dual linéaire
   (prop:lifted, certificat de Farkas de L_t(σ) dans l'espace relevé) ;
   chercher un certificat dual commun à toutes les complétions d'un préfixe,
   i.e. une infaisabilité de L_t(P·*) valable quel que soit l'ordre du reste.
   Réponse obtenue : le certificat d'un préfixe est un motif 2×2
   (`prop:precedence`, `sec:twobytwo`). Reste ouvert : le même certificat pour
   les prescriptions partielles de la lampe de poche (suite 4 du bilan).

## Environnement d'exécution (session Claude)

- `julialang-s3.julialang.org` et `storage.julialang.net` sont bloqués
  (constaté le 2026-12-14). Julia s'installe via micromamba (binaire des
  releases GitHub `mamba-org/micromamba-releases`) depuis conda-forge :
  `./micromamba create -y -p /tmp/jl -c conda-forge julia` (Julia 1.13).
  JuMP/HiGHS (checkA) ne s'installent pas. Pour les scripts B, environnement
  minimal : `JULIA_PKG_SERVER="" julia --project=/tmp/env -e 'using Pkg; Pkg.develop(path="deps/robinson")'`
  puis `julia --project=/tmp/env experiments/checkB5.jl`.
- Sous-modules : `git submodule update --init deps/robinson`, puis, pour le
  C++, `git -C deps/robinson submodule update --init --recursive deps/pc-tree`.
- C++ (cmake et g++ présents) : voir l'en-tête de
  `experiments/cpp/flashlight_ps.cpp` ; les binaires vont dans `/build/`
  (ignoré par git).
- `*.out` est dans `.gitignore` : ajouter les sorties avec `git add -f`.
- LaTeX : TeX Live s'installe par `apt-get` (ajouter `lmodern`) ; compiler dans
  `paper/` avec `pdflatex`, `bibtex`, puis deux fois `pdflatex`, et committer le PDF.
- Workflow git : une branche et une PR par étape, fusionnée quand Dominique
  le demande ; puis `git pull` sur le PC.
- Sur le PC : `cd experiments && julia --project=. checkB5.jl 2>&1 | tee checkB5.out`
  (le `2>&1` garde les erreurs dans la sortie).
