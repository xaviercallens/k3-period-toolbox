# Boîte à outils cosmologie K3-Astro (`k3_astro/toolbox/`)

Statut : outil exploratoire, tier X. Rien dans ce fichier n'est un résultat ; aucun nombre n'y est cité. Les nombres vivent
dans les certificats produits (`TBX_*.json`) et dans les certificats existants de `k3_astro/certificates/`, qui sont lus et
jamais écrits. Conception : [`DESIGN.md`](DESIGN.md). But et règles : [`GOAL.md`](GOAL.md).

## Ce que fait la boîte à outils

À partir d'un opérateur de Picard–Fuchs imprimé (spec JSON dans `targets/`), la chaîne produit de façon déterministe :

1. `pfop.py` : saisie exacte de l'opérateur (vérification d'égalité avec la transcription épinglée du dépôt), schéma de
   Riemann, relation de Fuchs, séries de Frobenius et intégralité `PASS(N)`, racine du carré symétrique (ordre 3),
   relation quadratique, descente par z ↦ zᵏ. Certificat `TBX_<NOM>_OPERATOR.json`.
2. `monodromy.sage` : lacets en étoile autour de chaque singularité, matrices de transition en boules (`ore_algebra`),
   lacet à l'infini sur un chemin explicite, base d'orbite d'un vecteur MUM, reconnaissance rationnelle **par
   inclusion dans les boules**, couche exacte (relations, forme invariante, réseaux d'orbite), contrôle négatif.
   Certificat `TBX_<NOM>_MONODROMY.json` (dont `R_infinity_orbit_basis` et `infinity_failing_entries`).
3. `lattice.py` : réseau d'orbite (Smith, signature, parité, genre via `genus_helper.sage`), isométrie explicite vers la
   forme normale de la spec, groupe discriminant, sous-groupes isotropes, sur-réseaux pairs invariants ; en rang 3,
   conjugaison au modèle Γ₀(N)+e, mots des générateurs, table par pointe, modèles négatifs et croisés.
   Certificat `TBX_<NOM>_LATTICE.json`.
4. `leangen.py` : énoncés Lean `def … : Prop` sur des matrices entières (`PROPOSED_<NOM>_LATTICE.lean`, écrit seulement
   dans `--out`) et, sur demande, preuves brouillon par `decide` dans un fichier scratch hors du dépôt.
5. `run_target.py` : pilote, comparateur de régression (valeurs attendues lues dans les certificats existants au moment
   du calcul), squelette d'audit en français `AUDIT_<NOM>.md`.

Modules auxiliaires : `common.py` (garde `--out`, JSON déterministe, matrices `Fraction`), `genus_helper.sage` (genre de
Sage en JSON).

## Utilisation

```
cd k3_astro/toolbox
python3 run_target.py --spec targets/apery.json --out <DIR>            # une cible, de bout en bout
python3 run_target.py --spec targets/apery.json --out <DIR> --lean-scratch
python3 run_target.py --regression --out <DIR>                         # les 6 specs de régression
python3 run_target.py --regression --no-lean-scratch --out <DIR>       # sans les preuves scratch
```

`--out` est obligatoire et refusé (code 2) s'il pointe dans `k3_astro/certificates/`, ailleurs dans `k3_astro/` hors de
`toolbox/`, ou à la racine du dépôt. Les journaux de chaque étape sont dans `<DIR>/logs/<nom>/`.

Preuves scratch : `leangen.py --prove-scratch` lance `lake env lean` avec `cwd = $LEAN_PROJECT_ROOT` (un projet Lean
dont `.lake` est construit). `--regression` utilise `$LEAN_PROJECT_ROOT`, et rien d'autre (le repli sur un dossier
voisin propre à cette machine a été retiré le 10 décembre 2026). Le fichier scratch est écrit sous `<DIR>/lean_scratch/<nom>/`, jamais dans le
dépôt ni dans `$LEAN_PROJECT_ROOT` (refus, chemins littéraux et résolus, car `.lake` est un lien symbolique sur cette
machine). `Statements.lean` n'est jamais touché.

Auto-tests (chacun avec contrôle négatif qui doit échouer comme prévu) :

```
python3 common.py --self-test
python3 pfop.py --self-test
sage -python monodromy.sage --self-test
sage -python genus_helper.sage --self-test
python3 lattice.py --self-test
python3 leangen.py --self-test          # LEAN_PROJECT_ROOT=… pour la moitié Lean ; LEANGEN_RANK5=1 pour le rang 5
python3 run_target.py --self-test
```

Codes de sortie : 0 succès ; 1 écart ou échec ; 2 refus (`--out` interdit, `--skip-sage` hors auto-test) ; 3 pour
`run_target.py`, erreur du comparateur ; 3 pour `leangen.py`, **SKIP** : la partie Lean n'a pas été exécutée
(`LEAN_PROJECT_ROOT` absent) ; 4 pour `run_target.py` hors régression, **incomplet** : une étape ou une entrée est SKIP
(pas de Sage, ou `--lean-scratch` sans projet Lean). Un SKIP n'est jamais un succès ; en régression, une étape Lean SKIP
rend le code non nul.

## Contrôles qui peuvent échouer (corrections de la revue du 10 décembre 2026)

- Le verdict de `lattice.py` échoue si la forme normale demandée n'est pas trouvée et vérifiée, si le lien au modèle
  prédit n'existe pas, ou si un modèle négatif a un entrelaceur.
- Un modèle négatif sans candidat intégral dans la boîte de recherche est marqué `vacuous` et ne compte pas comme
  contrôle ; le mode de comparaison `negative_model_real` le refuse.
- Le lacet à l'infini n'est traité comme une pointe que s'il est MUM en arithmétique exacte
  ((A−1)³ = 0 ≠ (A−1)²) ; sinon il est inscrit dans `model.per_cusp_skipped`.
- Si le lacet à l'infini est demandé mais non reconnu, le verdict de `monodromy.sage` le dit
  (« infinity loop not recognised »).

## Ce que ce module ne prouve pas

- **Tier X.** Les sorties de la boîte à outils sont exploratoires (tier X) ou des reconnaissances. Elles ne promeuvent
  aucune affirmation d'un tier à un autre. Les réseaux T cités depuis la littérature restent de tier L.
- **Reconnaissance, pas théorème.** Les rationnels sont reconnus à l'intérieur de boules certifiées (seuils de la spec,
  `monodromy.recognition`). Que ces matrices *soient* la monodromie de l'opérateur relève de l'étape de reconnaissance ;
  ce n'est pas un théorème.
- **Lacet à l'infini.** Il est calculé sur un chemin polygonal explicite et apparié en boules à un produit des lacets
  finis. Sa classe d'homotopie (le mot exact dans le groupe fondamental) n'est pas enregistrée. Un lacet à l'infini non
  MUM n'est pas utilisé comme pointe. S'il n'est pas reconnu, rien n'est affirmé sur sa matrice exacte.
- **Réseau d'orbite ≠ T.** Le réseau d'orbite d'un vecteur MUM n'est le réseau transcendant que si le groupe est le
  groupe complet (indice 1 dans le modèle) ; même alors, l'identification de T reste de tier L.
- **Intégralité.** `PASS(N)` est une évidence finie jusqu'à l'ordre N, dépendante de la normalisation.
- **Lean.** Les énoncés générés sont des *propositions* `def … : Prop`, non validées et non gelées : ce ne sont pas des
  énoncés de `Statements.lean`. Une preuve scratch par `decide` dans un fichier temporaire n'est pas une preuve de
  record ; elle n'est pas passée par les portes du dépôt (verrou des énoncés, audit des axiomes, producteur ≠
  vérificateur).
- **Familles Lean émises.** `lattice.py` (`lean_schema`) ne transmet à `leangen.py` que les générateurs, la forme et le
  générateur altéré : seules les familles −1 (relations), −2 (forme invariante) et −N (contrôle négatif) sont émises
  par la chaîne. Les familles −3 à −6 (entrelacement, indice, scindage, sur-réseaux) existent dans `leangen.py` ; l'auto-test
  de `leangen.py` en exerce une partie sur des données chargées depuis des certificats existants, mais la chaîne ne les
  produit pas.
- **Régression.** Elle vérifie que la boîte à outils retrouve les invariants des certificats existants *sous les
  hypothèses fournies par la spec* (niveau du modèle, types de réflexion, mot de pointe, forme normale cible, base).
  Elle ne découvre pas ces hypothèses. `scan_models` (balayage exploratoire des niveaux) existe dans `lattice.py` mais
  n'est branché ni dans `run()` ni dans `run_target.py`.
- **Recherche bornée.** L'absence d'isométrie ou d'entrelaceur dans une boîte de recherche n'est pas une preuve de
  non-existence, sauf quand le genre diffère (et le certificat le dit).
- **Genre.** Calculé par Sage ; sans Sage, le champ vaut `SKIP`, jamais un succès.
- **Physique.** Aucune affirmation sur la physique des corrélateurs ; aucun lien avec le programme K3-DarkMatter.
- **Producteur = vérificateur.** Le même agent a écrit et vérifié ces modules ; aucune vérification indépendante.

---
Generated-by: Claude Opus 5.5 | Verified-by: — (producteur = vérificateur) | Reviewed-by: T0 N
