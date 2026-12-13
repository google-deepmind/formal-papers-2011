# Well-quasi-ordering Aronszajn lines

> This formalization is of the published version of the paper (DOI `10.4064/fm213-3-1`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carlos Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*,
*Fundamenta Mathematicae* 213 (2011), 197–211 (DOI: https://doi.org/10.4064/fm213-3-1),
cited below as [MR].

## Source & Attribution

- **Title**: *Well-quasi-ordering Aronszajn lines*
- **Author(s)**: Carlos Martinez-Ranero
- **Copyright**: The article PDF carries the notice "© Instytut Matematyczny PAN, 2011". The
  IMPAN article page states "Free download under CC-BY license" without naming a version; the
  version used for this package is CC BY 4.0.
- **Source**: DOI: https://doi.org/10.4064/fm213-3-1; *Fundamenta Mathematicae* 213(3) (2011),
  197–211, Instytut Matematyczny PAN
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization, written under human direction, adapted from the
  published article: statements and proofs were translated into Lean 4, some arguments were
  repaired or replaced (see Formalization Notes). The modules under `Univ/` prove results that
  [MR] cites from J. T. Moore (and S. Todorčević); those proofs are not adapted from [MR] (see
  "Proofs of Moore's results" below for their sources). No endorsement by or affiliation with the
  original author or copyright holder is implied.

The Lean 4 code is licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).

## Overview

[MR] proves that under the Proper Forcing Axiom (PFA) the class of Aronszajn lines is
well-quasi-ordered (Theorem 1.2) and indeed better-quasi-ordered (Theorem 4.8) by embeddability.
The proof fixes a Countryman line `C`, builds a hierarchy `𝒜^α` (`α < ω₂`) of "fragmented"
Aronszajn lines from `C`- and `C*`-indexed sums, shows each level is bqo (Lemma 4.7), shows
that every Aronszajn line into which Moore's universal line `η_C` does not embed lies in some
level (Theorem 4.5), and puts `η_C` on top.

This package formalizes that argument completely under the standard Lean axioms
(`lake exe axioms` reports no PaperLib megatheorems), and it also **proves the three results of
J. T. Moore that [MR] cites without proof**:

| Statement (`MooreStatements.lean`) | Content (each includes its own forcing-axiom antecedent) | Source | Proof |
| :--- | :--- | :--- | :--- |
| `MooreMinimality` | `MA(ℵ₁)` ⇒ every Countryman line embeds into each of its uncountable suborders | Moore, Michigan Math. J. 55 (2007), Thm 1.6; [MR] Fact 3.10 | `mooreMinimality` (`Facts.lean`, from `Univ/Minimality/`) |
| `MooreUniversality` | `PFA` ⇒ for every Countryman `C`, every Aronszajn line embeds into `η_C` | Moore, Math. Res. Lett. 16 (2009), Thm 1.2; [MR] Thm 1.4 | `mooreUniversality` (`Moore.lean`, from `Univ/`) |
| `MooreDichotomy` | `PFA` ⇒ every Aronszajn line `A` is bi-embeddable with `η_C`, or has a nonempty interval bi-embeddable with `C` or `C*` | Moore 2009, Prop. 6.1 (stated without proof); [MR] Thm 3.12 | `mooreDichotomy` (`Moore.lean`, from `Univ/Dichotomy/`) |

The headline theorems take exactly one hypothesis, `(hPFA : Forcing.ProperForcingAxiom.{u})`,
and no theorem of the package takes any of the three statements as a hypothesis. The existence
of a Countryman line (Shelah), which [MR] also cites, is **proved** here in ZFC.

## Module Structure

All modules are in `Papers/martinez_ranero_wqo_aronszajn_lines_2011/`, namespace
`Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `Embedding.lean`: bi-embeddability `Equi` and embedding lemmas for lexicographic sums,
  sigma-sums and products, extending PaperLib's `Emb`.
- `ALineBasic.lean`: `ω₁` facts; closure properties of "Aronszajn line or countable"; Aronszajn
  lines are not σ-scattered, contain `ℚ`, and have cardinality `ℵ₁`.
- `Countryman.lean`: Countryman lines (`IsCountryman`), closure properties, `C ⋠ C*`, the
  lexicographic square, `C ×ₗ ℚ`.
- `CountrymanExistence.lean`: ZFC construction of a Countryman line from a coherent
  finite-to-one sequence (`CountrymanLine`, `exists_isCountryman`), and a densely ordered one
  (`DenseCountrymanLine`).
- `MooreLine.lean`: Moore's lines `ζ_C`, `η_C` (`MooreEta`); `C, C* ⪯ η_C`; `η_C` is an
  Aronszajn line; dependence on `C` only up to `≡` and reversal.
- `MooreStatements.lean`: the statements `MooreMinimality`, `MooreUniversality`,
  `MooreDichotomy` of Moore's three results.
- `Facts.lean`: `mooreMinimality` and [MR] Facts 3.10 and 3.11 (`MA(ℵ₁)`).
- `Moore.lean`: `mooreUniversality`, `mooreDichotomy` and [MR] Theorems 1.3, 1.4 and 3.12
  (`PFA`), with the facts about `η_C` and Countryman lines used in Section 4.
- `Univ/`: the proofs of Moore's three results (see "Proofs of Moore's results" below).
- `SumTools.lean`, `Hierarchy.lean`, `Setup.lean`: sum manipulations; the hierarchy `Lvl`
  (repaired Definition 4.4), [MR]'s literal `OrigLvl`, rank; the standing hypothesis `HypC C`.
- `Lemma47Defs.lean`, `Lemma47.lean`: the lines `D^±_α` (`DD`) and [MR] Lemma 4.7.
- `LvlALine.lean`, `InH.lean`: levels consist of Aronszajn lines or countable lines; the union
  `⋃_{α<ω₂} 𝒜^α` (`InH`) and its closure under sums.
- `Thm45.lean`: fragmented lines (Definition 4.1) and [MR] Theorem 4.5.
- `BQOTools.lean`, `LevelBQO.lean`: a rank lemma for bqo; each level and their union are bqo.
- `LiteralClass.lean`: the literal class `𝒜` of [MR] §1 (`IsLiteralA`) and transfer of bqo to it.
- `Theorem48.lean`: `IsAleph1Dense` (Definition 3.7), [MR] Lemma 4.7 as stated, and Theorem 4.8
  relative to a given densely ordered Countryman line.
- `Main.lean`: the headline theorems.
- `Witnesses.lean`: non-vacuity witnesses.
- `CRank/`: [MR] Definition 4.2 (the condensation relation `x ∼ y` and the iterated
  condensations `c_α`; `Rel.lean`, `Quot.lean`, `Stages.lean`) and Theorem 4.3 (the C-rank;
  `Thm43.lean`).

Import structure: `MooreStatements` ← `Univ/` ← `Facts` (minimality; imported by
`Univ/Dichotomy/Interval.lean`) ← `Univ/Dichotomy/` ← `Moore` ← `Setup` ← Section 4 modules ←
`Main`. `Facts` and `Moore` import `Univ/` privately, so the `Univ/` declarations do not leak
into the Section 4 modules.

## Formalized Results

| [MR] item | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.2 (PFA): Aronszajn lines are wqo | `theorem_1_2`, `theorem_1_2_seq`; literal class: `theorem_1_2_literal` |
| Theorem 4.8 (PFA): Aronszajn lines are bqo | `theorem_4_8`; literal class: `theorem_4_8_literal`; relative to a given `C`: `theorem_4_8_of_isCountryman` |
| §1: Aronszajn line, literal class `𝒜` | `Order.IsAronszajnLine` (PaperLib), `IsLiteralA`, `isLiteralA_iff` |
| §1: existence of Countryman lines (Shelah, cited) | `exists_isCountryman`, `isCountryman_countrymanLine`, `isCountryman_denseCountrymanLine` (proved) |
| Moore's minimality theorem (MA(ℵ₁)), universality theorem and dichotomy (PFA), cited | `mooreMinimality`, `mooreUniversality`, `mooreDichotomy` (proved) |
| Theorem 1.3 (Moore's basis theorem for A-lines, PFA) | `theorem_1_3` (derived from `mooreDichotomy`) |
| Theorem 1.4 (Moore, PFA): `η_C` is universal | `theorem_1_4`, `MooreEta.isGreatest` |
| Definition 3.7: `ℵ₁`-dense line | `IsAleph1Dense`, `IsAleph1Dense.denselyOrdered`, `MooreEta.isAleph1Dense` |
| Fact 3.10 ([MR] cites Todorčević, *Walks*; MA): Countryman lines are minimal | `fact_3_10`, `fact_3_10_of_pfa`, `IsCountryman.equi_of_orderEmbedding` |
| Fact 3.11 (MA): `C ≡ C × C` | `fact_3_11`, `fact_3_11_of_pfa` |
| Theorem 3.12 (Moore, PFA): dichotomy | `theorem_3_12` |
| p. 205: the form of the dichotomy used in §4 (no closed interval embeds into `C` or `C*` ⇒ `η_C ⪯ A`) | `Univ.Dichotomy.emb_of_cDense`, `Univ.Dichotomy.mixed_tfae` |
| Definition of `η_C` (§1, after Theorem 1.4) | `MooreZeta`, `MooreEta`, `IsCountryman.isAronszajnLine_mooreEta` |
| Definition 4.1: fragmented Aronszajn lines `𝒜_F` | `IsFragmented` |
| Definition 4.2: condensation `x ∼ y`, the maps `c_α` and the lines `A_α` | `CRank.condRel`, `CRank.stage`, `CRank.c`, `CRank.Aα`, `CRank.c_zero`, `CRank.mem_c_add_one`, `CRank.c_limit` |
| Theorem 4.3: the condensations stabilize below `ω₂`; the C-rank | `CRank.theorem_4_3`, `CRank.cRank`, `CRank.cRank_lt_omega2_of_isFragmented` |
| Definition 4.4: the hierarchy `𝒜^α` | `Lvl` (repaired), `OrigLvl` (literal), `origLvl_lvl` |
| Definition 4.6: rank | `rank`, `rank_mono` |
| Lemma 4.7 | `lemma_4_7`; parts: `lemma47_one`, `lemma47_two`, `lemma47_three`, `DD_incomparable`, `DD_rank`, `DD_isAronszajnLine` |
| Theorem 4.5 (PFA): `𝒜_F = ⋃_{α<ω₂} 𝒜^α` | `theorem_4_5`, `isFragmented_iff_inH`; literal hierarchy, one inclusion: `isFragmented_of_origLvl` |
| §4: each level, and their union, is bqo | `lvl_bqo`, `inH_bqo`, `isBQO_isFragmented` |
| Non-vacuity witnesses | `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`, `isLiteralA_denseCountrymanLine`, `isLiteralA_rat`, `denseCountrymanLine_binders`, `isAronszajnLine_mooreEta_denseCountrymanLine`, `isFragmented_self`, `not_isFragmented_mooreEta`, `lvl_zero_self` |

## Formalization Notes

### Moore's results and set-theoretic inputs

1. **The three cited results of Moore are proved.** `MooreMinimality`, `MooreUniversality` and
   `MooreDichotomy` (`MooreStatements.lean`) are `Prop`-valued definitions whose bodies are the
   cited statements, *including* their forcing-axiom antecedents, so each is a ZFC statement.
   They are proved as `mooreMinimality` (`Facts.lean`), `mooreUniversality` and `mooreDichotomy`
   (`Moore.lean`) from the proofs in `Univ/` (see "Proofs of Moore's results" below), and no
   theorem of the package assumes them. `MooreDichotomy` (Moore 2009, Proposition 6.1) appears
   in that paper's concluding remarks without proof, and as printed its first alternative reads
   "bi-embeddable with C" where `η_C` is meant: the printed version is false, since `η_C` itself
   is an Aronszajn line that is not bi-embeddable with `C` (`C* ⪯ η_C` but `C* ⋠ C`), every
   interval of `η_C` with at least two points contains a copy of `η_C` (hence of both `C` and
   `C*`), and an interval bi-embeddable with `C` or `C*` is uncountable. The statement is the
   corrected version, which is what [MR] Theorem 3.12 uses. Each labelled result takes only the
   forcing axiom its proof uses (`MA(ℵ₁)` for Facts 3.10, 3.11 and Lemma 4.7, `PFA` otherwise).
2. **Derived, not assumed.** [MR] Theorem 1.3 (Moore's basis theorem, for Aronszajn lines) is
   derived from the dichotomy and `C ⪯ η_C` (`theorem_1_3`); "under PFA every Countryman line
   is bi-embeddable with `C` or `C*`" is derived from it and minimality
   (`IsCountryman.equi_or_equi_orderDual`); PFA ⇒ MA(ℵ₁) is PaperLib's
   `Forcing.ProperForcingAxiom.martinsAxiom_aleph_one`. (The proofs in `Univ/` also prove Moore's
   basis theorem for Aronszajn lines directly, as `Univ.BasisN.basisN`.)
3. **Countryman lines exist (proved).** [MR] cites Shelah for the existence of a Countryman
   line. `CountrymanExistence.lean` proves it in ZFC via a coherent finite-to-one sequence
   `e_α : α → ℕ` (`α < ω₁`, in the style of Todorčević), ordering the set `{e_α}`
   lexicographically; the Countryman property is proved directly by a finite-signature argument.
   The construction uses only finite-to-one (not injective) maps, and the line is the set of top
   nodes, not the whole tree.
4. **What cannot be witnessed.** `PFA` is independent of ZFC, so the headline binder
   `hPFA` cannot be instantiated inside Lean. `Witnesses.lean` shows in ZFC that everything else
   is non-vacuous:
   Aronszajn lines exist (two of them incomparable), the literal class has countable and
   uncountable members, the structural binders `IsCountryman C` and `[DenselyOrdered C]` of
   Lemma 4.7 and Theorem 4.5 are jointly satisfiable (`denseCountrymanLine_binders`),
   `η_C` is a non-fragmented Aronszajn line and `C` is a fragmented one in level 0, and `η_C`
   is `ℵ₁`-dense (`isAleph1Dense_mooreEta_denseCountrymanLine`).
5. **Universe convention.** `Cardinal.MartinsAxiom (ℵ₁ : Cardinal.{u})` and
   `Forcing.ProperForcingAxiom.{u}` quantify over forcing notions in `Type u`, and the linear
   orders are in the same `Type u`.

### Definitions and readings

6. **Aronszajn lines are uncountable.** The headline theorems use PaperLib's
   `Order.IsAronszajnLine`: uncountable, no `ω₁`, no `ω₁*`, no uncountable suborder of real
   type. [MR] §1 does not require uncountability; its literal class is `IsLiteralA`, shown equal
   to "Aronszajn line or countable" (`isLiteralA_iff`). The `_literal` theorems cover it (its
   countable members are handled by Laver's theorem).
7. **"Separable".** [MR]'s "separable suborder" is read as "suborder of real type" (embeds into
   `ℝ`) in both carriers. The equivalence of this reading with topological separability in the
   order topology is classical but not formalized.
8. **Better-quasi-order.** `Descriptive.IsBetterQuasiOrder` / `IsBQO` from PaperLib are stated
   with locally constant (open-fibre) maps on `[ℕ]^ω`; [MR] Definition 2.6 uses Borel maps.
   The equivalence of these definitions (via Galvin–Prikry) is classical; PaperLib proves its
   Borel form only for countable index types, so the general equivalence is not formalized.
9. **Bi-embeddability and Aronszajn-line lemmas are paper-local** (`Embedding.lean`,
   `ALineBasic.lean`), since the corresponding `PaperLib` additions were not merged.

### Repairs and deviations from [MR]

10. **Definition 4.4 repaired.** With the literal definition, `𝒜^α` is not closed under
    suborders. For example, nonempty countable suborders lie in no level, and the proofs of
    Lemma 4.7(3) and Theorem 4.8 decompose lines into sums whose pieces may be countable. The
    remark after Definition 4.6 (rank is monotone under `⪯`, for `A, B ∈ 𝒜_F`) is used without
    proof, and its literal truth is not settled here. The formalization uses `Lvl`: level 0 is "`⪯ C` or `⪯ C*`", and sums are taken up to `⪯`. The literal hierarchy
    `OrigLvl` embeds in it under PFA (`origLvl_lvl`); the converse is not formalized.
    Theorem 4.5 is proved for `Lvl` (restricted to Aronszajn lines); for `OrigLvl` only the
    inclusion `𝒜^α ⊆ 𝒜_F` is proved (`isFragmented_of_origLvl`).
11. **`D^±_α` defined uniformly** as a labelled sum over `B × (B × ℕ)` by transfinite recursion.
    It agrees with [MR]'s definition up to `≡` at `0` and at successors (`DD_succ_equi`); at
    limits it replaces the "dense partition of `C` into `cf(α)` pieces". Incomparability of
    `D^+_α` and `D^-_α` is proved directly.
12. **Lemma 4.7(3) in the strict form.** [MR] states `A ≺ D^±_α` but its proof gives only
    `⪯`; the strict form is proved.
13. **Lemma 4.7: the MA(ℵ₁) label is corrected, and only density of `C` is used.** [MR] states
    Lemma 4.7 under MA(ℵ₁) for an `ℵ₁`-dense `C`. For the literal Definition 4.4 that label is
    insufficient: clause (3) at `α = 0` asserts that every Countryman line is `≡ C` or `≡ C*`,
    which is consistently false under MA(ℵ₁) alone (Moore–Todorčević 2026, Polymeris 2026,
    correcting Moore 2009 Thm 1.1 and *Walks* 2.1.13) and holds under PFA
    (`IsCountryman.equi_or_equi_orderDual`). For the repaired hierarchy, MA(ℵ₁) suffices (through
    `mooreMinimality`), as [MR] labels it, and that is what `lemma_4_7` proves.
    References: J. T. Moore and S. Todorčević, *Forcing axioms and the structure theory of
    Aronszajn trees*, arXiv:2610.05574 (2026), Thm 4.3(2) and Remark 4.4; L. Polymeris,
    *Countryman basis and club-isomorphisms under MA(ω₁)*, arXiv:2610.05582 (2026), Thm A.
    `lemma_4_7` and `theorem_4_5` assume `[DenselyOrdered C]`, which every `ℵ₁`-dense line
    satisfies (`IsAleph1Dense.denselyOrdered`); the headline uses `DenseCountrymanLine`
    (`CountrymanLine ×ₗ ℚ`). `IsAleph1Dense` is witnessed in ZFC by `η_C`
    (`isAleph1Dense_mooreEta_denseCountrymanLine`), which is not Countryman
    (`MooreEta.not_isCountryman`). "Every Countryman line has an `ℵ₁`-dense Countryman suborder"
    is not formalized and nothing needs it.
14. **Facts 3.10 and 3.11** are stated for every Countryman line, not only the fixed `C`.
    **Fact 3.9 is not needed**: Fact 3.11 is proved from minimality and the fact that `C ×ₗ C`
    is Countryman; the uses of Fact 3.9 and of dense partitions in §4 are replaced by
    `emb_sigma_of_gaps`, `convex_hit` and `exists_regroup`.
15. **Theorem 4.5 by a single condensation** (`HRel`: `x ∼ y` iff `[x, y] ∈ ⋃_{α<ω₂} 𝒜^α`)
    instead of the transfinite condensation and C-rank of Definition 4.2 / Theorem 4.3; only the
    bound `α < ω₂` is proved, not "C-rank + 2". [MR] (before Definition 4.2) states that every
    partition of a fragmented Aronszajn line into convex pieces is a fragmented Aronszajn line.
    With Aronszajn lines read as uncountable (note 6), this has a gap: [MR] does not check that
    the partition (the line whose points are the pieces) is uncountable. Under [MR]'s literal
    class a countable partition is an A-line, so there the claim holds. The formalization uses
    instead that an uncountable set of representatives is an Aronszajn line.
    Definition 4.2 and Theorem 4.3 themselves are formalized separately in `CRank/`: the
    condensation relation `CRank.condRel` (`[x, y]` embeds into a sum `∑_{i ∈ I} A_i` with
    `I ⪯ ℚ` and `A_i ∈ {C, C*}`), the iterated condensations `CRank.stage` / `CRank.c` (by
    transfinite recursion, unions at limits) and the quotients `CRank.Aα`; Theorem 4.3
    (`CRank.theorem_4_3`, `CRank.cRank_lt_omega2_of_isFragmented`) is proved in ZFC from
    `#A ≤ ℵ₁`, as in [MR]. The further claims in [MR]'s proof of Theorem 4.3 (that the
    condensation of an A-line is an A-line, and the consequences drawn for `A_α` at the C-rank)
    are not part of its statement and are not formalized; nothing else uses the C-rank.
16. **Facts used without proof in [MR] are proved**: `#A = ℵ₁` for Aronszajn lines
    (`IsAronszajnLine.mk_eq_aleph_one`) and regularity of `ℵ₂` (made explicit in `InH.sigma`).
17. **Galvin–Prikry replaced.** The bqo arguments use `IsBQO.sum`, `isBQO_of_finite` and a rank
    lemma `isBQO_of_rank`; one argument covers `α = 0`, successors and limits. [MR]'s unstated
    rank comparison is `emb_of_rank_lt`.
18. **Final assembly written out.** [MR] leaves implicit the passage from "each `𝒜^α` is bqo" to
    Theorem 4.8. Here an Aronszajn line either contains `η_C` (and is then `≡ η_C` by
    universality) or is fragmented and lies in `⋃_{α<ω₂} 𝒜^α`, which is bqo; the disjoint sum
    of two bqos is bqo.
19. **Background facts not formalized**: Facts 3.3 and 3.6 (partition trees), Theorem 1.1
    (Baumgartner), and the Abraham–Shelah results quoted in §1; none is used by the proofs.
20. **Laver's theorem** (σ-scattered orders, with bqo labels, are bqo) is used through its proof
    in PaperLib (module `PaperLib.Order.LinearOrder.Laver.Theorem`; the theorem declarations,
    e.g. `PaperLib.Order.isBetterQuasiOrder_labelled_sigmaScattered`, live in namespace
    `PaperLib.Order`, the supporting definitions such as the labelled orders `QLO` in namespace
    `PaperLib.Order.Laver`), not assumed.

### Proofs of Moore's results (`Univ/`)

The modules under `Univ/` (namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`)
prove Moore's three results from PaperLib's `Forcing.ProperForcingAxiom` and
`Cardinal.MartinsAxiom`. They are new Lean proofs, not adapted from [MR]; where they follow
published arguments, these are cited in the module docstrings (re-proved, not assumed):

| Directory | Content |
| :--- | :--- |
| `Univ/Defs*.lean` | shared definitions: the `ω₁` API, strict accumulation points, trees of sequences, the interface propositions `EmbedOfH`, `BasisN`, `PhiProp`, `KLMVPhi`, `PhiPFA`; `DefsBridgeMR.lean` compares `Univ.IsAleph1Dense` with [MR] Definition 3.7 |
| `Univ/Minimality/` | `mooreMinimality` (MA(ℵ₁)): ℵ₁-dense non-stationary suborders and an embedding theorem under MA(ℵ₁) |
| `Univ/EmbedOfH/` | `embedOfH`: an Aronszajn line all of whose uncountable suborders contain a copy of an ℵ₁-dense non-stationary Countryman line `D` embeds into `D` (PFA) |
| `Univ/KGate/` | `phiPFA`: the property `ϕ(F)` of [KLMV] from PFA, via a proper poset in the style of set mapping reflection [SMR] |
| `Univ/CohTree/`, `Univ/ClubIso/` | a coherent Countryman tree (Todorčević's coherent sequences); club isomorphisms of Aronszajn trees and specialness under PFA (after [Kr22], [Kr17] and Baumgartner's incomparability lemma) |
| `Univ/Moore2006/`, `Univ/Moore2006B/` | [10] Propositions 5.8–5.11 and Lemmas 5.21–5.34, with the uses of BPFA and of elementary submodels replaced by PFA and hull models |
| `Univ/Carrier/` | hull models over `ZFSet` (Skolem closure under witness lists) and the transport of properness to `Type u`, used by `Univ/Moore2006B/` |
| `Univ/BasisN/` | `BasisN`: Moore's basis theorem for Aronszajn lines (PFA) |
| `Univ/Universality/`, `Univ/Main.lean` | the assembly `mooreUniversality_of` and `Univ.mooreUniversality` |
| `Univ/Dichotomy/` | `Univ.mooreDichotomy`; `Corollaries.lean`: the form of the dichotomy used on [MR] p. 205 |

**Moore's dichotomy.** Moore states Proposition 6.1 of [U] without proof. The proof in
`Univ/Dichotomy/` is new; it is kernel-checked, but it has not been published as a paper proof.
It splits on whether every uncountable interval of `A` contains copies of both `C` and `C*`. If
so, a fusion argument along `ζ_C` embeds `η_C` into `A` (using [MR] Fact 3.11, so `MA(ℵ₁)`),
and universality gives `A ≡ η_C`. If not, an uncountable interval omits `C*` (or `C`), and
`embedOfH` with `BasisN` makes it bi-embeddable with `C` (or `C*`).

**Labels in docstrings.** The docstrings in `Univ/` label proof steps by the part of the
(unpublished) proof notes from which the formalization was planned: GF6 (the proof of
universality as a whole and its assembly), G1a (club isomorphisms and specialness), G1b ([10]
Propositions 5.8–5.11), G1c (the basis theorem `BasisN`), G2 (`embedOfH`), G3 ([10] Lemmas
5.21–5.34 without BPFA), GB1b (the coherent Countryman tree) and K (the property `ϕ(F)` from
PFA; "K-gate"). Section and step numbers after a label (e.g. "G3 24.5", "GF6 §3.12") refer to
those notes; "blueprint" items (F1, U1, B9, …) are nodes of the formalization plan, "EL-n",
"IO-n", "MM-n" and "BR-n" are items of its lists of elementarity facts, interface obligations,
model-membership facts and bridges, and "Decision D-acc" / "erratum E-acc" record the choice
of *strict* accumulation points (`Univ.acc`). These labels are bookkeeping only: every Lean
statement is self-contained, and the notes are not needed to read or check the proofs.

**References for `Univ/`.**

- [10] J. T. Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. (2)
  163 (2006), 669–688, DOI: 10.4007/annals.2006.163.669.
- [U] J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
  DOI: 10.4310/MRL.2009.v16.n1.a12.
- J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan
  Math. J. 55 (2007), 437–457, DOI: 10.1307/mmj/1187647002.
- [KLMV] B. König, P. Larson, J. T. Moore and B. Veličković, *Bounding the consistency strength
  of a five element linear basis*, Israel J. Math. 164 (2008), 1–18,
  DOI: 10.1007/s11856-008-0018-1.
- [SMR] J. T. Moore, *Set mapping reflection*, J. Math. Log. 5 (2005), 87–97,
  DOI: 10.1142/S0219061305000407.
- [Kr22] J. Krueger, *Suslin tree preservation and club isomorphisms*, J. Symb. Log. 90 (2025),
  298–309, DOI: 10.1017/jsl.2022.89.
- [Kr17] J. Krueger, *Club isomorphisms on higher Aronszajn trees*, Ann. Pure Appl. Logic 169
  (2018), 1044–1081, DOI: 10.1016/j.apal.2018.05.003.
- [KM] J. Krueger and J. T. Moore, *A virtual five element basis for the uncountable linear
  orders*, arXiv:2510.03581.
- S. Todorčević, *Walks on Ordinals and Their Characteristics*, Progress in Mathematics 263,
  Birkhäuser (2007), DOI: 10.1007/978-3-7643-8529-3.
