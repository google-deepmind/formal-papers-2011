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
  "The Moore development (`Univ/`)" below for their sources). No endorsement by or affiliation
  with the original author or copyright holder is implied.

The Lean 4 code is licensed under Apache-2.0 (see [`LICENSE`](LICENSE)).

## Overview

[MR] proves that under the Proper Forcing Axiom (PFA) the class of Aronszajn lines is
well-quasi-ordered (Theorem 1.2) and indeed better-quasi-ordered (Theorem 4.8) by embeddability.
The proof fixes a Countryman line `C`, builds a hierarchy `𝒜^α` (`α < ω₂`) of "fragmented"
Aronszajn lines from `C`- and `C*`-indexed sums, shows each level is bqo (Lemma 4.7), shows
that every Aronszajn line into which Moore's universal line `η_C` does not embed lies in some
level (Theorem 4.5), and puts `η_C` on top.

This package formalizes that argument under the standard Lean axioms, with the repairs listed in
the Formalization Notes (in particular a repaired Definition 4.4, notes 10–13, and a proof of
Theorem 4.5 by a single condensation, note 15). It also **proves the cited results that the
argument uses**: the existence of a Countryman line (Shelah; proved here in ZFC), Moore's
minimality theorem for Countryman lines (`MA(ℵ₁)`), Moore's universality theorem for `η_C`
(`PFA`) together with the prerequisites from Moore's five-element basis paper, and Moore's
dichotomy (`PFA`), for which the package gives a new proof. Background results that the argument
does not use (Baumgartner's Theorem 1.1, Facts 3.3, 3.6 and 3.9, the Abraham–Shelah results) are
not formalized (notes 14 and 19). The headline theorems take exactly one hypothesis,
`(hPFA : Forcing.ProperForcingAxiom.{u})`.

## Conditional Hypotheses

**The package has no conditional `Prop` hypotheses.** No theorem assumes an unproved statement:
the only set-theoretic hypotheses are the two forcing axioms of PaperLib, which appear as
antecedents (explicit binders such as `hPFA` and `hma`) exactly where [MR] or Moore assume
them.
Both are independent of ZFC, so they cannot be discharged inside Lean (note 4 below lists the
ZFC non-vacuity witnesses for everything else).

| Forcing axiom | Declarations that assume it |
| :--- | :--- |
| `Forcing.ProperForcingAxiom.{u}` (PFA) | Headline: `theorem_1_2`, `theorem_1_2_seq`, `theorem_4_8`, `theorem_1_2_literal`, `theorem_4_8_literal`. Numbered results: `theorem_1_3`, `theorem_1_4`, `theorem_3_12`, `theorem_4_5`. Supporting: `isFragmented_iff_inH`, `inH_of_isFragmented`, `isFragmented_of_origLvl`, `origLvl_lvl`, `hypC_of_pfa`, `fact_3_10_of_pfa`, `fact_3_11_of_pfa`, `MooreEta.equi_of_orderEmbedding`, `MooreEta.isGreatest`, `MooreEta.equi_of_isCountryman`, `IsCountryman.equi_or_equi_orderDual`, `isBQO_isFragmented`, `isBQO_aronszajnLine_of_hypC` and the six `*_of_isCountryman` forms of the headline theorems (`Theorem48.lean`). Antecedent of the statements `MooreUniversality` and `MooreDichotomy`. |
| `Cardinal.MartinsAxiom (Cardinal.aleph 1)` (`MA(ℵ₁)`) | `fact_3_10`, `fact_3_11`, `lemma_4_7`, `IsCountryman.equi_of_orderEmbedding`, `hypC_of_martinsAxiom`. Antecedent of the statement `MooreMinimality`. |

PFA implies `MA(ℵ₁)` (PaperLib's `Forcing.ProperForcingAxiom.martinsAxiom_aleph_one`), which is
how the `_of_pfa` forms are obtained. Inside `Univ/`, intermediate theorems take the forcing
axioms as explicit binders in the same way (for example `Univ.Dichotomy.emb_of_mixed` assumes only
`MA(ℵ₁)`).

**Moore's three results are statements proved in the package.** `MooreMinimality`,
`MooreUniversality` and `MooreDichotomy` (`MooreStatements.lean`) are `Prop`-valued definitions
whose bodies are the cited statements *including* their forcing-axiom antecedents, so each is a
ZFC statement. They are proved, and no theorem takes any of them as a hypothesis:

| Statement | Content | Source | Proved by |
| :--- | :--- | :--- | :--- |
| `MooreMinimality` | `MA(ℵ₁)` ⇒ every Countryman line embeds into each of its uncountable suborders | Moore 2007, Thm 1.6; [MR] Fact 3.10 | `mooreMinimality` (`Facts.lean`; proof `Univ.mooreMinimality`) |
| `MooreUniversality` | `PFA` ⇒ for every Countryman `C`, every Aronszajn line embeds into `η_C` | Moore 2009, Thm 1.2; [MR] Thm 1.4 | `mooreUniversality` (`Moore.lean`; proof `Univ.mooreUniversality`) |
| `MooreDichotomy` | `PFA` ⇒ every Aronszajn line `A` is bi-embeddable with `η_C`, or has a nonempty interval bi-embeddable with `C` or `C*` | Moore 2009, Prop. 6.1 (no proof); [MR] Thm 3.12 | `mooreDichotomy` (`Moore.lean`; proof `Univ.mooreDichotomy`) |

`MooreDichotomy` is Proposition 6.1 of Moore's *A universal Aronszajn line* (2009), stated there
in the concluding remarks **without proof**, and printed with a misprint: its first alternative
reads "bi-embeddable with `C`" where `η_C` is meant (note 1). The package uses the corrected form,
which is the form [MR] states as Theorem 3.12, and **gives it a new proof** (`Univ/Dichotomy/`,
described below); to our knowledge no proof of the dichotomy has appeared in print.

**Internal interface propositions (all discharged).** Two kinds of `Prop`-valued bundles occur
as hypotheses of intermediate theorems; each is proved in the package and supplied by the
callers, so none of them is an assumption of a numbered result:

- `HypC C` (`Setup.lean`): the properties of the fixed line `C` used in [MR] Section 4 (`C` and
  `C*` are "base lines" and incomparable). It is proved from `MA(ℵ₁)` by `hypC_of_martinsAxiom`
  (and from PFA by `hypC_of_pfa`), and `lemma_4_7`, `theorem_4_5` and the headline theorems
  discharge it this way.
- `Univ.EmbedOfH`, `Univ.BasisN`, `Univ.PhiPFA` (`Univ/DefsProps.lean`): the interfaces between
  the parts of the proof of universality, hypotheses of `Univ.mooreUniversality_of` and
  `Univ.BasisN.basisN_of`. They are proved as `Univ.embedOfH`, `Univ.BasisN.basisN` and
  `Univ.phiPFA`, and `Univ.mooreUniversality` is `mooreUniversality_of embedOfH BasisN.basisN
  phiPFA`.

**Universe convention.** `Cardinal.MartinsAxiom (ℵ₁ : Cardinal.{u})` and
`Forcing.ProperForcingAxiom.{u}` quantify over forcing notions in `Type u`, and all linear
orders are taken in the same `Type u` (the headline theorems are about
`{L : LinOrd.{u} // Order.IsAronszajnLine L}`). Reading `Type u` as `V_κ` for an inaccessible
`κ`, these are the usual `MA(ℵ₁)` and `PFA`, and every forcing notion used for orders of size
`ℵ₁` lies in `Type u`. See note 5 for what the formal forcing axioms say.

## Module Structure

All modules are in `Papers/martinez_ranero_wqo_aronszajn_lines_2011/`, namespace
`Papers.martinez_ranero_wqo_aronszajn_lines_2011` (sub-namespaces `CRank` and `Univ`).

- `Embedding.lean`: bi-embeddability `Equi` and embedding lemmas for lexicographic sums,
  sigma-sums and products, extending PaperLib's `Emb`.
- `ALineBasic.lean`: `ω₁` facts; closure properties of "Aronszajn line or countable"; Aronszajn
  lines are not σ-scattered, contain `ℚ`, and have cardinality `ℵ₁`.
- `Countryman.lean`: Countryman lines (`IsCountryman`), closure properties, `C ⋠ C*`, the
  lexicographic square, `C ×ₗ ℚ`.
- `CountrymanExistence.lean`: ZFC construction of a Countryman line from a coherent
  finite-to-one sequence (`CountrymanLine`, `exists_isCountryman`), and a densely ordered one
  (`DenseCountrymanLine`).
- `MooreLine.lean`: Moore's lines `ζ_C` (`MooreZeta`), `η_C` (`MooreEta`); `C, C* ⪯ η_C`; `η_C`
  is an Aronszajn line; dependence on `C` only up to `≡` and reversal.
- `MooreStatements.lean`: the statements `MooreMinimality`, `MooreUniversality`,
  `MooreDichotomy`.
- `Facts.lean`: `mooreMinimality` and [MR] Facts 3.10 and 3.11 (`MA(ℵ₁)`).
- `Moore.lean`: `mooreUniversality`, `mooreDichotomy` and [MR] Theorems 1.3, 1.4 and 3.12
  (`PFA`), with the facts about `η_C` and Countryman lines used in Section 4.
- `Univ/`: the proofs of Moore's results and of their prerequisites (see
  "The Moore development (`Univ/`)" below).
- `CRank/`: [MR] Definition 4.2 (the condensation relation `x ∼ y` and the iterated
  condensations `c_α`; `Rel.lean`, `Quot.lean`, `Stages.lean`) and Theorem 4.3 (the C-rank;
  `Thm43.lean`).
- `SumTools.lean`, `Hierarchy.lean`, `Setup.lean`: sum manipulations; the hierarchy `Lvl`
  (repaired Definition 4.4), [MR]'s literal `OrigLvl`, rank; the standing properties `HypC C`.
- `Lemma47Defs.lean`, `Lemma47.lean`: the lines `D^±_α` (`DD`) and the parts of [MR] Lemma 4.7.
- `LvlALine.lean`, `InH.lean`: levels consist of Aronszajn lines or countable lines; the union
  `⋃_{α<ω₂} 𝒜^α` (`InH`) and its closure under sums.
- `Thm45.lean`: fragmented lines (Definition 4.1) and [MR] Theorem 4.5.
- `BQOTools.lean`, `LevelBQO.lean`: a rank lemma for bqo; each level and their union are bqo.
- `LiteralClass.lean`: the literal class `𝒜` of [MR] §1 (`IsLiteralA`) and transfer of bqo to it.
- `Theorem48.lean`: `IsAleph1Dense` (Definition 3.7), [MR] Lemma 4.7 for the repaired hierarchy
  (`MA(ℵ₁)`, densely ordered `C`; notes 10 and 13), and Theorem 4.8 relative to a given densely
  ordered Countryman line.
- `Main.lean`: the headline theorems.
- `Witnesses.lean`: non-vacuity witnesses (ZFC), including an `ℵ₁`-dense Countryman line.

Import structure: `MooreStatements` ← `Univ/` ← `Facts` (minimality; imported by
`Univ/Dichotomy/Interval.lean`) ← `Univ/Dichotomy/` ← `Moore` ← `Setup` ← Section 4 modules ←
`Main`. `Facts` and `Moore` import `Univ/` privately, so the `Univ/` declarations do not leak
into the Section 4 modules. `Univ/CohTree/Seq.lean` imports `CountrymanExistence` (for
Todorčević's sequence `cohSeq`). `CRank/` builds on `SumTools` and `Thm45` (for `IsFragmented`)
and is not imported by any other module. Two further leaves, not imported by any module, sit above
`Univ/`: `Univ/DefsBridgeMR.lean` (it imports `Theorem48`) and `Witnesses.lean` (it imports `Main`
and, privately, `Univ/DefsBridgeMR.lean` and `Univ/Minimality/NonStationary.lean`).

## Formalized Results

| [MR] item | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.2 (PFA): Aronszajn lines are wqo | `theorem_1_2`, `theorem_1_2_seq`; literal class: `theorem_1_2_literal` |
| Theorem 4.8 (PFA): Aronszajn lines are bqo | `theorem_4_8`; literal class: `theorem_4_8_literal`; relative to a given `C`: `theorem_4_8_of_isCountryman`, `isBetterQuasiOrder_of_isCountryman` |
| §1: Aronszajn line, literal class `𝒜` | `Order.IsAronszajnLine` (PaperLib), `IsLiteralA`, `isLiteralA_iff` |
| §1: existence of Countryman lines (Shelah, cited) | `exists_isCountryman`, `isCountryman_countrymanLine`, `isCountryman_denseCountrymanLine` (proved in ZFC) |
| §1: Moore's theorems cited by [MR] | statements `MooreMinimality`, `MooreUniversality`, `MooreDichotomy`; proofs `mooreMinimality`, `mooreUniversality`, `mooreDichotomy` |
| Theorem 1.3 (PFA, Moore's basis theorem for A-lines) | `theorem_1_3` (from `theorem_3_12`; also proved directly as `Univ.BasisN.basisN`) |
| Theorem 1.4 (PFA, Moore): `η_C` is universal | `theorem_1_4`, `MooreEta.isGreatest`, `MooreEta.equi_of_orderEmbedding` |
| Definition 3.7: `ℵ₁`-dense line | `IsAleph1Dense`, `IsAleph1Dense.denselyOrdered`, `MooreEta.isAleph1Dense`; an `ℵ₁`-dense Countryman line exists: `exists_isCountryman_isAleph1Dense` |
| Fact 3.10 (MA(ℵ₁)): Countryman lines are minimal | `fact_3_10`, `fact_3_10_of_pfa`, `IsCountryman.equi_of_orderEmbedding` |
| Fact 3.11 (MA(ℵ₁)): `C ≡ C × C` | `fact_3_11`, `fact_3_11_of_pfa` |
| Theorem 3.12 (PFA, Moore): the dichotomy | `theorem_3_12` |
| p. 205: the form of the dichotomy used in §4 (no nondegenerate closed interval embeds into `C` or `C*` ⇒ `η_C ⪯ A`) | `Univ.Dichotomy.emb_of_cDense`, `Univ.Dichotomy.mixed_tfae` |
| Definition of `η_C` (§1, after Theorem 1.4) | `MooreZeta`, `MooreEta`, `IsCountryman.isAronszajnLine_mooreEta` |
| Definition 4.1: fragmented Aronszajn lines `𝒜_F` | `IsFragmented` |
| Definition 4.2: condensation `x ∼ y`, the maps `c_α` and the lines `A_α` | `CRank.condRel`, `CRank.stage`, `CRank.c`, `CRank.Aα`, `CRank.c_zero`, `CRank.mem_c_add_one`, `CRank.c_limit` |
| Theorem 4.3: the condensations stabilize below `ω₂`; the C-rank | `CRank.theorem_4_3`, `CRank.cRank`, `CRank.c_cRank_of_isFragmented`, `CRank.cRank_lt_omega2_of_isFragmented` |
| Definition 4.4: the hierarchy `𝒜^α` | `Lvl` (repaired), `OrigLvl` (literal), `origLvl_lvl` |
| Definition 4.6: rank | `rank`, `rank_mono` |
| Lemma 4.7 (MA(ℵ₁)) | `lemma_4_7`; parts: `lemma47_one`, `lemma47_two`, `lemma47_three`, `DD_incomparable`, `DD_rank`, `DD_isAronszajnLine` |
| Theorem 4.5 (PFA): `𝒜_F = ⋃_{α<ω₂} 𝒜^α` | `theorem_4_5`, `isFragmented_iff_inH`, `inH_of_isFragmented`; literal hierarchy, one inclusion: `isFragmented_of_origLvl` |
| §4: each level, and their union, is bqo | `lvl_bqo`, `inH_bqo`, `isBQO_isFragmented` |
| Non-vacuity witnesses | `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`, `isLiteralA_denseCountrymanLine`, `isLiteralA_rat`, `denseCountrymanLine_binders`, `isAronszajnLine_mooreEta_denseCountrymanLine`, `isFragmented_self`, `not_isFragmented_mooreEta`, `lvl_zero_self`, `isAleph1Dense_mooreEta_denseCountrymanLine`, `exists_isCountryman_isAleph1Dense_subset`, `exists_isCountryman_isAleph1Dense` |

## The Moore development (`Univ/`)

The modules under `Univ/` (namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ`)
prove Moore's minimality, universality and dichotomy, and the prerequisites they need, from
PaperLib's `Forcing.ProperForcingAxiom` and `Cardinal.MartinsAxiom`. They are not adapted from
[MR]. Where a part formalizes a published argument, the module docstrings cite it (the cited
results are re-proved, not assumed); where the proof is new, this is said below.

| Directory | Main declarations (namespace `Univ`) | Content | Relation to the literature |
| :--- | :--- | :--- | :--- |
| `Defs*.lean` | `EmbedOfH`, `BasisN`, `PhiProp`, `KLMVPhi`, `PhiPFA` (`DefsProps.lean`) | shared definitions: the `ω₁` API, strict accumulation points `acc`, trees of sequences, the interface propositions; `DefsBridgeMR.lean` relates `Univ.IsAleph1Dense` to [MR] Definition 3.7 | definitions |
| `Minimality/` | `mooreMinimality` (`Main.lean`), `exists_aleph1Dense_nonStationary` (`NonStationary.lean`), `embed_of_countryman` (`MA.lean`) | minimality of Countryman lines under `MA(ℵ₁)`; every Aronszajn line has an ℵ₁-dense non-stationary suborder | along [U] §3 (Thm 3.1 via Lemma 3.10), under `MA(ℵ₁)`; [U] Fact 2.3, stated there without proof, is proved |
| `EmbedOfH/` | `embedOfH` (`Main.lean`) | PFA: an Aronszajn line all of whose uncountable suborders contain a copy of an ℵ₁-dense non-stationary Countryman line `D` embeds into `D` | the conclusion towards which [U] §3 is directed; proved by a different route: PFA is applied once to a single poset of finite maps with finite sets of ordinals as side conditions (in the style of Abraham–Shelah), not via a σ-closed forcing |
| `KGate/` | `phiPFA` (`PhiPFA.lean`), `KGate.klmvPhi_of_pfa`, `KGate.phiProp_of_klmvPhi` | [U] Thm 4.2 in the form `PhiProp`: [KLMV]'s property `ϕ(F)` from PFA, via reflection posets in the style of set mapping reflection [SMR] | re-proof along [KLMV] and [SMR] |
| `CohTree/` | `isCountryman_cohTree` (`Countryman.lean`) | a coherent Countryman tree built from Todorčević's coherent finite-to-one sequence (`cohSeq` of `CountrymanExistence.lean`) | Todorčević [Walks] |
| `ClubIso/` | `ClubIso.exists_clubIso` (`Main.lean`), `ClubIso.isSpecialTree_of_pfa` (`Special.lean`) | club isomorphisms of pruned Aronszajn trees under PFA; Aronszajn trees are special | after [Kr22], [Kr17] and Baumgartner's incomparability lemma |
| `Moore2006/`, `Moore2006B/` | `Moore2006B.theorem_B7_G3` (`B7.lean`) | [M06] Propositions 5.8–5.11 and 5.15–5.17 and the results 5.21–5.34 | formalization of [M06] §5, with the uses of BPFA and of elementary submodels replaced by PFA and hull models (primed labels such as "Theorem 5.22′" mark the modified forms) |
| `Carrier/` | (infrastructure) | hull models over `ZFSet` (Skolem closure under witness lists), the levels `H(ℵ₂) ⊆ H(θ₁) ⊆ H(θ₂) ⊆ H(λ)`, transport of properness and of PFA to posets in `Type u` | Lean infrastructure for `Moore2006B/` |
| `BasisN/` | `BasisN.basisN` (`Main.lean`) | Moore's basis theorem restricted to Aronszajn lines: under PFA every Aronszajn line contains a copy of `C` or of `C*` | follows the proof in [M06] §5 |
| `Universality/`, `Main.lean` | `mooreUniversality_of` (`Universality/Main.lean`), `mooreUniversality` (`Main.lean`) | [U] Lemma 4.4 (`Universality/Oriented.lean`), [U] Thm 4.3 from two instances of Thm 4.2 (`Universality/PerpCover.lean`), and the embedding of an Aronszajn line into `η_C` | formalization of the proof of [U] Thm 1.2 (§§4–5) |
| `Dichotomy/` | `mooreDichotomy` (`Main.lean`), `Dichotomy.emb_of_mixed` (`Mixed.lean`), `Dichotomy.equi_of_isEmpty_orderDual`, `Dichotomy.exists_interval_equi` (`Main.lean`), `Dichotomy.emb_of_cDense`, `Dichotomy.mixed_tfae` (`Corollaries.lean`) | Moore's dichotomy and the form used on [MR] p. 205 | **new proof** (Moore states [U] Prop. 6.1 without proof) |

The headline statements of `Univ/` are restated at the top level of the package:
`mooreMinimality` in `Facts.lean`, `mooreUniversality` and `mooreDichotomy` in `Moore.lean`.

**The proof of Moore's dichotomy.** Fix a Countryman line `C`, and call a linear order `A`
*`C`-mixed* if every uncountable interval of `A` contains a copy of `C` and a copy of `C*`.

- *`A` is `C`-mixed.* Then `η_C ⪯ A` (`Univ.Dichotomy.emb_of_mixed`, which uses only
  `MA(ℵ₁)`), and `A ⪯ η_C` by universality, so `A ≡ η_C`. The embedding of `η_C` is built by a
  fusion along `ζ_C = C* + 1 + C`: a pointed interval `(J, x)` (an interval `J` with uncountably
  many points of `A` on each side of `x ∈ J`) is split into pointed intervals `(J_z, x_z)`,
  `z ∈ ζ_C`, increasing in `z`, inside `J`, with `x_0 = x`; this uses that `A` is mixed and that
  `C ×ₗ C ⪯ C` under `MA(ℵ₁)` ([MR] Fact 3.11). Iterating the splitting along the entries of an
  eventually zero sequence `f ∈ η_C` gives an eventually constant sequence of points, and its
  eventual value defines a strictly increasing map `η_C → A` (`Dichotomy/Fusion.lean`).
- *`A` is not `C`-mixed.* Then some uncountable interval `I` of `A` omits `C*` (or `C`), and
  `I ≡ C` (or `I ≡ C*`) by `Univ.Dichotomy.equi_of_isEmpty_orderDual`: an ℵ₁-dense
  non-stationary `D ⊆ C` (`Univ.exists_aleph1Dense_nonStationary`) embeds into every uncountable
  `X ⊆ I` by the basis theorem (`Univ.BasisN.basisN`), since `X` contains no copy of `C*`; hence
  `I ⪯ D ⊆ C` by `Univ.embedOfH`, and `C ⪯ I` by the basis theorem again.

Apart from universality, the second case is the only place where the proof uses more than
`MA(ℵ₁)`. The proof is complete and kernel-checked, but it has not been published as a paper
proof.

**Labels in docstrings.** The docstrings in `Univ/` label proof steps by the part of the
(unpublished) proof notes from which the formalization was planned: GF6 (the proof of
universality as a whole and its assembly), G1a (club isomorphisms and specialness), G1b ([M06]
Propositions 5.8–5.11), G1c (the basis theorem `BasisN`), G2 (`embedOfH`), G3 ([M06] Lemmas
5.21–5.34 without BPFA), GB1b (the coherent Countryman tree) and K (the property `ϕ(F)` from
PFA; "K-gate"). Section and step numbers after a label (e.g. "G3 24.5", "GF6 §3.12") refer to
those notes; "blueprint" items (F1, U1, B9, …) are nodes of the formalization plan, "EL-n",
"IO-n", "MM-n" and "BR-n" are items of its lists of elementarity facts, interface obligations,
model-membership facts and bridges, and "Decision D-acc" / "erratum E-acc" record the choice
of *strict* accumulation points (`Univ.acc`). These labels are bookkeeping only: every Lean
statement is self-contained, and the notes are not needed to read or check the proofs.

**References for `Univ/`.**

- [M06] J. T. Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. (2)
  163 (2006), 669–688, DOI: 10.4007/annals.2006.163.669.
- [U] J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
  DOI: 10.4310/MRL.2009.v16.n1.a12.
- J. T. Moore, *A universal Aronszajn line*, in: Set Theory, Oberwolfach Report No. 2/2008,
  pp. 99–101, DOI: 10.4171/OWR/2008/02 (announcement of the dichotomy, Proposition 4).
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
  orders*, arXiv:2510.03581 (preprint).
- [Walks] S. Todorčević, *Walks on Ordinals and Their Characteristics*, Progress in Mathematics
  263, Birkhäuser (2007), DOI: 10.1007/978-3-7643-8529-3.

## Formalization Notes

### Statements and set-theoretic inputs

1. **Moore's dichotomy: misprint and correction.** As printed in [U] (Proposition 6.1), the first
   alternative reads "bi-embeddable with `C`". This is a misprint for `η_C` (the Oberwolfach
   announcement, Proposition 4, has `η_C`): the printed version is false, since `η_C` itself is
   an Aronszajn line that is not bi-embeddable with `C` (`C* ⪯ η_C` but `C* ⋠ C`), every
   interval of `η_C` with at least two points contains a copy of `η_C` (hence of both `C` and
   `C*`), and an interval bi-embeddable with `C` or `C*` is uncountable. `MooreDichotomy` is the
   corrected version, which is what [MR] Theorem 3.12 uses; it is proved as `mooreDichotomy`.
2. **Derived, not assumed.** [MR] Theorem 1.3 (Moore's basis theorem, for Aronszajn lines) is
   derived from the dichotomy and `C ⪯ η_C` (`theorem_1_3`); `Univ/` also proves it directly
   (`Univ.BasisN.basisN`), and that proof is used by the proof of the dichotomy. "Under PFA every
   Countryman line is bi-embeddable with `C` or `C*`" is derived from it and minimality
   (`IsCountryman.equi_or_equi_orderDual`); PFA ⇒ MA(ℵ₁) is PaperLib's
   `Forcing.ProperForcingAxiom.martinsAxiom_aleph_one`.
3. **Countryman lines exist (proved).** [MR] cites Shelah for the existence of a Countryman
   line. `CountrymanExistence.lean` proves it in ZFC via a coherent finite-to-one sequence
   `e_α : α → ℕ` (`α < ω₁`, in the style of Todorčević), ordering the set `{e_α}`
   lexicographically; the Countryman property is proved directly by a finite-signature argument.
   The construction uses only finite-to-one (not injective) maps, and the line is the set of top
   nodes, not the whole tree. (`Univ/CohTree/` builds a second, tree-shaped Countryman line,
   which the proof of the basis theorem needs.)
4. **What cannot be witnessed.** `PFA` and `MA(ℵ₁)` are independent of ZFC, so the binders
   `hPFA` and `hma` cannot be instantiated inside Lean. `Witnesses.lean` shows in ZFC that
   everything else is non-vacuous: Aronszajn lines exist (two of them incomparable), the literal
   class has countable and uncountable members, the structural binders `IsCountryman C` and
   `[DenselyOrdered C]` of Lemma 4.7 and Theorem 4.5 are jointly satisfiable
   (`denseCountrymanLine_binders`), `η_C` is a non-fragmented Aronszajn line and `C` is a
   fragmented one in level 0, `η_C` is `ℵ₁`-dense (`isAleph1Dense_mooreEta_denseCountrymanLine`),
   and [MR]'s standing assumption is satisfiable: every Countryman line has an `ℵ₁`-dense
   Countryman suborder (`exists_isCountryman_isAleph1Dense_subset`), so an `ℵ₁`-dense Countryman
   line exists (`exists_isCountryman_isAleph1Dense`).
5. **The formal forcing axioms.** `Forcing.ProperForcingAxiom.{u}` (PaperLib) says: for every
   nonempty proper preorder in `Type u` and every family of at most `ℵ₁` dense sets there is a
   filter meeting all of them, where properness is defined combinatorially (master conditions for
   a club of countable sets), without forcing extensions. `Cardinal.MartinsAxiom` is Martin's
   Axiom for ccc preorders in `Type u`. The kernel checks that the theorems follow from these
   definitions (and from those of `IsCountryman`, `Order.IsAronszajnLine`, `MooreEta`); whether
   the definitions faithfully represent the literature is for the reader to check.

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
    proof, and its literal truth is not settled here. The formalization uses `Lvl`: level 0 is
    "`⪯ C` or `⪯ C*`", and sums are taken up to `⪯`. The literal hierarchy `OrigLvl` embeds in
    it under PFA (`origLvl_lvl`); the converse is not formalized. Theorem 4.5 is proved for
    `Lvl` (restricted to Aronszajn lines); for `OrigLvl` only the inclusion `𝒜^α ⊆ 𝒜_F` is
    proved (`isFragmented_of_origLvl`).
11. **`D^±_α` defined uniformly** as a labelled sum over `B × (B × ℕ)` by transfinite recursion.
    It agrees with [MR]'s definition up to `≡` at `0` and at successors (`DD_succ_equi`); at
    limits it replaces the "dense partition of `C` into `cf(α)` pieces". Incomparability of
    `D^+_α` and `D^-_α` is proved directly.
12. **Lemma 4.7(3) in the strict form.** [MR] states `A ≺ D^±_α` but its proof gives only
    `⪯`; the strict form is proved.
13. **Lemma 4.7: the MA(ℵ₁) label is corrected, and only density of `C` is used.** [MR] states
    Lemma 4.7 under MA(ℵ₁) for an `ℵ₁`-dense `C`. For the literal Definition 4.4 that label is
    insufficient: clause (3) at `α = 0` asserts that every Countryman line is `≡ C` or `≡ C*`.
    This holds under PFA (`IsCountryman.equi_or_equi_orderDual`); by two recent preprints it is
    consistently false under MA(ℵ₁) alone: J. T. Moore and S. Todorčević, *Forcing axioms and the
    structure theory of Aronszajn trees*, arXiv:2610.05574 (2026), Thm 4.3(2) and Remark 4.4;
    L. Polymeris, *Countryman basis and club-isomorphisms under MA(ω₁)*, arXiv:2610.05582 (2026),
    Thm A. These preprints present this as a correction of Moore 2009, Thm 1.1 and *Walks*
    Cor. 2.1.13. Nothing in the package depends on them: they only explain why the MA(ℵ₁) label
    is discussed here. For the repaired hierarchy, MA(ℵ₁) suffices (through `mooreMinimality`), as
    [MR] labels it, and that is what `lemma_4_7` proves.
    `lemma_4_7` and `theorem_4_5` assume `[DenselyOrdered C]`, which every `ℵ₁`-dense line
    satisfies (`IsAleph1Dense.denselyOrdered`); the headline uses `DenseCountrymanLine`
    (`CountrymanLine ×ₗ ℚ`). [MR]'s standing assumption, an `ℵ₁`-dense Countryman line, is
    satisfiable in ZFC: every Countryman line has an `ℵ₁`-dense Countryman suborder
    (`exists_isCountryman_isAleph1Dense_subset`, from [U] Fact 2.3,
    `Univ.exists_aleph1Dense_nonStationary`), so one exists (`exists_isCountryman_isAleph1Dense`).
    `η_C` is a further `ℵ₁`-dense line (`isAleph1Dense_mooreEta_denseCountrymanLine`), which is
    not Countryman (`MooreEta.not_isCountryman`).
14. **Facts 3.10 and 3.11** are stated for every Countryman line, not only the fixed `C`.
    **Fact 3.9 is not needed**: Fact 3.11 is proved from minimality and the fact that `C ×ₗ C`
    is Countryman; the uses of Fact 3.9 and of dense partitions in §4 are replaced by
    `emb_sigma_of_gaps`, `convex_hit` and `exists_regroup`.
15. **Theorem 4.5 by a single condensation; Definition 4.2 and Theorem 4.3 formalized
    separately.** [MR] proves Theorem 4.5 through the transfinite condensation of
    Definition 4.2 and the C-rank of Theorem 4.3, and at the C-rank applies the dichotomy (p. 205).
    The proof of `theorem_4_5` instead uses a single condensation (`HRel`: `x ∼ y` iff
    `[x, y] ∈ ⋃_{α<ω₂} 𝒜^α`, `Thm45.lean`) and applies the dichotomy (`theorem_3_12`) once, to
    the line of class representatives; it proves the bound `α < ω₂`, not "C-rank + 2". [MR] (before
    Definition 4.2) states that every partition of a fragmented Aronszajn line into convex pieces
    is a fragmented Aronszajn line. With Aronszajn lines read as uncountable (note 6), this has a
    gap: [MR] does not check that the partition (the line whose points are the pieces) is
    uncountable. Under [MR]'s literal class a countable partition is an A-line, so there the
    claim holds. The formalization uses instead that an uncountable set of representatives is an
    Aronszajn line.
    Definition 4.2 and Theorem 4.3 are formalized as stated in `CRank/`: the condensation
    relation `CRank.condRel` (`[x, y]` embeds into a sum `∑_{i ∈ I} A_i` with `I ⪯ ℚ` and
    `A_i ∈ {C, C*}`), the iterated condensations `CRank.stage` / `CRank.c` (by transfinite
    recursion, unions at limits) and the quotients `CRank.Aα`; Theorem 4.3
    (`CRank.theorem_4_3`, `CRank.cRank_lt_omega2_of_isFragmented`) is proved in ZFC from
    `#A ≤ ℵ₁`, as in [MR]. Two choices are documented in the code: `[x, y]` is the unordered
    interval `Set.uIcc x y`, so `CRank.condRel` is symmetric by definition (for `x ≤ y` it is
    [MR]'s `[x, y]`); and `condRel`, `stage` and `c` are defined for every nonempty `C` and every
    linear order `A`, Theorem 4.3 being the case of the general `CRank.exists_c_stable`
    (`#A ≤ ℵ₁`) for fragmented Aronszajn lines. The further claims in [MR]'s proof of
    Theorem 4.3 (that the condensation of an A-line is an A-line, and the consequences drawn for
    `A_α` at the C-rank) are not part of its statement and are not formalized. The two
    developments are independent: nothing else in the package uses the C-rank, and the single
    condensation `HRel` is not compared with the stages `CRank.stage`.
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
