/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.HodgeAdicFiltration
public import TauCeti.RingTheory.QCalculus.Framing.Koszul
public import TauCeti.RingTheory.QCalculus.Framing.Rational

/-!
# The coordinate `q`-Hodge filtration of a framed algebra

Let `E` be a commutative `D`-algebra with a `q`-framing `F` (`TauCeti.QFraming`), for instance
`E = S⟦h⟧` over `A⟦h⟧` with `q = 1 + h`, for an algebra `S` with étale coordinates `T_s` over `A`.
Its `q`-de Rham complex is the Koszul complex of the `q`-derivatives `∇_s`. The **coordinate
`q`-Hodge filtration** of this complex has the term `(q - 1) ^ max (i - j) 0 • Ωʲ` in step `i` and
form degree `j` (`TauCeti.QFraming.qHodgeFiltration`). It depends on the coordinates. This file
proves three properties of it.

* **Reduction.** If `q - 1` is a nonzerodivisor on `E`, multiplication by `q - 1` and reduction form
  a short exact sequence from step `i` to step `i + 1`, and to step `i + 1` of the Hodge filtration
  of the Koszul complex of the reduced derivations `∂_s` on `E / (q - 1)`
  (`TauCeti.QFraming.shortExact_qHodgeFiltration`). So the filtration is a `q`-deformation of the
  Hodge filtration of this Koszul complex. If the `∂_s` are dual to a basis `dx_s` of the Kähler
  differentials, for instance for étale coordinates, this is the de Rham complex in coordinates.
* **Rational comparison.** Over a `ℚ`-algebra `S`, the comparison of the `q`-de Rham complex of
  `S⟦X⟧` with the Koszul complex of the derivations `∂_s` identifies the `q`-Hodge filtration with
  the combination of the Hodge and the `X`-adic filtration
  (`TauCeti.QFraming.ofDerivationsQHodgeFiltrationIso`).
* **The `q`-Hodge complex before completion.** If `q - 1` is a nonzerodivisor on `E`, the colimit of
  the steps `F⁰ → F¹ → ⋯` along multiplication by `q - 1` is the Koszul complex of the operators
  `(q - 1) ∇_s`
  (`TauCeti.QFraming.isColimitQHodgeCocone`). The `q`-Hodge complex is its `(q - 1)`-completion,
  which is not formed here.

## Main definitions

* `TauCeti.QFraming.qHodgeFiltration`: the coordinate `q`-Hodge filtration.
* `TauCeti.QFraming.qHodgeCocone`: the cocone of the maps from the steps of the filtration to the
  Koszul complex of the operators `(q - 1) ∇_s`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Paragraph 3.5 and
  Example 3.12.
-/

public section

noncomputable section

open CategoryTheory Limits Finset CochainComplex

universe u v w

namespace TauCeti.QFraming

section General

variable {ι : Type w} [LinearOrder ι] {D : Type u} [CommRing D] {E : Type v} [CommRing E]
  [Algebra D E] {q : D} (F : QFraming ι E q)

/-- Step `i` of the **coordinate `q`-Hodge filtration**: the subcomplex of the framed `q`-de Rham
complex of the cochains whose coefficient on every index set `J` is a multiple of
`(q - 1) ^ max (i - #J) 0` (`TauCeti.mem_hodgeAdicSubmodule_koszulCochainComplex_iff`). The steps
`i ≤ 0` are the whole complex, by `CochainComplex.isIso_hodgeAdicFiltrationι` with `m = 0`. It is an
abbreviation, so that the API of `CochainComplex.hodgeAdicFiltration` applies to it. -/
abbrev qHodgeFiltration (i : ℤ) : CochainComplex (ModuleCat.{max w v} D) ℤ :=
  F.koszulComplex.hodgeAdicFiltration (q - 1) i

section Reduction

variable {J : Ideal D} (hq : q - 1 ∈ J)

/-- **The Hodge filtration in coordinates.** For the Koszul complex of the reduced derivations
modulo `J` and `a ∈ J`, for instance `a = q - 1`, the Hodge-adic filtration is the Hodge filtration:
step `i` vanishes in the degrees `n < i`, and it is the brutal truncation in degrees at least `i`
by `CochainComplex.hodgeAdicFiltrationIsoStupidTrunc`. -/
theorem isStrictlyGE_hodgeAdicFiltration_reducedKoszulComplex {a : D} (ha : a ∈ J) (i : ℤ) :
    ((F.reducedKoszulComplex J hq).hodgeAdicFiltration a i).IsStrictlyGE i :=
  isStrictlyGE_hodgeAdicFiltration fun _ _ ↦ F.smul_reducedKoszulComplex_eq_zero hq ha

/-- **The `q`-Hodge filtration modulo `q - 1`.** If `q - 1` is a nonzerodivisor on `E`,
multiplication by `q - 1` and the reduction modulo `q - 1` form a short exact sequence from step
`i` of the `q`-Hodge filtration to step `i + 1`, and to step `i + 1` of the Hodge filtration of the
Koszul complex of the derivations `∂_s` on `E / (q - 1)`. If there is a coordinate, the hypothesis
holds by `TauCeti.QFraming.isSMulRegular_sub_one`. -/
theorem shortExact_qHodgeFiltration (hE : IsSMulRegular E (q - 1)) (i : ℤ) :
    (ShortComplex.mk (F.koszulComplex.hodgeAdicFiltrationSMul (q - 1) (le_refl (i + 1)))
      (hodgeAdicFiltrationMap (q - 1)
        (F.toReducedKoszulComplex _ (Ideal.mem_span_singleton_self (q - 1))) (i + 1))
      (hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationMap_eq_zero _
        (fun _ ω ↦ F.toReducedKoszulComplex_span_f_apply_eq_zero_iff.2 ⟨ω, rfl⟩) _)).ShortExact :=
  shortExact_hodgeAdicFiltration _ (isSMulRegular_koszulCochainComplex_X _ _ hE)
    (F.toReducedKoszulComplex_f_surjective _)
    (fun _ _ ↦ F.toReducedKoszulComplex_span_f_apply_eq_zero_iff) i

end Reduction

section Colimit

variable (hE : IsSMulRegular E (q - 1))

/-- The cocone from the sequence `F⁰ → F¹ → ⋯` of steps of the `q`-Hodge filtration, with maps
multiplication by `q - 1`, to the Koszul complex of the operators `(q - 1) ∇_s`. -/
abbrev qHodgeCocone : Cocone (F.koszulComplex.hodgeAdicFiltrationSequence (q - 1)) :=
  koszulHodgeAdicCocone F.pairwise_commute_qDeriv F.toModified.pairwise_commute_qDeriv hE
    F.toModified_qDeriv

/-- **The coordinate `q`-Hodge complex before `(q - 1)`-completion.** If `q - 1` is a nonzerodivisor
on `E`, the colimit of the `q`-Hodge filtration along multiplication by `q - 1` is the Koszul
complex of the operators `(q - 1) ∇_s`, the modified `q`-derivatives of `F.toModified`. If there is
a coordinate, the hypothesis holds by `TauCeti.QFraming.isSMulRegular_sub_one`. -/
def isColimitQHodgeCocone : IsColimit (F.qHodgeCocone hE) :=
  isColimitKoszulHodgeAdicCocone ..

end Colimit

end General

section Rational

open PowerSeries nonZeroDivisors

variable {A : Type u} {S : Type v} [CommRing A] [CommRing S] [Algebra A S] [Algebra ℚ S]
variable {ι : Type w} [LinearOrder ι] (t : ι → S) (d : ι → Derivation A S S)
  (hd : Pairwise fun i j ↦ Commute (d i : Module.End A S) (d j))
  (hself : ∀ i, d i (t i) = 1) (hne : Pairwise fun i j ↦ d i (t j) = 0)
  (ht : ∀ i, t i ∈ S⁰)

/-- **The rational comparison is filtered.** Let `S` be a `ℚ`-algebra with commuting derivations
`∂_i` dual to coordinates `T_i` that are nonzerodivisors, and let `u_i` be the invertible operator
`Derivation.qDerivUnit (d i) (t i)`, so that `∇_i = u_i ∂_i`. Applying `∏_{i ∈ J} u_i` to the
coefficient of `dT_J` is the isomorphism `TauCeti.QFraming.ofDerivationsKoszulIso` from the Koszul
complex of the `∂_i` on `S⟦X⟧` to the framed `q`-de Rham complex for `q = 1 + X`. It identifies the
combination of the Hodge and the `X`-adic filtration with the `q`-Hodge filtration. -/
def ofDerivationsQHodgeFiltrationIso (i : ℤ) :
    (koszulCochainComplex (fun i ↦ endEquiv A S (C (d i : Module.End A S)))
      (Derivation.pairwise_commute_endEquiv_C hd)).hodgeAdicFiltration X i ≅
      (ofDerivations t d hd hself hne ht).qHodgeFiltration i :=
  ((hodgeAdicFiltrationFunctor X).mapIso (ofDerivationsKoszulIso t d hd hself hne ht)).app
      (Opposite.op i) ≪≫
    eqToIso (congrArg (hodgeAdicFiltration _ · i) (add_sub_cancel_left 1 X).symm)

/-- The comparison of the filtrations is the restriction of the comparison of the complexes. -/
@[reassoc (attr := simp)]
theorem ofDerivationsQHodgeFiltrationIso_hom_ι (i : ℤ) :
    (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht i).hom ≫
        (ofDerivations t d hd hself hne ht).koszulComplex.hodgeAdicFiltrationι (1 + X - 1) i =
      hodgeAdicFiltrationι _ X i ≫ (ofDerivationsKoszulIso t d hd hself hne ht).hom := by
  -- The values of `hodgeAdicFiltrationFunctor` are the steps of the filtration only after unfolding
  -- it, so `rw` cannot evaluate the composite.
  have h : (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht i).hom =
      hodgeAdicFiltrationMap X (ofDerivationsKoszulIso t d hd hself hne ht).hom i ≫
        eqToHom (congrArg (hodgeAdicFiltration _ · i) (add_sub_cancel_left 1 X).symm) := rfl
  rw [h, Category.assoc, eqToHom_hodgeAdicFiltrationι _ (add_sub_cancel_left 1 X).symm,
    hodgeAdicFiltrationMap_ι]

/-- The inverse comparison of the filtrations is the restriction of the inverse comparison of the
complexes. -/
@[reassoc (attr := simp)]
theorem ofDerivationsQHodgeFiltrationIso_inv_ι (i : ℤ) :
    (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht i).inv ≫ hodgeAdicFiltrationι _ X i =
      hodgeAdicFiltrationι _ (1 + X - 1) i ≫
        (ofDerivationsKoszulIso t d hd hself hne ht).inv := by
  rw [Iso.inv_comp_eq, ofDerivationsQHodgeFiltrationIso_hom_ι_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The comparison of the filtrations is compatible with the inclusions of the steps. -/
@[reassoc]
theorem hodgeAdicFiltrationLE_comp_ofDerivationsQHodgeFiltrationIso_hom {i j : ℤ} (h : j ≤ i) :
    hodgeAdicFiltrationLE _ X h ≫ (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht j).hom =
      (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht i).hom ≫
        hodgeAdicFiltrationLE _ (1 + X - 1) h := by
  simp [← cancel_mono
    ((ofDerivations t d hd hself hne ht).koszulComplex.hodgeAdicFiltrationι (1 + X - 1) j)]

/-- The comparison of the filtrations is compatible with multiplication by `X = q - 1` from step to
step. -/
@[reassoc]
theorem hodgeAdicFiltrationSMul_comp_ofDerivationsQHodgeFiltrationIso_hom {i j : ℤ}
    (h : j ≤ i + 1) :
    hodgeAdicFiltrationSMul _ X h ≫ (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht j).hom =
      (ofDerivationsQHodgeFiltrationIso t d hd hself hne ht i).hom ≫
        hodgeAdicFiltrationSMul _ (1 + X - 1) h := by
  simp [← cancel_mono
    ((ofDerivations t d hd hself hne ht).koszulComplex.hodgeAdicFiltrationι (1 + X - 1) j)]

end Rational

end TauCeti.QFraming
