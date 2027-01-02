/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.HodgeAdicFiltration.Colimit
public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# The Hodge-adic filtration of a Koszul complex

Let `M` be a module over a commutative ring `R`, `h ∈ R`, and `D : ι → Module.End R M` a commuting
family. Step `i` of the Hodge-adic filtration (`CochainComplex.hodgeAdicFiltration`) of the Koszul
complex `K_M(D)` consists of the cochains whose coefficient on every index set `J` lies in
`h ^ max (i - #J) 0 • M`. For one endomorphism `D`, step one is the complex `D : h M → M`.

If `h` is a nonzerodivisor on `M`, the colimit of the steps `F⁰ → F¹ → ⋯` along multiplication by
`h` is the Koszul complex of the family `h D`.

## Main definitions

* `TauCeti.koszulCochainComplexSMulDifferentialIso`: multiplying the differential of `K_M(D)` by
  `h` gives `K_M(h D)`.
* `TauCeti.koszulHodgeAdicCocone`: the cocone of the maps from the steps of the filtration to
  `K_M(h D)`.

## Main results

* `TauCeti.mem_hodgeAdicSubmodule_koszulCochainComplex_iff`: the terms of the filtration in
  coefficients.
* `TauCeti.isIso_hodgeAdicFiltrationι_koszulCochainComplex`: the steps `i ≤ 0` are the whole
  complex.
* `TauCeti.koszulHodgeAdicCocone_ι_app_f_val`: the maps to the colimit in coefficients.
* `TauCeti.isColimitKoszulHodgeAdicCocone`: the cocone is a colimit cocone.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12.
-/

public section

open CategoryTheory Limits Finset CochainComplex HomologicalComplex

universe u v w

namespace TauCeti

variable {R : Type u} [CommRing R] {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M]
  [Module R M] {D : ι → Module.End R M} {hD : Pairwise fun i j ↦ Commute (D i) (D j)} {h : R}

/-- **The Hodge-adic filtration of a Koszul complex in coefficients**: a cochain lies in step `i`
exactly when its coefficient on every index set `J` is a multiple of `h ^ max (i - #J) 0`. -/
theorem mem_hodgeAdicSubmodule_koszulCochainComplex_iff {i n : ℤ}
    {ω : (koszulCochainComplex D hD).X n} :
    ω ∈ (koszulCochainComplex D hD).hodgeAdicSubmodule h i n ↔
      ∀ J, ∃ m, h ^ (i - #J).toNat • m = Subtype.val ω J := by
  refine mem_hodgeAdicSubmodule_iff.trans (exists_smul_eq_koszulCochainsInt_iff.trans
    (forall_congr' fun J ↦ ?_))
  by_cases hJ : (#J : ℤ) = n
  · rw [hJ]
  · rw [mem_koszulCochainsInt.1 ω.property J hJ]
    exact iff_of_true ⟨0, smul_zero _⟩ ⟨0, smul_zero _⟩

variable (D hD h) in
/-- The steps `i ≤ 0` of the Hodge-adic filtration of a Koszul complex are the whole complex. -/
theorem isIso_hodgeAdicFiltrationι_koszulCochainComplex {i : ℤ} (hi : i ≤ 0) :
    IsIso ((koszulCochainComplex D hD).hodgeAdicFiltrationι h i) :=
  isIso_hodgeAdicFiltrationι _ _ 0 hi

variable (hD) {D' : ι → Module.End R M}
  (hD' : Pairwise fun i j ↦ Commute (D' i) (D' j))

/-- Multiplying the differential of the Koszul complex of `D` by `h` gives the Koszul complex of
the family `h D`. -/
noncomputable def koszulCochainComplexSMulDifferentialIso (hDD' : ∀ i, D' i = h • D i) :
    (koszulCochainComplex D hD).smulDifferential h ≅ koszulCochainComplex D' hD' :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl ((koszulCochainComplex D hD).X n)) (by
    rintro n _ rfl
    obtain rfl : D' = h • D := funext hDD'
    ext ω : 2
    -- The components are identities, so the two composites are the differentials by definition.
    refine Subtype.ext ((koszulCochainComplex_d_apply _ hD' rfl ω).trans ?_)
    rw [koszulCochainDifferential_smul, LinearMap.smul_apply]
    exact (congrArg (h • ·) (koszulCochainComplex_d_apply D hD rfl ω)).symm)

/-- The isomorphism does not change the underlying cochain. -/
@[simp]
theorem koszulCochainComplexSMulDifferentialIso_hom_f_apply_val (hDD' : ∀ i, D' i = h • D i)
    {n : ℤ} (ω : (koszulCochainComplex D hD).X n) :
    Subtype.val ((koszulCochainComplexSMulDifferentialIso hD hD' hDD').hom.f n ω) =
      Subtype.val ω :=
  (rfl)

/-- The inverse of the isomorphism does not change the underlying cochain. -/
@[simp]
theorem koszulCochainComplexSMulDifferentialIso_inv_f_apply_val (hDD' : ∀ i, D' i = h • D i)
    {n : ℤ} (ω : (koszulCochainComplex D' hD').X n) :
    Subtype.val ((koszulCochainComplexSMulDifferentialIso hD hD' hDD').inv.f n ω) =
      Subtype.val ω :=
  (rfl)

section Colimit

variable (hM : IsSMulRegular M h) (hDD' : ∀ i, D' i = h • D i)

/-- The cocone from the sequence `F⁰ → F¹ → ⋯` of steps of the Hodge-adic filtration of `K_M(D)`,
with maps multiplication by `h`, to the Koszul complex of the family `h D`. The body is
exposed so that its point reduces to this Koszul complex, whose elements are cochains. -/
@[expose, simps! pt] noncomputable def koszulHodgeAdicCocone :
    Cocone ((koszulCochainComplex D hD).hodgeAdicFiltrationSequence h) :=
  (hodgeAdicFiltrationCocone (isSMulRegular_koszulCochainComplex_X D hD hM)).extend
    (koszulCochainComplexSMulDifferentialIso hD hD' hDD').hom

/-- The maps of the cocone are those to `K_M(D)` with the differential `h d`, followed by the
isomorphism of that complex with `K_M(h D)`. -/
@[reassoc (attr := simp)]
theorem koszulHodgeAdicCocone_ι_app (i : ℕ) :
    (koszulHodgeAdicCocone hD hD' hM hDD').ι.app i =
      hodgeAdicFiltrationRescale (isSMulRegular_koszulCochainComplex_X D hD hM) i ≫
        (koszulCochainComplexSMulDifferentialIso hD hD' hDD').hom :=
  (rfl)

/-- **The maps to the colimit in coefficients**: if the coefficient on `J` of a cochain in step `i`
is `h ^ max (i - #J) 0 • m`, then that of its image is `h ^ max (#J - i) 0 • m`. -/
theorem koszulHodgeAdicCocone_ι_app_f_val {i : ℕ} {n : ℤ}
    (ω : (koszulCochainComplex D hD).hodgeAdicSubmodule h i n) {J : Finset ι} {m : M}
    (hm : h ^ ((i : ℤ) - #J).toNat • m = Subtype.val ω.val J) :
    Subtype.val (((koszulHodgeAdicCocone hD hD' hM hDD').ι.app i).f n ω) J =
      h ^ ((#J : ℤ) - i).toNat • m := by
  obtain ⟨ν, hν⟩ := mem_hodgeAdicSubmodule_iff.1 ω.property
  have key : Subtype.val ((hodgeAdicFiltrationRescale
      (isSMulRegular_koszulCochainComplex_X D hD hM) i ≫
        (koszulCochainComplexSMulDifferentialIso hD hD' hDD').hom).f n ω) =
      h ^ (n - i).toNat • Subtype.val ν :=
    (koszulCochainComplexSMulDifferentialIso_hom_f_apply_val hD hD' hDD' _).trans
      (congrArg Subtype.val (hodgeAdicFiltrationRescale_f_apply_eq _ (by lia) hν))
  have hνJ : h ^ (i - n).toNat • Subtype.val ν J = Subtype.val ω.val J :=
    congrFun (congrArg Subtype.val hν) J
  rw [koszulHodgeAdicCocone_ι_app]
  refine (congrFun key J).trans ?_
  rw [Pi.smul_apply]
  by_cases hJ : (#J : ℤ) = n
  · rw [hJ] at hm ⊢
    rw [hM.pow _ (hm.trans hνJ.symm)]
  · rw [mem_koszulCochainsInt.1 ω.val.property J hJ] at hm
    rw [mem_koszulCochainsInt.1 ν.property J hJ, hM.pow _ (hm.trans (smul_zero _).symm),
      smul_zero, smul_zero]

/-- **The colimit of the Hodge-adic filtration of `K_M(D)` along multiplication by `h`** is the
Koszul complex of the family `h D`. -/
noncomputable def isColimitKoszulHodgeAdicCocone :
    IsColimit (koszulHodgeAdicCocone hD hD' hM hDD') :=
  -- The source of the isomorphism is the point of the cocone by definition.
  letI e : (hodgeAdicFiltrationCocone (isSMulRegular_koszulCochainComplex_X D hD hM)).pt ≅
      koszulCochainComplex D' hD' := koszulCochainComplexSMulDifferentialIso hD hD' hDD'
  (isColimitHodgeAdicFiltrationCocone _).extendIso e.hom

end Colimit

end TauCeti
