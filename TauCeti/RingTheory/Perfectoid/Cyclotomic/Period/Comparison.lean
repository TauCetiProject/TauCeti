/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.PeriodAlgebra
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.RingPair
public import TauCeti.RingTheory.WittVector.Ideal.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.AdicCompletion
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.BaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.ExtendScalars
import TauCeti.Algebra.Category.ModuleCat.ModuleCoeff
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.TensorProduct.IdealSection
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.WittVector.Ideal.Tensor.Reduction
import TauCeti.RingTheory.WittVector.Ideal.Tensor.Regular
import TauCeti.RingTheory.WittVector.Tensor.Regular

/-!
# From almost coefficients to period coefficients

Let `B` be a perfect ring of characteristic `p`, let `Λ` be an algebra over the Witt vectors `W(B)`
in which `p` is regular, and let `K` be a flat `Λ`-algebra. The period coefficients of a `B`-algebra
`b` are `K ⊗_Λ P_Λ(b)`, where `P_Λ(b)` is the `p`-adic completion of `Λ ⊗_{W(B)} W(b)`. For an ideal
`I` of `B`, the almost coefficients are `b ⊗_B (B ⊗_{W(B)} Λ) ⊗_B I`. This file shows that a natural
map `ψ ∘ φ → ψ'` of functors to perfect flat `B`-algebras which is bijective on cohomology along
`α : N' → N ∘ φ` with the almost coefficients is bijective on cohomology with the period
coefficients, under the following conditions: `I` is radical and flat, the Witt ideal `W(I)`
contains an element that becomes invertible in `K`, `N` has flat base change, and the cohomology of
`N'` with coefficients `G ∘ ψ'` commutes with `K ⊗_Λ -` for every functor `G` from `B`-algebras to
`Λ`-modules.

The two coefficients are connected through `(Λ ⊗ W(I)) ⊗ W(b)`. Its reduction modulo `p` is the
almost coefficients, so bijectivity passes to its `p`-adic completion
(`CategoryTheory.Functor.IsExtComparisonBijective.adicCompletion`). For `t ∈ W(I)`, multiplication
`Λ ⊗ W(I) → Λ` has the inverse `l ↦ l ⊗ t` up to `t`, so after base change to `K`, where `t` is a
unit, it identifies the completion of `(Λ ⊗ W(I)) ⊗ W(b)` with `P_Λ(b)`.

## Main results

* `CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff_of_ideal`: the comparison for an
  ideal `I` as above.
* `CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff`: the comparison for a period ring
  pair `(Λ, K)` over a valuation ring `B` and `I` its maximal ideal.
* `CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff_of_isSMulRegular`: the same for
  functors whose values are perfect without `ϖ`-torsion, for some `ϖ` for which `B` is separated.

## Provenance

Adapted from `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`). The maximal ideal there is a radical flat ideal here.
-/

public section

open CategoryTheory TensorProduct TauCeti

universe t t' w v v' u u'

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] {B : Type w} [CommRing B]
  (Λ : Type w) [CommRing Λ] [Algebra (WittVector p B) Λ] (I : Ideal B)

/-- The coefficients `b ↦ (Λ ⊗ W(I)) ⊗ W(b)`. -/
private noncomputable def wittIdealCoeff : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ where
  obj b := ModuleCat.of Λ
    ((Λ ⊗[WittVector p B] WittVector.ideal p I) ⊗[WittVector p B] (wittVector p B).obj b)
  map f := ModuleCat.ofHom (AlgebraTensorModule.lTensor Λ
    (Λ ⊗[WittVector p B] WittVector.ideal p I) ((wittVector p B).map f).hom.toLinearMap)
  map_id _ := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- The coefficients `b ↦ Λ ⊗ W(b)`. -/
private noncomputable abbrev wittCoeff : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ :=
  wittVector p B ⋙ extendScalars (WittVector p B) Λ ⋙
    forget₂ (CommAlgCat.{w} Λ) (AlgCat.{w} Λ) ⋙ forget₂ (AlgCat.{w} Λ) (ModuleCat.{w} Λ)

/-- The map `(Λ ⊗ W(I)) ⊗ W(b) → Λ ⊗ W(b)` that multiplies `Λ` by the elements of `W(I)`. -/
private noncomputable def wittIdealMul :
    wittIdealCoeff p Λ I ⟶ wittCoeff p Λ where
  app b := ModuleCat.ofHom (AlgebraTensorModule.rTensor (WittVector p B) ((wittVector p B).obj b)
    (AlgebraTensorModule.idealMul (WittVector p B) Λ Λ (WittVector.ideal p I)))
  naturality b b' f := by
    -- `(wittCoeff p Λ).map f` is `W(f)` tensored with the identity of `Λ`, by definition.
    exact ModuleCat.hom_ext (AlgebraTensorModule.rTensor_comp_lTensor_comm _ _)

variable {I} in
/-- For `t ∈ W(I)`, the map `Λ ⊗ W(b) → (Λ ⊗ W(I)) ⊗ W(b)`, `l ⊗ x ↦ (l ⊗ t) ⊗ x`. -/
private noncomputable def wittIdealSection {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (b : CommAlgCat.{w} B) :
    (wittCoeff p Λ).obj b ⟶ (wittIdealCoeff p Λ I).obj b :=
  ModuleCat.ofHom (AlgebraTensorModule.rTensor (WittVector p B) ((wittVector p B).obj b)
    (AlgebraTensorModule.idealSection (WittVector p B) Λ Λ ht))

variable {I} in
/-- `wittIdealMul` followed by `wittIdealSection` is multiplication by `t`. -/
private theorem wittIdealMul_comp_section {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (b : CommAlgCat.{w} B) :
    (wittIdealMul p Λ I).app b ≫ wittIdealSection p Λ ht b =
      algebraMap (WittVector p B) Λ t • 𝟙 ((wittIdealCoeff p Λ I).obj b) := by
  -- Both maps are `rTensor` of maps on the left factor, by definition.
  exact ModuleCat.hom_ext (AlgebraTensorModule.rTensor_comp_rTensor_eq_smul_id _
    (AlgebraTensorModule.idealSection_comp_idealMul _ Λ Λ ht))

variable {I} in
/-- `wittIdealSection` followed by `wittIdealMul` is multiplication by `t`. -/
private theorem section_comp_wittIdealMul {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (b : CommAlgCat.{w} B) :
    wittIdealSection p Λ ht b ≫ (wittIdealMul p Λ I).app b =
      algebraMap (WittVector p B) Λ t • 𝟙 ((wittCoeff p Λ).obj b) := by
  -- Both maps are `rTensor` of maps on the left factor, by definition.
  exact ModuleCat.hom_ext (AlgebraTensorModule.rTensor_comp_rTensor_eq_smul_id _
    (AlgebraTensorModule.idealMul_comp_idealSection _ Λ Λ ht))

variable [Algebra (WittVector p B) B]
  (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)

/-- The zeroth coordinates `(Λ ⊗ W(I)) ⊗ W(b) → b ⊗ (B ⊗ Λ) ⊗ I`, naturally in `b`. -/
private noncomputable def wittIdealReduction :
    wittIdealCoeff p Λ I ⋙ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} ⟶
      tensorModule B (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I)) ⋙
        forget₂ (ModuleCat.{w} B) AddCommGrpCat.{w} where
  app b := AddCommGrpCat.ofHom <|
    letI := WittVector.mapAlgebra p B b
    WittVector.almostReduction p Λ I hcc b (algebraMap_wittVector_obj p b)
  naturality b b' f := by
    let := WittVector.mapAlgebra p B b
    let := WittVector.mapAlgebra p B b'
    ext x
    -- By definition, the source functor sends `f` to `lTensor` of `W(f)`, and the target functor
    -- sends it to `rTensor` of `f`.
    exact WittVector.almostReduction_lTensor p Λ I hcc b (algebraMap_wittVector_obj p b)
      (algebraMap_wittVector_obj p b') f.hom.toLinearMap ((wittVector p B).map f).hom.toLinearMap
      (fun y ↦ congrArg (fun z ↦ WittVector.coeff z 0) (wittVector_map_hom_apply p f y)) x

end CommAlgCat

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {φ : C' ⥤ C}
  {p : ℕ} [Fact p.Prime] {B : Type w} [CommRing B] [CharP B p] [PerfectRing B p]
  {Λ : Type w} [CommRing Λ] [Algebra (WittVector p B) Λ] {I : Ideal B}
  [Algebra (WittVector p B) B] {ψ : C ⥤ CommAlgCat.{w} B} {ψ' : C' ⥤ CommAlgCat.{w} B}
  {K : Type w} [CommRing K] [Algebra Λ K]

/-- The coefficients `b ↦ b ⊗_B (B ⊗_{W(B)} Λ) ⊗_B I`. -/
private noncomputable abbrev almostCoeff (p : ℕ) [Fact p.Prime] {B : Type w} [CommRing B]
    [Algebra (WittVector p B) B] (Λ : Type w) [CommRing Λ] [Algebra (WittVector p B) Λ]
    (I : Ideal B) : CommAlgCat.{w} B ⥤ ModuleCat.{w} B :=
  CommAlgCat.tensorModule B (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I))

/-- A comparison bijective for the almost coefficients `b ⊗ (B ⊗ Λ) ⊗ I` is bijective for the
`p`-adic completion of `(Λ ⊗ W(I)) ⊗ W(b)`, whose reduction modulo `p` they are. -/
private theorem IsExtComparisonBijective.adicCompletion_wittIdealCoeff
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (hI : I.IsRadical) [Module.Flat B I] (hΛ : IsSMulRegular Λ (p : Λ))
    [∀ A, PerfectRing (ψ.obj A) p] [∀ A, Module.Flat B (ψ.obj A)]
    [∀ A, PerfectRing (ψ'.obj A) p] [∀ A, Module.Flat B (ψ'.obj A)]
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N}
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (almostCoeff p Λ I)).inv ≫
        whiskerRight β (almostCoeff p Λ I))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.wittIdealCoeff p Λ I ⋙
          ModuleCat.adicCompletion (Ideal.span {(p : Λ)}))).inv ≫
        whiskerRight β (CommAlgCat.wittIdealCoeff p Λ I ⋙
          ModuleCat.adicCompletion (Ideal.span {(p : Λ)})))) α := by
  have hreg (b : CommAlgCat.{w} B) [PerfectRing b p] [Module.Flat B b] :
      IsSMulRegular ((CommAlgCat.wittIdealCoeff p Λ I).obj b) (p : Λ) :=
    let := WittVector.mapAlgebra p B b
    isSMulRegular_natCast_iff.2 <| WittVector.isSMulRegular_p_tensor p
      (RingHom.ext (CommAlgCat.algebraMap_wittVector_obj p b))
      (WittVector.isSMulRegular_p_tensor_ideal p I hI (isSMulRegular_natCast_iff.1 hΛ))
  have hred (b : CommAlgCat.{w} B) [PerfectRing b p] :
      IsSMulReductionMod (p : Λ) fun x : (CommAlgCat.wittIdealCoeff p Λ I).obj b ↦
        (CommAlgCat.wittIdealReduction p Λ I hcc).app b x :=
    let := WittVector.mapAlgebra p B b
    WittVector.isSMulReductionMod_almostReduction p Λ I hcc b
      (CommAlgCat.algebraMap_wittVector_obj p b) (surjective_frobenius B p)
      PerfectRing.bijective_frobenius.2 hI
  rw [← whiskerModuleCoeff_associator_inv_comp_whiskerRight]
  rw [moduleCoeffMap_associator_inv_comp_whiskerRight] at h
  -- `ψ ⋙ (F ⋙ forget₂)` and `(ψ ⋙ F) ⋙ forget₂` are equal by definition, so whiskering
  -- `wittIdealReduction` with `ψ` gives a map out of the coefficients of `ψ ⋙ wittIdealCoeff`.
  refine IsExtComparisonBijective.adicCompletion (a := (p : Λ))
    (F := ψ ⋙ CommAlgCat.wittIdealCoeff p Λ I) (F' := ψ' ⋙ CommAlgCat.wittIdealCoeff p Λ I)
    (q := ψ.whiskerLeft (CommAlgCat.wittIdealReduction p Λ I hcc))
    (q' := ψ'.whiskerLeft (CommAlgCat.wittIdealReduction p Λ I hcc))
    (β := (Functor.associator φ ψ _).inv ≫ whiskerRight β (CommAlgCat.wittIdealCoeff p Λ I))
    (fun A ↦ hreg (ψ.obj A)) (fun A ↦ hreg (ψ'.obj A)) (fun A ↦ hred (ψ.obj A))
    (fun A ↦ hred (ψ'.obj A)) ?_ h
  ext A x
  -- At `A`, the square is the naturality square of `wittIdealReduction` at `β.app A`: the
  -- associators are identities, by definition.
  exact ConcreteCategory.congr_hom ((CommAlgCat.wittIdealReduction p Λ I hcc).naturality
    (β.app A)) x

/-- **From almost coefficients to period coefficients, for an ideal.** Let `p` be regular in `Λ`,
let `K` be flat over `Λ`, and let `I` be a radical ideal of `B`, flat over `B`, such that some
`t ∈ W(I)` becomes a unit in `K`. Let `β : ψ ∘ φ → ψ'` be a map of functors to perfect flat
`B`-algebras. Suppose that `N` has flat base change and that, for every functor `G` from
`B`-algebras to `Λ`-modules and every `n`, the map `K ⊗_Λ Hⁿ(N', G ∘ ψ') → Hⁿ(N', K ⊗_Λ G ∘ ψ')` is
bijective. If the comparison along `α` is bijective for the coefficients
`b ↦ b ⊗ (B ⊗_{W(B)} Λ) ⊗ I`, it is bijective for the period coefficients `b ↦ K ⊗_Λ P_Λ(b)`. -/
theorem IsExtComparisonBijective.periodCoeff_of_ideal
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (hI : I.IsRadical) [Module.Flat B I] (hΛ : IsSMulRegular Λ (p : Λ)) [Module.Flat Λ K]
    {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (hu : IsUnit (algebraMap Λ K (algebraMap (WittVector p B) Λ t)))
    [∀ A, PerfectRing (ψ.obj A) p] [∀ A, Module.Flat B (ψ.obj A)]
    [∀ A, PerfectRing (ψ'.obj A) p] [∀ A, Module.Flat B (ψ'.obj A)]
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N} (hN : HasFlatBaseChange.{t} N)
    (hN' : ∀ (G : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ) (n : ℕ),
      Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ G) n))
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.tensorModule B
          (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I)))).inv ≫
        whiskerRight β (CommAlgCat.tensorModule B
          (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I))))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.periodCoeff p B Λ K)).inv ≫
        whiskerRight β (CommAlgCat.periodCoeff p B Λ K))) α := by
  let Q := ModuleCat.adicCompletion.{w, w} (Ideal.span {(p : Λ)})
  have hten := IsExtComparisonBijective.tensorLeft_of_comp_eq_smul_id (K := K) hu
    Q (CommAlgCat.wittIdealMul p Λ I)
    (CommAlgCat.wittIdealSection p Λ ht) (CommAlgCat.wittIdealMul_comp_section p Λ ht)
    (CommAlgCat.section_comp_wittIdealMul p Λ ht) (h.adicCompletion_wittIdealCoeff hcc hI hΛ)
    (hN.bijective Λ K _) (hN' _)
  have hext : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ ((CommAlgCat.wittCoeff p Λ ⋙ Q) ⋙
          ModuleCat.extendScalars (algebraMap Λ K))).inv ≫
        whiskerRight β ((CommAlgCat.wittCoeff p Λ ⋙ Q) ⋙
          ModuleCat.extendScalars (algebraMap Λ K)))) α := by
    rw [← whiskerModuleCoeff_associator_inv_comp_whiskerRight,
      isExtComparisonBijective_extendScalars_iff_tensorLeft,
      whiskerModuleCoeff_associator_inv_comp_whiskerRight]
    -- `(F ⋙ Q) ⋙ G` and `F ⋙ (Q ⋙ G)` are equal by definition.
    exact hten
  rw [moduleCoeffMap_associator_inv_comp_whiskerRight] at hext ⊢
  -- The functors in `hext` and in the goal agree with those of the isomorphism up to the bracketing
  -- of composites, by definition.
  exact (isExtComparisonBijective_whiskerRight_iff_of_iso
    (isoWhiskerRight (isoWhiskerRight (CommAlgCat.periodAlgModuleIso p B Λ)
      (ModuleCat.extendScalars (algebraMap Λ K)))
      (forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})) β α).mp hext

/-- **From almost coefficients to period coefficients.** Let `B` be a valuation ring with maximal
ideal `𝔪`, and `(Λ, K)` a period ring pair with `K` flat over `Λ`. Let `β : ψ ∘ φ → ψ'` be a map of
functors to perfect flat `B`-algebras. Suppose that `N` has flat base change and that, for every
functor `G` from `B`-algebras to `Λ`-modules and every `n`, the map
`K ⊗_Λ Hⁿ(N', G ∘ ψ') → Hⁿ(N', K ⊗_Λ G ∘ ψ')` is bijective. If the comparison along `α` is bijective
for the coefficients `b ↦ b ⊗ (B ⊗_{W(B)} Λ) ⊗ 𝔪`, it is bijective for the period coefficients
`b ↦ K ⊗_Λ P_Λ(b)`. -/
theorem IsExtComparisonBijective.periodCoeff [IsDomain B] [ValuationRing B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff) {ε : B}
    (hK : Perfectoid.IsPeriodRingPair ε Λ K) [Module.Flat Λ K]
    [∀ A, PerfectRing (ψ.obj A) p] [∀ A, Module.Flat B (ψ.obj A)]
    [∀ A, PerfectRing (ψ'.obj A) p] [∀ A, Module.Flat B (ψ'.obj A)]
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N} (hN : HasFlatBaseChange.{t} N)
    (hN' : ∀ (G : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ) (n : ℕ),
      Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ G) n))
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.tensorModule B (ModuleCat.of B
          ((B ⊗[WittVector p B] Λ) ⊗[B] IsLocalRing.maximalIdeal B)))).inv ≫
        whiskerRight β (CommAlgCat.tensorModule B (ModuleCat.of B
          ((B ⊗[WittVector p B] Λ) ⊗[B] IsLocalRing.maximalIdeal B))))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.periodCoeff p B Λ K)).inv ≫
        whiskerRight β (CommAlgCat.periodCoeff p B Λ K))) α := by
  have : Module.Flat B (IsLocalRing.maximalIdeal B) := Module.Flat.of_isBezout
  obtain ⟨t, ht, hu⟩ := hK.exists_mem_ideal_maximalIdeal_isUnit
  exact .periodCoeff_of_ideal hcc (IsLocalRing.maximalIdeal.isMaximal B).isPrime.isRadical
    hK.isRegular_natCast.left.isSMulRegular ht hu hN hN' h

/-- `IsExtComparisonBijective.periodCoeff` for functors to perfect `B`-algebras without
`ϖ`-torsion, where `B` is separated for the `ϖ`-adic topology: such algebras are flat over the
valuation ring `B`. The hypotheses on `N` and `N'` are the same. -/
theorem IsExtComparisonBijective.periodCoeff_of_isSMulRegular [IsDomain B] [ValuationRing B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    {ε ϖ : B} [IsHausdorff (Ideal.span {ϖ}) B]
    (hK : Perfectoid.IsPeriodRingPair ε Λ K) [Module.Flat Λ K]
    [∀ A, PerfectRing (ψ.obj A) p] (hψ : ∀ A, IsSMulRegular (ψ.obj A) ϖ)
    [∀ A, PerfectRing (ψ'.obj A) p] (hψ' : ∀ A, IsSMulRegular (ψ'.obj A) ϖ)
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N} (hN : HasFlatBaseChange.{t} N)
    (hN' : ∀ (G : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ) (n : ℕ),
      Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ G) n))
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.tensorModule B (ModuleCat.of B
          ((B ⊗[WittVector p B] Λ) ⊗[B] IsLocalRing.maximalIdeal B)))).inv ≫
        whiskerRight β (CommAlgCat.tensorModule B (ModuleCat.of B
          ((B ⊗[WittVector p B] Λ) ⊗[B] IsLocalRing.maximalIdeal B))))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.periodCoeff p B Λ K)).inv ≫
        whiskerRight β (CommAlgCat.periodCoeff p B Λ K))) α := by
  have hflat {b : CommAlgCat.{w} B} (hb : IsSMulRegular b ϖ) : Module.Flat B b :=
    have : Module.IsTorsionFree B b := ⟨fun _ ha ↦ hb.of_isHausdorff ha.ne_zero⟩
    Module.Flat.of_isBezout
  have (A : C) := hflat (hψ A)
  have (A : C') := hflat (hψ' A)
  exact .periodCoeff hcc hK hN hN' h

end CategoryTheory.Functor
