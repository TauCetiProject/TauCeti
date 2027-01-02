/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Decalage

/-!
# Dividing commuting operators by a regular scalar

A commuting family that vanishes modulo a regular element has a unique
divided family. Equivariant linear maps intertwine the divided operators,
which in particular still commute. Thus the Koszul décalage calculation
requires only a pointwise divisibility condition.
-/

public noncomputable section

namespace TauCeti

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {a : R}
  (ha : IsSMulRegular M a) (D : Module.End R M) (hD : ∀ x, ∃ y, a • y = D x)

/-- The unique quotient of an endomorphism by a regular scalar. -/
def dividedEnd : Module.End R M :=
  (LinearEquiv.ofInjective (LinearMap.lsmul R M a) ha).symm.toLinearMap ∘ₗ
    D.codRestrict _ hD

@[simp]
theorem smul_dividedEnd_apply (x : M) : a • dividedEnd ha D hD x = D x :=
  LinearEquiv.ofInjective_symm_apply (f := LinearMap.lsmul R M a) (h := ha) _

@[simp]
theorem smul_dividedEnd : a • dividedEnd ha D hD = D := by
  ext x
  exact smul_dividedEnd_apply ha D hD x

theorem dividedEnd_unique (E : Module.End R M) (h : D = a • E) :
    dividedEnd ha D hD = E := by
  ext x
  apply ha
  exact (smul_dividedEnd_apply ha D hD x).trans (DFunLike.congr_fun h x)

theorem dividedEnd_intertwine (hb : IsSMulRegular N a) (E : Module.End R N)
    (hE : ∀ x, ∃ y, a • y = E x) (f : M →ₗ[R] N) (hf : f ∘ₗ D = E ∘ₗ f) :
    f ∘ₗ dividedEnd ha D hD = dividedEnd hb E hE ∘ₗ f := by
  ext x
  apply hb
  change a • f (dividedEnd ha D hD x) = a • dividedEnd hb E hE (f x)
  rw [← map_smul, smul_dividedEnd_apply, smul_dividedEnd_apply]
  exact DFunLike.congr_fun hf x

theorem dividedEnd_commute (E : Module.End R M) (hE : ∀ x, ∃ y, a • y = E x)
    (hc : Commute D E) : Commute (dividedEnd ha D hD) (dividedEnd ha E hE) :=
  dividedEnd_intertwine ha E hE ha E hE _ (dividedEnd_intertwine ha D hD ha D hD E hc.symm).symm

section Koszul

variable {ι : Type*} (T : ι → Module.End R M)
  (hT : Pairwise fun i j ↦ Commute (T i) (T j))
  (hd : ∀ i x, ∃ y, a • y = T i x)

include hT in
theorem pairwise_dividedEnd :
    Pairwise fun i j ↦ Commute (dividedEnd ha (T i) (hd i)) (dividedEnd ha (T j) (hd j)) :=
  fun i j hij ↦ dividedEnd_commute ha (T i) (hd i) (T j) (hd j) (hT hij)

variable [LinearOrder ι]

/-- The décalage of the Koszul complex is obtained by dividing its operators,
assuming only that their values are divisible by the regular scalar. -/
def koszulDividedEndIso :
    (koszulCochainComplex T hT).principalDecalage a
        (isSMulRegular_koszulCochainComplex_X T hT ha) ≅
      koszulCochainComplex (fun i ↦ dividedEnd ha (T i) (hd i))
        (pairwise_dividedEnd ha T hT hd) :=
  principalDecalageKoszulCochainComplexIso ha hT _
    (fun i ↦ (smul_dividedEnd ha (T i) (hd i)).symm) (pairwise_dividedEnd ha T hT hd)

theorem koszulDividedEndIso_hom_f_apply (n : ℤ)
    (x : (koszulCochainComplex T hT).decalageSubmodule a n) :
    Subtype.val (((koszulDividedEndIso ha T hT hd).hom.f n) x) = Subtype.val x.val :=
  principalDecalageKoszulCochainComplexIso_hom_f_apply ..

end Koszul

end TauCeti
