/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Split
public import TauCeti.RingTheory.KoszulComplex.CyclotomicWeights

/-!
# The split toric weight calculation

Take the direct sum of a Koszul complex with trivial operators (the integral
weights) and the completed sum of the nonintegral cyclotomic weights. The
cohomology of its décalage is the module of alternating cochains on the integral
part, with the comparison induced by projection. This computes the split algebraic
model and does not assume a comparison with continuous group cochains.
-/

public section

open CategoryTheory Limits HomologicalComplex CochainComplex

universe v u

namespace TauCeti

variable (R : Type u) [CommRing R] (ι A : Type v) [LinearOrder ι]
  [AddCommGroup A] [Module R A]

/-- The Koszul complex of the trivial action on the integral summand. -/
noncomputable abbrev trivialKoszulComplex :=
  koszulCochainComplex (0 : ι → Module.End R A) (by intro i j _; exact Commute.refl _)

lemma trivialKoszulComplex_d (i j : ℤ) : (trivialKoszulComplex R ι A).d i j = 0 := by
  by_cases h : i + 1 = j
  · refine ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
    rw [koszulCochainComplex_d_apply _ _ h]
    funext J
    simp
    rfl
  · exact HomologicalComplex.shape _ _ _ h

variable {R ι A} {ζ : Rˣ} {J M : Type v} [AddCommGroup M] [Module R M]
  (u : J → ι → Rˣ) (m : J → ι → ℤ)

/-- The nonintegral part, completed at the common annihilator. -/
noncomputable abbrev completedCyclotomicWeights (ζ : Rˣ) (M : Type v)
    [AddCommGroup M] [Module R M] :=
  completedCoproduct (Ideal.span {(ζ : R) - 1}) (fun j ↦ scalarWeightComplex
    (fun j i ↦ (↑(u j i ^ m j i) : R) - 1) j M)

variable (hA : IsSMulRegular A ((ζ : R) - 1)) (hM : IsSMulRegular M ((ζ : R) - 1))

include hA hM in
lemma isSMulRegular_splitWeights_X (n : ℤ) :
    IsSMulRegular ((trivialKoszulComplex R ι A ⊞ completedCyclotomicWeights u m ζ M).X n)
      ((ζ : R) - 1) :=
  isSMulRegular_X_of_split (isSMulRegular_koszulCochainComplex_X _ _ hA)
    (isSMulRegular_completedCoproduct_X (fun _ ↦ isSMulRegular_koszulCochainComplex_X _ _ hM))
    biprod.inl biprod.fst biprod.inr biprod.snd biprod.total n

variable {u m} {p : ℕ} {d : J → ι → ℕ}

/-- Projection to the integral summand identifies the cohomology after décalage
with the Koszul cochains on that summand. -/
noncomputable def homologyPrincipalDecalageSplitWeightsIso
    (hp : p.Prime) (hζ : ζ ^ p = 1) (hu : ∀ j i, u j i ^ (p ^ d j i) = ζ)
    (hm : ∀ j, ∃ i, ¬ (p : ℤ) ^ (d j i + 1) ∣ m j i) (n : ℤ) :
    ((trivialKoszulComplex R ι A ⊞ completedCyclotomicWeights u m ζ M).principalDecalage
      ((ζ : R) - 1) (isSMulRegular_splitWeights_X u m hA hM)).homology n ≅
      ModuleCat.of R (koszulCochainsInt R ι A n) := by
  let C := trivialKoszulComplex R ι A
  let hC := isSMulRegular_koszulCochainComplex_X (0 : ι → Module.End R A)
    (by intro i j _; exact Commute.refl _) hA
  let e : C.principalDecalage ((ζ : R) - 1) hC ≅ C :=
    principalDecalageIsoOfCompEqSMul hC (fun _ ↦ Iso.refl _)
      (by intro i j; simp [C, trivialKoszulComplex_d])
  exact (homologyPrincipalDecalageSplitIso hC _ biprod.inl biprod.fst biprod.inr biprod.snd
      biprod.total biprod.inl_fst n
      (exactAt_principalDecalage_completedCyclotomicWeights hp hζ hu hm hM n)).symm ≪≫
    homologyMapIso e n ≪≫ (C.isoHomologyπ _ n rfl (trivialKoszulComplex_d _ _ _ _ _)).symm ≪≫
    C.iCyclesIso n _ rfl (trivialKoszulComplex_d _ _ _ _ _)

end TauCeti
