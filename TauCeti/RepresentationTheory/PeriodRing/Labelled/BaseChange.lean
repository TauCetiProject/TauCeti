/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Labelled.Basic

/-!
# Extending scalars in a labelled period space

Take the eigenspace before projecting to the label. Extending the coefficients
along a compatible label always preserves the old periods, by the map
`v ↦ 1 ⊗ v`. For a projective extension, split the coefficient module off a free
module. Each coordinate gives an old period, and every projected tensor is a
finite sum of these periods scaled by the extended label. Thus the labelled
spans agree even when the group moves the label.

With HT(χ_cyc) = +1, weight m uses eigenvalue χ_cyc^m before projection,
or equivalently invariants after twisting by −m. The filtration index is −m.
-/

public section

noncomputable section

open TensorProduct TensorProduct.AlgebraTensorModule

namespace Representation

variable {F R S V : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
  [CommSemiring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommMonoid V] [Module R V] [Module F V] [IsScalarTower F R V]
  (C : Type*) [CommSemiring C] [Algebra F C] [Algebra R C] [Algebra S C]
  [IsScalarTower F R C] [IsScalarTower F S C] [IsScalarTower R S C]

open Filter in
/-- The labelled projection of any tensor is a finite linear combination of its
coordinate projections. A sum over any sufficiently large finite set works. -/
private theorem eventually_sum_cancelBaseChange
    (s : S →ₗ[R] S →₀ R) (hs : Function.LeftInverse (Finsupp.linearCombination R id) s)
    (P : S → C ⊗[F] (S ⊗[R] V) →ₗ[C] C ⊗[F] V)
    (hP : ∀ i c a v, P i (c ⊗ₜ[F] (a ⊗ₜ[R] v)) = c ⊗ₜ[F] (s a i • v))
    (x : C ⊗[F] (S ⊗[R] V)) :
    ∀ᶠ t : Finset S in atTop,
      cancelBaseChange R S C C V (mapOfCompatibleSMul S F C C (S ⊗[R] V) x) =
        ∑ i ∈ t, i • mapOfCompatibleSMul R F C C V (P i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with t ht hu
    simp only [map_add, smul_add, Finset.sum_add_distrib, ht, hu]
  | tmul c w =>
    induction w using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      filter_upwards [hx, hy] with t ht hu
      simp only [tmul_add, map_add, smul_add, Finset.sum_add_distrib, ht, hu]
    | tmul a v =>
      filter_upwards [eventually_ge_atTop (s a).support] with t ht
      have ha : ∑ i ∈ t, s a i • i = a := by
        simpa only [Finsupp.linearCombination_apply, id_eq,
          Finsupp.sum_of_support_subset (s a) ht (fun i r ↦ r • i) (by simp)] using hs a
      simp only [hP, mapOfCompatibleSMul_tmul, cancelBaseChange_tmul, tmul_smul,
        smul_comm _ (_ : R), ← smul_assoc, smul_tmul', ← sum_tmul, ← Finset.sum_smul, ha]

variable {Γ : Type*} [Monoid Γ] [MulSemiringAction Γ C] [SMulCommClass Γ F C]
  (χ : Γ →* F) (ρ : Representation R Γ V)

variable (S) in
/-- Along a compatible label, extending coefficients preserves the original periods.
This inclusion needs no projectivity assumption. -/
theorem labeledPeriodSpace_le_map_baseChange :
    ρ.labeledPeriodSpace C χ ≤
      ((ρ.baseChange S).labeledPeriodSpace C χ).map (cancelBaseChange R S C C V).toLinearMap := by
  let j : (ρ.restrictScalars F).IntertwiningMap ((ρ.baseChange S).restrictScalars F) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      ((TensorProduct.mk R S V 1).restrictScalars F) fun g v ↦ by simp
  rw [labeledPeriodSpace_le_iff]
  intro x hx
  have h (g : Γ) :
      ((ρ.baseChange S).restrictScalars F).periodAction C g (j.toLinearMap.baseChange C x) =
        χ g • j.toLinearMap.baseChange C x := by
    rw [periodAction_baseChange j, hx, LinearMap.map_smul_of_tower]
  refine ⟨_, (ρ.baseChange S).mapOfCompatibleSMul_mem_labeledPeriodSpace C χ h, ?_⟩
  clear h hx
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp [j]
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

variable (S) [Module.Projective R S] in
/-- A projective extension of coefficients preserves the labelled space.
No invariance of the two coefficient rings under the group action is needed. -/
theorem map_labeledPeriodSpace_baseChange :
    ((ρ.baseChange S).labeledPeriodSpace C χ).map (cancelBaseChange R S C C V).toLinearMap =
      ρ.labeledPeriodSpace C χ := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := S)
  -- A coordinate functional on the coefficients intertwines the restricted actions.
  let j (i : S) : ((ρ.baseChange S).restrictScalars F).IntertwiningMap
      (ρ.restrictScalars F) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (((_root_.TensorProduct.lid R V).toLinearMap.comp
        (((FunLike.evalLinearMap R (S →₀ R) i).comp s).rTensor V)).restrictScalars F) fun g w ↦ by
          induction w using TensorProduct.inductionOn with
          | tmul a v => simp
          | add _ _ hx hy => simp only [map_add, hx, hy]
  refine le_antisymm ?_ (labeledPeriodSpace_le_map_baseChange S C χ ρ)
  rw [Submodule.map_le_iff_le_comap, labeledPeriodSpace_le_iff]
  intro x hx
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
  obtain ⟨t, ht⟩ := (eventually_sum_cancelBaseChange C s hs
    (fun i ↦ (j i).toLinearMap.baseChange C) (fun _ _ _ _ ↦ by simp [j]) x).exists
  rw [ht]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_of_tower_mem _ _ ?_
  apply ρ.mapOfCompatibleSMul_mem_labeledPeriodSpace C χ
  intro g
  rw [periodAction_baseChange (j i), hx, LinearMap.map_smul_of_tower]

end Representation
