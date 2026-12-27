/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Labelled

/-!
# Extending scalars in a labelled period space

Take the eigenspace before projecting to the label. Extending the coefficients
along a compatible label always preserves the old periods, by the map
`v ↦ 1 ⊗ v`. For a free extension, the group acts coordinatewise with
respect to a basis, even when it moves the label. Each coordinate contributes
a multiple of an old period, so the resulting spans agree.

With HT(χ_cyc) = +1, weight m uses eigenvalue χ_cyc^m before projection,
or equivalently invariants after twisting by −m. The filtration index is −m.
-/

public section

noncomputable section

open TensorProduct TensorProduct.AlgebraTensorModule

namespace Representation

variable {F R S V ι : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
  [CommSemiring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommMonoid V] [Module R V] [Module F V] [IsScalarTower F R V]
  (C : Type*) [CommSemiring C] [Algebra F C] [Algebra R C] [Algebra S C]
  [IsScalarTower F R C] [IsScalarTower F S C] [IsScalarTower R S C]

/-- On a single coordinate the labelled projection scales by the image of the
corresponding basis vector under the extended label. -/
theorem cancelBaseChange_periodBaseChangeEquiv_symm_single (b : Module.Basis ι R S)
    (i : ι) (x : C ⊗[F] V) :
    cancelBaseChange R S C C V (mapOfCompatibleSMul S F C C (S ⊗[R] V)
      ((periodBaseChangeEquiv C b).symm (Finsupp.single i x))) =
        b i • mapOfCompatibleSMul R F C C V x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => simp [smul_tmul']
  | add x y hx hy => rw [Finsupp.single_add, map_add, map_add, map_add, hx, hy, map_add, smul_add]

variable {Γ : Type*} [Monoid Γ] [MulSemiringAction Γ C] [SMulCommClass Γ F C]
  (χ : Γ →* F) (ρ : Representation R Γ V)

variable (S) in
/-- Along a compatible label, extending coefficients preserves the original periods.
This inclusion requires no basis for the extension. -/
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

variable (S) [Module.Free R S] in
/-- A free extension of coefficients does not change the labelled space.
No invariance of the two coefficient rings under the group action is needed. -/
theorem map_labeledPeriodSpace_baseChange :
    ((ρ.baseChange S).labeledPeriodSpace C χ).map (cancelBaseChange R S C C V).toLinearMap =
      ρ.labeledPeriodSpace C χ := by
  classical
  let b := Module.Free.chooseBasis R S
  let e := periodBaseChangeEquiv (F := F) (V := V) C b
  have he (g : Γ) (x : C ⊗[F] (S ⊗[R] V)) : e (χ g • x) = χ g • e x :=
    e.toLinearMap.map_smul_of_tower _ _
  refine le_antisymm ?_ (labeledPeriodSpace_le_map_baseChange S C χ ρ)
  rw [Submodule.map_le_iff_le_comap, labeledPeriodSpace_le_iff]
  intro x hx
  have h (i) (g : Γ) :
      (ρ.restrictScalars F).periodAction C g (e x i) = χ g • e x i := by
    rw [← periodBaseChangeEquiv_periodAction, hx, he, smul_apply]
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
  have hsum : x = ∑ i ∈ (e x).support, e.symm (Finsupp.single i (e x i)) := by
    rw [← map_sum, show ∑ i ∈ (e x).support, Finsupp.single i (e x i) = e x from
      (e x).sum_single, e.symm_apply_apply]
  rw [hsum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [cancelBaseChange_periodBaseChangeEquiv_symm_single]
  exact Submodule.smul_of_tower_mem _ _
    (ρ.mapOfCompatibleSMul_mem_labeledPeriodSpace C χ (h i))

end Representation
