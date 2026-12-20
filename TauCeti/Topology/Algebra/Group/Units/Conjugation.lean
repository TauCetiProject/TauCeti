/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Units.Conjugation
public import TauCeti.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Continuity and closed kernels of conjugation actions

For a closed subgroup of the units of a topological ring, the condition that
conjugation fixes each element of `V` modulo a closed submodule `W` is closed.

At a fixed element, conjugation and each power of conjugation minus the identity
depend continuously on the unit. This lets the proof in `Subgroup.Radical.Powers`
extend unipotence modulo the radical to the closure.
-/

public section

open Set

namespace Subgroup

variable {R A : Type*} [CommRing R] [Ring A] [Module R A] {H : Subgroup Aˣ}
  {V W : Submodule R A} {hW : ∀ g ∈ H, ∀ y ∈ W, g.val * y * ↑(g⁻¹) ∈ W}

/-- The kernel is closed if the ambient subgroup and the submodule `W` are closed. -/
theorem isClosed_conjugationKernel [TopologicalSpace A] [IsTopologicalRing A]
    (hH : IsClosed (H : Set Aˣ)) (hw : IsClosed (W : Set A)) :
    IsClosed (conjugationKernel H V W hW : Set Aˣ) := by
  have he : (conjugationKernel H V W hW : Set Aˣ) = (H : Set Aˣ) ∩
      ⋂ y ∈ V, (fun g : Aˣ ↦ g.val * y * ↑(g⁻¹) - y) ⁻¹' (W : Set A) := by
    ext g
    simp only [mem_inter_iff, mem_iInter, mem_preimage, SetLike.mem_coe,
      mem_conjugationKernel_iff]
  rw [he]
  exact hH.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    hw.preimage ((Units.continuous_conj_apply _).sub continuous_const))

end Subgroup

/-- Conjugation of a continuous function by a continuous family of units is continuous. -/
theorem Continuous.conjLinear_apply (R : Type*) {A X : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [TopologicalSpace A] [ContinuousMul A] [TopologicalSpace X]
    {f : X → Aˣ} {g : X → A} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Units.conjLinear R (f x) (g x)) := by
  simp only [Units.conjLinear_apply, Units.inv_eq_val_inv]
  exact ((Units.continuous_val.comp hf).mul hg).mul (Units.continuous_coe_inv.comp hf)

/-- For fixed `x`, each power of the difference between conjugation and the identity
acts continuously as the unit varies. -/
theorem TauCeti.continuous_pow_conjLinear_sub_one (R : Type*) {A : Type*}
    [CommSemiring R] [Ring A] [Algebra R A] [TopologicalSpace A] [IsTopologicalRing A]
    (x : A) (n : ℕ) :
    Continuous (fun g : Aˣ ↦ ((Units.conjLinear R g - 1) ^ n) x) := by
  induction n with
  | zero => simpa using (continuous_const (y := x) : Continuous (fun _ : Aˣ ↦ x))
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    exact (Continuous.conjLinear_apply R continuous_id ih).sub ih

/-- The stabilizer of a closed subspace under conjugation is closed. -/
theorem Submodule.isClosed_spaceStabilizer {R E : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] [TopologicalSpace E] [ContinuousMul E] (D : Submodule R E)
    (hD : IsClosed (D : Set E)) : IsClosed (D.spaceStabilizer : Set Eˣ) := by
  let : TopologicalSpace (ConjAct Eˣ) := inferInstanceAs (TopologicalSpace Eˣ)
  let : ContinuousInv (ConjAct Eˣ) := inferInstanceAs (ContinuousInv Eˣ)
  have hc (y : E) (_ : y ∈ (D : Set E)) :
      Continuous fun g : ConjAct Eˣ ↦ g • y := by
    have h := (continuous_id (X := Eˣ)).conjLinear_apply R (continuous_const (y := y))
    simp only [Units.conjLinear_apply] at h
    exact h
  have h := hD.stabilizer hc
  rw [← Submodule.stabilizer_coe] at h
  erw [Submodule.spaceStabilizer_eq_comap, Subgroup.coe_comap]
  exact h.preimage (show Continuous (ConjAct.toConjAct : Eˣ → ConjAct Eˣ) from continuous_id)
