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

`Submodule.isClosed_conjStabilizer` shows that the conjugation stabilizer of a closed
submodule is closed when multiplication is continuous.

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

open scoped Pointwise

/-- The stabilizer of a closed subspace under conjugation is closed. -/
theorem Submodule.isClosed_conjStabilizer {R E : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] [TopologicalSpace E] [ContinuousMul E] (D : Submodule R E)
    (hD : IsClosed (D : Set E)) : IsClosed (D.conjStabilizer : Set Eˣ) := by
  -- Transport the topology and continuous inversion through the conjugation type synonym.
  let : TopologicalSpace (ConjAct Eˣ) := inferInstanceAs (TopologicalSpace Eˣ)
  let : ContinuousInv (ConjAct Eˣ) := inferInstanceAs (ContinuousInv Eˣ)
  have ht : Continuous (ConjAct.toConjAct : Eˣ → ConjAct Eˣ) := continuous_id
  have ho : Continuous (ConjAct.ofConjAct : ConjAct Eˣ → Eˣ) := continuous_id
  have hc (y : E) (_ : y ∈ (D : Set E)) :
      Continuous fun g : ConjAct Eˣ ↦ g • y := by
    simpa only [Units.conjLinear_eq_smul, ConjAct.toConjAct_ofConjAct] using
      ho.conjLinear_apply R (continuous_const (y := y))
  have h := hD.stabilizer hc
  rw [← Submodule.stabilizer_coe] at h
  have he : (D.conjStabilizer : Set Eˣ) =
      ConjAct.toConjAct ⁻¹' (MulAction.stabilizer (ConjAct Eˣ) D : Set (ConjAct Eˣ)) := by
    ext g
    exact Submodule.mem_conjStabilizer_iff_toConjAct
  rw [he]
  exact h.preimage ht
