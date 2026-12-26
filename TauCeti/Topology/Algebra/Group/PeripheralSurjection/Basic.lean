/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Basic
public import TauCeti.GroupTheory.GroupAction.PeripheralSurjection.Basic

/-!
# Continuous surjections nontrivial on a peripheral set

The simultaneous action on peripheral surjections preserves continuity. For a centre-free
target, passing to a quotient of the source identifies the continuous surjections precisely
when the quotient kernel acts trivially on them. This applies to profinite groups and finite
discrete targets. The kernel condition only involves continuous surjections.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §7.3, proof of Lemma 7.4.
-/

public section

namespace TauCeti.PeripheralSurjection

open ConjAct MulOpposite

variable {Γ Δ G : Type*} [Group Γ] [Group Δ] [Group G] [TopologicalSpace Γ]
  [TopologicalSpace Δ] [TopologicalSpace G] {c : Set Γ}

/-- Changing the marking preserves continuity since the target transformation is a fixed
conjugation. -/
theorem continuous_op_smul_iff [ContinuousConstSMul (ConjAct G) G] (g : Gᵐᵒᵖ)
    (φ : PeripheralSurjection c G) : Continuous (g • φ).hom ↔ Continuous φ.hom :=
  continuous_const_smul_iff (f := φ.hom) (toConjAct (unop g)⁻¹)

/-- The source and marking actions together preserve continuous surjections. -/
theorem continuous_prod_smul_iff [ContinuousConstSMul (ConjAct G) G] (a : Γ × Gᵐᵒᵖ)
    (φ : PeripheralSurjection c G) : Continuous (a • φ).hom ↔ Continuous φ.hom := by
  rw [prod_smul, toConjAct_smul, continuous_op_smul_iff, continuous_op_smul_iff]

/-- Pullback along a quotient map gives a bijection on continuous peripheral surjections to
a centre-free target exactly when the quotient kernel acts trivially on this set. -/
theorem bijOn_pullback_continuous_iff (p : Γ →* Δ) (hp : Topology.IsQuotientMap p)
    (hG : Subgroup.center G = ⊥) :
    Set.BijOn (pullback p hp.surjective)
      {ψ : PeripheralSurjection (p '' c) G | Continuous ψ.hom}
      {φ : PeripheralSurjection c G | Continuous φ.hom} ↔
      ∀ γ ∈ p.ker, ∀ φ : PeripheralSurjection c G, Continuous φ.hom → toConjAct γ • φ = φ := by
  have he (ψ : PeripheralSurjection (p '' c) G) :
      Continuous (pullback p hp.surjective ψ).hom ↔ Continuous ψ.hom := by
    rw [hom_pullback]
    exact hp.continuous_iff.symm
  simp only [toConjAct_smul_eq_self_iff hG]
  constructor
  · intro hb γ hγ φ hφ
    obtain ⟨ψ, -, hψ⟩ := hb.surjOn hφ
    exact (mem_range_pullback_iff p hp.surjective φ).mp ⟨ψ, hψ⟩ hγ
  · intro h
    refine Set.BijOn.mk (fun ψ hψ ↦ (he ψ).mpr hψ)
      (pullback_injective p hp.surjective).injOn ?_
    intro φ hφ
    obtain ⟨ψ, rfl⟩ := (mem_range_pullback_iff p hp.surjective φ).mpr
      (fun γ hγ ↦ h γ hγ φ hφ)
    exact ⟨ψ, (he ψ).mp hφ, rfl⟩

section Marking

variable [ContinuousConstSMul (ConjAct G) G]

/-- Continuous peripheral surjections with their action by changes of marking. -/
def continuousSubMulAction (c : Set Γ) (G : Type*) [Group G] [TopologicalSpace G]
    [ContinuousConstSMul (ConjAct G) G] : SubMulAction Gᵐᵒᵖ (PeripheralSurjection c G) where
  carrier := {φ | Continuous φ.hom}
  smul_mem' g {φ} hφ := (continuous_op_smul_iff g φ).mpr hφ

@[simp]
theorem mem_continuousSubMulAction {φ : PeripheralSurjection c G} :
    φ ∈ continuousSubMulAction c G ↔ Continuous φ.hom := Iff.rfl

variable (p : Γ →* Δ) (hp : Topology.IsQuotientMap p) (hG : Subgroup.center G = ⊥)
  (hk : ∀ γ ∈ p.ker, ∀ φ : PeripheralSurjection c G, Continuous φ.hom → toConjAct γ • φ = φ)

/-- Pullback identifies the continuous markings of the quotient and of the source
when the kernel acts trivially on the latter. -/
noncomputable def continuousPullbackEquiv :
    continuousSubMulAction (p '' c) G ≃ continuousSubMulAction c G :=
  Set.BijOn.equiv _ ((bijOn_pullback_continuous_iff p hp hG).mpr hk)

@[simp]
theorem coe_continuousPullbackEquiv (ψ : continuousSubMulAction (p '' c) G) :
    (continuousPullbackEquiv p hp hG hk ψ : PeripheralSurjection c G) =
      pullback p hp.surjective ψ := (rfl)

/-- Descent followed by pullback recovers the original continuous surjection. -/
@[simp]
theorem pullback_continuousPullbackEquiv_symm (φ : continuousSubMulAction c G) :
    pullback p hp.surjective ((continuousPullbackEquiv p hp hG hk).symm φ) =
      (φ : PeripheralSurjection c G) := by
  rw [← coe_continuousPullbackEquiv p hp hG hk, Equiv.apply_symm_apply]

@[simp]
theorem continuousPullbackEquiv_op_smul (g : Gᵐᵒᵖ) (ψ : continuousSubMulAction (p '' c) G) :
    continuousPullbackEquiv p hp hG hk (g • ψ) = g • continuousPullbackEquiv p hp hG hk ψ := by
  apply Subtype.ext
  simp only [coe_continuousPullbackEquiv, SubMulAction.val_smul, map_smul]

end Marking

end TauCeti.PeripheralSurjection
