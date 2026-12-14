/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Basic
public import TauCeti.GroupTheory.GroupAction.PeripheralSurjection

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
theorem continuous_op_smul_iff [SeparatelyContinuousMul G] (g : Gᵐᵒᵖ)
    (φ : PeripheralSurjection c G) : Continuous (g • φ).hom ↔ Continuous φ.hom := by
  have h (a : Gᵐᵒᵖ) (ψ : PeripheralSurjection c G) (hψ : Continuous ψ.hom) :
      Continuous (a • ψ).hom := by
    rw [hom_op_smul, MonoidHom.conjAct_smul_def]
    exact (IsTopologicalGroup.continuous_conj (unop a)⁻¹).comp hψ
  exact ⟨fun hφ ↦ by simpa using h g⁻¹ (g • φ) hφ, h g φ⟩

/-- The source and marking actions together preserve continuous surjections. -/
theorem continuous_prod_smul_iff [SeparatelyContinuousMul G] (a : Γ × Gᵐᵒᵖ)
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

end TauCeti.PeripheralSurjection
