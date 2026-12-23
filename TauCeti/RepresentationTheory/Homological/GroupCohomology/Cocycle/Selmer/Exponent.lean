/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Passing to the exponent of a Selmer module

For `ρ : G → Mₙ(O)` over a discrete valuation ring `O` with uniformizer `ϖ`, the Selmer module
with coefficients `(O / ϖ ^ k)ⁿ` is killed by some `ϖ ^ i` with `i ≤ k`. Taking `i` least, the
module with coefficients `(O / ϖ ^ i)ⁿ` is no shorter, and for `i ≠ 0` it has a member with a
value with a unit coordinate. This lets a length bound be proved only for modules with such a
member.

## Main results

* `TauCeti.isUnit_of_pow_smul_ne_zero`: an element of `O / ϖ ^ (m + 1)` that `ϖ ^ m` does not
  kill is a unit.
* `TauCeti.exists_length_cocycleSelmerModule_pow_le`: passage to the exponent.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/Descent.lean`:
`New.Selmer.isUnit_of_pow_smul_ne_zero` and `New.Selmer.exists_length_selmerModule_pow_le`.
There the Selmer module is that of a Galois representation of a number field; here it is
`TauCeti.cocycleSelmerModule` for any map `ρ : G → Mₙ(O)` on a topological space `G` with a
multiplication.
-/

@[expose] public section

open Module Submodule Matrix.Module

namespace TauCeti

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

/-- Let `ϖ` be a uniformizer of `O` and `i = m + 1`. An element of `O / ϖ ^ i` that `ϖ ^ m` does
not kill is a unit. -/
theorem isUnit_of_pow_smul_ne_zero (hϖ : Irreducible ϖ) {i m : ℕ} (hi : i = m + 1)
    {y : O ⧸ Ideal.span {ϖ ^ i}} (hy : ϖ ^ m • y ≠ 0) : IsUnit y := by
  subst hi
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  by_contra h_nonunit
  have h_mem : s ∈ IsLocalRing.maximalIdeal O := fun h ↦ h_nonunit (h.map _)
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h_mem
  have h_dvd : ϖ ^ (m + 1) ∣ ϖ ^ m * s := by
    simpa [pow_succ] using mul_dvd_mul_left (ϖ ^ m) h_mem
  exact hy ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h_dvd)

variable {G : Type*} [Mul G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Passage to the exponent.** Let `ϖ` be a uniformizer of `O` and `ρ : G → Mₙ(O)`. For some
`i ≤ k`, the Selmer module with coefficients `(O / ϖ ^ k)ⁿ` is no longer than the one with
coefficients `(O / ϖ ^ i)ⁿ`, and if `i ≠ 0` the latter has a member with a value with a unit
coordinate. -/
theorem exists_length_cocycleSelmerModule_pow_le (ρ : G → Matrix n n O) (X : Set G)
    (L : Set (G →₀ Matrix n n O)) (hϖ : Irreducible ϖ) (k : ℕ) :
    ∃ i ≤ k,
      length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {ϖ ^ k}) ρ X L) ≤
        length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {ϖ ^ i}) ρ X L) ∧
      (i ≠ 0 → ∃ z ∈ cocycleSelmerModule O (n → O ⧸ Ideal.span {ϖ ^ i}) ρ X L,
        ∃ (g : G) (j : n), IsUnit (z g j)) := by
  classical
  let K := FractionRing O
  let D := cocycleSelmerModule O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) ρ X L
  -- Both modules are torsion submodules of `D`; let `ϖ ^ i` be the exponent of `D[ϖ ^ k]`.
  obtain ⟨i, hik, hi, h_min⟩ : ∃ i ≤ k, (∀ y ∈ torsionBy O D (ϖ ^ k), ϖ ^ i • y = 0) ∧
      ∀ m < i, ¬∀ y ∈ torsionBy O D (ϖ ^ k), ϖ ^ m • y = 0 := by
    have hk : ∀ y ∈ torsionBy O D (ϖ ^ k), ϖ ^ k • y = 0 := fun y hy ↦ (mem_torsionBy_iff _ _).1 hy
    have h_ex : ∃ i : ℕ, ∀ y ∈ torsionBy O D (ϖ ^ k), ϖ ^ i • y = 0 := ⟨k, hk⟩
    exact ⟨Nat.find h_ex, Nat.find_min' h_ex hk, Nat.find_spec h_ex, fun _ ↦ Nat.find_min h_ex⟩
  have h_eq : torsionBy O D (ϖ ^ k) = torsionBy O D (ϖ ^ i) :=
    le_antisymm (fun y hy ↦ (mem_torsionBy_iff _ _).2 (hi y hy))
      (torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow ϖ hik))
  have hϖi : ϖ ^ i ≠ 0 := pow_ne_zero i hϖ.ne_zero
  refine ⟨i, hik, ?_, fun hi₀ ↦ ?_⟩
  · rw [length_cocycleSelmerModule_quotient_eq_length_torsionBy ρ X L K (pow_ne_zero k hϖ.ne_zero),
      length_cocycleSelmerModule_quotient_eq_length_torsionBy ρ X L K hϖi, h_eq]
  -- A member of `D[ϖ ^ i]` that `ϖ ^ (i - 1)` does not kill comes from coefficients `(O / ϖ ^ i)ⁿ`.
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hi₀
  obtain ⟨y, hy, hy_ne⟩ : ∃ y ∈ torsionBy O D (ϖ ^ k), ϖ ^ m • y ≠ 0 := by
    push Not at h_min
    exact h_min m (by omega)
  have h_range := range_cocycleSelmerModuleMap_mapMatrixModule ρ X L
    (divQuotient_injective (K := K) hϖi) (range_divQuotient hϖi)
  obtain ⟨z, rfl⟩ : y ∈ LinearMap.range _ := h_range ▸ h_eq ▸ hy
  have hz : ϖ ^ m • z ≠ 0 := fun h ↦ hy_ne (by rw [← map_smul, h, map_zero])
  obtain ⟨g, j, h_val⟩ :
      ∃ (g : G) (j : n), ϖ ^ m • (z : G → n → O ⧸ Ideal.span {ϖ ^ i}) g j ≠ 0 := by
    by_contra! h_zero
    exact hz (Subtype.ext (funext₂ h_zero))
  exact ⟨z, z.property, g, j, isUnit_of_pow_smul_ne_zero hϖ hm h_val⟩

end TauCeti
