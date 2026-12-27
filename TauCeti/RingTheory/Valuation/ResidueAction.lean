/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Maps acting on residues

Let `v` be a valuation on a field `L`, with valuation ring `O` and residue field `k`. A map
`τ : L → L` *acts on residues through* ring maps `ψ : k → Ω` and `σ : Ω → Ω` if it preserves `O`
and `ψ (res (τ x)) = σ (ψ (res x))` for `x ∈ O`. When `Ω` is nontrivial, such a map preserves the
maximal ideal of `O`, since `ψ` is injective. A ring endomorphism of `L` preserving the maximal
ideal keeps the elements outside `O` outside it, since it sends `x⁻¹` into the maximal ideal.

Frobenius elements, which act on residues as the `q`-power map, and automorphisms of an
extension compatible with an automorphism of a geometric point are the standard examples.

## Main results

* `Valuation.map_lt_one_of_residue`: a map acting on residues through ring maps to a nontrivial
  ring preserves the maximal ideal.
* `Valuation.one_lt_map_of_forall_lt_one`: a ring endomorphism preserving the maximal ideal keeps
  a pole a pole.
-/

public section

open IsLocalRing

namespace Valuation

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

/-- **A ring endomorphism preserving the maximal ideal keeps a pole a pole.** If `τ` sends every
`x` with `v x < 1` to an element with `v (τ x) < 1`, then `1 < v x` implies `1 < v (τ x)`, since
`τ` sends `x⁻¹` into the maximal ideal. -/
theorem one_lt_map_of_forall_lt_one {R : Type*} [FunLike R L L] [RingHomClass R L L] {τ : R}
    (hτ : ∀ x, v x < 1 → v (τ x) < 1) {x : L} (hx : 1 < v x) : 1 < v (τ x) := by
  have hx0 : x ≠ 0 := v.ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  rw [v.one_lt_val_iff ((map_ne_zero τ).mpr hx0), ← map_inv₀]
  exact hτ _ ((v.one_lt_val_iff hx0).mp hx)

/-- **A map acting on residues through ring maps preserves the maximal ideal.** Let `ψ` and `σ` be
ring maps from the residue field of `v` and from a nontrivial ring `Ω` to `Ω`. If a map `τ : L → L`
preserves the valuation ring of `v` and satisfies `ψ (res (τ x)) = σ (ψ (res x))` there, then
`v x < 1` implies `v (τ x) < 1`: the residue of `x` is `0`, so that of `τ x` is sent to `0` by the
injective map `ψ`. -/
theorem map_lt_one_of_residue {Ω Fψ Fσ : Type*} [Ring Ω] [Nontrivial Ω]
    [FunLike Fψ (ResidueField v.valuationSubring) Ω]
    [RingHomClass Fψ (ResidueField v.valuationSubring) Ω] [FunLike Fσ Ω Ω] [RingHomClass Fσ Ω Ω]
    (ψ : Fψ) {σ : Fσ} {τ : L → L}
    (hτ : ∀ x (hx : v x ≤ 1), ∃ hτx : v (τ x) ≤ 1,
      ψ (residue v.valuationSubring ⟨τ x, (v.mem_valuationSubring_iff _).mpr hτx⟩) =
        σ (ψ (residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)))
    {x : L} (hx : v x < 1) : v (τ x) < 1 := by
  obtain ⟨hτx, h⟩ := hτ x hx.le
  have h0 : residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).mpr hx.le⟩ = 0 :=
    (residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr hx)
  rw [h0, map_zero, map_zero,
    map_eq_zero_iff ψ (RingHom.injective (ψ : ResidueField v.valuationSubring →+* Ω)),
    residue_eq_zero_iff, mem_maximalIdeal_iff] at h
  exact h

end Valuation
