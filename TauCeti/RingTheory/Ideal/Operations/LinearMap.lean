/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Linear maps and ideal multiples of submodules over a smaller ring

Let `M` and `N` be modules over a ring `K` and over a ring `O` with compatible actions, for instance
vector spaces over the fraction field of `O`, and let `I` be an ideal of `O`. A `K`-linear map that
sends an `O`-submodule `L` of `M` into an `O`-submodule `L'` of `N` sends `I • L` into `I • L'`.
This file states this for submodules and for the `O`-spans of families.

## Main results

* `Submodule.map_mem_smul`: the statement for submodules.
* `Submodule.pow_apply_mem_iff_of_sub_mem`: the powers of a `K`-linear endomorphism that preserves
  an `O`-submodule respect congruences modulo it.
* `Submodule.map_mem_smul_span_range`: the statement for the `O`-spans of two families.
* `Submodule.map_mem_smul_span_range_of_eq_zero_or_mem_range`: the case of a map that sends each
  member of the first family to `0` or to a member of the second.
* `Submodule.map_mem_smul_span_range_or_exists_sub_mem`: such a map sends a vector that is
  congruent to `0` or to a member of the first family, modulo `I` times the span of that family, to
  one that is congruent to `0` or to a member of the second, modulo `I` times the span of that.
-/

public section

namespace Submodule

variable {O K M N ν ν' : Type*} [Semiring O] [Semiring K] [AddCommMonoid M] [AddCommMonoid N]
  [Module O M] [Module K M] [Module O N] [Module K N] [LinearMap.CompatibleSMul M N O K]

/-- A `K`-linear map that sends an `O`-submodule `L` into an `O`-submodule `L'` sends `I • L` into
`I • L'`, for every ideal `I` of `O`. -/
theorem map_mem_smul {L : Submodule O M} {L' : Submodule O N} {g : M →ₗ[K] N}
    (hg : ∀ x ∈ L, g x ∈ L') {I : Ideal O} {x : M} (hx : x ∈ I • L) : g x ∈ I • L' := by
  have hle : L ≤ L'.comap (g.restrictScalars O) := fun y hy => by simpa using hg y hy
  simpa using smul_comap_le_comap_smul (g.restrictScalars O) L' I (smul_mono_right I hle hx)

/-- Let a `K`-linear endomorphism `g` of `M` map an `O`-submodule `L` into itself. If `x ≡ y` modulo
`L`, then `gⁿ x ∈ L` exactly when `gⁿ y ∈ L`. -/
theorem pow_apply_mem_iff_of_sub_mem {O K M : Type*} [Ring O] [Semiring K] [AddCommGroup M]
    [Module O M] [Module K M] {L : Submodule O M} {g : Module.End K M} (hg : ∀ x ∈ L, g x ∈ L)
    {x y : M} (hxy : x - y ∈ L) (n : ℕ) : (g ^ n) x ∈ L ↔ (g ^ n) y ∈ L := by
  have hn : (g ^ n) x - (g ^ n) y ∈ L := by
    rw [← map_sub, FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate (s := (L : Set M)) hg n hxy
  exact ⟨fun hx => by simpa using sub_mem hx hn, fun hy => by simpa using add_mem hn hy⟩

/-- A `K`-linear map that sends the members of a family `v` into the `O`-span of a family `w` sends
`I` times the `O`-span of `v` into `I` times the `O`-span of `w`, for every ideal `I` of `O`. -/
theorem map_mem_smul_span_range {v : ν → M} {w : ν' → N} {g : M →ₗ[K] N}
    (hg : ∀ n, g (v n) ∈ span O (Set.range w)) {I : Ideal O} {x : M}
    (hx : x ∈ I • span O (Set.range v)) : g x ∈ I • span O (Set.range w) := by
  have hle : span O (Set.range v) ≤ (span O (Set.range w)).comap (g.restrictScalars O) :=
    span_le.mpr (Set.range_subset_iff.mpr fun n => by simpa using hg n)
  exact map_mem_smul (fun y hy => by simpa using hle hy) hx

/-- A `K`-linear map that sends each member of a family `v` to `0` or to a member of a family `w`
sends `I` times the `O`-span of `v` into `I` times the `O`-span of `w`, for every ideal `I` of `O`.
-/
theorem map_mem_smul_span_range_of_eq_zero_or_mem_range {v : ν → M} {w : ν' → N} {g : M →ₗ[K] N}
    (hg : ∀ n, g (v n) = 0 ∨ g (v n) ∈ Set.range w) {I : Ideal O} {x : M}
    (hx : x ∈ I • span O (Set.range v)) : g x ∈ I • span O (Set.range w) :=
  map_mem_smul_span_range (fun n => (hg n).elim (fun h0 => h0 ▸ zero_mem _) (subset_span ·)) hx

/-- Let a `K`-linear map `g` send each member of a family `v` to `0` or to a member of a family `w`.
If `x` is congruent to `0` or to a member of `v` modulo `I` times the `O`-span of `v`, then `g x` is
congruent to `0` or to some `w l` modulo `I` times the `O`-span of `w`, and in the second case `x`
is congruent to some `v n` with `g (v n) = w l`. -/
theorem map_mem_smul_span_range_or_exists_sub_mem {O K M N ν ν' : Type*} [Semiring O] [Semiring K]
    [AddCommGroup M] [AddCommGroup N] [Module O M] [Module K M] [Module O N] [Module K N]
    [LinearMap.CompatibleSMul M N O K] {v : ν → M} {w : ν' → N} {g : M →ₗ[K] N}
    (hg : ∀ n, g (v n) = 0 ∨ g (v n) ∈ Set.range w) {I : Ideal O} {x : M}
    (hx : x ∈ I • span O (Set.range v) ∨ ∃ n, x - v n ∈ I • span O (Set.range v)) :
    g x ∈ I • span O (Set.range w) ∨ ∃ n l, g (v n) = w l ∧
      x - v n ∈ I • span O (Set.range v) ∧ g x - w l ∈ I • span O (Set.range w) := by
  have hmap {y : M} (hy : y ∈ I • span O (Set.range v)) :=
    map_mem_smul_span_range_of_eq_zero_or_mem_range hg hy
  rcases hx with h0 | ⟨n, hn⟩
  · exact .inl (hmap h0)
  · rcases hg n with h0 | ⟨l, hl⟩
    · exact .inl (by simpa only [map_sub, h0, sub_zero] using hmap hn)
    · exact .inr ⟨n, l, hl.symm, hn, by simpa only [map_sub, ← hl] using hmap hn⟩

end Submodule
