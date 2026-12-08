/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Tactic.Module

/-!
# Derived completeness for a principal ideal

`TauCeti.IsDerivedComplete I M` asks that the telescope map `(xₙ) ↦ (xₙ - f • xₙ₊₁)` be bijective
for every `f ∈ I`. For a principal ideal it is enough to ask this for the generator.

## Main results

* `TauCeti.bijective_telescope_mul`: if the telescope map of `f` is bijective on `M`, so is the
  telescope map of every multiple `r * f`.
* `TauCeti.isDerivedComplete_span_singleton_iff`: `M` is derived `(f)`-complete if and only if
  the telescope map of `f` is bijective on `M`.

## References

* `src/Lib/PadicComparison/Completion.lean` (`New.Variety.IsDerivedComplete.toTauCeti` and
  `New.Variety.IsDerivedComplete.ofTauCeti`) in
  <https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>,
  Apache 2.0, which descends from <https://github.com/lsernau/grh-lean>. The proofs here are
  adapted from these two lemmas.
* [Stacks Project, Lemma 15.93.1, Tag 091P](https://stacks.math.columbia.edu/tag/091P).
-/

public section

open Function

namespace TauCeti

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- If the telescope map `(xₙ) ↦ (xₙ - f • xₙ₊₁)` is bijective on `M`, then so is the telescope
map `(xₙ) ↦ (xₙ - (r * f) • xₙ₊₁)` for every `r`. -/
theorem bijective_telescope_mul {f : R} (h : Bijective (telescope M f)) (r : R) :
    Bijective (telescope M (r * f)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun k ↦ ?_, fun c ↦ ?_⟩
  · -- The sequence `j ↦ rʲ • xₖ₊ⱼ` is killed by the telescope map of `f`, so it vanishes.
    have hz : telescope M f (fun j ↦ r ^ j • x (k + j)) = 0 := funext fun j ↦ by
      have hj := congrFun hx (k + j)
      rw [telescope_apply, Pi.zero_apply] at hj ⊢
      rw [← add_assoc, ← smul_zero (r ^ j), ← hj, pow_succ]
      module
    simpa using congrFun ((map_eq_zero_iff _ h.1).1 hz) 0
  · -- Solve the telescope equation of `f` with right side `j ↦ rʲ • cₖ₊ⱼ` for each `k`; then
    -- the solutions satisfy `zₖ (j + 1) = r • zₖ₊₁ j`, and `k ↦ zₖ 0` is the required preimage.
    choose z hz using fun k ↦ h.2 fun j ↦ r ^ j • c (k + j)
    have hshift (k : ℕ) : (fun j ↦ z k (j + 1)) = r • z (k + 1) := h.1 <| funext fun j ↦ by
      have h1 := congrFun (hz k) (j + 1)
      have h2 := congrFun (hz (k + 1)) j
      simp only [telescope_apply, Pi.smul_apply] at h1 h2 ⊢
      rw [h1, smul_comm f r, ← smul_sub, h2, smul_smul, ← pow_succ',
        show k + 1 + j = k + (j + 1) by omega]
    refine ⟨fun k ↦ z k 0, funext fun k ↦ ?_⟩
    have h0 := congrFun (hz k) 0
    have h1 := congrFun (hshift k) 0
    rw [telescope_apply, pow_zero, one_smul, add_zero] at h0
    rw [Pi.smul_apply, zero_add] at h1
    rw [telescope_apply, mul_comm, mul_smul, ← h1, h0]

/-- A module `M` is derived `(f)`-complete if and only if the telescope map
`(xₙ) ↦ (xₙ - f • xₙ₊₁)` is bijective on `M`. -/
theorem isDerivedComplete_span_singleton_iff {f : R} :
    IsDerivedComplete (Ideal.span {f}) M ↔ Bijective (telescope M f) := by
  refine ⟨fun h ↦ h.bijective (Ideal.mem_span_singleton_self f),
    fun h ↦ isDerivedComplete_iff.2 fun g hg ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hg
  exact bijective_telescope_mul h r

end TauCeti
