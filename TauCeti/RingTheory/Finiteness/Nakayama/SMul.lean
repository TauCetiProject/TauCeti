/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nakayama

/-!
# Non-units acting surjectively on finite torsion-free modules

Let `M` be a finitely generated torsion-free module over a domain `R`. If multiplication by a
non-unit `r` is surjective on `M`, then `M = 0` (`Module.subsingleton_of_surjective_smul`).
Indeed `M = (r) • M`, so by Nakayama's lemma some `s ≡ 1` modulo `r` kills `M`; and `s ≠ 0`, since
otherwise `r` divides `1`, so `s` acts injectively on the torsion-free module `M`.

The same lemma cancels a scalar multiple: for a finite module, `a • ⊤ ≤ N ⊔ (a * z) • ⊤` with `z` in
the Jacobson radical implies `a • ⊤ ≤ N` (`Submodule.smul_top_le_of_le_sup_mul_smul_top`).
Adapted from Tau Ceti PR #50400 by sqrt-of-2; it is used for the edge pairing in
lsernau/grh-lean, `grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`
(revision `72fead1`; Copyright 2026 Anthropic, PBC; Apache 2.0).
-/

public section

namespace Module

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [IsTorsionFree R M] {r : R}

/-- **A finitely generated torsion-free module over a domain on which a non-unit `r` acts
surjectively is zero.** -/
theorem subsingleton_of_surjective_smul (hr : ¬ IsUnit r)
    (h : Function.Surjective (r • · : M → M)) : Subsingleton M := by
  -- `M = (r) • M`, so Nakayama gives `s ≡ 1` modulo `r` killing `M`.
  obtain ⟨s, hs1, hs⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {r}) (⊤ : Submodule R M) Module.Finite.fg_top fun m _ ↦ by
      obtain ⟨n, rfl⟩ := h m
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) Submodule.mem_top
  -- `s ≠ 0`, since otherwise `-1` is a multiple of `r`.
  have hs0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hs1
    exact hr (IsUnit.of_mul_eq_one (b := -a) (by rw [mul_neg, mul_comm, ha, zero_sub, neg_neg]))
  -- So `s` acts injectively on `M`, and kills it.
  exact ⟨fun x y ↦ (IsRegular.of_ne_zero hs0).isSMulRegular <|
    (hs x Submodule.mem_top).trans (hs y Submodule.mem_top).symm⟩

end Module

open scoped Pointwise

namespace Submodule

/-- **Nakayama cancellation for scalar multiples.** For a finite module `M`, if `a • ⊤` lies in
`N` up to the smaller multiple `(a * z) • ⊤` with `z` in the Jacobson radical, then
`a • ⊤ ≤ N`. -/
theorem smul_top_le_of_le_sup_mul_smul_top {O M : Type*} [CommRing O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] {N : Submodule O M} {a z : O}
    (hz : z ∈ Ring.jacobson O) (h : a • (⊤ : Submodule O M) ≤ N ⊔ (a * z) • ⊤) :
    a • (⊤ : Submodule O M) ≤ N := by
  refine le_of_le_smul_of_le_jacobson (I := Ring.jacobson O)
    ((Module.Finite.fg_top : (⊤ : Submodule O M).FG).map _) le_rfl
    (h.trans (sup_le_sup_left (fun _ hw ↦ ?_) _))
  obtain ⟨w, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hw
  rw [mul_comm, mul_smul]
  exact smul_mem_smul hz (smul_mem_pointwise_smul _ _ _ trivial)

end Submodule
