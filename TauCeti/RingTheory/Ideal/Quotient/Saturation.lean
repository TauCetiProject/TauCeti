/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Colon

/-!
# Saturation by a family with finitely generated image

For an ideal `I` of a commutative ring and a family `x`, suppose the classes of `x` span
a finitely generated ideal in the quotient. Then `r` belongs to the saturation of `I` by
the span of `x` exactly when each `x i` has a power taking `r` into `I`.
-/

public section

namespace Ideal

/-- If the classes of `x` span a finitely generated ideal modulo `I`, membership in the
saturation of `I` by the span of `x` can be tested by a separate power of each generator. -/
theorem mem_iSup_colon_pow_span_range_iff_forall_exists_of_fg_map
    {R ι : Type*} [CommRing R] (I : Ideal R) (x : ι → R) (r : R)
    (hx : ((span (Set.range x)).map (Quotient.mk I)).FG) :
    r ∈ ⨆ n : ℕ, I.colon (↑(span (Set.range x) ^ n) : Set R) ↔
      ∀ i, ∃ n : ℕ, x i ^ n * r ∈ I := by
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_iSup_colon_pow h
    exact ⟨n, hn (x i) mem_span_range_self⟩
  · intro h
    rw [map_span] at hx
    obtain ⟨n, hn⟩ :=
      (Submodule.exists_forall_mem_span_pow_smul_mem_iff (⊥ : Ideal (R ⧸ I))
        (Quotient.mk I r) hx).mpr (by
          simpa only [Set.forall_mem_image, Set.forall_mem_range, smul_eq_mul, mem_bot,
            ← _root_.map_pow, ← map_mul, Quotient.eq_zero_iff_mem] using h)
    rw [← map_span, ← Ideal.map_pow] at hn
    refine Submodule.mem_iSup_of_mem n (Submodule.mem_colon.mpr fun s hs ↦ ?_)
    simpa only [smul_eq_mul, mem_bot, ← map_mul, Quotient.eq_zero_iff_mem, mul_comm r] using
      hn _ (mem_map_of_mem (Quotient.mk I) hs)

end Ideal
