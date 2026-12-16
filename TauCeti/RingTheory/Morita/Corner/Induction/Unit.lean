/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction

/-!
# The unit of induction to a corner

When the ring homomorphism onto the corner is surjective, every element of
`e (Be ⊗[A] N)` is a single tensor `e ⊗ n`. For the identity homomorphism of the
corner this allows left linear maps out of `Be ⊗[eBe] N` to be compared on the
corner alone.
-/

public section

namespace IsIdempotentElem.Induction

variable {A B : Type*} [Ring A] [Ring B] {e : B} {he : IsIdempotentElem e}
  {φ : A →+* he.Corner} {N : Type*} [AddCommGroup N] [Module A N]

/-- The unit of induction along a surjection onto a corner is surjective. -/
theorem includeRight_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (includeRight he φ N) := by
  rintro ⟨x, hx⟩
  suffices ∃ n : N, tmul he φ 1 n = e • x by
    obtain ⟨n, hn⟩ := this
    refine ⟨n, Subtype.ext ?_⟩
    rw [coe_includeRight_apply, hn, he.smul_eq_self_of_mem_smul_top hx]
  clear hx
  induction x using induction_on with
  | tmul b n =>
    obtain ⟨a, ha⟩ := hφ (he.compress b)
    exact ⟨a • n, by rw [tmul_smul, ha, one_mul, val_compress, tmul_mul_self, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [tmul_add, hm, hn, smul_add]⟩

end IsIdempotentElem.Induction
