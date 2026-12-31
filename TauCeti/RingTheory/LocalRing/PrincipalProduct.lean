/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.RingTheory.LocalRing.Module

/-!
# Factors of principal submodules over a local ring

Let `R` be a local ring and `B` an `R`-algebra without zero divisors, such as a field containing
`R`. If a product `M * N` of `R`-submodules of `B` is principal and nonzero, then both factors are
principal. Indeed `M * N` is spanned by the products `m * n`, so over the local ring `R` it is
spanned by a single one of them, and cancelling `n` shows that `m` spans `M`. In particular a
submodule of `B` is principal exactly when one of its positive powers is. For ideals this is why the
blowup of an ideal and the blowups of its powers have the same local rings.

## Main results

* `Submodule.IsPrincipal.of_mul_left`, `Submodule.IsPrincipal.of_mul_right`: the factors of a
  nonzero principal product are principal.
* `Submodule.isPrincipal_pow_iff`: `M ^ n` is principal exactly when `M` is, for `n ≠ 0`.
-/

public section

namespace Submodule

variable {R B : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [NoZeroDivisors B] [Algebra R B]
  {M N : Submodule R B}

/-- Over a local ring, the left factor of a nonzero principal product of submodules of an algebra
without zero divisors is principal. -/
theorem IsPrincipal.of_mul_left (h : (M * N).IsPrincipal) (h0 : M * N ≠ ⊥) : M.IsPrincipal := by
  rw [mul_eq_span_mul_set] at h h0
  obtain ⟨_, ⟨m, hm, n, hn, rfl⟩, hmn⟩ :=
    h.span_eq_bot_or_exists_mem_span_eq_span_singleton.resolve_left h0
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hmn)
  refine ⟨m, le_antisymm (fun x hx ↦ ?_) (by simpa using hm)⟩
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (hmn ▸ subset_span ⟨x, hx, n, hn, rfl⟩ :
    x * n ∈ span R {m * n})
  exact mem_span_singleton.2 ⟨r, mul_right_cancel₀ hn0 (by rw [smul_mul_assoc, hr])⟩

/-- Over a local ring, the right factor of a nonzero principal product of submodules of an algebra
without zero divisors is principal. -/
theorem IsPrincipal.of_mul_right (h : (M * N).IsPrincipal) (h0 : M * N ≠ ⊥) : N.IsPrincipal := by
  rw [mul_comm] at h h0
  exact h.of_mul_left h0

/-- Over a local ring, a submodule of an algebra without zero divisors is principal exactly when
one of its positive powers is. -/
@[simp]
theorem isPrincipal_pow_iff {n : ℕ} (hn : n ≠ 0) : (M ^ n).IsPrincipal ↔ M.IsPrincipal := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨a, ha⟩⟩ ↦ ⟨a ^ n, by rw [ha, span_pow, Set.singleton_pow]⟩⟩
  rcases eq_or_ne M ⊥ with rfl | hM
  · infer_instance
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, pow_succ'] at h
  exact h.of_mul_left (by simp [← pow_succ', pow_eq_bot, hM])

end Submodule
