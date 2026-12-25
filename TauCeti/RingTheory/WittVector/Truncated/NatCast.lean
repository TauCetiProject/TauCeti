/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import TauCeti.RingTheory.WittVector.Truncated.Ghost
import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

/-!
# Integers invertible in finite Witt rings

An integer which is invertible in `R` is invertible in every `W_n(R)`, and conversely if `n` is
positive. In particular `W_n(R)` is a `ℤ_(p)`-algebra whenever `R` is one.

## References

* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*, §1.1.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- A natural number invertible in `R` is invertible in the finite Witt ring `W_n(R)`. -/
theorem isUnit_natCast {m : ℕ} (hm : IsUnit (m : R)) (n : ℕ) :
    IsUnit (m : TruncatedWittVector p n R) := by
  induction n with
  | zero =>
    have : Subsingleton (TruncatedWittVector p 0 R) := ⟨fun _ _ ↦ ext fun i ↦ i.elim0⟩
    exact isUnit_of_subsingleton _
  | succ n ih =>
    obtain ⟨u, hu⟩ := hm.exists_right_inv
    -- The error `1 - m [u]` has zeroth coordinate `0`, so it is a Verschiebung `V w`.
    have hker : 1 - m * teichmuller p (n + 1) u ∈
        (RingHom.ker (truncate (p := p) (R := R) (Nat.le_add_left 1 n)) :
          Set (TruncatedWittVector p (n + 1) R)) := by
      rw [SetLike.mem_coe, RingHom.mem_ker]
      ext i
      rw [Subsingleton.elim i 0, ← ghostComponent_zero, ← ghostComponent_zero]
      simp [hu]
    rw [ker_truncate_eq_range_iterateVerschiebung] at hker
    obtain ⟨w, hw⟩ := hker
    obtain ⟨v, hv⟩ := ih.exists_right_inv
    -- `V` is additive, so `V w = V (m v w) = m V (v w)`.
    refine IsUnit.of_mul_eq_one (teichmuller p (n + 1) u + iterateVerschiebung n 1 (v * w)) ?_
    rw [mul_add, ← nsmul_eq_mul m (iterateVerschiebung n 1 _), ← map_nsmul, nsmul_eq_mul,
      ← mul_assoc, hv, one_mul, hw]
    ring

/-- A natural number is invertible in a finite Witt ring of positive length exactly when it is
invertible in the coefficient ring. -/
@[simp]
theorem isUnit_natCast_succ_iff {m n : ℕ} :
    IsUnit (m : TruncatedWittVector p (n + 1) R) ↔ IsUnit (m : R) :=
  ⟨fun h ↦ by simpa using h.map (ghostComponent (p := p) (R := R) (0 : Fin (n + 1))),
    fun h ↦ isUnit_natCast h _⟩

end TruncatedWittVector
