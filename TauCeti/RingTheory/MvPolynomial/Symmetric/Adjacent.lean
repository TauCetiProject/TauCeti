/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Symmetry from adjacent transpositions

A polynomial in finitely many variables is symmetric precisely when exchanging any two
adjacent variables fixes it. This criterion reduces permutation invariance to the adjacent
exchanges used in polynomial divided differences, over any commutative semiring.
-/

public section

namespace MvPolynomial

/-- A polynomial is symmetric if and only if exchanging any two adjacent variables fixes it. -/
theorem isSymmetric_iff_rename_adjacent_swap_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    p.IsSymmetric ↔ ∀ i : Fin (n - 1),
      rename (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩) p = p := by
  constructor
  · exact fun hp i => hp _
  · intro hp w
    cases n with
    | zero =>
      rw [Subsingleton.elim w 1]
      simp
    | succ n =>
      have hw := (Equiv.Perm.mclosure_swap_castSucc_succ n).ge (Submonoid.mem_top w)
      induction hw using Submonoid.closure_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        have hleft : (⟨i, by omega⟩ : Fin (n + 1)) = i.castSucc := by
          apply Fin.ext
          simp only [Fin.val_castSucc]
        have hright : (⟨i + 1, by omega⟩ : Fin (n + 1)) = i.succ := by
          apply Fin.ext
          simp only [Fin.val_succ]
        simpa only [hleft, hright] using hp i
      | one => simp
      | mul a b _ _ ha hb =>
        rw [Equiv.Perm.coe_mul, ← rename_rename, hb, ha]

end MvPolynomial
