/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Equivariant polynomial families

A family of polynomials indexed by a permutation set is equivariant when permuting the
index agrees with renaming the polynomial variables. Equivariance can be checked on adjacent
transpositions. This provides one criterion for families on all colour sequences and on
fixed-content orbits in polynomial representations.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial BraidGroup

variable {R : Type*} [CommSemiring R]

/-- Equivariance of polynomial families on a permutation set can be checked on adjacent
transpositions. This applies to all sequences and to each fixed-content orbit. -/
theorem family_equivariant_iff_adjacent {n : ℕ} {J : Type*}
    [MulAction (Equiv.Perm (Fin n)) J] {f : J → MvPolynomial (Fin n) R} :
    (∀ (w : Equiv.Perm (Fin n)) (i : J), f (w • i) = rename w (f i)) ↔
      ∀ (r : Fin (n - 1)) (i : J),
        f (transposition r • i) = rename (transposition r) (f i) := by
  constructor
  · intro hf r i
    exact hf (transposition r) i
  · intro hf w
    induction w using (permCoxeterSystem n).simple_induction with
    | simple r => simpa only [permCoxeterSystem_simple] using hf r
    | one => intro i; simp
    | mul u v hu hv =>
      intro i
      rw [mul_smul, hu, hv, rename_rename, Equiv.Perm.coe_mul]

end TauCeti.MvPolynomial
