/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs

/-!
# The trace for a basis of powers with a scalar `n`-th power

Let `S` be an algebra over `R` with a basis `1, u, …, u ^ (n - 1)` such that `u ^ n` is in `R`. For
`j ≠ 0`, multiplication by `u ^ j` shifts the index of the basis by `j` modulo `n`, so the diagonal
of its matrix is zero. Hence each diagonal entry of the matrix of multiplication by `s` is the
coordinate of `s` at `1`, and the trace of `s` is `n` times this coordinate.

If `S` is a ring `B` over itself through an endomorphism `φ`, and `n = p`, the coordinate at `1` is
an operator `ψ` with `ψ ∘ φ = 1`, and the result is the identity `Tr = p • φ ∘ ψ`, which holds also
if `p` is not invertible. In `(φ, Γ)`-module theory, `u` is `1 + π` and `u ^ p = φ u`.

## Main results

* `Module.Basis.leftMulMatrix_apply_same_of_pow_eq`: the diagonal entries of the matrix of a
  multiplication.
* `Module.Basis.trace_eq_mul_repr_zero_of_pow_eq`: the trace is `n` times the coordinate at `1`.

## References

* F. Cherbonnier and P. Colmez, *Représentations p-adiques surconvergentes*, Invent. Math. 133
  (1998), §III.2.
-/

public section

namespace Module.Basis

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S] {n : ℕ} [NeZero n]
  (b : Basis (Fin n) R S) {u : S} (hb : ∀ i, b i = u ^ (i : ℕ)) {a : R}
  (hu : u ^ n = algebraMap R S a)

include hb hu

private theorem repr_mul_apply_same (i j : Fin n) : b.repr (b j * b i) i = b.repr (b j) 0 := by
  obtain rfl | hj := eq_or_ne j 0
  · rw [hb 0, Fin.val_zero, pow_zero, one_mul, ← pow_zero u, ← Fin.val_zero n, ← hb 0]
    simp
  have hj0 : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hj
  rw [b.repr_self_apply, ite_eq_right hj, hb, hb, ← pow_add]
  obtain h | h := lt_or_ge (j + i : ℕ) n
  · rw [← hb ⟨j + i, h⟩, b.repr_self_apply, ite_eq_right]
    exact fun hij ↦ hj0 (by simpa using congrArg Fin.val hij)
  · have hlt : (j + i : ℕ) - n < n := by omega
    rw [← Nat.add_sub_cancel' h, pow_add, hu, ← Algebra.smul_def, ← hb ⟨_, hlt⟩, map_smul,
      smul_apply, b.repr_self_apply, ite_eq_right, smul_zero]
    exact fun hij ↦ by have := congrArg Fin.val hij; dsimp at this; omega

/-- If the powers `u ^ i` for `i < n` are a basis and `u ^ n` is a scalar, every diagonal entry of
the matrix of the multiplication by `s` is the coordinate of `s` at `1`. -/
theorem leftMulMatrix_apply_same_of_pow_eq (s : S) (i : Fin n) :
    Algebra.leftMulMatrix b s i i = b.repr s 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ LinearMap.mulRight R (b i)) (f₂ := b.coord 0)
    fun j ↦ b.repr_mul_apply_same hb hu i j) s

omit hb hu in
/-- **The trace is `n` times the zeroth coordinate** for a basis of powers `u ^ i`, `i < n`, such
that `u ^ n` is a scalar. -/
theorem trace_eq_mul_repr_zero_of_pow_eq {S : Type*} [CommRing S] [Algebra R S]
    (b : Basis (Fin n) R S) {u : S} (hb : ∀ i, b i = u ^ (i : ℕ)) (hu : u ^ n = algebraMap R S a)
    (s : S) : Algebra.trace R S s = n * b.repr s 0 := by
  simp [Algebra.trace_eq_matrix_trace b, Matrix.trace, b.leftMulMatrix_apply_same_of_pow_eq hb hu]

end Module.Basis
