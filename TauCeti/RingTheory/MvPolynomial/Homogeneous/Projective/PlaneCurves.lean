/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.Points
import TauCeti.Data.Nat.Choose.Basic

/-!
# The Bézout bound for projective plane curves

Over any field, two relatively prime forms `f, g ∈ k[x₀, x₁, x₂]` of degrees `m` and `n` have at
most `m n` common zeros in the projective plane `ℙ²(k)`.

The proof is Step 1 of Fulton's proof of Bézout's theorem, the dimension count for forms: the
Hilbert function of the ideal `(f, g)` has the value `m n` in every degree `d ≥ m + n`. The forms
of large degree separate the points of any finite set, so the number of points is at most this
value. The field may be finite, and points on every line at infinity are counted.

The affine bound for two relatively prime polynomials in two variables is
`MvPolynomial.encard_zeroSet_inter_zeroSet_le`.

## Main results

* `MvPolynomial.IsHomogeneous.hilbertFunction_span_pair_eq_mul`: in three variables, the Hilbert
  function of the ideal of two relatively prime forms of degrees `m`, `n` is `m n` in the degrees
  `d ≥ m + n`.
* `TauCeti.ncard_projectiveZeroLocus_le_mul`: the common zeros are finite in number, at most `m n`.

## References

* W. Fulton, *Algebraic Curves*, 2008 edition, §5.3, proof of Bézout's theorem, Step 1,
  pp. 57–58, and Corollary 3, p. 58, over an algebraically closed field.
* D. Cox, J. Little and D. O'Shea, *Ideals, Varieties, and Algorithms*, fourth edition,
  Springer, 2015, §8.7, Theorem 7, p. 456, over `ℂ`.
-/

public section

open MvPolynomial Filter

variable {σ k : Type*} [Field k]

/-- **The Hilbert function of two plane curves.** In three variables, the Hilbert function of the
ideal of two relatively prime forms of degrees `m` and `n` is `m n` in every degree
`d ≥ m + n`. -/
theorem MvPolynomial.IsHomogeneous.hilbertFunction_span_pair_eq_mul [Fintype σ]
    (hσ : Fintype.card σ = 3) {f g : MvPolynomial σ k} {m n d : ℕ} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous n) (hfg : IsRelPrime f g) (hd : m + n ≤ d) :
    (Ideal.span {f, g}).hilbertFunction d = m * n := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h := hf.hilbertFunction_span_pair_add hg hfg s
  simp only [hσ, Nat.multichoose_three] at h
  -- The alternating sum of the four binomial coefficients is `m n`.
  have hchoose (a : ℕ) : 2 * (a + 2).choose 2 = (a + 2) * (a + 1) := by
    simp [Nat.two_mul_choose_two]
  have h2 := congrArg (2 * ·) h
  simp only [mul_add, hchoose] at h2
  nlinarith

/-- **The Bézout bound for projective plane curves.** Over any field, two relatively prime forms in
three variables, of degrees `m` and `n`, have finitely many common zeros in the projective plane,
at most `m n` of them. -/
theorem TauCeti.ncard_projectiveZeroLocus_le_mul {f g : MvPolynomial (Fin 3) k} {m n : ℕ}
    (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) (hfg : IsRelPrime f g) :
    (projectiveZeroLocus (Ideal.span {f, g})).Finite ∧
      (projectiveZeroLocus (Ideal.span {f, g})).ncard ≤ m * n := by
  rw [← Set.encard_le_coe_iff_finite_ncard_le]
  refine Ideal.encard_projectiveZeroLocus_le_of_frequently_hilbertFunction_le
    ((eventually_ge_atTop (m + n)).frequently.mono fun d hd ↦ ?_)
  exact (hf.hilbertFunction_span_pair_eq_mul (Fintype.card_fin 3) hg hfg hd).le
