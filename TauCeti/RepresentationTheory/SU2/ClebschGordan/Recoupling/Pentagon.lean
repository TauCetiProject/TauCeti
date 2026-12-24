/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Recoupling.Basic
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality

/-!
# The pentagon of recouplings of four spins

* `TauCeti.SU2.recouplingCoefficient_pentagon`: for four spins `j₁, j₂, j₃, j₄` of total spin
  `J`, the change of coupling from `((j₁ j₂) j₁₂, j₃) j₁₂₃, j₄` to `j₁, (j₂, (j₃ j₄) j₃₄) j₂₃₄`
  through two recouplings equals the one through three:
  `((j₁₂ j₃) j₁₂₃, j₄ | j₁₂, (j₃ j₄) j₃₄) ((j₁ j₂) j₁₂, j₃₄ | j₁, (j₂ j₃₄) j₂₃₄) =
  Σ_{j₂₃} ((j₁ j₂) j₁₂, j₃ | j₁, (j₂ j₃) j₂₃) ((j₁ j₂₃) j₁₂₃, j₄ | j₁, (j₂₃ j₄) j₂₃₄)
  ((j₂ j₃) j₂₃, j₄ | j₂, (j₃ j₄) j₃₄)`. Through the recoupling theorem it is the
  Biedenharn–Elliott identity for the 6-j symbol.

## Proof

The coupled vector `|((j₁ j₂) j₁₂, j₃) j₁₂₃, j₄; J M⟩` has the coefficients
`Σ_{m₁₂₃} ⟨e_{m₁} e_{m₂} e_{m₃} | (j₁ j₂) j₁₂, j₃; j₁₂₃ m₁₂₃⟩ (j₁₂₃ m₁₂₃ j₄ m₄ | J M)` in the
product basis, a left coupled vector of three spins (`TauCeti.SU2.coupledLeftCoeff`) and one more
Clebsch–Gordan coefficient. No four-spin vector is defined. Its projection onto
`e_{m₁} ⊗ |j₂, (j₃ j₄) j₃₄; j₂₃₄ m₂₃₄⟩` is computed in two ways, and each is a product of
recoupling coefficients times `(j₁ m₁ j₂₃₄ m₂₃₄ | J M)`.

* Through the coupling `(j₁ j₂) j₁₂, (j₃ j₄) j₃₄`, two recouplings. Regrouping the sums makes
  the vector a sum over `m₁₂` of `(j₁ m₁ j₂ m₂ | j₁₂ m₁₂)` times the left coupled vector
  `|(j₁₂ j₃) j₁₂₃, j₄; J M⟩`, and the recoupling theorem in the product basis
  (`TauCeti.SU2.sum_clebschGordan_mul_coupledLeftCoeff`) applies twice.
* Through `(j₁, (j₂ j₃) j₂₃) j₁₂₃, j₄` and `j₁, ((j₂ j₃) j₂₃, j₄) j₂₃₄`, three recouplings. The
  recoupling expansion `TauCeti.SU2.sum_recouplingCoefficient_mul_coupledRightCoeff` rewrites the
  inner vector `|(j₁ j₂) j₁₂, j₃; j₁₂₃ m₁₂₃⟩`, and the recoupling theorem in the product basis
  applies in its right form (`TauCeti.SU2.sum_clebschGordan_mul_coupledRightCoeff`) and in its
  left form.

The independence of `M` (`TauCeti.SU2.recouplingCoefficient_eq_of_le`) brings every coefficient
to its top weight. At `M = J`, the orthonormality of the coefficients `(j₁ m₁ j₂₃₄ m₂₃₄ | J J)`
(`TauCeti.SU2.sum_clebschGordan_mul_clebschGordan`) removes the common factor. Neither the
orthonormality nor the completeness of a four-spin basis is needed.

## Prior formalizations

Tau Ceti's `TauCeti.UqSl2.sixJ_pentagon` and `TauCeti.UqSl2.recouplingCoeff_pentagon` are pentagon
identities of the same shape for the quantum group `U_q(sl₂)`, derived from Mac Lane's pentagon
for the associator of a tensor product of modules. They do not specialise to this file: they
require a generic parameter, `q ^ n ≠ 1` for every `n > 0`, which excludes `q = 1`. Their entries
are for inclusions normalized by their leading coefficient, not for orthonormal coupled bases,
and they depend on the signs of the modules. No lemma relates them to `TauCeti.SU2.clebschGordan`
or `TauCeti.SU2.recouplingCoefficient`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, §6.1 and (6.2.12), p. 97.
-/

public section

namespace TauCeti.SU2

open Finset

/-- Regrouping a four-spin coupled vector: for the doubled spins `(a, b, c, d) = 2(j₁, j₂, j₃, j₄)`
and `(e, f, D) = 2(j₁₂, j₁₂₃, J)`, the coefficient of `e_p ⊗ e_q ⊗ e_r ⊗ e_s` in
`|((j₁ j₂) j₁₂, j₃) j₁₂₃, j₄; J M⟩` is `Σ_{m₁₂} (j₁ m₁ j₂ m₂ | j₁₂ m₁₂)` times the coefficient of
`e_{m₁₂} ⊗ e_r ⊗ e_s` in the left coupled vector `|(j₁₂ j₃) j₁₂₃, j₄; J M⟩`. -/
private theorem sum_coupledLeftCoeff_mul_clebschGordan (a b c d e f D I p q r s : ℕ) :
    ∑ m ∈ range (f + 1), coupledLeftCoeff a b c e f m p q r * clebschGordan f d D m s I =
      ∑ k ∈ range (e + 1), clebschGordan a b e p q k * coupledLeftCoeff e c d f D I k r s := by
  simp only [coupledLeftCoeff_def, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun m _ ↦ by ring

/-- Recoupling the first three spins of `|((j₁ j₂) j₁₂, j₃) j₁₂₃, j₄; J M⟩` (doubled spins as in
`sum_coupledLeftCoeff_mul_clebschGordan`, and `x = 2j₂₃`): its coefficients are
`Σ_{j₂₃} ((j₁ j₂) j₁₂, j₃; j₁₂₃ | j₁, (j₂ j₃) j₂₃; j₁₂₃) Σ_{m₂₃} (j₂ m₂ j₃ m₃ | j₂₃ m₂₃)` times the
coefficient of `e_p ⊗ e_{m₂₃} ⊗ e_s` in `|(j₁ j₂₃) j₁₂₃, j₄; J M⟩`. A recoupling coefficient
written without a weight is taken at its top weight, on which it does not depend. -/
private theorem sum_coupledLeftCoeff_mul_clebschGordan_eq_sum (a b c d e f D I p q r s : ℕ) :
    ∑ m ∈ range (f + 1), coupledLeftCoeff a b c e f m p q r * clebschGordan f d D m s I =
      ∑ x ∈ range (b + c + 1), recouplingCoefficient a b c e x f f *
        ∑ l ∈ range (x + 1), clebschGordan b c x q r l * coupledLeftCoeff a x d f D I p l s := by
  calc _ = ∑ m ∈ range (f + 1), ∑ x ∈ range (b + c + 1), ∑ l ∈ range (x + 1),
        recouplingCoefficient a b c e x f f * clebschGordan b c x q r l *
          (clebschGordan a x f p l m * clebschGordan f d D m s I) := by
        refine sum_congr rfl fun m hm ↦ ?_
        rw [← sum_recouplingCoefficient_mul_coupledRightCoeff, sum_mul]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [recouplingCoefficient_eq_of_le _ _ _ _ _ _ (Nat.lt_succ_iff.1 (mem_range.1 hm)),
          coupledRightCoeff_def, mul_sum, sum_mul]
        exact sum_congr rfl fun l _ ↦ by ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [coupledLeftCoeff_def, mul_sum, mul_sum]
        exact sum_congr rfl fun m _ ↦ by ring

/-- **Two recouplings.** For the doubled spins `(a, b, c, d) = 2(j₁, j₂, j₃, j₄)` and
`(e, f, g, h, D) = 2(j₁₂, j₁₂₃, j₃₄, j₂₃₄, J)`, the projection of
`|((j₁ j₂) j₁₂, j₃) j₁₂₃, j₄; J M⟩` onto `e_{m₁} ⊗ |j₂, (j₃ j₄) j₃₄; j₂₃₄ m₂₃₄⟩` is
`((j₁₂ j₃) j₁₂₃, j₄; J M | j₁₂, (j₃ j₄) j₃₄; J M) ((j₁ j₂) j₁₂, j₃₄; J M | j₁, (j₂ j₃₄) j₂₃₄; J M)`
times `(j₁ m₁ j₂₃₄ m₂₃₄ | J M)`, through the coupling `(j₁ j₂) j₁₂, (j₃ j₄) j₃₄`. -/
private theorem sum_coupledRightCoeff_mul_sum_eq_mul (a b c d e f g h D I p n : ℕ) :
    ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), ∑ s ∈ range (d + 1),
        coupledRightCoeff b c d g h n q r s *
          ∑ m ∈ range (f + 1), coupledLeftCoeff a b c e f m p q r * clebschGordan f d D m s I =
      recouplingCoefficient e c d f g D I * recouplingCoefficient a b g e h D I *
        clebschGordan a h D p n I := by
  simp only [sum_coupledLeftCoeff_mul_clebschGordan]
  calc _ = ∑ q ∈ range (b + 1), ∑ t ∈ range (g + 1), ∑ k ∈ range (e + 1),
        clebschGordan b g h q t n * clebschGordan a b e p q k *
          ∑ r ∈ range (c + 1), ∑ s ∈ range (d + 1),
            clebschGordan c d g r s t * coupledLeftCoeff e c d f D I k r s := by
        refine sum_congr rfl fun q _ ↦ ?_
        simp only [coupledRightCoeff_def, sum_mul_sum]
        rw [sum_comm_pairs]
        refine sum_congr rfl fun t _ ↦ sum_congr rfl fun k _ ↦ ?_
        simp only [mul_sum]
        exact sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ by ring
    _ = _ := by
        simp only [sum_clebschGordan_mul_coupledLeftCoeff]
        rw [mul_assoc, ← sum_clebschGordan_mul_coupledLeftCoeff]
        simp only [coupledLeftCoeff_def, mul_sum]
        exact sum_congr rfl fun q _ ↦ sum_congr rfl fun t _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- **Three recouplings.** With the doubled spins of `sum_coupledRightCoeff_mul_sum_eq_mul` and
`x = 2j₂₃`, the same projection is
`Σ_{j₂₃} ((j₁ j₂) j₁₂, j₃; j₁₂₃ | j₁, (j₂ j₃) j₂₃; j₁₂₃)
((j₁ j₂₃) j₁₂₃, j₄; J M | j₁, (j₂₃ j₄) j₂₃₄; J M)
((j₂ j₃) j₂₃, j₄; j₂₃₄ m₂₃₄ | j₂, (j₃ j₄) j₃₄; j₂₃₄ m₂₃₄)` times `(j₁ m₁ j₂₃₄ m₂₃₄ | J M)`, through
the couplings `(j₁, (j₂ j₃) j₂₃) j₁₂₃, j₄` and `j₁, ((j₂ j₃) j₂₃, j₄) j₂₃₄`. -/
private theorem sum_coupledRightCoeff_mul_sum_eq_sum (a b c d e f g h D I p n : ℕ) :
    ∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1), ∑ s ∈ range (d + 1),
        coupledRightCoeff b c d g h n q r s *
          ∑ m ∈ range (f + 1), coupledLeftCoeff a b c e f m p q r * clebschGordan f d D m s I =
      (∑ x ∈ range (b + c + 1), recouplingCoefficient a b c e x f f *
        recouplingCoefficient a x d f h D I * recouplingCoefficient b c d x g h n) *
        clebschGordan a h D p n I := by
  simp only [sum_coupledLeftCoeff_mul_clebschGordan_eq_sum, mul_sum]
  calc _ = ∑ x ∈ range (b + c + 1), recouplingCoefficient a b c e x f f *
        ∑ l ∈ range (x + 1), ∑ s ∈ range (d + 1),
          (∑ q ∈ range (b + 1), ∑ r ∈ range (c + 1),
            clebschGordan b c x q r l * coupledRightCoeff b c d g h n q r s) *
          coupledLeftCoeff a x d f D I p l s := by
        simp only [mul_sum, sum_mul]
        simp only [sum_comm (s := range (d + 1)) (t := range (b + c + 1))]
        simp only [sum_comm (s := range (c + 1)) (t := range (b + c + 1))]
        simp only [sum_comm (s := range (b + 1)) (t := range (b + c + 1))]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm_pairs, sum_comm]
        exact sum_congr rfl fun l _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun q _ ↦
          sum_congr rfl fun r _ ↦ by ring
    _ = _ := by
        simp only [sum_clebschGordan_mul_coupledRightCoeff, mul_assoc, ← mul_sum,
          sum_clebschGordan_mul_coupledLeftCoeff, sum_mul]
        exact sum_congr rfl fun x _ ↦ by ring

/-- **The pentagon of recouplings of four spins**: for the doubled spins
`(a, b, c, d) = 2(j₁, j₂, j₃, j₄)` and couplings `(e, f, g, h, D) = 2(j₁₂, j₁₂₃, j₃₄, j₂₃₄, J)`,
the change of coupling from `((j₁ j₂) j₁₂, j₃) j₁₂₃, j₄` to `j₁, (j₂, (j₃ j₄) j₃₄) j₂₃₄` is the
same through `(j₁ j₂) j₁₂, (j₃ j₄) j₃₄` (two recouplings) and through
`(j₁, (j₂ j₃) j₂₃) j₁₂₃, j₄` and `j₁, ((j₂ j₃) j₂₃, j₄) j₂₃₄` (three):
`((j₁₂ j₃) j₁₂₃, j₄; J M | j₁₂, (j₃ j₄) j₃₄; J M) ((j₁ j₂) j₁₂, j₃₄; J M | j₁, (j₂ j₃₄) j₂₃₄; J M) =
Σ_{j₂₃} ((j₁ j₂) j₁₂, j₃; j₁₂₃ m₁₂₃ | j₁, (j₂ j₃) j₂₃; j₁₂₃ m₁₂₃)
((j₁ j₂₃) j₁₂₃, j₄; J M | j₁, (j₂₃ j₄) j₂₃₄; J M)
((j₂ j₃) j₂₃, j₄; j₂₃₄ m₂₃₄ | j₂, (j₃ j₄) j₃₄; j₂₃₄ m₂₃₄)`, the sum over all `j₂₃ ≤ j₂ + j₃`,
with `x = 2j₂₃`, for the weights `m₁₂₃` and `m₂₃₄` in range and any `M` (for `M > J` both sides
are `0`). This is the counterpart, for `SU(2)` and orthonormal coupled bases, of
`TauCeti.UqSl2.sixJ_pentagon`. -/
theorem recouplingCoefficient_pentagon (a b c d e f g h D : ℕ) {I I₁ I₂ : ℕ} (hI₁ : I₁ ≤ f)
    (hI₂ : I₂ ≤ h) :
    recouplingCoefficient e c d f g D I * recouplingCoefficient a b g e h D I =
      ∑ x ∈ range (b + c + 1), recouplingCoefficient a b c e x f I₁ *
        recouplingCoefficient a x d f h D I * recouplingCoefficient b c d x g h I₂ := by
  rcases le_or_gt I D with hI | hI
  swap
  · -- Above the top weight, `M > J`, the coefficients of total spin `J` vanish on both sides.
    have h₀ (a b c e f : ℕ) : recouplingCoefficient a b c e f D I = 0 := by
      simp [recouplingCoefficient_def, clebschGordan_eq_zero_of_lt hI]
    simp [h₀]
  -- Every coefficient equals the one at its top weight.
  simp only [recouplingCoefficient_eq_of_le _ _ _ _ _ _ hI,
    recouplingCoefficient_eq_of_le _ _ _ _ _ _ hI₁, recouplingCoefficient_eq_of_le _ _ _ _ _ _ hI₂]
  by_cases hT : IsTriad a h D
  swap
  · -- Both sides have a factor whose last triple `(j₁ j₂₃₄ J)` is inadmissible:
    -- `((j₁ j₂) j₁₂, j₃₄ | j₁, (j₂ j₃₄) j₂₃₄)` on the left and
    -- `((j₁ j₂₃) j₁₂₃, j₄ | j₁, (j₂₃ j₄) j₂₃₄)` in each term on the right.
    simp [recouplingCoefficient_eq_zero_of_not_isTriad (fun H ↦ hT H.2.2.2)]
  set L := recouplingCoefficient e c d f g D D * recouplingCoefficient a b g e h D D
  set R := ∑ x ∈ range (b + c + 1), recouplingCoefficient a b c e x f f *
    recouplingCoefficient a x d f h D D * recouplingCoefficient b c d x g h h
  have hpn (p n : ℕ) (hn : n ≤ h) :
      L * clebschGordan a h D p n D = R * clebschGordan a h D p n D := by
    rw [← sum_coupledRightCoeff_mul_sum_eq_mul, sum_coupledRightCoeff_mul_sum_eq_sum]
    simp only [R, recouplingCoefficient_eq_of_le b c d _ g h hn]
  have h₁ := sum_clebschGordan_mul_clebschGordan (d' := D) (i' := D) hT le_rfl
  simp only [and_self, ite_true] at h₁
  calc L = ∑ p ∈ range (a + 1), ∑ n ∈ range (h + 1),
        L * clebschGordan a h D p n D * clebschGordan a h D p n D := by
        simp only [mul_assoc, ← mul_sum, h₁, mul_one]
    _ = ∑ p ∈ range (a + 1), ∑ n ∈ range (h + 1),
        R * clebschGordan a h D p n D * clebschGordan a h D p n D :=
        sum_congr rfl fun p _ ↦ sum_congr rfl fun n hn ↦ by
          rw [hpn p n (Nat.lt_succ_iff.1 (mem_range.1 hn))]
    _ = R := by simp only [mul_assoc, ← mul_sum, h₁, mul_one]

end TauCeti.SU2
