/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Matrix.Coordinates
import TauCeti.RingTheory.Nilpotent.NewtonPolyPow
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.CharP
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Polynomial characters of unipotent subgroups

Over any field, a polynomial character of a subgroup with unipotent image
is trivial.

In characteristic zero, a polynomial on the powers of a unipotent matrix gives a
polynomial in the exponent. For a character, the values at opposite powers multiply
to one. Both polynomials must therefore be constant. In characteristic `p > 0`, a
power of `p` sends the unipotent matrix to the identity and the field has no nontrivial roots of
unity of that order.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti

open MvPolynomial Set
open scoped Polynomial

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Over a field of characteristic zero, a polynomial in the matrix entries of the
natural powers of a unipotent image is a polynomial in the exponent. -/
theorem exists_polynomial_eval_unipotent_pow {M : Type*} [Monoid M] [CharZero K]
    {ρ : M →* Matrix.GeneralLinearGroup ι K} {u : M}
    (hu : IsNilpotent ((ρ u).val - 1)) (p : MvPolynomial (ι × ι) K) :
    ∃ q : K[X], ∀ n : ℕ, q.eval (n : K) = eval (matrixCoordinates ρ (u ^ n)) p := by
  obtain ⟨d, hd⟩ := hu
  let F (ij : ι × ι) := newtonPolyPow d (ρ u).val (Matrix.entryAddMonoidHom K ij.1 ij.2)
  refine ⟨MvPolynomial.aeval F p, fun n ↦ ?_⟩
  have hF : (fun s ↦ Polynomial.eval (n : K) (F s)) = matrixCoordinates ρ (u ^ n) := by
    ext ij
    rw [matrixCoordinates_def, map_pow, Units.val_pow_eq_pow_val]
    exact eval_newtonPolyPow_natCast hd (Matrix.entryAddMonoidHom K ij.1 ij.2) n
  simp only [MvPolynomial.aeval_def, Polynomial.algebraMap_eq, MvPolynomial.polynomial_eval_eval₂,
    Polynomial.evalRingHom, Polynomial.eval₂RingHom_comp_C, MvPolynomial.eval₂_id, hF]

variable {G : Type*} [Group G] {ρ : G →* Matrix.GeneralLinearGroup ι K}

/-- A polynomial that is multiplicative on a unipotent subgroup and
takes the value one at the identity is constant on the subgroup. -/
theorem eval_eq_one_of_unipotent_character {U : Subgroup G}
    (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) {p : MvPolynomial (ι × ι) K}
    (h1 : eval (matrixCoordinates ρ 1) p = 1)
    (hm : ∀ x ∈ U, ∀ u ∈ U, eval (matrixCoordinates ρ (x * u)) p =
      eval (matrixCoordinates ρ x) p * eval (matrixCoordinates ρ u) p)
    {u : G} (hu : u ∈ U) : eval (matrixCoordinates ρ u) p = 1 := by
  rcases CharP.exists' K with hz | ⟨l, hl, hchar⟩
  · obtain ⟨q, hq⟩ := exists_polynomial_eval_unipotent_pow (hn u hu) p
    obtain ⟨r, hr⟩ := exists_polynomial_eval_unipotent_pow (hn u⁻¹ (U.inv_mem hu)) p
    have he : q * r = 1 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, hq, hr, Polynomial.eval_one]
      simpa only [inv_pow, mul_inv_cancel, h1] using
        (hm _ (U.pow_mem hu n) _ (U.pow_mem (U.inv_mem hu) n)).symm
    have hc := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one r he))
    have hq₀ := hq 0
    have hq₁ := hq 1
    rw [hc, Polynomial.eval_C, pow_zero, h1] at hq₀
    rw [hc, Polynomial.eval_C, pow_one] at hq₁
    exact hq₁.symm.trans hq₀
  let n := Fintype.card ι
  let χ : U →* K := {
    toFun := fun x ↦ eval (matrixCoordinates ρ (x : G)) p
    map_one' := by simpa only [Subgroup.coe_one] using h1
    map_mul' := fun x y ↦ by
      simpa only [Subgroup.coe_mul] using hm _ x.property _ y.property }
  have hpow : eval (matrixCoordinates ρ (u ^ (l ^ n))) p =
      eval (matrixCoordinates ρ u) p ^ (l ^ n) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_pow] using
      map_pow χ ⟨u, hu⟩ (l ^ n)
  have he : ρ (u ^ (l ^ n)) = ρ 1 := by
    rw [map_pow, map_one]
    exact Matrix.GeneralLinearGroup.pow_eq_one_of_isNilpotent_sub_one (hn u hu)
      (Nat.lt_pow_self hl.out.one_lt).le
  apply eq_one_of_pow_expChar_pow_eq_one (p := l) (n := n)
  rw [← hpow]
  simpa only [matrixCoordinates_def, he] using h1

end TauCeti
