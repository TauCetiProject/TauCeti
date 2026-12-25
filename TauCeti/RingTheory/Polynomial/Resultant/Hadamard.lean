/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Hadamard's bound for resultants and common factors modulo an integer

For `f, g ∈ ℤ[X]` write `‖f‖² = ∑ᵢ fᵢ²` for the squared Euclidean norm of the coefficient vector.
The Sylvester matrix of `f` and `g` has `deg g` columns that are shifted coefficient vectors of `f`
and `deg f` columns that are shifted coefficient vectors of `g`, so Hadamard's inequality for its
columns bounds the resultant: `Res(f, g)² ≤ ‖f‖^(2 deg g) ‖g‖^(2 deg f)`.

The bound turns a congruence into an equality. If `f` and `g` have a common monic factor `u` of
positive degree modulo `m`, then `m` divides `Res(f, g)`, because `Res(f, g) = s f + t g` for
integer polynomials `s`, `t` and a monic polynomial of positive degree divides no nonzero constant
modulo `m`. When `m² > ‖f‖^(2 deg g) ‖g‖^(2 deg f)` this forces `Res(f, g) = 0`, so `f` and `g`
have a common factor of positive degree over `ℚ`. For an irreducible `g` this common factor is `g`
itself, by Gauss's lemma: a short integer polynomial that is divisible by `u` modulo `m` is a
multiple of `g`. This is the statement through which the reduction algorithm of Lenstra, Lenstra
and Lovász recovers the irreducible factors of an integer polynomial.

## Main results

* `Polynomial.resultant_sq_le`: Hadamard's bound for the resultant of integer polynomials.
* `Polynomial.not_isCoprime_map_of_dvd_mod`: integer polynomials, not both constant, with a common
  monic factor of positive degree modulo `m`, where `m` is large compared with their norms, are not
  coprime over `ℚ`.
* `Polynomial.dvd_of_dvd_mod_of_lt`: a short multiple of `u` modulo `m` is divisible by every
  irreducible `g` that `u` divides modulo `m`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Lemma 16.20, p. 487.
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, (2.7), p. 527.
-/

public section

open Finset

namespace Polynomial

/-- The squared Euclidean norm of the coefficients of `X ^ a * p`, read in any number `N > a + n`
of coordinates, is the squared norm of the coefficients of `p`, for `p` of degree at most `n`. -/
private theorem sum_fin_coeff_X_pow_mul_sq {p : ℤ[X]} {a n N : ℕ} (hp : p.natDegree ≤ n)
    (hN : a + n < N) :
    ∑ i : Fin N, (((X ^ a * p).coeff i : ℤ) : ℝ) ^ 2 =
      ((∑ i ∈ p.support, p.coeff i ^ 2 : ℤ) : ℝ) := by
  obtain ⟨c, rfl⟩ : ∃ c, N = a + c := ⟨N - a, by omega⟩
  refine (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (((X ^ a * p).coeff i : ℤ) : ℝ) ^ 2) _).trans ?_
  rw [sum_range_add, sum_eq_zero fun i hi ↦ by
      rw [coeff_X_pow_mul', ite_eq_right_iff.2 fun h ↦ absurd h (by simpa using mem_range.mp hi)]
      simp, zero_add]
  have h := p.sum_over_range' (f := fun _ c ↦ c ^ 2) (fun _ ↦ zero_pow two_ne_zero) c (by omega)
  rw [sum_def] at h
  rw [h, Int.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [add_comm a i, coeff_X_pow_mul, Int.cast_pow]

/-- **Hadamard's bound for the resultant.** For integer polynomials `f` and `g`,
`Res(f, g)² ≤ ‖f‖^(2 deg g) ‖g‖^(2 deg f)`, where `‖f‖² = ∑ᵢ fᵢ²`. -/
theorem resultant_sq_le (f g : ℤ[X]) :
    resultant f g ^ 2 ≤ (∑ i ∈ f.support, f.coeff i ^ 2) ^ g.natDegree *
      (∑ i ∈ g.support, g.coeff i ^ 2) ^ f.natDegree := by
  have hres : (sylvester f g f.natDegree g.natDegree).det = resultant f g := by rw [resultant]
  have h := Matrix.natAbs_det_le_prod_norm_toLp_col (sylvester f g f.natDegree g.natDegree)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [hres] at hsq
  -- The columns are the coefficient vectors of `X ^ a * g` for `a < deg f` and of `X ^ b * f` for
  -- `b < deg g`.
  rw [sylvester_eq_coeff_X_pow_mul le_rfl le_rfl, ← prod_pow, Fin.prod_univ_add] at hsq
  simp only [EuclideanSpace.real_norm_sq_eq, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] at hsq
  rw [prod_congr rfl fun a _ ↦ sum_fin_coeff_X_pow_mul_sq le_rfl (by omega),
    prod_congr rfl fun b _ ↦ sum_fin_coeff_X_pow_mul_sq le_rfl (by omega), prod_const, prod_const,
    card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, ← Int.cast_natCast,
    Int.natCast_natAbs, Int.cast_abs, sq_abs, mul_comm] at hsq
  exact_mod_cast hsq

/-- **Common factors modulo `m`.** Let `f, g ∈ ℤ[X]`, not both constant, and let a monic `u` of
positive degree divide both `f` and `g` modulo `m`. If `‖f‖^(2 deg g) ‖g‖^(2 deg f) < m²`, then
`f` and `g` are not coprime in `ℚ[X]`. -/
theorem not_isCoprime_map_of_dvd_mod {f g u : ℤ[X]} {m : ℤ} (hu : u.Monic)
    (hu0 : 0 < u.natDegree) (hdeg : 0 < f.natDegree ∨ 0 < g.natDegree)
    (huf : ∃ w : ℤ[X], C m ∣ f - u * w) (hug : ∃ w : ℤ[X], C m ∣ g - u * w)
    (hm : (∑ i ∈ f.support, f.coeff i ^ 2) ^ g.natDegree *
      (∑ i ∈ g.support, g.coeff i ^ 2) ^ f.natDegree < m ^ 2) :
    ¬ IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) := by
  intro hcop
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hres : resultant f g ≠ 0 := by
    have := resultant_ne_zero _ _ hcop
    rwa [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, map_ne_zero_iff _ hinj] at this
  -- `Res(f, g) = f p + g q`, so `u` divides the constant `Res(f, g)` modulo `m`.
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
    (by omega)
  obtain ⟨w₁, hw₁⟩ := huf
  obtain ⟨w₂, hw₂⟩ := hug
  have hdvd : m ∣ resultant f g := by
    refine hu.dvd_of_C_dvd_C_sub_mul hu0 (a := w₁ * p + w₂ * q) ?_
    rw [← hpq, show f * p + g * q - u * (w₁ * p + w₂ * q) =
      (f - u * w₁) * p + (g - u * w₂) * q by ring]
    exact dvd_add (dvd_mul_of_dvd_left hw₁ _) (dvd_mul_of_dvd_left hw₂ _)
  have hle : m ^ 2 ≤ resultant f g ^ 2 := by
    rw [← sq_abs m, ← sq_abs (resultant f g)]
    exact pow_le_pow_left₀ (abs_nonneg m) (Int.le_of_dvd (abs_pos.2 hres)
      ((abs_dvd_abs _ _).2 hdvd)) 2
  exact (hle.trans (resultant_sq_le f g)).not_gt hm

/-- **Short multiples.** Let `g ∈ ℤ[X]` be irreducible and let a monic `u` of positive degree
divide both `g` and `b` modulo `m`. If `‖g‖^(2 deg b) ‖b‖^(2 deg g) < m²`, then `g ∣ b`. -/
theorem dvd_of_dvd_mod_of_lt {g b u : ℤ[X]} {m : ℤ} (hu : u.Monic) (hu0 : 0 < u.natDegree)
    (hg : Irreducible g) (hug : ∃ w : ℤ[X], C m ∣ g - u * w)
    (hub : ∃ w : ℤ[X], C m ∣ b - u * w)
    (hm : (∑ i ∈ g.support, g.coeff i ^ 2) ^ b.natDegree *
      (∑ i ∈ b.support, b.coeff i ^ 2) ^ g.natDegree < m ^ 2) :
    g ∣ b := by
  by_cases hdeg : 0 < g.natDegree ∨ 0 < b.natDegree
  · have hcop := not_isCoprime_map_of_dvd_mod hu hu0 hdeg hug hub hm
    rcases Nat.eq_zero_or_pos g.natDegree with hg0 | hg0
    · -- A constant `g` is a unit over `ℚ`, hence coprime to everything.
      obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero hg0⟩
      refine (hcop (isCoprime_one_left.of_isCoprime_of_dvd_left ?_)).elim
      rw [Polynomial.map_C]
      exact (isUnit_C.2 (isUnit_iff_ne_zero.2 (by
        simpa using (C_ne_zero.1 hg.ne_zero : c ≠ 0)))).dvd
    · have hprim := hg.isPrimitive hg0.ne'
      rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim]
      exact not_not.1 (mt ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).1
        hg).coprime_iff_not_dvd.2 hcop)
  · -- Both `g` and `b` are constants divisible by `m`, and `|m| ≥ 2` forces `g = ± m`.
    simp only [not_or, not_lt] at hdeg
    obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hdeg.1)⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = C d := ⟨_, eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hdeg.2)⟩
    simp only [natDegree_C, pow_zero, mul_one] at hm
    obtain ⟨w₁, hw₁⟩ := hug
    obtain ⟨w₂, hw₂⟩ := hub
    obtain ⟨k, rfl⟩ := hu.dvd_of_C_dvd_C_sub_mul hu0 hw₁
    have hmd := hu.dvd_of_C_dvd_C_sub_mul hu0 hw₂
    rw [C_mul] at hg
    rcases hg.isUnit_or_isUnit rfl with hm1 | hk
    · rcases Int.isUnit_iff.1 (isUnit_C.1 hm1) with rfl | rfl <;> norm_num at hm
    · exact _root_.map_dvd C ((isUnit_C.1 hk).mul_right_dvd.2 hmd)

end Polynomial
