/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Galois descent of polynomials up to a scalar

Let `K / k` be a Galois extension of fields, possibly infinite, and let `R` be a polynomial over
`K`. The Galois group acts on `MvPolynomial σ K` coefficientwise. A polynomial is a scalar
multiple `C c * f` of a polynomial `f` with coefficients in `k` exactly when each of its Galois
conjugates `map τ R` is associated to it
(`MvPolynomial.exists_eq_C_mul_map_iff_forall_associated_map`): normalize one coefficient of `R`
to `1`; then each conjugate of the normalized polynomial is a constant multiple of it with the same
coefficient `1`, so it is fixed by the Galois group and has its coefficients in `k`.

So a polynomial `R` over `K` that is not a scalar multiple of a polynomial over `k` has a conjugate
`R' = map τ R` that is not associated to it. If `R` is irreducible, so is `R'`, of the same total
degree, and `R'` vanishes at every point of `k^σ` where `R` does, because `τ` fixes `k`
(`MvPolynomial.exists_irreducible_totalDegree_eq_not_associated`). This is how zero sets of
polynomials over the algebraic closure of a field `k` of characteristic zero are compared with the
`k`-points they contain: the `k`-points of the zero set of such an `R` lie in the zero set of two
non-associated irreducible polynomials.

## Main results

* `MvPolynomial.eval_comp_algebraMap_map_algEquiv`: the value of a conjugate `map τ R` at a point
  of `k^σ` is the conjugate of the value.
* `MvPolynomial.exists_eq_C_mul_map_iff_forall_associated_map`: a polynomial over `K` is a scalar
  multiple of one over `k` exactly when it is associated to all of its Galois conjugates.
* `MvPolynomial.exists_irreducible_totalDegree_eq_not_associated`: an irreducible polynomial that
  is not a scalar multiple of one over `k` has an irreducible conjugate of the same degree, not
  associated to it, that vanishes on its `k`-points.
-/

public section

namespace MvPolynomial

variable {σ k K : Type*}

section CommSemiring

variable [CommSemiring k] [CommSemiring K] [Algebra k K]

/-- The value of the conjugate `map τ R` of a polynomial under a `k`-algebra automorphism `τ` of
`K`, at a point of `k^σ`, is the image under `τ` of the value of `R` there. -/
theorem eval_comp_algebraMap_map_algEquiv (τ : K ≃ₐ[k] K) (R : MvPolynomial σ K) (x : σ → k) :
    eval (algebraMap k K ∘ x) (map (τ : K →+* K) R) = τ (eval (algebraMap k K ∘ x) R) := by
  rw [eval_map, eval, coe_eval₂Hom, ← RingHom.coe_coe τ, eval₂_comp_left, RingHom.comp_id]
  congr 1
  ext i
  simp

end CommSemiring

variable [Field k] [Field K] [Algebra k K]

/-- **Galois descent up to a scalar.** For a Galois extension `K / k`, possibly infinite, a
polynomial `R` over `K` is a scalar multiple of a polynomial with coefficients in `k` exactly when
it is associated to each of its Galois conjugates `map τ R`. -/
theorem exists_eq_C_mul_map_iff_forall_associated_map [IsGalois k K] {R : MvPolynomial σ K} :
    (∃ (c : K) (f : MvPolynomial σ k), R = C c * map (algebraMap k K) f) ↔
      ∀ τ : K ≃ₐ[k] K, Associated (map (τ : K →+* K) R) R := by
  constructor
  · rintro ⟨c, f, rfl⟩ τ
    have hτk : (τ : K →+* K).comp (algebraMap k K) = algebraMap k K := RingHom.ext τ.commutes
    rw [map_mul, map_C, map_map, hτk, RingHom.coe_coe]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hτc : τ c ≠ 0 := by simpa using hc
      rw [show C (τ c) = C (τ c / c) * C c by rw [← C_mul, div_mul_cancel₀ _ hc], mul_assoc]
      exact associated_unit_mul_left _ _ ((div_ne_zero hτc hc).isUnit.map C)
  · intro h
    rcases eq_or_ne R 0 with rfl | hR
    · exact ⟨0, 0, by simp⟩
    obtain ⟨m, hm⟩ := exists_coeff_ne_zero hR
    -- Every conjugate is `R` times a nonzero constant, so the coefficients of `R` divided by
    -- `R.coeff m` are fixed by the Galois group.
    have hfix (n : σ →₀ ℕ) (τ : K ≃ₐ[k] K) :
        τ ((R.coeff m)⁻¹ * R.coeff n) = (R.coeff m)⁻¹ * R.coeff n := by
      obtain ⟨u, hu⟩ := h τ
      obtain ⟨c, -, hc⟩ := (isUnit_iff_eq_C_of_isReduced (R := K)).mp u.isUnit
      have hcoeff (n : σ →₀ ℕ) : c * τ (R.coeff n) = R.coeff n := by
        simpa [hc, mul_comm _ (C c), coeff_C_mul, coeff_map] using
          congrArg (fun p ↦ p.coeff n) hu
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hm (by simpa using (hcoeff m).symm)
      rw [map_mul, map_inv₀, eq_div_of_mul_eq hc0 ((mul_comm _ _).trans (hcoeff n)),
        eq_div_of_mul_eq hc0 ((mul_comm _ _).trans (hcoeff m))]
      field_simp
    obtain ⟨f, hf⟩ : C (R.coeff m)⁻¹ * R ∈ Set.range (map (algebraMap k K)) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro y hy
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hy
      rw [coeff_C_mul]
      exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr (hfix n)
    exact ⟨R.coeff m, f, by rw [hf, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hm, C_1, one_mul]⟩

/-- **A conjugate factor.** Let `K / k` be a Galois extension and `R` an irreducible polynomial
over `K` that is not a scalar multiple of a polynomial with coefficients in `k`. Then there is an
irreducible polynomial `R'` over `K` of the same total degree, not associated to `R`, that vanishes
at every point of `k^σ` at which `R` vanishes. It is a Galois conjugate of `R`. -/
theorem exists_irreducible_totalDegree_eq_not_associated [IsGalois k K] {R : MvPolynomial σ K}
    (hR : Irreducible R)
    (hdesc : ∀ (c : K) (f : MvPolynomial σ k), R ≠ C c * map (algebraMap k K) f) :
    ∃ R' : MvPolynomial σ K, Irreducible R' ∧ R'.totalDegree = R.totalDegree ∧
      ¬Associated R' R ∧
        ∀ x : σ → k, eval (algebraMap k K ∘ x) R = 0 → eval (algebraMap k K ∘ x) R' = 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : K ≃ₐ[k] K, ¬Associated (map (τ : K →+* K) R) R := by
    by_contra! h
    obtain ⟨c, f, hcf⟩ := exists_eq_C_mul_map_iff_forall_associated_map.mpr h
    exact hdesc c f hcf
  refine ⟨map (τ : K →+* K) R, ?_, totalDegree_map_of_injective R τ.injective, hτ, fun x hx ↦ ?_⟩
  · simpa [mapEquiv_apply] using hR.map (mapEquiv σ (τ : K ≃+* K))
  · rw [eval_comp_algebraMap_map_algEquiv, hx, map_zero]

end MvPolynomial
