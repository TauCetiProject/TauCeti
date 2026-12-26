/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Polynomial.Comp.Descent
import TauCeti.Algebra.Polynomial.Comp.Translation
import TauCeti.Algebra.Polynomial.Comp.XPow
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Descent of Dickson polynomials along a homomorphism of fields

Let `φ : F → L` be a homomorphism of fields, and write `D_m(X, a)` for the Dickson polynomial
`dickson 1 a m` of the first kind. If a polynomial `p` over `F` becomes, over `L`, a Dickson
polynomial up to polynomials of degree one, and its degree `m` is nonzero in `F`, then it has
this form over `F`.

If `m ≥ 3` and the inner polynomial is a translation, then the three highest coefficients of `p`
determine the translation and the parameter. In `D_m(X, a)` the coefficient of `X ^ (m - 1)`
vanishes, so the translation comes from `F`, and the coefficient of `X ^ (m - 2)` is `-m a`, so the
parameter comes from `F`. An inner scaling is moved to the outside by homogeneity,
`D_m(k X, k ^ 2 a) = k ^ m D_m(X, a)`. For `m = 1` and `m = 2` the polynomial `D_m(X, a)` is `X ^ m`
up to an outer translation, and the descent of powers applies.

## Main results

* `Polynomial.exists_map_eq_of_map_eq_comp_dickson`: the parameter of a Dickson polynomial descends,
  for `m ≥ 3` nonzero in `F` and an outer polynomial of degree one.
* `Polynomial.exists_eq_comp_dickson_comp_X_add_C_of_map_eq`: if the inner linear map is a
  translation, and `m ≥ 3` is nonzero in `F`, then the translation, the parameter and the outer
  linear map all descend.
* `Polynomial.exists_eq_comp_dickson_comp_of_map_eq`: a polynomial over `F` that is a Dickson
  polynomial `D_m(X, a)` up to linear maps over `L` is so over `F`, for `m` nonzero in `F`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Lemma 2, pp. 25–27.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/DicksonFactor.lean`, is a prior formalization of the descent for an inner
  translation. It also finds the translation and the parameter from the three highest coefficients.
-/

public section

namespace Polynomial

variable {F L : Type*} [Field F] [Field L] {φ : F →+* L} {p : F[X]} {m : ℕ}

/-- **The parameter of a Dickson polynomial descends**: if the image of `p` over `L` is
`w ∘ D_m(X, x)` with `w` of degree one, where `m ≥ 3` is nonzero in `F`, then `x` comes from `F`.
For `m = 2` this fails, as `D_2(X, x) = X ^ 2 - 2 x` is `X ^ 2` up to a translation. -/
theorem exists_map_eq_of_map_eq_comp_dickson {w : L[X]} {x : L} (hw : w.natDegree = 1)
    (hm : 3 ≤ m) (hmF : (m : F) ≠ 0) (h : p.map φ = w.comp (dickson 1 x m)) : ∃ e, φ e = x := by
  obtain ⟨c, hc, d, rfl⟩ := natDegree_eq_one.mp hw
  have hcoeff (j : ℕ) (hj : j ≠ 0) : φ (p.coeff j) = c * (dickson 1 x m).coeff j := by
    rw [← coeff_map, h]
    simp [coeff_C, hj]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
  have hmL : ((j + 2 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast φ]
    exact (_root_.map_ne_zero φ).mpr hmF
  -- the parameter is a quotient of the coefficients of `X ^ j` and `X ^ (j + 2)`
  have hc₁ : φ (p.coeff (j + 2)) = c := by
    rw [hcoeff _ (by omega), coeff_dickson_self 1 x (by omega), mul_one]
  have hc₂ : φ (p.coeff j) = -(c * ((j + 2 : ℕ) * x)) := by
    rw [hcoeff _ (by omega), coeff_dickson_add_two]
    push_cast
    ring
  refine ⟨-p.coeff j / ((j + 2 : ℕ) * p.coeff (j + 2)), ?_⟩
  rw [map_div₀, map_neg, map_mul, map_natCast, hc₁, hc₂, div_eq_iff (mul_ne_zero hmL hc)]
  ring

/-- **Descent of a Dickson polynomial with an inner translation**: if the image of `p` over `L` is
`w ∘ D_m(X, x) ∘ (X + β)` with `w` of degree one, where `m ≥ 3` is nonzero in `F`, then `w`, `x` and
`β` come from `F`, and `p` is the corresponding composite over `F`. -/
theorem exists_eq_comp_dickson_comp_X_add_C_of_map_eq {w : L[X]} {x β : L}
    (hw : w.natDegree = 1) (hm : 3 ≤ m) (hmF : (m : F) ≠ 0)
    (h : p.map φ = w.comp ((dickson 1 x m).comp (X + C β))) :
    ∃ (u : F[X]) (e b : F), u.map φ = w ∧ φ e = x ∧ φ b = β ∧
      p = u.comp ((dickson 1 e m).comp (X + C b)) := by
  have hdeg : p.natDegree = m := by
    rw [← natDegree_map φ, h, natDegree_comp, natDegree_comp, hw, natDegree_dickson,
      natDegree_X_add_C, one_mul, mul_one]
  obtain ⟨b, rfl⟩ := exists_map_eq_of_map_eq_comp_comp_X_add_C (by rwa [hdeg])
    (by rw [natDegree_dickson]; omega) (nextCoeff_dickson 1 x m) h
  obtain ⟨e, rfl⟩ := exists_map_eq_of_map_eq_comp_dickson (φ := φ) (p := p.comp (X - C b))
    (x := x) hw hm hmF (by
      rw [map_comp, h, comp_assoc, comp_assoc]
      simp)
  obtain ⟨u, rfl, hp⟩ := exists_eq_comp_of_map_eq_comp_map (φ := φ) (p := p)
    (q := (dickson 1 e m).comp (X + C b)) (u := w) (by simp [natDegree_comp]; omega)
    (by rw [h, map_comp, map_dickson]; simp)
  exact ⟨u, e, b, rfl, rfl, rfl, hp⟩

/-- **Dickson polynomials up to linear maps descend**: let `φ : F → L` be a homomorphism of fields
and `m` nonzero in `F`. If the image of `p` over `L` is `u ∘ D_m(X, a) ∘ v` with `u` and `v` of
degree one, then `p` has this form over `F`, with a parameter in `F`. -/
theorem exists_eq_comp_dickson_comp_of_map_eq {u v : L[X]} {a : L} (hu : u.natDegree = 1)
    (hv : v.natDegree = 1) (hmF : (m : F) ≠ 0) (h : p.map φ = u.comp ((dickson 1 a m).comp v)) :
    ∃ (u' v' : F[X]) (e : F), u'.natDegree = 1 ∧ v'.natDegree = 1 ∧
      p = u'.comp ((dickson 1 e m).comp v') := by
  rcases lt_or_ge m 3 with hm | hm
  · -- for `m = 1, 2`, the polynomial `D_m(X, a)` is `X ^ m` up to a translation
    obtain ⟨c, hc⟩ : ∃ c, dickson 1 a m = (X - C c : L[X]).comp (X ^ m) := by
      interval_cases m
      · simp at hmF
      · exact ⟨0, by simp⟩
      · refine ⟨a + a, ?_⟩
        rw [dickson_two, sub_comp, X_comp, C_comp, C_add]
        push_cast
        ring
    have h₀ : dickson 1 (0 : F) m = X ^ m := by
      interval_cases m
      · simp at hmF
      · simp
      · simp [sq]
    obtain ⟨u', v', hu', hv', hp⟩ := exists_eq_comp_X_pow_comp_of_map_eq (φ := φ) (p := p)
      (u := u.comp (X - C c)) (by rw [natDegree_comp, hu, natDegree_X_sub_C]) hv hmF
      (by rw [h, hc]; simp only [comp_assoc])
    exact ⟨u', v', 0, hu', hv', by rwa [h₀]⟩
  -- write `v = k (X + β)` and `a = k ^ 2 x`, and move the scaling by `k` to the outside
  obtain ⟨k, hk, β, rfl⟩ := exists_eq_C_mul_X_add_C_of_natDegree_eq_one hv
  obtain ⟨x, rfl⟩ : ∃ x, a = k ^ 2 * x := ⟨a / k ^ 2, by field_simp⟩
  have hw : (u.comp (C (k ^ m) * X)).natDegree = 1 := by
    rw [natDegree_comp, hu, natDegree_C_mul_X _ (pow_ne_zero m hk)]
  obtain ⟨u', e, b, hu', -, -, hp⟩ := exists_eq_comp_dickson_comp_X_add_C_of_map_eq
    (φ := φ) (p := p) (x := x) (β := β) hw hm hmF (by
      rw [h, dickson_sq_mul_comp_C_mul]
      simp only [comp_assoc, mul_comp, C_comp, X_comp])
  exact ⟨u', X + C b, e, by rw [← natDegree_map φ, hu', hw], natDegree_X_add_C b, hp⟩

end Polynomial
