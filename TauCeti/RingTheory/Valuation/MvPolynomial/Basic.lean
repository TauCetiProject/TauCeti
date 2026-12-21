/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.Integers

/-!
# Valuations of multivariate polynomials over valued fields

Over a valued field `(K, v)` with valuation subring `V = v.valuationSubring`, every multivariate
polynomial `q : MvPolynomial σ K` can be rescaled as `q = c • g.map (algebraMap V K)` where `g`
has coefficients in `V` and nonzero reduction modulo the maximal ideal of `V`.

When the residue field of `V` is infinite, finitely many nonzero polynomials over the residue field
have a common nonvanishing point, which lifts to an integral point `y : σ → V` at which each of
finitely many multivariate polynomials over `K` attains a value at least as large as all of its
coefficients. This is the non-archimedean equality between the Gauss valuation and the supremum
valuation on the unit polydisc.

## Main results

* `Valuation.exists_eq_smul_map_valuationSubring`: every multivariate polynomial over a valued
  field is a scalar multiple of an integral polynomial with nonzero reduction in the residue field.
* `Valuation.exists_val_coeff_le_val_eval`: over a valued field with infinite residue field, there
  is an integral point at which each of finitely many multivariate polynomials takes a value at
  least as large as all of its coefficients.

## References

* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, Springer, 1984: equality of the
  Gauss norm and the supremum norm on the unit polydisc.
-/

public section

namespace Valuation

open MvPolynomial IsLocalRing

variable {K σ Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Every multivariate polynomial `q` over a valued field `(K, v)` can be written as
`q = c • g.map (algebraMap v.valuationSubring K)` for some scalar `c : K` and integral polynomial
`g : MvPolynomial σ v.valuationSubring` whose reduction to the residue field is nonzero. -/
theorem exists_eq_smul_map_valuationSubring (v : Valuation K Γ₀) (q : MvPolynomial σ K) :
    ∃ (c : K) (g : MvPolynomial σ v.valuationSubring),
      MvPolynomial.map (residue v.valuationSubring) g ≠ 0 ∧
        q = c • g.map (algebraMap v.valuationSubring K) := by
  classical
  set V : ValuationSubring K := v.valuationSubring
  obtain ⟨k, hk⟩ : ∃ k : σ →₀ ℕ, ∀ m ∈ q.support,
      V.valuation (q.coeff m) ≤ V.valuation (q.coeff k) :=
    Set.exists_upper_bound_image q.support (V.valuation ∘ q.coeff) (Set.toFinite _)
  have hdvd : ∀ m ∈ q.support, ∃ w : V, (w : K) * q.coeff k = q.coeff m :=
    fun m hm ↦ (V.valuation_le_iff _ _).mp (hk m hm)
  choose! w hw using hdvd
  let g : MvPolynomial σ V := monomial k 1 + ∑ d ∈ q.support.erase k, monomial d (w d)
  have hcoeff (d : σ →₀ ℕ) :
      g.coeff d = if k = d then 1 else if d ∈ q.support then w d else 0 := by
    obtain rfl | hkd := eq_or_ne k d <;> simp [g, coeff_monomial, eq_comm, *]
  refine ⟨q.coeff k, g, ne_of_apply_ne (·.coeff k) (by simp [coeff_map, hcoeff]), ?_⟩
  ext d
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, coeff_map, hcoeff]
  split_ifs with hkd hd
  · simp [hkd]
  · simp [← hw d hd, mul_comm]
  · simpa using hd

/-- Over a valued field `(K, v)` with infinite residue field, there is an integral point
`y : σ → v.valuationSubring` at which each of finitely many multivariate polynomials `f i` takes a
value at least as large as all of its coefficients.

Adapted from `New.exists_val_coeff_le_val_eval` in `grh/src/Lib/General/Algebra/SeriesBounds.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_val_coeff_le_val_eval {ι : Type*} [Finite ι] (v : Valuation K Γ₀)
    [Infinite (ResidueField v.valuationSubring)] (f : ι → MvPolynomial σ K) :
    ∃ y : σ → v.valuationSubring,
      ∀ (i : ι) (m : σ →₀ ℕ),
        v ((f i).coeff m) ≤ v (eval (algebraMap v.valuationSubring K ∘ y) (f i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set V : ValuationSubring K := v.valuationSubring
  choose c g hg hfg using fun i : ι ↦ exists_eq_smul_map_valuationSubring v (f i)
  obtain ⟨y₀, hy₀⟩ :
      ∃ y₀ : σ → ResidueField V,
        eval y₀ (∏ i : ι, MvPolynomial.map (residue V) (g i)) ≠ eval y₀ 0 :=
    not_forall.mp fun heq ↦
      Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hg i) (MvPolynomial.funext heq)
  obtain ⟨y, rfl⟩ : ∃ y : σ → V, residue V ∘ y = y₀ := residue_surjective.comp_left y₀
  have hunit (i : ι) : IsUnit (eval y (g i)) := by
    rw [map_prod, map_zero, Finset.prod_ne_zero_iff] at hy₀
    rw [← residue_ne_zero_iff_isUnit]
    simpa [eval_map, ← eval₂_comp] using hy₀ i (Finset.mem_univ i)
  refine ⟨y, fun i m ↦ ?_⟩
  have hle : v (algebraMap V K ((g i).coeff m)) ≤ v (algebraMap V K (eval y (g i))) :=
    (Valuation.integer.integers v).le_of_dvd (hunit i).dvd
  rw [hfg i, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, coeff_map,
    map_mul, map_mul, eval_C, eval_map, ← eval₂_comp, map_mul]
  gcongr

end Valuation
