/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import TauCeti.RingTheory.MvPowerSeries.Primitive.Iterate
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Derivative
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.VariableProjection

/-!
# Images of iterated partial derivatives on closed polydiscs

For an ultrametric normed commutative `ℚ`-algebra, a restricted series belongs to the image
of `∂ᵢᵏ` exactly when its iterated formal primitive is restricted at the **same** polyradius.
The image contains the polynomials and is therefore dense in the Gauss norm.

Over a `p`-adic field the image is proper for every positive order on the closed unit disc.
Indeed, the formal sum of the monomials `Xᵢ^(p^m)` has restricted derivative, but integrating
back gives coefficients equal to one at arbitrarily high degrees. This explains why one
cannot invert the partial theta operator on the whole target by discarding its polynomial
kernel. The obstruction also works over nonreduced coefficient algebras in which the powers
of `p` tend to zero.

## References

* K. Buzzard, *On p-adic families of automorphic forms*, §7, for the theta operator.
-/

public section

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries Filter
open scoped Topology

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R]
  {c : σ → ℝ} [∀ i, Fact (0 < c i)]

/-- A restricted series admits a restricted `k`-fold primitive in `Xᵢ` precisely when the
canonical formal primitive with all terms of degree below `k` in `Xᵢ` set to zero is restricted. -/
theorem mem_range_iterate_restrictedPDeriv_iff [Algebra ℚ R] {i : σ} {k : ℕ}
    {f : IsRestricted.subring (R := R) c} :
    f ∈ Set.range (restrictedPDeriv i)^[k] ↔
      IsRestricted c ((primitive i)^[k] (f : MvPowerSeries σ R)) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [coe_iterate_restrictedPDeriv, iterate_primitive_iterate_pderiv,
      ← coe_restrictedFilterSupport]
    exact Subtype.property _
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    rw [coe_iterate_restrictedPDeriv]
    exact Function.LeftInverse.iterate (pderiv_primitive i) k _

/-- Every iterated partial derivative has dense range for the Gauss norm, at any positive
polyradius. -/
theorem denseRange_iterate_restrictedPDeriv [Algebra ℚ R] (i : σ) (k : ℕ) :
    DenseRange (restrictedPDeriv (R := R) (c := c) i)^[k] := by
  let : Algebra ℚ≥0 R := ((algebraMap ℚ R).comp (algebraMap ℚ≥0 ℚ)).toAlgebra
  have h : Function.Semiconj (polynomialToRestricted (R := R) c)
      (MvPolynomial.pderiv i) (restrictedPDeriv i) :=
    fun p ↦ Subtype.ext (by simp [pderiv_coe])
  refine denseRange_polynomialToRestricted.mono ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := (MvPolynomial.pderiv_surjective i).iterate k p
  exact ⟨_, (h.iterate_right k q).symm⟩

-- A formal series with a restricted derivative and nondecaying coefficients along the
-- powers of p. Multiplying the derivative by Xᵢ keeps the exponents on the same support.
omit [IsUltrametricDist R] [∀ i, Fact (0 < c i)] in
private theorem exists_isRestricted_pderiv_coeff_powers {p : ℕ}
    (hp : IsTopologicallyNilpotent (p : R)) {i : σ} (hi : c i = 1) :
    ∃ g : MvPowerSeries σ R, IsRestricted c (pderiv i g) ∧
      ∀ m : ℕ, coeff (Finsupp.single i (p ^ m)) g = 1 := by
  classical
  let e := fun m : ℕ ↦ Finsupp.single i (p ^ m)
  let g : MvPowerSeries σ R := (Set.range e).indicator fun _ ↦ 1
  have hg (m : ℕ) : coeff (e m) g = 1 :=
    (coeff_apply g _).trans (Set.indicator_of_mem (Set.mem_range_self m) _)
  refine ⟨g, ?_, hg⟩
  rw [← isRestricted_X_mul_iff (hi ▸ one_ne_zero : c i ≠ 0)]
  have h : Tendsto (fun m : ℕ ↦ ‖(p : R) ^ m‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop, ← tendsto_zero_iff_norm_tendsto_zero]
    exact hp
  intro U hU
  refine eventually_cofinite.mpr (((eventually_cofinite.mp (h.eventually hU)).image e).subset
    fun t ht ↦ ?_)
  by_cases he : t ∈ Set.range e
  · obtain ⟨m, rfl⟩ := he
    refine ⟨m, fun hm ↦ ht ?_, rfl⟩
    simp only [coeff_X_mul_pderiv, hg]
    simpa [e, Finsupp.prod_single_index, hi] using hm
  · refine (ht ?_).elim
    have hzero : coeff t g = 0 := (coeff_apply g _).trans (Set.indicator_of_notMem he _)
    simpa [hzero] using mem_of_mem_nhds hU

omit [IsUltrametricDist R] [∀ i, Fact (0 < c i)] in
/-- Over a nontrivial normed commutative ring where the powers of a positive integer `p`
tend to zero, some restricted series has no restricted primitive in a variable of radius one.
The other radii are arbitrary. -/
theorem exists_isRestricted_not_exists_isRestricted_pderiv_eq [Nontrivial R] {p : ℕ}
    (hp₀ : 0 < p) (hp : IsTopologicallyNilpotent (p : R)) {i : σ} (hi : c i = 1) :
    ∃ f : MvPowerSeries σ R, IsRestricted c f ∧ ¬ ∃ g, IsRestricted c g ∧ pderiv i g = f := by
  by_contra! hs
  -- A primitive of Xᵢ^(p-1) already forces p to be a unit in R.
  have hu : IsUnit (p : R) := by
    let t := Finsupp.single i (p - 1)
    obtain ⟨u, -, hu⟩ := hs _ (isRestricted_monomial c t 1)
    have heq := congrArg (coeff t) hu
    rw [coeff_pderiv, coeff_monomial_same, ← Nat.cast_succ,
      Finsupp.single_eq_same, Nat.succ_eq_add_one, Nat.sub_add_cancel hp₀] at heq
    exact IsUnit.of_mul_eq_one_right _ heq
  have hp₁ : 1 < p := by
    refine lt_of_le_of_ne hp₀ (fun he ↦ ?_)
    subst p
    simp [IsTopologicallyNilpotent] at hp
  let e := fun m : ℕ ↦ Finsupp.single i (p ^ m)
  have he : Function.Injective e :=
    (Finsupp.single_injective i).comp (pow_right_strictMono₀ hp₁).injective
  obtain ⟨g, hd, hg⟩ := exists_isRestricted_pderiv_coeff_powers hp hi
  obtain ⟨f, hf, hfg⟩ := hs _ hd
  -- Every primitive agrees with g at these positive exponents, contradicting decay.
  have hlim := hf.comp he.tendsto_cofinite
  have hpos := norm_pos_iff.mpr (one_ne_zero : (1 : R) ≠ 0)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  have heq := congrArg (fun u ↦ coeff (e m) (X i * u)) hfg
  simp only [coeff_X_mul_pderiv, e, Finsupp.single_eq_same,
    Nat.cast_pow, hg] at heq
  have hf' : coeff (e m) f = 1 := (hu.pow m).mul_right_inj.mp heq
  simp only [Function.comp_apply, hf'] at hm
  simp [e, Finsupp.prod_single_index, hi] at hm

/-- Over a nontrivial ultrametric normed commutative ring where the powers of a positive
integer `p` tend to zero, no positive iterate of the partial derivative in a unit-radius
variable is surjective. This applies in particular over every normed extension of `ℚ_p`. -/
theorem not_surjective_iterate_restrictedPDeriv [Nontrivial R] {p : ℕ}
    (hp₀ : 0 < p) (hp : IsTopologicallyNilpotent (p : R)) {i : σ} (hi : c i = 1)
    {k : ℕ} (hk : 0 < k) :
    ¬ Function.Surjective (restrictedPDeriv (R := R) (c := c) i)^[k] := by
  intro h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hs : Function.Surjective (restrictedPDeriv (R := R) (c := c) i) := by
    rw [Function.iterate_succ'] at h
    exact h.of_comp
  obtain ⟨f, hf, hno⟩ := exists_isRestricted_not_exists_isRestricted_pderiv_eq hp₀ hp hi
  obtain ⟨g, hg⟩ := hs ⟨f, hf⟩
  exact hno ⟨g, g.property, by simpa only [coe_restrictedPDeriv] using Subtype.ext_iff.mp hg⟩

end TauCeti.MvPowerSeries
