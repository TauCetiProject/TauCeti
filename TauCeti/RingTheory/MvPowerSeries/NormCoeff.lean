/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Finsupp.WellFounded
import TauCeti.Algebra.Order.Antidiag.Finsupp.Basic
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# Geometric coefficient bounds for multivariate power series

Over an ultrametric seminormed ring, fix nonnegative rates `s : σ → ℝ` and consider power series
whose coefficients decay geometrically at these rates,

```text
‖coeff t f‖ ≤ a * ∏ i, s i ^ t i      for every exponent t.
```

For positive rates this says that the Gauss norm of `f` at the polyradii `s⁻¹` is at most `a`; the
rates may also vanish, which no Gauss norm at a finite radius expresses. Such bounds are
submultiplicative: each coefficient of a product is a finite sum of products of coefficients, and
the ultrametric inequality bounds it by its largest term. The same recursion bounds the inverse of
a series whose constant coefficient is a unit `u`: if `‖u⁻¹‖ ‖coeff t φ‖ ≤ ∏ i, s i ^ t i` for
every `t ≠ 0`, then the coefficients of the inverse `invOfUnit φ u` are bounded by
`‖u⁻¹‖ ∏ i, s i ^ t i`.

The ultrametric inequality also selects a term: for a nonempty finite product, a lower bound on
the norm of its coefficient at `γ` is a lower bound on the product of the norms of coefficients of
the factors at exponents adding up to `γ`.

These bounds control the matrix coefficients of substitution operators on Tate algebras, such as
the slash operators of Möbius transformations acting on the coefficient modules of `p`-adic
families of automorphic forms.

## Main results

* `MvPowerSeries.prod_pow_nonneg`: the rate `∏ i, s i ^ t i` is nonnegative, and
  `MvPowerSeries.nonneg_of_forall_prod_pow_nonneg` for the converse.
* `MvPowerSeries.prod_pow_add`: the rate is multiplicative in the exponent.
* `MvPowerSeries.prod_pow_single`: the rate of the exponent `single i n` is `s i ^ n`.
* `MvPowerSeries.norm_coeff_monomial_le_prod_pow`: the bound of a monomial.
* `MvPowerSeries.norm_coeff_mul_le_mul_prod_pow`: the bounds multiply under multiplication.
* `MvPowerSeries.norm_coeff_pow_le_pow_mul_prod_pow` and
  `MvPowerSeries.norm_coeff_prod_le_prod_mul_prod_pow`: the bounds of powers and finite products.
* `MvPowerSeries.norm_coeff_invOfUnit_le_mul_prod_pow`: the bound of an inverse.
* `MvPowerSeries.norm_coeff_mul_le_prod_pow`, `MvPowerSeries.norm_coeff_pow_le_prod_pow`,
  `MvPowerSeries.norm_coeff_prod_le_prod_pow` and `MvPowerSeries.norm_coeff_invOfUnit_le_prod_pow`:
  the same bounds for the unit bound `a = 1`.
* `MvPowerSeries.norm_coeff_mul_prod_pow_le_one`: integral coefficients are preserved by
  multiplication by a finite product of powers of integral series, using `Submonoid.prod_mem`.
* `MvPowerSeries.norm_coeff_mul_le_mul`, `MvPowerSeries.norm_coeff_pow_le_one`: uniform
  coefficient bounds multiply.
* `MvPowerSeries.norm_coeff_map_le_of_C_dvd`: divisibility by a constant gives a uniform bound
  after mapping coefficients into the closed unit ball of a seminormed ring.
* `MvPowerSeries.norm_coeff_X_le_one` and `MvPowerSeries.norm_coeff_pderiv_le`: the variables have
  coefficients in the closed unit ball, and a partial derivative keeps a uniform bound.
* `TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod`: for a nonempty finite product, a
  lower bound on the norm of a coefficient is a lower bound on the product of the norms of
  coefficients of the factors at exponents adding up to the same exponent.

## References

* `TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod` adapts the witness extraction in
  `New.CMLattice.leastValLE_of_copySubst` in `src/New/Derivatives/Sharpness/LeastValuation.lean`
  of <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, stated there
  over `ℂ_[p]` for products of substitutions of copies; here the factors are arbitrary series over
  every ultrametric seminormed commutative ring.
-/

public section

namespace MvPowerSeries

open Finset

variable {σ R : Type*}

/-- The geometric rate `∏ i, s i ^ t i` of nonnegative rates `s` is nonnegative. -/
theorem prod_pow_nonneg {s : σ → ℝ} (hs : ∀ i, 0 ≤ s i) (t : σ →₀ ℕ) :
    0 ≤ t.prod (s · ^ ·) := by
  rw [Finsupp.prod]
  exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (hs i) _

/-- The weights of exponents are multiplicative. -/
theorem prod_pow_add {c : σ → ℝ} (s t : σ →₀ ℕ) :
    (s + t).prod (c · ^ ·) = s.prod (c · ^ ·) * t.prod (c · ^ ·) :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

/-- The rate of the exponent `single i n`, i.e. of the monomial `Xᵢ ^ n`, is `s i ^ n`. -/
theorem prod_pow_single {s : σ → ℝ} (i : σ) (n : ℕ) :
    (Finsupp.single i n).prod (s · ^ ·) = s i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

/-- If the geometric rate `∏ i, s i ^ t i` is nonnegative for every `t ≠ 0`, then so is every
`s i`. -/
theorem nonneg_of_forall_prod_pow_nonneg {s : σ → ℝ}
    (h : ∀ t : σ →₀ ℕ, t ≠ 0 → 0 ≤ t.prod (s · ^ ·)) (i : σ) : 0 ≤ s i := by
  simpa [prod_pow_single] using h (Finsupp.single i 1) (by simp)

/-- Divisibility by `C π` bounds the coefficients after mapping to a seminormed ring,
provided the coefficient homomorphism takes values in the closed unit ball. -/
theorem norm_coeff_map_le_of_C_dvd {η R K : Type*} [Semiring R] [SeminormedRing K]
    (f : R →+* K) (hf : ∀ u, ‖f u‖ ≤ 1) {π : R} {F : MvPowerSeries η R}
    (h : C π ∣ F) (d : η →₀ ℕ) : ‖coeff d (map f F)‖ ≤ ‖f π‖ := by
  obtain ⟨u, hu⟩ := (C_dvd_iff_dvd_coeff _ _).mp h d
  rw [coeff_map, hu, map_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hf u))

section Ring

variable [SeminormedRing R] [IsUltrametricDist R] {s : σ → ℝ}

/-- **Geometric coefficient bounds are submultiplicative.** If the coefficients of `f` and `g`
are bounded by `a * ∏ i, s i ^ t i` and `b * ∏ i, s i ^ t i`, those of `f * g` are bounded by
`a * b * ∏ i, s i ^ t i`. -/
theorem norm_coeff_mul_le_mul_prod_pow {f g : MvPowerSeries σ R} {a b : ℝ}
    (hf : ∀ t, ‖coeff t f‖ ≤ a * t.prod (s · ^ ·)) (hg : ∀ t, ‖coeff t g‖ ≤ b * t.prod (s · ^ ·))
    (t : σ →₀ ℕ) : ‖coeff t (f * g)‖ ≤ a * b * t.prod (s · ^ ·) := by
  classical
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, t), by simp⟩ fun x hx ↦ ?_
  rw [← mem_antidiagonal.mp hx, prod_pow_add, mul_mul_mul_comm]
  exact norm_mul_le_of_le (hf x.1) (hg x.2)

/-- The unit case of `MvPowerSeries.norm_coeff_mul_le_mul_prod_pow`: if the coefficients of `f`
and `g` are bounded by `∏ i, s i ^ t i`, so are those of `f * g`. -/
theorem norm_coeff_mul_le_prod_pow {f g : MvPowerSeries σ R}
    (hf : ∀ t, ‖coeff t f‖ ≤ t.prod (s · ^ ·)) (hg : ∀ t, ‖coeff t g‖ ≤ t.prod (s · ^ ·))
    (t : σ →₀ ℕ) : ‖coeff t (f * g)‖ ≤ t.prod (s · ^ ·) := by
  simpa only [one_mul] using norm_coeff_mul_le_mul_prod_pow (a := 1) (b := 1)
    (fun t ↦ (one_mul _).trans_ge (hf t)) (fun t ↦ (one_mul _).trans_ge (hg t)) t

/-- **Uniform coefficient bounds multiply.** If the coefficients of `f` and `g` have norm at most
`a` and `b`, those of `f * g` have norm at most `a * b`. -/
theorem norm_coeff_mul_le_mul {f g : MvPowerSeries σ R} {a b : ℝ} (hf : ∀ t, ‖coeff t f‖ ≤ a)
    (hg : ∀ t, ‖coeff t g‖ ≤ b) (t : σ →₀ ℕ) : ‖coeff t (f * g)‖ ≤ a * b := by
  simpa using norm_coeff_mul_le_mul_prod_pow (s := fun _ ↦ (1 : ℝ)) (fun t ↦ by simpa using hf t)
    (fun t ↦ by simpa using hg t) t

omit [IsUltrametricDist R] in
/-- A monomial `x Xᵉ` with `‖x‖ ≤ ∏ i, s i ^ e i` has the geometric coefficient bound
`∏ i, s i ^ t i`. -/
theorem norm_coeff_monomial_le_prod_pow (hs : ∀ i, 0 ≤ s i) {e : σ →₀ ℕ} {x : R}
    (hx : ‖x‖ ≤ e.prod (s · ^ ·)) (t : σ →₀ ℕ) :
    ‖coeff t (monomial e x)‖ ≤ t.prod (s · ^ ·) := by
  classical
  rw [coeff_monomial]
  split_ifs with ht
  · exact ht ▸ hx
  · rw [norm_zero]
    exact prod_pow_nonneg hs t

variable [NormOneClass R]

omit [IsUltrametricDist R] in
/-- The constant series `1` has the geometric coefficient bound `∏ i, s i ^ t i`. -/
theorem norm_coeff_one_le_prod_pow (hs : ∀ i, 0 ≤ s i) (t : σ →₀ ℕ) :
    ‖coeff t (1 : MvPowerSeries σ R)‖ ≤ t.prod (s · ^ ·) := by
  classical
  rw [coeff_one]
  split_ifs with ht
  · simp [ht]
  · rw [norm_zero]
    exact prod_pow_nonneg hs t

/-- Raising a series to the `n`-th power raises its geometric coefficient bound `a` to `a ^ n`. -/
theorem norm_coeff_pow_le_pow_mul_prod_pow (hs : ∀ i, 0 ≤ s i) {f : MvPowerSeries σ R} {a : ℝ}
    (hf : ∀ t, ‖coeff t f‖ ≤ a * t.prod (s · ^ ·)) (n : ℕ) (t : σ →₀ ℕ) :
    ‖coeff t (f ^ n)‖ ≤ a ^ n * t.prod (s · ^ ·) := by
  induction n generalizing t with
  | zero => simpa using norm_coeff_one_le_prod_pow hs t
  | succ n ih => simpa only [pow_succ] using norm_coeff_mul_le_mul_prod_pow ih hf t

/-- The unit case of `MvPowerSeries.norm_coeff_pow_le_pow_mul_prod_pow`: if the coefficients of
`f` are bounded by `∏ i, s i ^ t i`, so are those of `f ^ n`. -/
theorem norm_coeff_pow_le_prod_pow {f : MvPowerSeries σ R}
    (hf : ∀ t, ‖coeff t f‖ ≤ t.prod (s · ^ ·)) (n : ℕ) (t : σ →₀ ℕ) :
    ‖coeff t (f ^ n)‖ ≤ t.prod (s · ^ ·) := by
  have hs := nonneg_of_forall_prod_pow_nonneg fun t _ ↦ (norm_nonneg _).trans (hf t)
  simpa only [one_pow, one_mul] using norm_coeff_pow_le_pow_mul_prod_pow hs (a := 1)
    (fun t ↦ (one_mul _).trans_ge (hf t)) n t

/-- If the coefficients of `f` have norm at most `1`, so do those of `f ^ n`. -/
theorem norm_coeff_pow_le_one {f : MvPowerSeries σ R} (hf : ∀ t, ‖coeff t f‖ ≤ 1) (n : ℕ)
    (t : σ →₀ ℕ) : ‖coeff t (f ^ n)‖ ≤ 1 := by
  simpa using norm_coeff_pow_le_prod_pow (s := fun _ ↦ (1 : ℝ))
    (fun t ↦ by simpa using hf t) n t

omit [IsUltrametricDist R] in
/-- The coefficients of a variable `X i` have norm at most `1`. -/
theorem norm_coeff_X_le_one (i : σ) (t : σ →₀ ℕ) : ‖coeff t (X i : MvPowerSeries σ R)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end Ring

section CommRing

variable [SeminormedCommRing R] [IsUltrametricDist R]

/-- An integral series `P` stays integral after multiplication by a finite product of powers of
integral series. Here integrality means all coefficient norms are at most one. -/
theorem norm_coeff_mul_prod_pow_le_one (P : MvPowerSeries σ R)
    {ι : Type*} {S : Finset ι} {f : ι → MvPowerSeries σ R} (m : ι → ℕ)
    (hP : ∀ d, ‖coeff d P‖ ≤ 1) (hf : ∀ i ∈ S, ∀ d, ‖coeff d (f i)‖ ≤ 1) :
    ∀ d, ‖coeff d (P * ∏ i ∈ S, f i ^ m i)‖ ≤ 1 := by
  let Preserves (Q : MvPowerSeries σ R) :=
    ∀ B : MvPowerSeries σ R, (∀ d, ‖coeff d B‖ ≤ 1) → ∀ d, ‖coeff d (B * Q)‖ ≤ 1
  let M : Submonoid (MvPowerSeries σ R) :=
    { carrier := {Q | Preserves Q}
      one_mem' := fun B hB d ↦ by simpa only [mul_one] using hB d
      mul_mem' := fun h₁ h₂ B hB d ↦ by simpa only [mul_assoc] using h₂ (B * _) (h₁ B hB) d }
  have mem_M (Q : MvPowerSeries σ R) : Q ∈ M ↔ Preserves Q := Iff.rfl
  have hf_mem (i : ι) (hi : i ∈ S) : f i ∈ M := (mem_M _).mpr fun B hB d ↦ by
    simpa only [mul_one] using norm_coeff_mul_le_mul hB (hf i hi) d
  have hprod : (∏ i ∈ S, f i ^ m i) ∈ M :=
    M.prod_mem fun i hi ↦ M.pow_mem (hf_mem i hi) (m i)
  exact (mem_M _).mp hprod P hP

variable [NormOneClass R] {s : σ → ℝ}

/-- A finite product of series has the product of their geometric coefficient bounds as its
geometric coefficient bound. -/
theorem norm_coeff_prod_le_prod_mul_prod_pow {ι : Type*} (hs : ∀ i, 0 ≤ s i) (S : Finset ι)
    {f : ι → MvPowerSeries σ R} {a : ι → ℝ}
    (hf : ∀ j ∈ S, ∀ t, ‖coeff t (f j)‖ ≤ a j * t.prod (s · ^ ·)) (t : σ →₀ ℕ) :
    ‖coeff t (∏ j ∈ S, f j)‖ ≤ (∏ j ∈ S, a j) * t.prod (s · ^ ·) := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty => simpa using norm_coeff_one_le_prod_pow hs t
  | insert j S hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact norm_coeff_mul_le_mul_prod_pow (hf j (mem_insert_self j S))
      (ih fun j' hj' ↦ hf j' (mem_insert_of_mem hj')) t

/-- The unit case of `MvPowerSeries.norm_coeff_prod_le_prod_mul_prod_pow`: if the coefficients of
each `f j` are bounded by `∏ i, s i ^ t i`, so are those of `∏ j ∈ S, f j`. -/
theorem norm_coeff_prod_le_prod_pow {ι : Type*} (hs : ∀ i, 0 ≤ s i) (S : Finset ι)
    {f : ι → MvPowerSeries σ R} (hf : ∀ j ∈ S, ∀ t, ‖coeff t (f j)‖ ≤ t.prod (s · ^ ·))
    (t : σ →₀ ℕ) : ‖coeff t (∏ j ∈ S, f j)‖ ≤ t.prod (s · ^ ·) := by
  simpa only [prod_const_one, one_mul] using norm_coeff_prod_le_prod_mul_prod_pow hs S
    (a := fun _ ↦ 1) (fun j hj t ↦ (one_mul _).trans_ge (hf j hj t)) t

/-- **A partial derivative keeps a uniform coefficient bound**: its coefficients are coefficients
of `f` times natural numbers, which have norm at most `1` in an ultrametric ring. -/
theorem norm_coeff_pderiv_le {f : MvPowerSeries σ R} {a : ℝ} (hf : ∀ t, ‖coeff t f‖ ≤ a) (i : σ)
    (t : σ →₀ ℕ) : ‖coeff t (pderiv i f)‖ ≤ a := by
  rw [coeff_pderiv]
  refine (norm_mul_le_of_le (hf _) ?_).trans_eq (mul_one a)
  simpa using IsUltrametricDist.norm_natCast_le_one R (t i + 1)

end CommRing

section Inverse

variable [SeminormedRing R] [IsUltrametricDist R] {s : σ → ℝ}

/-- **Geometric coefficient bounds of an inverse.** Let `u` be a unit and let the nonconstant
coefficients of `φ` satisfy `‖u⁻¹‖ ‖coeff t φ‖ ≤ ∏ i, s i ^ t i`. Then every coefficient of
`invOfUnit φ u`, which is the inverse of `φ` when `u` is its constant coefficient
(`MvPowerSeries.mul_invOfUnit`), is bounded by `‖u⁻¹‖ ∏ i, s i ^ t i`. -/
theorem norm_coeff_invOfUnit_le_mul_prod_pow {φ : MvPowerSeries σ R} {u : Rˣ}
    (hφ : ∀ t ≠ 0, ‖(↑u⁻¹ : R)‖ * ‖coeff t φ‖ ≤ t.prod (s · ^ ·)) (t : σ →₀ ℕ) :
    ‖coeff t (invOfUnit φ u)‖ ≤ ‖(↑u⁻¹ : R)‖ * t.prod (s · ^ ·) := by
  classical
  have hs := nonneg_of_forall_prod_pow_nonneg fun t ht ↦
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hφ t ht)
  induction t using WellFoundedLT.induction with | _ t ih => ?_
  rw [coeff_invOfUnit]
  split_ifs with ht
  · simp [ht]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (prod_pow_nonneg hs t) fun x hx ↦ ?_
  split_ifs with hlt
  · -- In the recursion `x.1 + x.2 = t` with `x.2 < t`, so `x.1 ≠ 0` and `ih` applies to `x.2`.
    have hx1 : x.1 ≠ 0 := by
      rintro h
      rw [← mem_antidiagonal.mp hx, h, zero_add] at hlt
      exact hlt.false
    rw [← mem_antidiagonal.mp hx, prod_pow_add]
    calc ‖coeff x.1 φ * coeff x.2 (invOfUnit φ u)‖
        ≤ ‖coeff x.1 φ‖ * (‖(↑u⁻¹ : R)‖ * x.2.prod (s · ^ ·)) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih x.2 hlt) (norm_nonneg _))
      _ = ‖(↑u⁻¹ : R)‖ * ‖coeff x.1 φ‖ * x.2.prod (s · ^ ·) := by ring
      _ ≤ x.1.prod (s · ^ ·) * x.2.prod (s · ^ ·) :=
          mul_le_mul_of_nonneg_right (hφ x.1 hx1) (prod_pow_nonneg hs _)
  · rw [norm_zero]
    exact prod_pow_nonneg hs t

/-- The unit case of `MvPowerSeries.norm_coeff_invOfUnit_le_mul_prod_pow`: if `‖u⁻¹‖ ≤ 1` and the
nonconstant coefficients of `φ` are bounded by `∏ i, s i ^ t i`, so are all coefficients of
`invOfUnit φ u`. -/
theorem norm_coeff_invOfUnit_le_prod_pow {φ : MvPowerSeries σ R} {u : Rˣ}
    (hu : ‖(↑u⁻¹ : R)‖ ≤ 1) (hφ : ∀ t ≠ 0, ‖coeff t φ‖ ≤ t.prod (s · ^ ·)) (t : σ →₀ ℕ) :
    ‖coeff t (invOfUnit φ u)‖ ≤ t.prod (s · ^ ·) := by
  have hs := nonneg_of_forall_prod_pow_nonneg fun t ht ↦ (norm_nonneg _).trans (hφ t ht)
  exact (norm_coeff_invOfUnit_le_mul_prod_pow
    (fun t ht ↦ (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hφ t ht)) t).trans
    (mul_le_of_le_one_left (prod_pow_nonneg hs t) hu)

end Inverse

end MvPowerSeries

namespace TauCeti

open MvPowerSeries Finset

open scoped NNReal in
/-- **Selecting one term of a coefficient of a product.** Over an ultrametric seminormed
commutative ring, for a nonempty finite product `∏ i ∈ t, G i`, a lower bound `r` on the norm of
its coefficient at `γ` is a lower bound on `∏ i ∈ t, ‖coeff (β i) (G i)‖₊` for some exponents
`β i` that add up to `γ`. `‖1‖ = 1` is not needed.

This adapts the witness extraction in `New.CMLattice.leastValLE_of_copySubst` in
`src/New/Derivatives/Sharpness/LeastValuation.lean` of
<https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, which selects one
term of a coefficient of a product of substitutions of copies over `ℂ_[p]`; here the factors are
arbitrary series over every ultrametric seminormed commutative ring. -/
theorem exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod {σ R ι : Type*} [SeminormedCommRing R]
    [IsUltrametricDist R] (G : ι → MvPowerSeries σ R) {t : Finset ι} (ht : t.Nonempty)
    {γ : σ →₀ ℕ} {r : ℝ≥0} (h : r ≤ ‖coeff γ (∏ i ∈ t, G i)‖₊) :
    ∃ β : ι → σ →₀ ℕ, ∑ i ∈ t, β i = γ ∧ r ≤ ∏ i ∈ t, ‖coeff (β i) (G i)‖₊ := by
  classical
  obtain ⟨i₀, hi₀⟩ := ht
  -- One term of the sum that gives the coefficient of the product is as large as the sum.
  rw [coeff_prod] at h
  obtain ⟨β, hβ, h_max⟩ : ∃ β ∈ finsuppAntidiag t γ,
      ‖∑ β ∈ finsuppAntidiag t γ, ∏ i ∈ t, coeff (β i) (G i)‖ ≤ ‖∏ i ∈ t, coeff (β i) (G i)‖ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      ⟨_, t.single_mem_finsuppAntidiag hi₀ γ⟩ fun β ↦ ∏ i ∈ t, coeff (β i) (G i)
  -- That term is bounded by the product of the norms of its factors.
  have h_prod : ‖∏ i ∈ t, coeff (β i) (G i)‖ ≤ ∏ i ∈ t, ‖coeff (β i) (G i)‖ :=
    Finset.norm_prod_le' t ⟨i₀, hi₀⟩ fun i ↦ coeff (β i) (G i)
  refine ⟨β, (mem_finsuppAntidiag.1 hβ).1, NNReal.coe_le_coe.mp ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm] at h
  rw [NNReal.coe_prod]
  simp only [coe_nnNorm]
  exact h.trans (h_max.trans h_prod)

end TauCeti
