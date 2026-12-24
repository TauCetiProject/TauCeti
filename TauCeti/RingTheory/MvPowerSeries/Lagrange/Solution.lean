/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.MvPowerSeries.InverseFunction
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# The solution of `fᵢ = Xᵢ φᵢ(f)` in several variables

Let `R` be a commutative ring and `φ = (φᵢ)` a family of power series over `R`, where both the
variables and the members of the family are indexed by `σ`. There is a unique family `f = (fᵢ)`
of power series with `fᵢ = Xᵢ φᵢ(f)` for every `i`: the map `f ↦ (Xᵢ φᵢ(f))ᵢ` raises the order of
differences by one, so its iterates from `0` stabilize in every total degree. This file defines
that family, `MvPowerSeries.lagrangeSolution φ`, as the limit of the iterates, and proves that it
solves the equations and is their only solution. It is the family whose coefficients are given by
the Lagrange–Good formula.

No hypothesis on `φ` is needed, and `σ` may be infinite: the factors `Xᵢ` ensure that only
finitely many `fᵢ` contain a given monomial, so that `f` can be substituted into any power series
(`MvPowerSeries.HasSubst.lagrangeSolution`).

## Main definitions

* `MvPowerSeries.lagrangeSolution φ`: the unique family `f` with `fᵢ = Xᵢ φᵢ(f)`.

## Main results

* `MvPowerSeries.lagrangeSolution_eq`, `MvPowerSeries.eq_lagrangeSolution`,
  `MvPowerSeries.existsUnique_eq_X_mul_subst`: existence and uniqueness.
* `MvPowerSeries.coeff_lagrangeSolution`: the coefficients of total degree `n` are those of the
  `(n + 1)`-st iterate of `f ↦ (Xᵢ φᵢ(f))ᵢ` from `0`.
* `MvPowerSeries.constantCoeff_lagrangeSolution`: the solution has zero constant coefficients.
* `MvPowerSeries.map_lagrangeSolution`: compatibility with ring homomorphisms.
* `MvPowerSeries.subst_lagrangeSolution_X_mul_of_mul_eq_one`,
  `MvPowerSeries.subst_X_mul_lagrangeSolution_of_mul_eq_one`: if every `φᵢ` is invertible, the
  solution is the two-sided compositional inverse of the family `Xᵢ / φᵢ`.
* `MvPowerSeries.lagrangeSolution_unit`: in one variable, the solution is
  `PowerSeries.lagrangeSolution`.

## References

* I. P. Goulden and D. M. Jackson, *Combinatorial Enumeration*, Wiley, 1983, Theorem 1.2.9, p. 21.
* I. J. Good, *Generalizations to several variables of Lagrange's expansion, with applications
  to stochastic processes*, Proc. Cambridge Philos. Soc. 56 (1960), 367–380.

Existence and uniqueness are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/LagrangeInversion/MultivariateExistence.lean`.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- The unique family `f` with `fᵢ = Xᵢ φᵢ(f)` for every `i`, for an arbitrary family `φ`. The
coefficient of `Xᵉ` in `fᵢ` is that of the `(|e| + 1)`-st iterate of `f ↦ (Xᵢ φᵢ(f))ᵢ` from `0`,
which agrees with all later iterates in total degrees at most `|e|`. -/
noncomputable def lagrangeSolution (φ : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i e ↦ coeff e
    ((fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[e.degree + 1] 0 i)

/-- The coefficient of `Xᵉ` in the solution is that of the `(|e| + 1)`-st iterate of
`f ↦ (Xᵢ φᵢ(f))ᵢ` from `0`. -/
theorem coeff_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) (e : σ →₀ ℕ) :
    coeff e (lagrangeSolution φ i) =
      coeff e ((fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[e.degree + 1]
        0 i) := by
  rw [coeff_apply, lagrangeSolution]

/-- In every iterate of `f ↦ (Xᵢ φᵢ(f))ᵢ` from `0`, the `i`-th component is divisible by `Xᵢ`. -/
private theorem X_dvd_iterate (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    X i ∣ (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact dvd_mul_right _ _

/-- If `Xᵢ` divides `aᵢ` and `bᵢ`, and `aᵢ - bᵢ` has order at least `n` for every `i`, then
`Xᵢ φᵢ(a) - Xᵢ φᵢ(b)` has order at least `n + 1`. -/
private theorem le_order_X_mul_subst_sub (φ : σ → MvPowerSeries σ R) {a b : σ → MvPowerSeries σ R}
    (ha : ∀ i, X i ∣ a i) (hb : ∀ i, X i ∣ b i) {n : ℕ} (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order)
    (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (X i * (φ i).subst a - X i * (φ i).subst b).order := by
  have ha' : HasSubst a := .of_X_dvd ha
  have hb' : HasSubst b := .of_X_dvd hb
  -- removing the constant term of `φᵢ` does not change the difference
  have h := le_order_subst_sub_subst (H := φ i - C (constantCoeff (φ i))) (k := 1)
    (by simp [one_le_order_iff_constCoeff_eq_zero]) ha' hb'
    (fun j ↦ X_dvd_iff.mp (ha j) 0 rfl) (fun j ↦ X_dvd_iff.mp (hb j) 0 rfl) hab
  rw [subst_sub ha', subst_sub hb', subst_C, subst_C, sub_sub_sub_cancel_right,
    Nat.add_sub_cancel] at h
  rw [← mul_sub, add_comm, Nat.cast_add, Nat.cast_one]
  exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)) h).trans
    le_order_mul

/-- Consecutive iterates of `f ↦ (Xᵢ φᵢ(f))ᵢ` from `0` agree in total degrees below the index of
the first one. -/
private theorem le_order_iterate_succ_sub (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    (n : ℕ∞) ≤ ((fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n + 1] 0 i -
      (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i).order := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      le_order_X_mul_subst_sub φ (X_dvd_iterate φ (n + 1)) (X_dvd_iterate φ n) ih i

/-- A family of series that agrees with every `n`-th iterate in total degrees below `n` is the
solution. -/
private theorem eq_lagrangeSolution_of_forall_le_order {φ f : σ → MvPowerSeries σ R}
    (h : ∀ (n : ℕ) i, (n : ℕ∞) ≤
      (f i - (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i).order) :
    f = lagrangeSolution φ := by
  ext i e
  rw [coeff_lagrangeSolution, ← sub_eq_zero, ← map_sub]
  exact coeff_of_lt_order ((h (e.degree + 1) i).trans_lt' (by exact_mod_cast Nat.lt_add_one _))

/-- The solution agrees with the `n`-th iterate in total degrees below `n`. -/
private theorem le_order_lagrangeSolution_sub (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    (n : ℕ∞) ≤ (lagrangeSolution φ i -
      (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i).order := by
  choose f hf using fun i ↦ exists_forall_le_order_sub
    (f := fun n ↦ (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i)
    fun n ↦ le_order_iterate_succ_sub φ n i
  rw [← eq_lagrangeSolution_of_forall_le_order fun n i ↦ hf i n]
  exact hf i n

/-- The `i`-th component of the solution is divisible by `Xᵢ`. -/
theorem X_dvd_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) :
    X i ∣ lagrangeSolution φ i := by
  refine X_dvd_iff.mpr fun e he ↦ ?_
  rw [coeff_lagrangeSolution]
  exact X_dvd_iff.mp (X_dvd_iterate φ _ i) e he

/-- The solution has zero constant coefficients. -/
@[simp]
theorem constantCoeff_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) :
    constantCoeff (lagrangeSolution φ i) = 0 :=
  X_dvd_iff.mp (X_dvd_lagrangeSolution φ i) 0 rfl

/-- The solution can be substituted into any power series, also when there are infinitely many
variables. -/
@[simp]
theorem HasSubst.lagrangeSolution (φ : σ → MvPowerSeries σ R) : HasSubst (lagrangeSolution φ) :=
  .of_X_dvd (X_dvd_lagrangeSolution φ)

/-- **Existence** (Goulden–Jackson, Theorem 1.2.9): the solution satisfies `fᵢ = Xᵢ φᵢ(f)`. -/
theorem lagrangeSolution_eq (φ : σ → MvPowerSeries σ R) (i : σ) :
    lagrangeSolution φ i = X i * (φ i).subst (lagrangeSolution φ) := by
  refine congrFun (Eq.symm (eq_lagrangeSolution_of_forall_le_order
    (f := fun i ↦ X i * (φ i).subst (lagrangeSolution φ)) fun n i ↦ ?_)) i
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact le_order_X_mul_subst_sub φ (X_dvd_lagrangeSolution φ) (X_dvd_iterate φ n)
      (le_order_lagrangeSolution_sub φ n) i

/-- **Uniqueness**: every family `f` with `fᵢ = Xᵢ φᵢ(f)` for every `i` is the solution. Such a
family has zero constant coefficients, because of the factors `Xᵢ`. -/
theorem eq_lagrangeSolution {φ f : σ → MvPowerSeries σ R}
    (h : ∀ i, f i = X i * (φ i).subst f) : f = lagrangeSolution φ := by
  refine eq_lagrangeSolution_of_forall_le_order fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', h i]
    exact le_order_X_mul_subst_sub φ (fun j ↦ h j ▸ dvd_mul_right _ _) (X_dvd_iterate φ n) ih i

/-- For every family `φ` of power series there is a unique family `f` such that
`fᵢ = Xᵢ φᵢ(f)` for every `i`. -/
theorem existsUnique_eq_X_mul_subst (φ : σ → MvPowerSeries σ R) :
    ∃! f : σ → MvPowerSeries σ R, ∀ i, f i = X i * (φ i).subst f :=
  ⟨lagrangeSolution φ, lagrangeSolution_eq φ, fun _ h ↦ eq_lagrangeSolution h⟩

/-- The solution commutes with changes of coefficient ring. -/
theorem map_lagrangeSolution {S : Type*} [CommRing S] (g : R →+* S) (φ : σ → MvPowerSeries σ R)
    (i : σ) : map g (lagrangeSolution φ i) = lagrangeSolution (fun j ↦ map g (φ j)) i := by
  refine congrFun (eq_lagrangeSolution (f := fun i ↦ map g (lagrangeSolution φ i)) fun i ↦ ?_) i
  conv_lhs => rw [lagrangeSolution_eq φ i]
  rw [map_mul, map_X, map_subst (.lagrangeSolution φ)]

/-- If `φᵢ ψᵢ = 1`, substituting the solution `f` into `Xᵢ ψᵢ = Xᵢ / φᵢ` gives `Xᵢ`. -/
theorem subst_lagrangeSolution_X_mul_of_mul_eq_one {φ : σ → MvPowerSeries σ R} {i : σ}
    {ψ : MvPowerSeries σ R} (h : φ i * ψ = 1) : (X i * ψ).subst (lagrangeSolution φ) = X i := by
  have hf := HasSubst.lagrangeSolution φ
  rw [subst_mul hf, subst_X hf, lagrangeSolution_eq, mul_assoc, ← subst_mul hf, h,
    ← substAlgHom_apply hf, map_one, mul_one]

/-- If `φᵢ ψᵢ = 1` for every `i`, substituting the family `Xⱼ ψⱼ = Xⱼ / φⱼ` into the solution `f`
gives the variables. With `MvPowerSeries.subst_lagrangeSolution_X_mul_of_mul_eq_one`, `f` is the
two-sided compositional inverse of this family. -/
theorem subst_X_mul_lagrangeSolution_of_mul_eq_one {φ ψ : σ → MvPowerSeries σ R}
    (h : ∀ i, φ i * ψ i = 1) (i : σ) :
    (lagrangeSolution φ i).subst (fun j ↦ X j * ψ j) = X i := by
  have hf := HasSubst.lagrangeSolution φ
  -- `f` has the form `Xⱼ χⱼ` with `χⱼ = φⱼ(f)` invertible, so it has a right inverse `k`, which
  -- agrees with the left inverse `Xⱼ ψⱼ`
  set k := lagrangeSolution fun j ↦ (ψ j).subst (lagrangeSolution φ)
  have hk (j : σ) : (lagrangeSolution φ j).subst k = X j := by
    rw [lagrangeSolution_eq φ j]
    refine subst_lagrangeSolution_X_mul_of_mul_eq_one ?_
    rw [← subst_mul hf, mul_comm, h, ← substAlgHom_apply hf, map_one]
  rw [eq_of_subst_eq_X_of_subst_eq_X hf (.lagrangeSolution _)
    (fun j ↦ subst_lagrangeSolution_X_mul_of_mul_eq_one (h j)) hk]
  exact hk i

/-- In one variable, the solution is that of the single equation `f = X φ(f)`. -/
@[simp]
theorem lagrangeSolution_unit (φ : Unit → PowerSeries R) (i : Unit) :
    lagrangeSolution φ i = PowerSeries.lagrangeSolution (φ i) := by
  -- `R⟦X⟧` is `MvPowerSeries Unit R`, with its variable `X ()` and its substitution
  refine PowerSeries.eq_lagrangeSolution ?_
  rw [PowerSeries.subst_def]
  exact lagrangeSolution_eq φ i

end MvPowerSeries
