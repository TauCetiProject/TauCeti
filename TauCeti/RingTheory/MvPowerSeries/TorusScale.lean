/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Integral `q`-shifts of the variables of a multivariate power series

For a unit `q` of a commutative semiring `R` and an integer vector `a`, the *`q`-shift* `σ^a` is the
ring endomorphism of `R⟦t⟧` that multiplies each variable `t i` by `q ^ a i`. Entries of `a` may be
negative, so `a ↦ σ^a` is an action of the additive group `σ → ℤ`. On coefficients `σ^a` multiplies
the coefficient of `t ^ n` by `q ^ (∑ i, a i * n i)`.

The `q`-shifts are the operators in which linear `q`-difference equations are written. Let `P_j` be
a polynomial for each variable. The system `P_j(σ_j) f = c_j t_j ^ m_j σ^{a_j} f`, one equation for
each variable, says that `P_j(q ^ n_j)` times the coefficient of `f` at `n` vanishes for
`n_j < m_j`, and that the coefficients satisfy a recursion in steps of `m_j` in the direction of
`t_j`. With `m_j > 0` it determines `f` from the coefficients at those exponents `n` for which every
`P_j(q ^ n_j)` is a zero divisor. For the first order systems `f - σ_j f = c_j t_j σ^{a_j} f` this
is the constant coefficient alone, if no `1 - q ^ n` with `n > 0` is a zero divisor.

If a solution `f` is invertible, its quotients `F a = σ^a f / f` satisfy the cocycle law
`F (a + b) = F a * σ^a (F b)`, the normalization `F 0 = 1` and the equations
`1 - F e_j = c_j t_j F a_j`, where `e_j` is the unit vector of the index `j`. The last section
studies, for a finite set of variables, the families `F` with these properties by themselves, with
any power series `s_j` without constant term in place of `c_j t_j`. It needs no hypothesis on `q`,
which may be a root of unity. All coefficients of `F` lie in every subring that contains `q`, `q⁻¹`
and the coefficients of the `s_j`, and `F` is determined by the equations.

## Main definitions

* `MvPowerSeries.torusScale q a`: the ring endomorphism `t i ↦ q ^ a i * t i`.
* `MvPowerSeries.torusScaleAlgHom q a`: the same map as an algebra endomorphism.

## Main results

* `MvPowerSeries.coeff_torusScale`, `MvPowerSeries.coeff_torusScale_eq_zpow_dotProduct`: the action
  on coefficients.
* `MvPowerSeries.torusScale_zero`, `MvPowerSeries.torusScale_torusScale`: the action of the
  additive group of integer vectors.
* `MvPowerSeries.coeff_aeval_torusScaleAlgHom`: the action of a polynomial in `σ^a` on coefficients.
* `MvPowerSeries.aeval_torusScaleAlgHom_single_eq_iff`,
  `MvPowerSeries.eq_of_aeval_torusScaleAlgHom_single_eq`: `q`-difference equations of any order as
  recursions for the coefficients, and the uniqueness of their solutions.
* `MvPowerSeries.sub_torusScale_single_eq_iff`: a first order `q`-difference equation as a recursion
  for the coefficients.
* `MvPowerSeries.eq_of_sub_torusScale_single_eq`: a solution of a first order `q`-difference
  system is determined by its constant coefficient.
* `MvPowerSeries.coeff_mem_of_torusScale_cocycle`: in finitely many variables, the coefficients of a
  normalized multiplicative cocycle `F` with `1 - F e_j = s_j * F (v_j)`, where every `s_j` has
  constant coefficient `0`, lie in every subring containing `q`, `q⁻¹` and the coefficients of the
  `s_j`.
* `MvPowerSeries.eq_of_torusScale_cocycle`: under the same hypotheses on the index set and the
  `s_j`, these equations determine the normalized cocycle.
-/

public section

namespace MvPowerSeries

open Finsupp

section CommSemiring

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The `q`-shift by an integer vector `a`: the ring endomorphism of the power series ring that
multiplies the variable `X i` by `q ^ a i`, for a unit `q`. -/
noncomputable def torusScale (q : Rˣ) (a : σ → ℤ) : MvPowerSeries σ R →+* MvPowerSeries σ R :=
  rescale fun i ↦ ((q ^ a i : Rˣ) : R)

theorem torusScale_def (q : Rˣ) (a : σ → ℤ) :
    torusScale q a = rescale fun i ↦ ((q ^ a i : Rˣ) : R) :=
  (rfl)

/-- The `q`-shift by `a` multiplies the coefficient of `X ^ n` by `q ^ (∑ i, a i * n i)`. -/
@[simp]
theorem coeff_torusScale (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (torusScale q a f) = ((q ^ n.sum fun i m ↦ a i * m : Rˣ) : R) * coeff n f := by
  have h : q ^ (n.sum fun i m ↦ a i * m) = n.prod fun i m ↦ (q ^ a i) ^ m := by
    simp only [Finsupp.sum, Finsupp.prod, ← Finset.prod_zpow_eq_zpow_sum, zpow_mul, zpow_natCast]
  rw [torusScale_def, coeff_rescale, h]
  simp [Finsupp.prod, Units.coe_prod]

/-- In finitely many variables, the `q`-shift by `a` multiplies the coefficient of `X ^ n` by
`q ^ (a ⬝ᵥ n)`. -/
theorem coeff_torusScale_eq_zpow_dotProduct [Fintype σ] (q : Rˣ) (a : σ → ℤ)
    (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (torusScale q a f) = ((q ^ (a ⬝ᵥ fun i ↦ (n i : ℤ)) : Rˣ) : R) * coeff n f := by
  rw [coeff_torusScale, Finsupp.sum_fintype _ _ (by simp), dotProduct]

@[simp]
theorem constantCoeff_torusScale (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) :
    constantCoeff (torusScale q a f) = constantCoeff f :=
  constantCoeff_rescale _ f

@[simp]
theorem torusScale_C (q : Rˣ) (a : σ → ℤ) (r : R) : torusScale q a (C r) = C r :=
  rescale_C _ r

@[simp]
theorem torusScale_X (q : Rˣ) (a : σ → ℤ) (i : σ) :
    torusScale q a (X i) = C ((q ^ a i : Rˣ) : R) * X i :=
  rescale_X _ i

/-- The `q`-shift by the zero vector is the identity. -/
@[simp]
theorem torusScale_zero (q : Rˣ) : torusScale q (0 : σ → ℤ) = RingHom.id (MvPowerSeries σ R) := by
  ext
  simp

/-- The `q`-shift by `a` is the identity if every `q ^ a i` is `1`, for instance if `q ^ m = 1` and
every `a i` is divisible by `m`. -/
theorem torusScale_eq_id {q : Rˣ} {a : σ → ℤ} (h : ∀ i, q ^ a i = 1) :
    torusScale q a = RingHom.id (MvPowerSeries σ R) := by
  rw [torusScale_def, ← rescale_one]
  congr 1
  ext i
  simp [h]

/-- The `1`-shifts are the identity. -/
@[simp]
theorem torusScale_one_left (a : σ → ℤ) :
    torusScale (1 : Rˣ) a = RingHom.id (MvPowerSeries σ R) :=
  torusScale_eq_id fun i ↦ one_zpow (a i)

/-- Two `q`-shifts compose to the shift by the sum of the vectors. -/
@[simp]
theorem torusScale_torusScale (q : Rˣ) (a b : σ → ℤ) (f : MvPowerSeries σ R) :
    torusScale q a (torusScale q b f) = torusScale q (a + b) f := by
  ext n
  simp [add_mul, Finsupp.sum_add, zpow_add, mul_assoc]

/-- The `q⁻¹`-shift by `a` is the `q`-shift by `-a`. -/
theorem torusScale_inv_left (q : Rˣ) (a : σ → ℤ) :
    torusScale q⁻¹ a = (torusScale q (-a) : MvPowerSeries σ R →+* MvPowerSeries σ R) := by
  simp [torusScale_def]

/-- The `q`-shifts are natural in the coefficient ring. -/
theorem map_torusScale (φ : R →+* S) (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) :
    map φ (torusScale q a f) = torusScale (Units.map (φ : R →* S) q) a (map φ f) := by
  ext n
  simp [← map_zpow]

/-- The `q`-shift by an integer vector as an `R`-algebra endomorphism. Polynomials in it are the
constant coefficient operators of higher order `q`-difference equations. Over a commutative ring it
is `MvPowerSeries.rescaleAlgHom` at the family `i ↦ q ^ a i`; that map is not available over a
commutative semiring. -/
noncomputable def torusScaleAlgHom (q : Rˣ) (a : σ → ℤ) :
    MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R :=
  { torusScale q a with commutes' := torusScale_C q a }

@[simp]
theorem torusScaleAlgHom_apply (q : Rˣ) (a : σ → ℤ) (f : MvPowerSeries σ R) :
    torusScaleAlgHom q a f = torusScale q a f :=
  (rfl)

/-- A polynomial `P` in the `q`-shift by `a` multiplies the coefficient of `X ^ n` by the value of
`P` at `q ^ (∑ i, a i * n i)`. -/
@[simp]
theorem coeff_aeval_torusScaleAlgHom (q : Rˣ) (a : σ → ℤ) (P : Polynomial R)
    (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (Polynomial.aeval (torusScaleAlgHom q a).toLinearMap P f) =
      P.eval ((q ^ n.sum fun i m ↦ a i * m : Rˣ) : R) * coeff n f := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, add_mul]
  | monomial d r =>
    have h (d : ℕ) : coeff n (((torusScaleAlgHom q a).toLinearMap ^ d) f) =
        ((q ^ n.sum fun i m ↦ a i * m : Rˣ) : R) ^ d * coeff n f := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', mul_apply_eq_comp, AlgHom.toLinearMap_apply, torusScaleAlgHom_apply,
          coeff_torusScale, ih, pow_succ', mul_assoc]
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, coeff_smul, h,
      Polynomial.eval_monomial, mul_assoc]

/-- A polynomial `P` in the shift of the single variable `X j` multiplies the coefficient of `X ^ n`
by the value of `P` at `q ^ n j`. -/
theorem coeff_aeval_torusScaleAlgHom_single [DecidableEq σ] (q : Rˣ) (j : σ) (P : Polynomial R)
    (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    coeff n (Polynomial.aeval (torusScaleAlgHom q (Pi.single j 1)).toLinearMap P f) =
      P.eval ((q : R) ^ n j) * coeff n f := by
  have h : (n.sum fun i m ↦ (Pi.single j 1 : σ → ℤ) i * m) = n j := by
    simp +contextual [Finsupp.sum, Pi.single_apply, eq_comm]
  rw [coeff_aeval_torusScaleAlgHom, h, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The shift of the single variable `X j` multiplies the coefficient of `X ^ n` by `q ^ n j`. -/
theorem coeff_torusScale_single [DecidableEq σ] (q : Rˣ) (j : σ) (f : MvPowerSeries σ R)
    (n : σ →₀ ℕ) : coeff n (torusScale q (Pi.single j 1) f) = (q : R) ^ n j * coeff n f := by
  have h := coeff_aeval_torusScaleAlgHom_single q j Polynomial.X f n
  rwa [Polynomial.aeval_X, AlgHom.toLinearMap_apply, torusScaleAlgHom_apply,
    Polynomial.eval_X] at h

/-- The `q`-difference equation `P(σ_j) f = c X_j ^ m σ^a f`, with a polynomial `P` in the shift
`σ_j` of the variable `X_j`, holds exactly when `P(q ^ n_j)` times the coefficient of `f` at `n`
vanishes for every `n` with `n_j < m`, and the coefficients satisfy a recursion in steps of `m` in
the direction of `X_j`. -/
theorem aeval_torusScaleAlgHom_single_eq_iff [DecidableEq σ] {q : Rˣ} {j : σ} {P : Polynomial R}
    {c : R} {m : ℕ} {a : σ → ℤ} {f : MvPowerSeries σ R} :
    Polynomial.aeval (torusScaleAlgHom q (Pi.single j 1)).toLinearMap P f =
        C c * X j ^ m * torusScale q a f ↔
      (∀ n : σ →₀ ℕ, n j < m → P.eval ((q : R) ^ n j) * coeff n f = 0) ∧
        ∀ n : σ →₀ ℕ, P.eval ((q : R) ^ (m + n j)) * coeff (single j m + n) f =
          c * coeff n (torusScale q a f) := by
  have hlow (n : σ →₀ ℕ) (hn : n j < m) : coeff n (C c * X j ^ m * torusScale q a f) = 0 := by
    rw [mul_assoc, coeff_C_mul, X_pow_eq, coeff_monomial_mul,
      ite_eq_right (by simpa [single_le_iff] using hn), mul_zero]
  have hhigh (n : σ →₀ ℕ) : coeff (single j m + n) (C c * X j ^ m * torusScale q a f) =
      c * coeff n (torusScale q a f) := by
    rw [mul_assoc, coeff_C_mul, X_pow_eq, coeff_add_monomial_mul, one_mul]
  refine ⟨fun h ↦ ⟨fun n hn ↦ ?_, fun n ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← coeff_aeval_torusScaleAlgHom_single, h, hlow n hn]
  · rw [← hhigh, ← h, coeff_aeval_torusScaleAlgHom_single, add_apply, single_eq_same]
  · ext n
    rw [coeff_aeval_torusScaleAlgHom_single]
    obtain hn | hn := lt_or_ge (n j) m
    · rw [h.1 n hn, hlow n hn]
    · obtain ⟨p, rfl⟩ := le_iff_exists_add.1 (single_le_iff.2 hn)
      rw [hhigh, ← h.2, add_apply, single_eq_same]

/-- **Uniqueness for `q`-difference systems.** Let `f` and `g` solve the system
`P_j(σ_j) f = c_j X_j ^ m_j σ^{a_j} f`, one equation for each variable `X_j`, where `σ_j` is the
shift of `X_j` and every `m_j` is positive. If the coefficients of `f` and `g` agree at each
exponent `n` for which every `P_j(q ^ n_j)` is a zero divisor, then `f = g`. -/
theorem eq_of_aeval_torusScaleAlgHom_single_eq [DecidableEq σ] {q : Rˣ} {P : σ → Polynomial R}
    {c : σ → R} {m : σ → ℕ} (hm : ∀ j, m j ≠ 0) {a : σ → σ → ℤ} {f g : MvPowerSeries σ R}
    (hf : ∀ j, Polynomial.aeval (torusScaleAlgHom q (Pi.single j 1)).toLinearMap (P j) f =
      C (c j) * X j ^ m j * torusScale q (a j) f)
    (hg : ∀ j, Polynomial.aeval (torusScaleAlgHom q (Pi.single j 1)).toLinearMap (P j) g =
      C (c j) * X j ^ m j * torusScale q (a j) g)
    (h : ∀ n : σ →₀ ℕ, coeff n f = coeff n g ∨
      ∃ j, IsLeftRegular ((P j).eval ((q : R) ^ n j))) : f = g := by
  ext n
  induction hd : n.degree using Nat.strong_induction_on generalizing n with
  | _ d ih =>
  subst hd
  obtain h | ⟨j, hj⟩ := h n
  · exact h
  have hf := aeval_torusScaleAlgHom_single_eq_iff.1 (hf j)
  have hg := aeval_torusScaleAlgHom_single_eq_iff.1 (hg j)
  refine hj ?_
  obtain hn | hn := lt_or_ge (n j) (m j)
  · exact (hf.1 n hn).trans (hg.1 n hn).symm
  · -- The equation of `X j` expresses the coefficient at `n` through the one at `p`.
    obtain ⟨p, rfl⟩ := le_iff_exists_add.1 (single_le_iff.2 hn)
    have hp : coeff p f = coeff p g :=
      ih _ (by simpa [Nat.pos_iff_ne_zero] using hm j) p rfl
    have h := hf.2 p
    rw [coeff_torusScale, hp, ← coeff_torusScale, ← hg.2 p] at h
    simpa using h

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- The coefficients of the left hand side `f - σ_j f` of a first order `q`-difference equation. -/
theorem coeff_sub_torusScale_single [DecidableEq σ] (q : Rˣ) (j : σ) (f : MvPowerSeries σ R)
    (n : σ →₀ ℕ) :
    coeff n (f - torusScale q (Pi.single j 1) f) = (1 - (q : R) ^ n j) * coeff n f := by
  rw [map_sub, coeff_torusScale_single, sub_mul, one_mul]

/-- The first order `q`-difference equation `f - σ_j f = c X_j σ^a f` is a recursion for the
coefficients of `f` in the direction of the variable `X_j`. -/
theorem sub_torusScale_single_eq_iff [DecidableEq σ] {q : Rˣ} {j : σ} {c : R} {a : σ → ℤ}
    {f : MvPowerSeries σ R} :
    f - torusScale q (Pi.single j 1) f = C c * X j * torusScale q a f ↔
      ∀ m : σ →₀ ℕ, (1 - (q : R) ^ (m j + 1)) * coeff (single j 1 + m) f =
        c * coeff m (torusScale q a f) := by
  have h : f - torusScale q (Pi.single j 1) f = Polynomial.aeval
      (torusScaleAlgHom q (Pi.single j 1)).toLinearMap (1 - Polynomial.X : Polynomial R) f := by
    simp
  rw [h, ← pow_one (X j), aeval_torusScaleAlgHom_single_eq_iff]
  simp +contextual [add_comm 1, -coeff_torusScale]

/-- **Uniqueness for first order `q`-difference systems.** Suppose that no `1 - q ^ n` with `n > 0`
is a zero divisor. Then two solutions of the system `f - σ_j f = c_j X_j σ^{a_j} f`, one equation
for each variable `X_j`, are equal if they have the same constant coefficient. -/
theorem eq_of_sub_torusScale_single_eq [DecidableEq σ] {q : Rˣ}
    (hq : ∀ n, IsRegular (1 - (q : R) ^ (n + 1))) {c : σ → R} {a : σ → σ → ℤ}
    {f g : MvPowerSeries σ R}
    (hf : ∀ j, f - torusScale q (Pi.single j 1) f = C (c j) * X j * torusScale q (a j) f)
    (hg : ∀ j, g - torusScale q (Pi.single j 1) g = C (c j) * X j * torusScale q (a j) g)
    (h : constantCoeff f = constantCoeff g) : f = g := by
  refine eq_of_aeval_torusScaleAlgHom_single_eq (P := fun _ ↦ 1 - Polynomial.X) (m := fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) (by simpa using hf) (by simpa using hg) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · exact .inl (by simpa using h)
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact .inr ⟨j, by simpa [hd] using (hq d).left⟩

end CommRing

/-! ### Multiplicative cocycles for the `q`-shifts -/

section Cocycle

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- The `q`-shifts preserve membership of a coefficient in a multiplicatively closed set that
contains `1`, `q` and `q⁻¹`, for instance in a subring that contains `q` and `q⁻¹`. -/
theorem coeff_torusScale_mem {S : Type*} [SetLike S R] [SubmonoidClass S R] {s : S} {q : Rˣ}
    (hq : (q : R) ∈ s) (hq' : ((q⁻¹ : Rˣ) : R) ∈ s) (a : σ → ℤ) {f : MvPowerSeries σ R}
    {n : σ →₀ ℕ} (hf : coeff n f ∈ s) : coeff n (torusScale q a f) ∈ s := by
  have hu : q ∈ (Submonoid.ofClass s).units :=
    (Submonoid.ofClass s).mem_units_of_val_mem_inv_val_mem hq hq'
  rw [coeff_torusScale]
  exact mul_mem ((Submonoid.ofClass s).val_mem_of_mem_units (zpow_mem hu _)) hf

/-- In finitely many variables, let `F` be a normalized multiplicative cocycle for the `q`-shifts,
that is `F (a + b) = F a * σ^a (F b)` and `F 0 = 1`. If `F` has constant coefficient `1` at the unit
vectors, it does so at every vector. -/
theorem constantCoeff_eq_one_of_torusScale_cocycle [Finite σ] [DecidableEq σ] {q : Rˣ}
    {F : (σ → ℤ) → MvPowerSeries σ R} (hF : ∀ a b, F (a + b) = F a * torusScale q a (F b))
    (h0 : F 0 = 1) (h1 : ∀ j, constantCoeff (F (Pi.single j 1)) = 1) (a : σ → ℤ) :
    constantCoeff (F a) = 1 := by
  have hc (a b) : constantCoeff (F (a + b)) = constantCoeff (F a) * constantCoeff (F b) := by
    rw [hF, map_mul, constantCoeff_torusScale]
  let H : AddSubgroup (σ → ℤ) :=
    { carrier := {a | constantCoeff (F a) = 1}
      zero_mem' := by simp [h0]
      add_mem' := fun {a b} (ha : _ = _) (hb : _ = _) ↦ by simp [hc, ha, hb]
      neg_mem' := fun {a} (ha : _ = _) ↦ by simpa [ha, h0] using (hc a (-a)).symm }
  exact H.mem_of_single_one_mem h1 a

end CommSemiring

variable {σ R : Type*} [CommRing R]

/-- **Integrality of a cocycle.** In finitely many variables, let `F` be a normalized multiplicative
cocycle for the `q`-shifts, that is `F (a + b) = F a * σ^a (F b)` and `F 0 = 1`, with
`1 - F e_j = s_j * F (v_j)` at every unit vector `e_j`, where the series `s_j` have no constant
term. Then all coefficients of all `F a` lie in every subring that contains `q`, `q⁻¹` and the
coefficients of the `s_j`. Negative entries of `a` are included. -/
theorem coeff_mem_of_torusScale_cocycle [Finite σ] [DecidableEq σ] {S : Subring R} {q : Rˣ}
    (hq : (q : R) ∈ S) (hq' : ((q⁻¹ : Rˣ) : R) ∈ S) {s : σ → MvPowerSeries σ R} {v : σ → σ → ℤ}
    (hs0 : ∀ j, constantCoeff (s j) = 0) (hs : ∀ j n, coeff n (s j) ∈ S)
    {F : (σ → ℤ) → MvPowerSeries σ R} (hF : ∀ a b, F (a + b) = F a * torusScale q a (F b))
    (h0 : F 0 = 1) (h1 : ∀ j, 1 - F (Pi.single j 1) = s j * F (v j)) (a : σ → ℤ) (n : σ →₀ ℕ) :
    coeff n (F a) ∈ S := by
  have hc := constantCoeff_eq_one_of_torusScale_cocycle hF h0 fun j ↦
    (sub_eq_zero.1 (by simpa [hs0] using congrArg constantCoeff (h1 j))).symm
  induction hd : n.degree using Nat.strong_induction_on generalizing a n with
  | _ d ih =>
  subst hd
  replace ih (m : σ →₀ ℕ) (hm : m.degree < n.degree) (a) : coeff m (F a) ∈ S := ih _ hm a m rfl
  have hone (m : σ →₀ ℕ) : coeff m (1 : MvPowerSeries σ R) ∈ S := by
    classical
    rw [coeff_one]
    split_ifs <;> simp
  -- Multiplication by `F a` does not leave `S` in degree `n` if `F a` has its coefficient in `S`.
  have hmul {a : σ → ℤ} (ha : coeff n (F a) ∈ S) (b : σ → ℤ) :
      coeff n ((F a - 1) * torusScale q a (F b)) ∈ S := by
    refine coeff_mul_mem_of_lt (by simp [hc]) (fun m hm ↦ ?_)
      fun m hm ↦ coeff_torusScale_mem hq hq' a (ih m (Finsupp.degree_strictMono hm) b)
    rw [map_sub]
    obtain rfl | hlt := hm.eq_or_lt
    · exact sub_mem ha (hone _)
    · exact sub_mem (ih m (Finsupp.degree_strictMono hlt) a) (hone _)
  -- The vectors `a` for which the coefficient of `F a` at `n` lies in `S` form a subgroup.
  let H : AddSubgroup (σ → ℤ) :=
    { carrier := {a | coeff n (F a) ∈ S}
      zero_mem' := by simpa [h0] using hone n
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, show F (a + b) =
          (F a - 1) * torusScale q a (F b) + torusScale q a (F b) by rw [hF]; ring, map_add]
        exact add_mem (hmul ha b) (coeff_torusScale_mem hq hq' a hb)
      neg_mem' := fun {a} ha ↦ by
        have h : F a * torusScale q a (F (-a)) = 1 := by rw [← hF, add_neg_cancel, h0]
        rw [Set.mem_ofPred_eq,
          show F (-a) = torusScale q (-a) (1 - (F a - 1) * torusScale q a (F (-a))) by
            rw [sub_mul, h, one_mul, sub_sub_cancel, torusScale_torusScale, neg_add_cancel,
              torusScale_zero, RingHom.id_apply]]
        exact coeff_torusScale_mem hq hq' _ (by rw [map_sub]; exact sub_mem (hone n) (hmul ha _)) }
  refine H.mem_of_single_one_mem (fun j ↦ ?_) a
  -- Unfold the membership in `H`, which is the membership of this coefficient in `S`.
  change coeff n (F (Pi.single j 1)) ∈ S
  rw [← sub_sub_cancel 1 (F _), h1, map_sub]
  exact sub_mem (hone n)
    (coeff_mul_mem_of_lt (hs0 j) (fun m _ ↦ hs j m) fun m hm ↦
      ih m (Finsupp.degree_strictMono hm) _)

/-- **Uniqueness of a cocycle.** In finitely many variables, a normalized multiplicative cocycle
`F` for the `q`-shifts, that is `F (a + b) = F a * σ^a (F b)` and `F 0 = 1`, is determined by the
equations `1 - F e_j = s_j * F (v_j)` at the unit vectors `e_j`, where the series `s_j` have no
constant term. There is no hypothesis on the unit `q`. -/
theorem eq_of_torusScale_cocycle [Finite σ] [DecidableEq σ] {q : Rˣ}
    {s : σ → MvPowerSeries σ R} {v : σ → σ → ℤ} (hs0 : ∀ j, constantCoeff (s j) = 0)
    {F G : (σ → ℤ) → MvPowerSeries σ R}
    (hF : ∀ a b, F (a + b) = F a * torusScale q a (F b)) (hF0 : F 0 = 1)
    (hF1 : ∀ j, 1 - F (Pi.single j 1) = s j * F (v j))
    (hG : ∀ a b, G (a + b) = G a * torusScale q a (G b)) (hG0 : G 0 = 1)
    (hG1 : ∀ j, 1 - G (Pi.single j 1) = s j * G (v j)) : F = G := by
  -- Apply the previous theorem to `(F, G)` over `R × R` and to the diagonal subring.
  let S : Subring (R × R) := (RingHom.fst R R).eqLocus (RingHom.snd R R)
  let P (f g : MvPowerSeries σ R) : MvPowerSeries σ (R × R) := fun n ↦ (coeff n f, coeff n g)
  have hP (f g) (n : σ →₀ ℕ) : coeff n (P f g) = (coeff n f, coeff n g) := coeff_apply _ _
  have hfst (f g) : map (RingHom.fst R R) (P f g) = f := by ext n; simp [coeff_map, hP]
  have hsnd (f g) : map (RingHom.snd R R) (P f g) = g := by ext n; simp [coeff_map, hP]
  have hext {f g : MvPowerSeries σ (R × R)} (h1 : map (RingHom.fst R R) f = map (RingHom.fst R R) g)
      (h2 : map (RingHom.snd R R) f = map (RingHom.snd R R) g) : f = g :=
    MvPowerSeries.ext fun n ↦ Prod.ext
      (by simpa only [coeff_map, RingHom.coe_fst] using congrArg (coeff n) h1)
      (by simpa only [coeff_map, RingHom.coe_snd] using congrArg (coeff n) h2)
  let q' : (R × R)ˣ := Units.map ((RingHom.id R).prod (RingHom.id R) : R →* R × R) q
  have hq1 : Units.map (RingHom.fst R R : R × R →* R) q' = q := by ext; simp [q']
  have hq2 : Units.map (RingHom.snd R R : R × R →* R) q' = q := by ext; simp [q']
  funext a
  ext n
  have h : coeff n (P (F a) (G a)) ∈ S := coeff_mem_of_torusScale_cocycle (q := q')
    (s := fun j ↦ P (s j) (s j)) (v := v) (F := fun a ↦ P (F a) (G a))
    (by simp [S, q', RingHom.mem_eqLocus]) (by simp [S, q', RingHom.mem_eqLocus])
    (fun j ↦ by rw [← coeff_zero_eq_constantCoeff_apply, hP]; simp [hs0])
    (fun j n ↦ by simp [S, hP, RingHom.mem_eqLocus])
    (fun a b ↦ hext (by simp only [map_mul, map_torusScale, hfst, hq1, hF])
      (by simp only [map_mul, map_torusScale, hsnd, hq2, hG]))
    (hext (by simp only [hfst, hF0, map_one]) (by simp only [hsnd, hG0, map_one]))
    (fun j ↦ hext (by simp only [map_sub, map_one, map_mul, hfst, hF1])
      (by simp only [map_sub, map_one, map_mul, hsnd, hG1])) a n
  simpa only [S, RingHom.mem_eqLocus, hP, RingHom.coe_fst, RingHom.coe_snd] using h

end Cocycle

end MvPowerSeries
