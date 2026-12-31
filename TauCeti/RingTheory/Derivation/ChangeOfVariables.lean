/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.RingTheory.Derivation.Schwarzian
import TauCeti.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Differential operators under a change of variables

Let `B` and `B'` be commutative semirings with derivations `D` and `D'`, and let `σ : B →+* B'`
satisfy the chain rule `D' (σ b) = v σ(D b)` for a unit `v` of `B'`. The basic example is the
substitution `f ↦ f ∘ g` of a function `g` of one variable, with `v = g'`. This file describes the
induced maps from the ring `D.OperatorRing` of differential operators `L = ∑ bᵢ Xⁱ` to
`D'.OperatorRing`.

In the new variable `D` becomes `v⁻¹ X`. More generally, for `w` in `B'` there is a ring
homomorphism which applies `σ` to the coefficients and substitutes `v⁻¹ (X + w)` for `X`. Let `L` be
an operator of degree at most `n = m + 1`, with image `L'`. If `L` is monic of degree `n`, so is
`vⁿ L'`. If `n` is invertible in `B'`, one can take `w = ((n - 1) / 2) v' / v`, and then `vⁿ L'` has
no term of degree `n - 1` if `L` has none. With this `w` the operator transforms as a map

`ω^((1 - n) / 2) → ω^((1 + n) / 2)`

between powers of the line bundle `ω` of differentials: `L` becomes
`v^((1 + n) / 2) L₀ v^((n - 1) / 2)`, where `L₀` is `L` in the new variable. If `n` is even, these
powers are formed with a square root of `v`, but the operator does not depend on the root, and it is
defined without one.

## Main definitions

* `Derivation.OperatorRing.pullback`: the ring homomorphism `X ↦ v⁻¹ (X + w)` between rings of
  differential operators.
* `Derivation.densityShift D m v`: the element `(m / 2) v' / v`, for `m + 1` invertible.
* `Derivation.OperatorRing.densityPullback m`: the transformation of operators of order `m + 1` from
  densities of weight `-m / 2` to densities of weight `m / 2 + 1`, for `m + 1` invertible.

## Main results

* `Derivation.OperatorRing.densityPullback_densityPullback`: the transformations compose.
* `Derivation.OperatorRing.densityPullback_eq_of_sq_eq`: the formula in terms of a square root of
  `v`, and its independence of the root.
* `Derivation.OperatorRing.natDegree_densityPullback_le`: the transformation does not raise the
  degree.
* `Derivation.OperatorRing.coeff_densityPullback_succ`,
  `Derivation.OperatorRing.coeff_densityPullback`: among the operators of degree at most `m + 1`,
  those with leading coefficient `1` in degree `m + 1` and those without a term of degree `m` are
  preserved.
* `Derivation.OperatorRing.map_densityPullback`: naturality in the semirings with derivations.
* `Derivation.OperatorRing.densityPullback_X_sq_sub_C`: for `X² - q` the transformation is
  `q ↦ v² σ(q) - (1/2) S(v)`, with `S(v)` the Schwarzian.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.5.
-/

public noncomputable section

open TauCeti TauCeti.OreExtension

namespace Derivation

section Semiring

variable {R B R' B' : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring R']
  [CommSemiring B'] [Algebra R' B'] {D : Derivation R B B} {D' : Derivation R' B' B'}
  {σ : B →+* B'} {v : B'ˣ}

namespace OperatorRing

/-! ### The change of variables on differential operators -/

/-- **The change of variables on differential operators.** Let `σ : B →+* B'` satisfy the chain rule
`D' (σ b) = v * σ (D b)` for a unit `v`, as the substitution of a function `g` does for `v = g'`.
The ring homomorphism `D.OperatorRing →+* D'.OperatorRing` applies `σ` to the coefficients and sends
`X` to `v⁻¹ (X + w)`, for an element `w` of `B'`. For `w = 0` it describes the operators in the new
variable (`Derivation.OperatorRing.pullback_smul_map`). If `w` is the logarithmic derivative of a
unit `s`, the operators are moreover conjugated by `s`
(`Derivation.OperatorRing.C_mul_pullback_add_logDeriv`). -/
def pullback (hσ : ∀ b, D' (σ b) = v * σ (D b)) (w : B') : D.OperatorRing →+* D'.OperatorRing :=
  lift (CRingHom.comp σ) (C (↑v⁻¹ : B') * (X + C w)) fun b ↦ by
    have h : (↑v⁻¹ : B') * D' (σ b) = σ (D b) := by rw [hσ, v.inv_mul_cancel_left]
    simp only [RingHom.comp_apply, CRingHom_eq_C, AlgHom.id_apply, toSigmaDerivation_apply]
    rw [mul_assoc, OperatorRing.X_add_C_mul_C, mul_add, OperatorRing.C_mul_left_comm, ← C_mul, h]

variable (hσ : ∀ b, D' (σ b) = v * σ (D b))

@[simp]
theorem pullback_C (w : B') (b : B) : pullback hσ w (C b) = C (σ b) :=
  (lift_C ..).trans (CRingHom_eq_C _)

@[simp]
theorem pullback_X (w : B') : pullback hσ w X = C (↑v⁻¹ : B') * (X + C w) :=
  lift_X ..

/-- The image of `X` in the form `v * pullback X = X + w`. -/
theorem C_mul_pullback_X (w : B') : C (v : B') * pullback hσ w X = X + C w := by
  rw [pullback_X, ← mul_assoc, ← C_mul, v.mul_inv, C_one, one_mul]

/-- For `v = 1`, where `σ` commutes with the derivations, and `w = 0`, the change of variables is
the map `Derivation.OperatorRing.map` on coefficients. -/
@[simp]
theorem pullback_one (hσ : ∀ b, D' (σ b) = (1 : B'ˣ) * σ (D b)) :
    pullback hσ 0 = map σ fun b ↦ by rw [hσ, Units.val_one, one_mul] :=
  ringHom_ext (by simp) (by simp)

/-- **Changes of variables compose.** The change of variables by `(σ, v, w)` followed by the one by
`(τ, u, w')` is the one by `(τ ∘ σ, u τ(v), w' + u τ(w))`. -/
theorem pullback_comp_pullback {R'' B'' : Type*} [CommSemiring R''] [CommSemiring B'']
    [Algebra R'' B''] {D'' : Derivation R'' B'' B''} {τ : B' →+* B''} {u : B''ˣ}
    (hτ : ∀ b, D'' (τ b) = u * τ (D' b)) (w : B') (w' : B'') :
    (pullback hτ w').comp (pullback hσ w) =
      pullback (σ := τ.comp σ) (v := u * Units.map (τ : B' →* B'') v)
        (fun b ↦ by simp [hτ, hσ, mul_assoc]) (w' + u * τ w) := by
  refine ringHom_ext (by simp) ?_
  have hu : (C (↑u⁻¹ : B'') : D''.OperatorRing) * C (u * τ w) = C (τ w) := by
    rw [← C_mul, u.inv_mul_cancel_left]
  have hv : ((u * Units.map (τ : B' →* B'') v)⁻¹ : B''ˣ) = τ ↑v⁻¹ * (↑u⁻¹ : B'') := by
    rw [mul_inv_rev, ← map_inv, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
  simp only [RingHom.comp_apply, pullback_X, pullback_C, map_mul, map_add, hv, C_mul (τ ↑v⁻¹),
    mul_assoc]
  rw [← hu, ← mul_add, add_assoc]

/-- Adding the logarithmic derivative of a unit `s` to `w` conjugates the change of variables by
`s`: the image of `P` becomes `s⁻¹ P' s`, where `P'` is its image for `w`. -/
theorem C_mul_pullback_add_logDeriv (w : B') (s : B'ˣ) (P : D.OperatorRing) :
    C (s : B') * pullback hσ (w + D'.logDeriv (.ofMul s)) P = pullback hσ w P * C (s : B') := by
  induction P using induction_on_mul with
  | C b => simp only [pullback_C, ← C_mul, mul_comm]
  | X =>
    have hs : C (s : B') * (X + C (w + D'.logDeriv (.ofMul s))) =
        (X + C w) * (C (s : B') : D'.OperatorRing) := by
      rw [OperatorRing.X_add_C_mul_C, ← D'.val_smul_logDeriv, smul_eq_mul, C_mul, ← mul_add,
        add_assoc, ← map_add C]
    rw [pullback_X, pullback_X, mul_assoc, ← hs, OperatorRing.C_mul_left_comm]
  | add P Q hP hQ => rw [map_add, map_add, mul_add, add_mul, hP, hQ]
  | mul P Q hP hQ => rw [map_mul, map_mul, ← mul_assoc, hP, mul_assoc, hQ, mul_assoc]

/-- The change of variables with `w = 0` is compatible with the actions on functions: `σ` carries
`P • b` to the action of the image of `P` on `σ b`. -/
theorem pullback_smul_map (P : D.OperatorRing) (b : B) :
    pullback hσ 0 P • σ b = σ (P • b) := by
  induction P using induction_on_mul generalizing b with
  | C a => simp [C_smul]
  | X => simp [mul_smul, C_smul, hσ, -C_mul_monomial]
  | add P Q hP hQ => rw [map_add, add_smul, add_smul, hP, hQ, map_add]
  | mul P Q hP hQ => rw [map_mul, mul_smul, mul_smul, hQ, hP]

/-! ### Degree and leading coefficients -/

private theorem pullback_monomial (w : B') (k : ℕ) (b : B) :
    pullback hσ w (monomial k b) = C (σ b) * pullback hσ w X ^ k := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, pullback_C]

private theorem natDegree_pullback_X_pow_le (w : B') (k : ℕ) :
    (pullback hσ w X ^ k).natDegree ≤ k := by
  have hX : (pullback hσ w X).natDegree ≤ 1 := natDegree_le_iff.2 fun i hi ↦ by
    simp [coeff_X, coeff_C, show i ≠ 0 by lia, show i ≠ 1 by lia]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact (natDegree_mul_le _ _).trans (add_le_add ih hX)

private theorem coeff_pullback_X_pow_self (w : B') (k : ℕ) :
    coeff (pullback hσ w X ^ k) k = (↑(v⁻¹ ^ k) : B') := by
  induction k with
  | zero => simp [← C_one, coeff_C, -map_one]
  | succ k ih =>
    rw [pow_succ', pullback_X, mul_assoc, coeff_C_mul, add_mul, coeff_add, coeff_X_mul_succ,
      coeff_C_mul, ← pullback_X hσ, ih,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_pullback_X_pow_le hσ w k))]
    simp [pow_succ']

private theorem coeff_pullback_X_pow_succ (w : B') (k : ℕ) :
    coeff (pullback hσ w X ^ (k + 1)) k = (↑(v⁻¹ ^ (k + 1)) : B') *
      (((k + 1 : ℕ) : B') * w + ((k + 1).choose 2 : B') * D'.logDeriv (.ofMul v⁻¹)) := by
  induction k with
  | zero => simp [coeff_C, coeff_X]
  | succ k ih =>
    have hD : D' (↑(v⁻¹ ^ (k + 1)) : B') =
        (↑(v⁻¹ ^ (k + 1)) : B') * (((k + 1 : ℕ) : B') * D'.logDeriv (.ofMul v⁻¹)) := by
      rw [← D'.val_smul_logDeriv, ofMul_pow, map_nsmul, nsmul_eq_mul, smul_eq_mul]
    rw [pow_succ', pullback_X, mul_assoc, coeff_C_mul, add_mul, coeff_add, coeff_X_mul_succ,
      coeff_C_mul, ← pullback_X hσ, ih, coeff_pullback_X_pow_self, toSigmaDerivation_apply, hD,
      AlgHom.id_apply, Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, pow_succ' _ (k + 1),
      Units.val_mul]
    push_cast
    ring

private theorem coeff_pullback_of_natDegree_le (w : B') {L : D.OperatorRing} {n : ℕ}
    (hL : L.natDegree ≤ n) (k : ℕ) :
    coeff (pullback hσ w L) k =
      ∑ i : Fin (n + 1), σ (coeff L i) * coeff (pullback hσ w X ^ (i : ℕ)) k := by
  conv_lhs => rw [eq_sum_fin_monomial (n := n + 1) fun i hi ↦ natDegree_le_iff.1 hL i hi]
  simp only [map_sum, finsetSum_coeff, pullback_monomial, coeff_C_mul]

/-- A change of variables does not raise the degree of an operator. -/
theorem natDegree_pullback_le (w : B') (L : D.OperatorRing) :
    (pullback hσ w L).natDegree ≤ L.natDegree :=
  natDegree_le_iff.2 fun i hi ↦ by
    rw [coeff_pullback_of_natDegree_le hσ w le_rfl]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [natDegree_le_iff.1 (natDegree_pullback_X_pow_le hσ w j) i (by lia), mul_zero]

/-- The coefficient of degree `n` of an operator `L` of degree at most `n` is multiplied by `v⁻ⁿ`
under a change of variables. -/
theorem pow_mul_coeff_pullback (w : B') {L : D.OperatorRing} {n : ℕ} (hL : L.natDegree ≤ n) :
    (v : B') ^ n * coeff (pullback hσ w L) n = σ (coeff L n) := by
  rw [coeff_pullback_of_natDegree_le hσ w hL, Finset.sum_eq_single_of_mem (Fin.last n)
    (Finset.mem_univ _) fun i _ hi ↦ ?_]
  · rw [Fin.val_last, coeff_pullback_X_pow_self, mul_left_comm, ← Units.val_pow_eq_pow_val,
      inv_pow, Units.mul_inv, mul_one]
  · rw [natDegree_le_iff.1 (natDegree_pullback_X_pow_le hσ w i) n (Fin.val_lt_last hi), mul_zero]

/-- The coefficient of degree `n` of the image of an operator `L` of degree at most `n + 1` under a
change of variables. The logarithmic derivative of `v⁻¹` is `-(D' v / v)`. -/
theorem pow_succ_mul_coeff_pullback (w : B') {L : D.OperatorRing} {n : ℕ}
    (hL : L.natDegree ≤ n + 1) :
    (v : B') ^ (n + 1) * coeff (pullback hσ w L) n =
      v * σ (coeff L n) + σ (coeff L (n + 1)) * (((n + 1 : ℕ) : B') * w +
        ((n + 1).choose 2 : B') * D'.logDeriv (.ofMul v⁻¹)) := by
  have hv (k : ℕ) : (v : B') ^ k * (↑(v⁻¹ ^ k) : B') = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv]
  have hlt : ∑ i : Fin n, σ (coeff L i) * coeff (pullback hσ w X ^ (i : ℕ)) n = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [natDegree_le_iff.1 (natDegree_pullback_X_pow_le hσ w i) n i.is_lt, mul_zero]
  rw [coeff_pullback_of_natDegree_le hσ w hL, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [hlt, coeff_pullback_X_pow_self, coeff_pullback_X_pow_succ]
  set K := ((n + 1 : ℕ) : B') * w + ((n + 1).choose 2 : B') * D'.logDeriv (.ofMul v⁻¹)
  calc _ = v * σ (coeff L n) * (v ^ n * (↑(v⁻¹ ^ n) : B')) +
        σ (coeff L (n + 1)) * K * (v ^ (n + 1) * (↑(v⁻¹ ^ (n + 1)) : B')) := by ring
    _ = _ := by rw [hv, hv, mul_one, mul_one]

end OperatorRing

/-! ### Operators between densities -/

section Density

variable (m : ℕ)

/-- The element `w = (m / 2) (D v / v)` for `n = m + 1` invertible, written as
`(n (n - 1) / 2) (D v / v) / n`, so that `2` does not have to be invertible. By
`Derivation.OperatorRing.pow_succ_mul_coeff_pullback` it is the value of `w` for which a change of
variables does not create a term of degree `n - 1` in a monic operator of degree `n`. -/
def densityShift (D : Derivation R B B) [Invertible ((m + 1 : ℕ) : B)] (v : Bˣ) : B :=
  ⅟((m + 1 : ℕ) : B) * (((m + 1).choose 2 : B) * D.logDeriv (.ofMul v))

section Shift

variable [Invertible ((m + 1 : ℕ) : B)]

/-- The defining formula `densityShift m v = (n (n - 1) / 2) (D v / v) / n`, `n = m + 1`. -/
theorem densityShift_def (v : Bˣ) :
    D.densityShift m v = ⅟((m + 1 : ℕ) : B) * (((m + 1).choose 2 : B) * D.logDeriv (.ofMul v)) :=
  (rfl)

/-- The equation `n w = (n (n - 1) / 2) (D v / v)`, `n = m + 1`, which characterizes
`w = densityShift m v`. -/
theorem natCast_mul_densityShift (v : Bˣ) :
    ((m + 1 : ℕ) : B) * D.densityShift m v = ((m + 1).choose 2 : B) * D.logDeriv (.ofMul v) :=
  mul_invOf_cancel_left' _ _

/-- The element `densityShift m v` is a half of `m (D v / v)`. -/
theorem two_mul_densityShift (v : Bˣ) :
    2 * D.densityShift m v = m * D.logDeriv (.ofMul v) := by
  have h : ((m + 1 : ℕ) : B) * m = (m + 1).choose 2 * 2 := by
    exact_mod_cast congrArg (Nat.cast (R := B)) (by simpa using Nat.add_one_mul_choose_eq m 1)
  refine (isUnit_of_invertible ((m + 1 : ℕ) : B)).mul_left_cancel ?_
  rw [mul_left_comm, natCast_mul_densityShift, ← mul_assoc, ← mul_assoc, h, mul_comm (2 : B)]

@[simp]
theorem densityShift_one : D.densityShift m 1 = 0 := by
  simp [densityShift_def]

/-- `densityShift m` turns products of units into sums. -/
theorem densityShift_mul (u v : Bˣ) :
    D.densityShift m (u * v) = D.densityShift m u + D.densityShift m v := by
  simp only [densityShift_def, ofMul_mul, map_add, mul_add]

/-- For a unit `v = r²` with a square root, `densityShift m v` is the logarithmic derivative of
`rᵐ`, that is, `m (D r / r)`. -/
theorem densityShift_sq (r : Bˣ) :
    D.densityShift m (r ^ 2) = m * D.logDeriv (.ofMul r) := by
  rw [sq, densityShift_mul, ← two_mul, two_mul_densityShift]

end Shift

/-- The chain rule for `densityShift`. Only the value of the derivations at the unit matters. -/
theorem densityShift_map [Invertible ((m + 1 : ℕ) : B)] [Invertible ((m + 1 : ℕ) : B')]
    {v : B'} (u : Bˣ) (hu : D' (σ u) = v * σ (D u)) :
    D'.densityShift m (Units.map (σ : B →* B') u) = v * σ (D.densityShift m u) := by
  have hlog : D'.logDeriv (.ofMul (Units.map (σ : B →* B') u)) = v * σ (D.logDeriv (.ofMul u)) := by
    simpa using D.logDeriv_map D' (T := v • σ.toSemilinearMap) (u := u) (by simpa using hu)
  refine (isUnit_of_invertible ((m + 1 : ℕ) : B')).mul_left_cancel ?_
  rw [natCast_mul_densityShift, hlog, mul_left_comm, mul_left_comm ((m + 1 : ℕ) : B'),
    ← _root_.map_natCast σ (m + 1), ← map_mul, natCast_mul_densityShift, map_mul,
    _root_.map_natCast]

namespace OperatorRing

variable [Invertible ((m + 1 : ℕ) : B')] (hσ : ∀ b, D' (σ b) = v * σ (D b))

/-- **The change of variables on operators between densities.** Let `n = m + 1` be invertible in
`B'`, and let `σ : B →+* B'` satisfy the chain rule `D' (σ b) = v * σ (D b)`. If `σ` is the
substitution of a function `g`, with `v = g'`, then a density `f (dt)^λ` of weight `λ` pulls back to
`v^λ σ(f) (dt)^λ`. An operator `L` from the densities of weight `(1 - n) / 2` to those of weight
`(1 + n) / 2` therefore becomes `v^((1 + n) / 2) L' v^((n - 1) / 2)`, where `L'` is `L` in the new
variable. This is `vⁿ` times the change of variables with `w = densityShift m v`, which needs no
square root of `v` and is taken as the definition. For the comparison see
`Derivation.OperatorRing.densityPullback_eq_of_sq_eq`. -/
def densityPullback : D.OperatorRing →+ D'.OperatorRing :=
  (AddMonoidHom.mulLeft (C ((v : B') ^ (m + 1)))).comp
    (pullback hσ (D'.densityShift m v)).toAddMonoidHom

theorem densityPullback_apply (L : D.OperatorRing) :
    densityPullback m hσ L = C ((v : B') ^ (m + 1)) * pullback hσ (D'.densityShift m v) L :=
  (rfl)

/-- The operator depends on `σ` and `v`, and not on the proof of the chain rule. -/
theorem densityPullback_congr {σ' : B →+* B'} {v' : B'ˣ} (hσσ' : σ = σ') (hv : v = v')
    (hσ' : ∀ b, D' (σ' b) = v' * σ' (D b)) : densityPullback m hσ = densityPullback m hσ' := by
  subst hσσ' hv
  rfl

/-- The change of variables on operators is `σ`-semilinear for multiplication on the left. -/
theorem densityPullback_C_mul (b : B) (L : D.OperatorRing) :
    densityPullback m hσ (C b * L) = C (σ b) * densityPullback m hσ L := by
  rw [densityPullback_apply, densityPullback_apply, map_mul, pullback_C,
    OperatorRing.C_mul_left_comm]

/-- If `σ` commutes with the derivations, that is, for `v = 1`, the change of variables applies `σ`
to the coefficients. -/
@[simp]
theorem densityPullback_one (hσ : ∀ b, D' (σ b) = (1 : B'ˣ) * σ (D b)) (L : D.OperatorRing) :
    densityPullback m hσ L = map σ (fun b ↦ by rw [hσ, Units.val_one, one_mul]) L := by
  rw [densityPullback_apply, densityShift_one, pullback_one]
  simp

/-- **The changes of variables on operators compose**: the one along `(σ, v)` followed by the
one along `(τ, u)` is the one along `(τ ∘ σ, u τ(v))`. -/
theorem densityPullback_densityPullback {R'' B'' : Type*} [CommSemiring R''] [CommSemiring B'']
    [Algebra R'' B''] {D'' : Derivation R'' B'' B''} {τ : B' →+* B''} {u : B''ˣ}
    [Invertible ((m + 1 : ℕ) : B'')] (hτ : ∀ b, D'' (τ b) = u * τ (D' b)) (L : D.OperatorRing) :
    densityPullback m hτ (densityPullback m hσ L) =
      densityPullback (σ := τ.comp σ) (v := u * Units.map (τ : B' →* B'') v) m
        (fun b ↦ by simp [hτ, hσ, mul_assoc]) L := by
  rw [densityPullback_apply m hσ, densityPullback_C_mul, densityPullback_apply,
    densityPullback_apply, ← RingHom.comp_apply, pullback_comp_pullback hσ hτ, ← mul_assoc, ← C_mul]
  simp only [densityShift_mul, densityShift_map m v (hτ v), Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass, mul_pow, map_pow, mul_comm]

/-- **Naturality of the change of variables on operators.** Let `ρ` and `ρ'` be ring homomorphisms
that commute with the derivations. If they carry the change of variables `(σ, v)` to `(τ, u)`, that
is, `ρ' ∘ σ = τ ∘ ρ` and `ρ'(v) = u`, then the induced maps on operators commute with the changes of
variables. -/
theorem map_densityPullback {S C S' C' : Type*} [CommSemiring S] [CommSemiring C] [Algebra S C]
    [CommSemiring S'] [CommSemiring C'] [Algebra S' C'] {E : Derivation S C C}
    {E' : Derivation S' C' C'}
    [Invertible ((m + 1 : ℕ) : C')] {τ : C →+* C'} {u : C'ˣ} (hτ : ∀ c, E' (τ c) = u * τ (E c))
    {ρ : B →+* C} (hρ : ∀ b, ρ (D b) = E (ρ b)) {ρ' : B' →+* C'} (hρ' : ∀ b, ρ' (D' b) = E' (ρ' b))
    (hcomm : ρ'.comp σ = τ.comp ρ) (hu : Units.map (ρ' : B' →* C') v = u) (L : D.OperatorRing) :
    map ρ' hρ' (densityPullback m hσ L) = densityPullback m hτ (map ρ hρ L) := by
  subst hu
  have hw : ρ' (D'.densityShift m v) = E'.densityShift m (Units.map (ρ' : B' →* C') v) := by
    simpa using (densityShift_map (D := D') (D' := E') (σ := ρ') (v := 1) m v
      (by simpa using (hρ' v).symm)).symm
  have h : (map ρ' hρ').comp (pullback hσ (D'.densityShift m v)) =
      (pullback hτ (E'.densityShift m (Units.map (ρ' : B' →* C') v))).comp (map ρ hρ) := by
    refine ringHom_ext (fun b ↦ ?_) ?_
    · simpa using congrArg (OreExtension.C : C' → E'.OperatorRing) (RingHom.congr_fun hcomm b)
    · simp only [RingHom.comp_apply, pullback_X, map_X, map_C, map_mul, map_add, hw, ← map_inv,
        Units.coe_map, MonoidHom.coe_ofClass]
  simpa [densityPullback_apply] using
    congr((OreExtension.C (ρ' v ^ (m + 1)) : E'.OperatorRing) * $h L)

/-- **The transformation law in terms of a square root.** If `v = r²`, the operator `L` becomes
`rᵐ⁺² L' rᵐ`, where `L'` is `L` in the new variable. This is the transformation law of an operator
from the `-m`-th to the `(m + 2)`-th power of a square root of the line bundle of differentials. The
left side does not involve `r`, so all square roots of `v` give the same operator. -/
theorem densityPullback_eq_of_sq_eq {r : B'ˣ} (hr : r ^ 2 = v) (L : D.OperatorRing) :
    densityPullback m hσ L =
      C ((r : B') ^ (m + 2)) * pullback hσ 0 L * C ((r : B') ^ m) := by
  have h := C_mul_pullback_add_logDeriv hσ 0 (r ^ m) L
  rw [ofMul_pow, map_nsmul, nsmul_eq_mul, zero_add, ← densityShift_sq, hr, Units.val_pow_eq_pow_val]
    at h
  rw [mul_assoc, ← h, ← mul_assoc, ← C_mul, densityPullback_apply]
  congr 3
  rw [← hr, Units.val_pow_eq_pow_val]
  ring

/-- If `v = r²`, the transformed operator carries `r⁻ᵐ σ(b)` to `rᵐ⁺² σ(L b)`. In particular, if `b`
is a solution of `L b = 0`, then `r⁻ᵐ σ(b)` is a solution of the transformed equation. -/
theorem densityPullback_smul_of_sq_eq {r : B'ˣ} (hr : r ^ 2 = v) (L : D.OperatorRing) (b : B) :
    densityPullback m hσ L • ((↑(r ^ m)⁻¹ : B') * σ b) = (r : B') ^ (m + 2) * σ (L • b) := by
  rw [densityPullback_eq_of_sq_eq m hσ hr, mul_smul, mul_smul, C_smul, C_smul, smul_eq_mul,
    smul_eq_mul, ← Units.val_pow_eq_pow_val r m, Units.mul_inv_cancel_left, pullback_smul_map]

/-- The transformation of operators between densities does not raise the degree. -/
theorem natDegree_densityPullback_le (L : D.OperatorRing) :
    (densityPullback m hσ L).natDegree ≤ L.natDegree := by
  rw [densityPullback_apply]
  refine (natDegree_mul_le _ _).trans ?_
  rw [natDegree_C, zero_add]
  exact natDegree_pullback_le hσ _ L

variable {m} {L : D.OperatorRing} (hdeg : L.natDegree ≤ m + 1)
include hdeg

/-- The coefficient `l` of degree `m + 1` of an operator of degree at most `m + 1` transforms by
`l ↦ σ(l)`. In particular, if it is `1`, so is that of the transformed operator. -/
theorem coeff_densityPullback_succ :
    coeff (densityPullback m hσ L) (m + 1) = σ (coeff L (m + 1)) := by
  rw [densityPullback_apply, coeff_C_mul, pow_mul_coeff_pullback hσ _ hdeg]

/-- The coefficient `l` of degree `m` of an operator of degree at most `m + 1` transforms by
`l ↦ v σ(l)`. In particular, the operators of degree at most `m + 1` without a term of degree `m`
are preserved. -/
theorem coeff_densityPullback : coeff (densityPullback m hσ L) m = v * σ (coeff L m) := by
  rw [densityPullback_apply, coeff_C_mul, pow_succ_mul_coeff_pullback hσ _ hdeg,
    natCast_mul_densityShift, ← mul_add, ← map_add, ← ofMul_mul, mul_inv_cancel, ofMul_one,
    map_zero, mul_zero, mul_zero, add_zero]

end OperatorRing

end Density

end Semiring

section Ring

open OperatorRing

variable {R B R' B' : Type*} [CommSemiring R] [CommRing B] [Algebra R B] [CommSemiring R']
  [CommRing B'] [Algebra R' B'] {D : Derivation R B B} {D' : Derivation R' B' B'}
  {σ : B →+* B'} {v : B'ˣ} (hσ : ∀ b, D' (σ b) = v * σ (D b))

/-- **The transformation law of `X² - q`.** The operator `X² - q` becomes
`X² - (v² σ(q) - (1/2) S(v))`, where `S(v)` is the Schwarzian of `v`. So `q` transforms as a
projective connection. -/
theorem OperatorRing.densityPullback_X_sq_sub_C [Invertible (2 : B')] (q : B) :
    densityPullback 1 hσ (X ^ 2 - C q) =
      X ^ 2 - C ((v : B') ^ 2 * σ q - ⅟(2 : B') * D'.schwarzian v) := by
  set w := D'.densityShift 1 v with hw
  have hv : D'.logDeriv (.ofMul v) = 2 * w := by
    rw [hw, two_mul_densityShift, Nat.cast_one, one_mul]
  have hinv : D' ↑v⁻¹ = ↑v⁻¹ * -(2 * w) := by
    rw [← hv, ← D'.val_smul_logDeriv v⁻¹, ofMul_inv, map_neg, smul_eq_mul]
  have hX : (X + C w : D'.OperatorRing) * C (↑v⁻¹ : B') = C (↑v⁻¹ : B') * (X - C w) := by
    rw [OperatorRing.X_add_C_mul_C, hinv, C_mul, ← mul_add, sub_eq_add_neg, add_assoc,
      ← map_add C, ← map_neg C]
    ring_nf
  have hX2 : C ((v : B') ^ 2) * pullback hσ w (X ^ 2) = X ^ 2 - C (w ^ 2 - D' w) := by
    calc C ((v : B') ^ 2) * pullback hσ w (X ^ 2)
        = C (v : B') * (C (v : B') * pullback hσ w X * pullback hσ w X) := by
          rw [sq, sq, C_mul, map_mul (pullback hσ w), mul_assoc, mul_assoc]
      _ = C (v : B') * ((X + C w) * C (↑v⁻¹ : B') * (X + C w)) := by
          rw [C_mul_pullback_X, pullback_X, mul_assoc (X + C w)]
      _ = C (v : B') * C (↑v⁻¹ : B') * ((X - C w) * (X + C w)) := by
          rw [hX, mul_assoc, mul_assoc]
      _ = X ^ 2 - C (w ^ 2 - D' w) := by
          rw [← C_mul, v.mul_inv, C_one, one_mul, X_sub_C_mul_X_add_C]
  have hw2 : ⅟(2 : B') * D'.schwarzian v = D' w - w ^ 2 := by
    rw [D'.schwarzian_def, hv, D'.leibniz, D'.map_ofNat, smul_zero, add_zero, smul_eq_mul]
    linear_combination (D' w - w ^ 2 * (⅟(2 : B') * 2 + 1)) * invOf_mul_self (2 : B')
  rw [densityPullback_apply, map_sub, mul_sub, hX2, pullback_C, ← C_mul, sub_sub, ← map_add C, hw2]
  ring_nf

end Ring

end Derivation
