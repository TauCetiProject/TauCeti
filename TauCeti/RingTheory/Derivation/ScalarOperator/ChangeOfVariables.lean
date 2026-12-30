/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ScalarOperator.Gauge
public import TauCeti.RingTheory.Derivation.Schwarzian
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Scalar differential operators under a change of variables

Let `B` and `B'` be commutative rings with derivations `D` and `D'`, and let `σ : B →+* B'` satisfy
the chain rule `D' (σ b) = v σ(D b)` for a unit `v` of `B'`. The basic example is the substitution
`f ↦ f ∘ g` of a function `g` of one variable, with `v = g'`. This file describes how the scalar
differential operator `L` obtained by elimination from a system `y' + A y = 0`
(`Derivation.scalarOperator`) changes when the system is pulled back to `y' + v σ(A) y = 0`.

In the new variable `D` becomes `v⁻¹ X`. The operator `L`, monic of degree `n = m + 1`, becomes
`vⁿ L'`, where `L'` is obtained from `L` by applying `σ` to the coefficients and substituting
`v⁻¹ (X + w)` for `X`. Here `w` depends on the scalar matrix that is added to the system. The
operator `vⁿ L'` is monic of degree `n`, and for `w = ((n - 1) / 2) v' / v` it has no term of degree
`n - 1` if `L` has none. With this `w` the operator transforms as a map

`ω^((1 - n) / 2) → ω^((1 + n) / 2)`

between powers of the line bundle `ω` of differentials: `L` becomes
`v^((1 + n) / 2) L₀ v^((n - 1) / 2)`, where `L₀` is `L` in the new variable. If `n` is even, these
powers are formed with a square root of `v`, but the operator does not depend on the root, and it is
defined without one.

## Main definitions

* `Derivation.OperatorRing.pullback`: the ring homomorphism `X ↦ v⁻¹ (X + w)` between rings of
  differential operators.
* `Derivation.densityShift D m v`: the element `(m / 2) v' / v`.
* `Derivation.OperatorRing.densityPullback m`: the transformation of operators of order `m + 1` from
  densities of weight `-m / 2` to densities of weight `m / 2 + 1`.

## Main results

* `Derivation.scalarOperator_matrixGauge_diagonal_smul_map`,
  `Derivation.scalarOperator_matrixGauge_diagonal_densityShift`: elimination commutes with changes
  of variables.
* `Derivation.OperatorRing.densityPullback_densityPullback`: the transformations compose.
* `Derivation.OperatorRing.densityPullback_eq_of_sq_eq`: the formula in terms of a square root of
  `v`, and its independence of the root.
* `Derivation.OperatorRing.coeff_densityPullback_succ`,
  `Derivation.OperatorRing.coeff_densityPullback`: monic operators of degree `m + 1` and operators
  without a term of degree `m` are preserved.
* `Derivation.OperatorRing.map_densityPullback`: naturality in the rings with derivations.
* `Derivation.OperatorRing.densityPullback_X_sq_sub_C`: for `X² - q` the transformation is
  `q ↦ v² σ(q) - (1/2) S(v)`, with `S(v)` the Schwarzian.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.5.
-/

public noncomputable section

open TauCeti TauCeti.OreExtension Matrix
open scoped Matrix.Module

namespace Derivation

section Semiring

variable {R B R' B' : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [CommSemiring R']
  [CommSemiring B'] [Algebra R' B'] {D : Derivation R B B} {D' : Derivation R' B' B'}
  {σ : B →+* B'} {v : B'ˣ}

namespace OperatorRing

/-! ### The change of variables on differential operators -/

private theorem X_add_C_mul_C (w b : B') :
    (X + C w : D'.OperatorRing) * C b = C b * (X + C w) + C (D' b) := by
  rw [add_mul, OperatorRing.X_mul_C, mul_add, ← C_mul, ← C_mul, mul_comm w, add_right_comm]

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
    rw [mul_assoc, X_add_C_mul_C, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul, h,
      mul_comm (σ b)]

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
theorem pullback_one (hσ : ∀ b, D' (σ b) = (1 : B'ˣ) * σ (D b)) :
    pullback hσ 0 = map σ fun b ↦ by rw [hσ, Units.val_one, one_mul] :=
  ringHom_ext (by simp) (by simp)

/-- **Changes of variables compose.** The change of variables by `(σ, v, w)` followed by the one by
`(τ, u, w')` is the one by `(τ ∘ σ, u τ(v), w' + u τ(w))`. -/
theorem pullback_comp_pullback {R'' B'' : Type*} [CommSemiring R''] [CommRing B''] [Algebra R'' B'']
    {D'' : Derivation R'' B'' B''} {τ : B' →+* B''} {u : B''ˣ}
    (hτ : ∀ b, D'' (τ b) = u * τ (D' b)) (w : B') (w' : B'') :
    (pullback hτ w').comp (pullback hσ w) =
      pullback (σ := τ.comp σ) (v := u * Units.map (τ : B' →* B'') v)
        (fun b ↦ by simp [hτ, hσ, mul_assoc]) (w' + u * τ w) := by
  refine ringHom_ext (by simp) ?_
  have hu : (C (↑u⁻¹ : B'') : D''.OperatorRing) * C (u * τ w) = C (τ w) := by
    rw [← C_mul, u.inv_mul_cancel_left]
  have hv : ((u * Units.map (τ : B' →* B'') v)⁻¹ : B''ˣ) = τ ↑v⁻¹ * (↑u⁻¹ : B'') := by
    rw [mul_inv, ← map_inv, mul_comm]; simp
  rw [RingHom.comp_apply, pullback_X, pullback_X, map_mul, map_add, pullback_C, pullback_C,
    pullback_X, hv, C_mul, mul_assoc, ← hu, ← mul_add, add_assoc, ← map_add C]

/-- Adding the logarithmic derivative of a unit `s` to `w` conjugates the change of variables by
`s`: the image of `P` becomes `s⁻¹ P' s`, where `P'` is its image for `w`. -/
theorem C_mul_pullback_add_logDeriv (w : B') (s : B'ˣ) (P : D.OperatorRing) :
    C (s : B') * pullback hσ (w + D'.logDeriv (.ofMul s)) P = pullback hσ w P * C (s : B') := by
  induction P using induction_on_mul with
  | C b => simp only [pullback_C, ← C_mul, mul_comm]
  | X =>
    have hs : C (s : B') * (X + C (w + D'.logDeriv (.ofMul s))) =
        (X + C w) * (C (s : B') : D'.OperatorRing) := by
      rw [X_add_C_mul_C, ← D'.val_smul_logDeriv, smul_eq_mul, C_mul, ← mul_add, add_assoc,
        ← map_add C]
    rw [pullback_X, pullback_X, mul_assoc, ← hs, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      mul_comm]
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

end OperatorRing

/-! ### Operators between densities -/

section Density

variable (m : ℕ)

/-- The element `w = (m / 2) (D v / v)`, written as `(n (n - 1) / 2) (D v / v) / n` with
`n = m + 1`, so that only `n` has to be invertible. By
`Derivation.OperatorRing.coeff_C_pow_mul_pullback` it is the value of `w` for which a change of
variables does not create a term of degree `n - 1` in a monic operator of degree `n`. -/
def densityShift (D : Derivation R B B) [Invertible ((m + 1 : ℕ) : B)] (v : Bˣ) : B :=
  ⅟((m + 1 : ℕ) : B) * (((m + 1).choose 2 : B) * D.logDeriv (.ofMul v))

section Shift

variable [Invertible ((m + 1 : ℕ) : B)]

/-- The equation `n w = (n (n - 1) / 2) (D v / v)`, `n = m + 1`, which defines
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
  simp [densityShift]

/-- `densityShift m` turns products of units into sums. -/
theorem densityShift_mul (u v : Bˣ) :
    D.densityShift m (u * v) = D.densityShift m u + D.densityShift m v := by
  simp only [densityShift, ofMul_mul, map_add, mul_add]

/-- For a unit `v = r²` with a square root, `densityShift m v` is the logarithmic derivative of
`rᵐ`, that is, `m (D r / r)`. -/
theorem densityShift_sq (r : Bˣ) :
    D.densityShift m (r ^ 2) = m * D.logDeriv (.ofMul r) := by
  rw [sq, densityShift_mul, ← two_mul, two_mul_densityShift]

end Shift

/-- The chain rule for `densityShift`. -/
theorem densityShift_map [Invertible ((m + 1 : ℕ) : B)] [Invertible ((m + 1 : ℕ) : B')]
    (hσ : ∀ b, D' (σ b) = v * σ (D b)) (u : Bˣ) :
    D'.densityShift m (Units.map (σ : B →* B') u) = v * σ (D.densityShift m u) := by
  have hu : D'.logDeriv (.ofMul (Units.map (σ : B →* B') u)) = v * σ (D.logDeriv (.ofMul u)) := by
    simpa using D.logDeriv_map D' (T := (v : B') • σ.toSemilinearMap) (u := u) (by simpa using hσ u)
  refine (isUnit_of_invertible ((m + 1 : ℕ) : B')).mul_left_cancel ?_
  rw [natCast_mul_densityShift, hu, mul_left_comm, mul_left_comm ((m + 1 : ℕ) : B'),
    ← _root_.map_natCast σ (m + 1), ← map_mul, natCast_mul_densityShift, map_mul,
    _root_.map_natCast]

namespace OperatorRing

variable [Invertible ((m + 1 : ℕ) : B')] (hσ : ∀ b, D' (σ b) = v * σ (D b))

/-- **The change of variables on operators between densities.** Let `n = m + 1` and let
`σ : B →+* B'` satisfy the chain rule `D' (σ b) = v * σ (D b)`. If `σ` is the substitution of a
function `g`, with `v = g'`, then a density `f (dt)^λ` of weight `λ` pulls back to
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
  rw [densityPullback_apply, densityPullback_apply, map_mul, pullback_C, ← mul_assoc, ← mul_assoc,
    ← C_mul, ← C_mul, mul_comm]

/-- If `σ` commutes with the derivations, that is, for `v = 1`, the change of variables applies `σ`
to the coefficients. -/
theorem densityPullback_one (hσ : ∀ b, D' (σ b) = (1 : B'ˣ) * σ (D b)) (L : D.OperatorRing) :
    densityPullback m hσ L = map σ (fun b ↦ by rw [hσ, Units.val_one, one_mul]) L := by
  rw [densityPullback_apply, densityShift_one, pullback_one]
  simp

/-- **The changes of variables on operators compose**: the one along `(σ, v)` followed by the
one along `(τ, u)` is the one along `(τ ∘ σ, u τ(v))`. -/
theorem densityPullback_densityPullback {R'' B'' : Type*} [CommSemiring R''] [CommRing B'']
    [Algebra R'' B''] {D'' : Derivation R'' B'' B''} {τ : B' →+* B''} {u : B''ˣ}
    [Invertible ((m + 1 : ℕ) : B'')] (hτ : ∀ b, D'' (τ b) = u * τ (D' b)) (L : D.OperatorRing) :
    densityPullback m hτ (densityPullback m hσ L) =
      densityPullback (σ := τ.comp σ) (v := u * Units.map (τ : B' →* B'') v) m
        (fun b ↦ by simp [hτ, hσ, mul_assoc]) L := by
  rw [densityPullback_apply m hσ, densityPullback_C_mul, densityPullback_apply,
    densityPullback_apply, ← RingHom.comp_apply, pullback_comp_pullback hσ hτ, ← mul_assoc, ← C_mul]
  simp only [densityShift_mul, densityShift_map m hτ, Units.val_mul, Units.coe_map,
    MonoidHom.coe_ofClass, mul_pow, map_pow, mul_comm]

/-- **Naturality of the change of variables on operators.** Let `ρ` and `ρ'` be ring homomorphisms
that commute with the derivations. If they carry the change of variables `(σ, v)` to `(τ, u)`, that
is, `ρ' ∘ σ = τ ∘ ρ` and `ρ'(v) = u`, then the induced maps on operators commute with the changes of
variables. -/
theorem map_densityPullback {S C S' C' : Type*} [CommSemiring S] [CommRing C] [Algebra S C]
    [CommSemiring S'] [CommRing C'] [Algebra S' C'] {E : Derivation S C C}
    {E' : Derivation S' C' C'}
    [Invertible ((m + 1 : ℕ) : C')] {τ : C →+* C'} {u : C'ˣ} (hτ : ∀ c, E' (τ c) = u * τ (E c))
    {ρ : B →+* C} (hρ : ∀ b, ρ (D b) = E (ρ b)) {ρ' : B' →+* C'} (hρ' : ∀ b, ρ' (D' b) = E' (ρ' b))
    (hcomm : ρ'.comp σ = τ.comp ρ) (hu : Units.map (ρ' : B' →* C') v = u) (L : D.OperatorRing) :
    map ρ' hρ' (densityPullback m hσ L) = densityPullback m hτ (map ρ hρ L) := by
  subst hu
  have hw : ρ' (D'.densityShift m v) = E'.densityShift m (Units.map (ρ' : B' →* C') v) := by
    simpa using (densityShift_map (v := 1) m (by simpa using fun b ↦ (hρ' b).symm) v).symm
  have h : (map ρ' hρ').comp (pullback hσ (D'.densityShift m v)) =
      (pullback hτ (E'.densityShift m (Units.map (ρ' : B' →* C') v))).comp (map ρ hρ) := by
    refine ringHom_ext (fun b ↦ ?_) ?_
    · simpa using congrArg (OreExtension.C : C' → E'.OperatorRing) (RingHom.congr_fun hcomm b)
    · rw [RingHom.comp_apply, RingHom.comp_apply, pullback_X, map_X, pullback_X, map_mul, map_add,
        map_X, map_C, map_C, hw, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass]
  rw [densityPullback_apply, densityPullback_apply, map_mul, map_C, ← RingHom.comp_apply, h,
    RingHom.comp_apply, map_pow, Units.coe_map, MonoidHom.coe_ofClass]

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

end OperatorRing

end Density

end Semiring

section Ring

variable {R B R' B' : Type*} [CommSemiring R] [CommRing B] [Algebra R B] [CommSemiring R']
  [CommRing B'] [Algebra R' B'] {D : Derivation R B B} {D' : Derivation R' B' B'}
  {σ : B →+* B'} {v : B'ˣ} {m : ℕ}

/-! ### Elimination -/

variable (hσ : ∀ b, D' (σ b) = v * σ (D b))

/-- **The connection operator under a change of variables.** Pulling `D + A` back along `σ` gives
`D' + v σ(A)`. With an additional scalar matrix `w`, its operator on the image of a vector `P` of
differential operators under the change of variables by `(σ, v, w)` is `v` times the image of
`(D + A) P`. -/
theorem matrixConnection_smul_map_add_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (w : B')
    (A : Matrix ι ι B) (P : ι → D.OperatorRing) (i : ι) :
    D'.matrixConnection ((v : B') • A.map σ + scalar ι w) (OperatorRing.pullback hσ w ∘ P) i =
      C (v : B') * OperatorRing.pullback hσ w (D.matrixConnection A P i) := by
  have hsum : ∑ j, (C (scalar ι w i j) : D'.OperatorRing) * OperatorRing.pullback hσ w (P j) =
      C w * OperatorRing.pullback hσ w (P i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj.symm]]
    simp
  simp only [matrixConnection_apply, Function.comp_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_add, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
    hsum, mul_add, OperatorRing.pullback_C, ← mul_assoc, OperatorRing.C_mul_pullback_X,
    Finset.mul_sum, C_mul]
  abel

/-- If `A` is unit upper Hessenberg, the subdiagonal entries of the pullback `v σ(A)` are equal to
`v`. The gauge transformation by the diagonal matrix `(vᵐ, …, v, 1)` makes them equal to `1`. -/
theorem isUnitUpperHessenberg_matrixGauge_diagonal_smul_map (w : B')
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} (hA : A.IsUnitUpperHessenberg) :
    (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ w)).IsUnitUpperHessenberg := by
  have hA' : ((v : B') • A.map σ + scalar (Fin (m + 1)) w).IsUpperHessenberg := by
    refine IsUpperHessenberg.add_isUpperTriangular ?_
      (by rw [scalar_apply]; exact blockTriangular_diagonal _)
    exact hA.isUpperHessenberg.map (f := fun b ↦ (v : B') * σ b) (by simp)
  rw [← UpperTriangularGroup.coe_diagonalHom]
  refine isUnitUpperHessenberg_fin_succ_iff.2
    ⟨D'.isUpperHessenberg_matrixGauge (Subtype.property _) hA', fun j ↦ ?_⟩
  have := D'.matrixGauge_apply_succ (UpperTriangularGroup.diagonalHom fun i : Fin (m + 1) ↦
    v ^ (i.rev : ℕ)) hA' (not_isMax_of_lt j.castSucc_lt_last)
  have hrev : (j.castSucc.rev : ℕ) = j.succ.rev + 1 := by
    rw [Fin.val_rev, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  rw [Fin.orderSucc_castSucc, UpperTriangularGroup.diag_diagonalHom, hrev] at this
  rw [this]
  simp [hA.apply_succ_castSucc, j.castSucc_lt_succ.ne', pow_succ]

private theorem scalarOperator_matrixGauge_diagonal_smul_map_of_hessenberg (w : B')
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) B} (hA : A.IsUnitUpperHessenberg) :
    D'.scalarOperator (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ w)) =
        C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w (D.scalarOperator A) := by
  set g : GL (Fin (m + 1)) B' := GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ)
  have hg (y : Fin (m + 1) → D'.OperatorRing) (i : Fin (m + 1)) :
      ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) B').map (C : B' → D'.OperatorRing) • y) i =
        C ((v : B') ^ (i.rev : ℕ)) * y i := by
    rw [Matrix.Module.smul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      fun j _ hj ↦ by simp [g, hj.symm]]
    simp [g]
  have h (i : Fin (m + 1)) : D'.matrixConnection (D'.matrixGauge g ((v : B') • A.map σ +
      scalar _ w)) ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) B').map (C : B' → D'.OperatorRing) •
        (OperatorRing.pullback hσ w ∘ D.eliminationVector A)) i =
      C ((v : B') ^ (i.rev : ℕ)) * (C (v : B') *
        OperatorRing.pullback hσ w (D.matrixConnection A (D.eliminationVector A) i)) := by
    rw [matrixConnection_matrixGauge, hg, matrixConnection_smul_map_add_scalar hσ]
  have hP := D'.eq_eliminationVector
    (isUnitUpperHessenberg_matrixGauge_diagonal_smul_map (D' := D') (σ := σ) (v := v) w hA)
    (P := (g : Matrix (Fin (m + 1)) (Fin (m + 1)) B').map (C : B' → D'.OperatorRing) •
      (OperatorRing.pullback hσ w ∘ D.eliminationVector A)) (by simp [hg])
    fun i ↦ by rw [h, D.matrixConnection_eliminationVector_succ hA]; simp
  rw [scalarOperator_def, ← hP, h, D.scalarOperator_def]
  simp only [map_mul, ← C_neg_one_pow, OperatorRing.pullback_C, ← mul_assoc, ← C_mul]
  congr 2
  simp only [Fin.rev_zero, Fin.val_last, map_pow, map_neg, map_one]
  ring

/-- **Elimination commutes with changes of variables.** Let `A` be a matrix of order `m + 1` with
scalar operator `L`. The gauge transform of the pullback `v σ(A) + w` by the diagonal matrix
`(vᵐ, …, v, 1)` has the scalar operator `vᵐ⁺¹ L'`, where `L'` is the image of `L` under the change
of variables by `(σ, v, w)`. If `A` is unit upper Hessenberg, so is this gauge transform
(`Derivation.isUnitUpperHessenberg_matrixGauge_diagonal_smul_map`). -/
theorem scalarOperator_matrixGauge_diagonal_smul_map (w : B')
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D'.scalarOperator (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ w)) =
        C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w (D.scalarOperator A) := by
  -- both sides only depend on the entries on and above the diagonal, so the others can be changed
  let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) B :=
    of fun i j ↦ if i ≤ j then A i j else if i = Order.succ j then 1 else 0
  have h₁ (i j : Fin (m + 1)) (hij : i ≤ j) : A i j = A₁ i j := by simp [A₁, hij]
  have hA₁ : A₁.IsUnitUpperHessenberg := by
    refine isUnitUpperHessenberg_fin_succ_iff.2 ⟨isUpperHessenberg_iff.2 fun i j hij ↦ ?_, ?_⟩
    · simp [A₁, ((Order.le_succ j).trans_lt hij).not_ge, hij.ne']
    · simp [A₁, Fin.orderSucc_castSucc, Fin.castSucc_lt_succ.not_ge]
  rw [D.scalarOperator_congr h₁,
    ← scalarOperator_matrixGauge_diagonal_smul_map_of_hessenberg hσ w hA₁]
  refine D'.scalarOperator_congr fun i j hij ↦ ?_
  rw [matrixGauge_def, matrixGauge_def, ← map_inv]
  simp only [GeneralLinearGroup.coe_diagonal_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, h₁ i j hij]

/-- The trace of the matrix of
`Derivation.scalarOperator_matrixGauge_diagonal_smul_map`. The term with the logarithmic derivative
of `v` comes from the determinant `v ^ (m (m + 1) / 2)` of the diagonal matrix. -/
theorem trace_matrixGauge_diagonal_smul_map (w : B') (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ w)).trace =
        v * σ A.trace + ((m + 1 : ℕ) : B') * w -
          ((m + 1).choose 2 : B') * D'.logDeriv (.ofMul v) := by
  have hsum : ∑ i : Fin (m + 1), (i.rev : ℕ) = (m + 1).choose 2 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ i, Finset.sum_range_id, Nat.choose_two_right]
  have hdet : (GeneralLinearGroup.diagonal fun i : Fin (m + 1) ↦ v ^ (i.rev : ℕ)).det =
      v ^ (m + 1).choose 2 := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
    ext
    simp
  rw [trace_matrixGauge, trace_matrixRightLogDeriv, hdet, mul_comm, ← smul_eq_mul (↑_ : B') (D' _),
    ← logDeriv_apply, ofMul_pow, map_nsmul, nsmul_eq_mul]
  simp [trace, Finset.mul_sum, Finset.sum_add_distrib]

section Coefficients

variable (w : B') {L : D.OperatorRing} (hdeg : L.natDegree ≤ m + 1)
include hdeg

private theorem coeff_C_pow_mul_pullback_of_monic (hL : coeff L (m + 1) = 1) :
    (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L).natDegree ≤ m + 1 ∧
      coeff (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L) (m + 1) = 1 ∧
      coeff (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L) m =
        v * σ (coeff L m) + ((m + 1 : ℕ) : B') * w -
          ((m + 1).choose 2 : B') * D'.logDeriv (.ofMul v) := by
  rw [← D.scalarOperator_operatorCompanion hdeg hL,
    ← scalarOperator_matrixGauge_diagonal_smul_map hσ w, coeff_scalarOperator_eq_trace,
    trace_matrixGauge_diagonal_smul_map, trace_operatorCompanion,
    D.scalarOperator_operatorCompanion hdeg hL]
  exact ⟨D'.natDegree_scalarOperator_le _, D'.coeff_scalarOperator_succ _, rfl⟩

/-- An operator of degree at most `m + 1` is a combination of two monic ones, `Xᵐ⁺¹` and `L₁`. -/
private theorem coeff_C_pow_mul_pullback_aux :
    (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L).natDegree ≤ m + 1 ∧
      coeff (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L) (m + 1) =
        σ (coeff L (m + 1)) ∧
      coeff (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L) m =
        v * σ (coeff L m) + σ (coeff L (m + 1)) * (((m + 1 : ℕ) : B') * w -
          ((m + 1).choose 2 : B') * D'.logDeriv (.ofMul v)) := by
  set a := coeff L (m + 1) - 1 with ha
  set L₁ : D.OperatorRing := L - C a * X ^ (m + 1) with hL₁
  have hX : (X ^ (m + 1) : D.OperatorRing).natDegree ≤ m + 1 := by
    rw [X_pow_eq_monomial]; exact natDegree_monomial_le _ _
  have hdeg₁ : L₁.natDegree ≤ m + 1 := natDegree_le_iff.2 fun i hi ↦ by
    rw [hL₁, coeff_sub, coeff_C_mul, natDegree_le_iff.1 hdeg i hi, natDegree_le_iff.1 hX i hi,
      mul_zero, sub_zero]
  obtain ⟨h₁, h₁', h₁''⟩ := coeff_C_pow_mul_pullback_of_monic hσ w hdeg₁
    (by rw [hL₁, coeff_sub, coeff_C_mul, X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, ha];
        ring)
  obtain ⟨h₂, h₂', h₂''⟩ := coeff_C_pow_mul_pullback_of_monic hσ w hX
    (by simp [X_pow_eq_monomial, coeff_monomial])
  have hL : C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L =
      C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w L₁ +
        C (σ a) * (C ((v : B') ^ (m + 1)) * OperatorRing.pullback hσ w (X ^ (m + 1))) := by
    rw [← sub_add_cancel L (C a * X ^ (m + 1)), ← hL₁, map_add, map_mul, OperatorRing.pullback_C,
      mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, mul_comm (σ a)]
  rw [hL]
  refine ⟨natDegree_le_iff.2 fun i hi ↦ ?_, ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul (σ a), natDegree_le_iff.1 h₁ i hi, natDegree_le_iff.1 h₂ i hi,
      mul_zero, add_zero]
  · rw [coeff_add, coeff_C_mul (σ a), h₁', h₂', ha, map_sub, map_one]
    ring
  · have hc' : coeff (X ^ (m + 1) : D.OperatorRing) m = 0 := by
      simp [X_pow_eq_monomial, coeff_monomial]
    have hc : coeff L₁ m = coeff L m := by
      rw [hL₁, coeff_sub, coeff_C_mul, hc', mul_zero, sub_zero]
    rw [coeff_add, coeff_C_mul (σ a), h₁'', h₂'', hc, hc', ha, map_sub, map_one, map_zero]
    ring

/-- If `L` has degree at most `m + 1`, so has the operator `vᵐ⁺¹ L'`, where `L'` is the image of `L`
under a change of variables. -/
theorem OperatorRing.natDegree_C_pow_mul_pullback_le :
    (C ((v : B') ^ (m + 1)) * pullback hσ w L).natDegree ≤ m + 1 :=
  (coeff_C_pow_mul_pullback_aux hσ w hdeg).1

/-- The coefficient of degree `m + 1` of the operator `vᵐ⁺¹ L'`, where `L'` is the image under a
change of variables of an operator `L` of degree at most `m + 1`. -/
theorem OperatorRing.coeff_C_pow_mul_pullback_succ :
    coeff (C ((v : B') ^ (m + 1)) * pullback hσ w L) (m + 1) = σ (coeff L (m + 1)) :=
  (coeff_C_pow_mul_pullback_aux hσ w hdeg).2.1

/-- The coefficient of degree `m` of the operator `vᵐ⁺¹ L'`, where `L'` is the image under a change
of variables of an operator `L` of degree at most `m + 1`. -/
theorem OperatorRing.coeff_C_pow_mul_pullback :
    coeff (C ((v : B') ^ (m + 1)) * pullback hσ w L) m =
      v * σ (coeff L m) + σ (coeff L (m + 1)) * (((m + 1 : ℕ) : B') * w -
        ((m + 1).choose 2 : B') * D'.logDeriv (.ofMul v)) :=
  (coeff_C_pow_mul_pullback_aux hσ w hdeg).2.2

end Coefficients

/-! ### Coefficients, and elimination in terms of densities -/

namespace OperatorRing

section Coefficients

variable [Invertible ((m + 1 : ℕ) : B')] {L : D.OperatorRing} (hdeg : L.natDegree ≤ m + 1)
include hdeg

/-- The transform of an operator of degree at most `m + 1` has degree at most `m + 1`. -/
theorem natDegree_densityPullback_le : (densityPullback m hσ L).natDegree ≤ m + 1 :=
  natDegree_C_pow_mul_pullback_le hσ _ hdeg

/-- The coefficient `l` of degree `m + 1` of an operator of degree at most `m + 1` transforms by
`l ↦ σ(l)`. In particular, the transform of a monic operator is monic. -/
theorem coeff_densityPullback_succ :
    coeff (densityPullback m hσ L) (m + 1) = σ (coeff L (m + 1)) :=
  coeff_C_pow_mul_pullback_succ hσ _ hdeg

/-- The coefficient `l` of degree `m` of an operator of degree at most `m + 1` transforms by
`l ↦ v σ(l)`. In particular, operators without a term of degree `m` are preserved. -/
theorem coeff_densityPullback : coeff (densityPullback m hσ L) m = v * σ (coeff L m) := by
  rw [densityPullback_apply, coeff_C_pow_mul_pullback hσ _ hdeg, natCast_mul_densityShift,
    sub_self, mul_zero, add_zero]

end Coefficients

/-- **The transformation law of `X² - q`.** The operator `X² - q` becomes
`X² - (v² σ(q) - (1/2) S(v))`, where `S(v)` is the Schwarzian of `v`. So `q` transforms as a
projective connection. -/
theorem densityPullback_X_sq_sub_C [Invertible (2 : B')] (q : B) :
    densityPullback 1 hσ (X ^ 2 - C q) =
      X ^ 2 - C ((v : B') ^ 2 * σ q - ⅟(2 : B') * D'.schwarzian v) := by
  set w := D'.densityShift 1 v with hw
  have hv : D'.logDeriv (.ofMul v) = 2 * w := by
    rw [hw, two_mul_densityShift, Nat.cast_one, one_mul]
  have hinv : D' ↑v⁻¹ = ↑v⁻¹ * -(2 * w) := by
    rw [← hv, ← D'.val_smul_logDeriv v⁻¹, ofMul_inv, map_neg, smul_eq_mul]
  have hX : (X + C w : D'.OperatorRing) * C (↑v⁻¹ : B') = C (↑v⁻¹ : B') * (X - C w) := by
    rw [X_add_C_mul_C, hinv, C_mul, ← mul_add, sub_eq_add_neg, add_assoc, ← map_add C, ← map_neg C]
    ring_nf
  have hX2 : C ((v : B') ^ 2) * pullback hσ w (X ^ 2) = (X ^ 2 - C (w ^ 2 - D' w)) := by
    rw [← X_sub_C_mul_X_add_C, sq X, map_mul, sq, pullback_X, mul_assoc (C _) (X + C w),
      ← mul_assoc (X + C w) (C _), hX, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      mul_assoc (v : B'), v.mul_inv, mul_one, v.mul_inv, C_one, one_mul]
  have hw2 : ⅟(2 : B') * D'.schwarzian v = D' w - w ^ 2 := by
    rw [D'.schwarzian_def, hv, D'.leibniz, D'.map_ofNat, smul_zero, add_zero, smul_eq_mul]
    linear_combination (D' w - w ^ 2 * (⅟(2 : B') * 2 + 1)) * invOf_mul_self (2 : B')
  rw [densityPullback_apply, map_sub, mul_sub, hX2, pullback_C, ← C_mul, sub_sub, ← map_add C, hw2]
  ring_nf

end OperatorRing

/-- **Elimination commutes with changes of variables**, for the normalization that preserves
the matrices of trace zero. Let `A` be a matrix of order `m + 1`. The gauge transform by the
diagonal matrix `(vᵐ, …, v, 1)` of the pullback `v σ(A)`, corrected by the scalar matrix
`densityShift m v`, has as scalar operator the transform of that of `A`. -/
theorem scalarOperator_matrixGauge_diagonal_densityShift [Invertible ((m + 1 : ℕ) : B')]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) B) :
    D'.scalarOperator (D'.matrixGauge (GeneralLinearGroup.diagonal fun i ↦ v ^ (i.rev : ℕ))
      ((v : B') • A.map σ + scalar _ (D'.densityShift m v))) =
        OperatorRing.densityPullback m hσ (D.scalarOperator A) :=
  scalarOperator_matrixGauge_diagonal_smul_map hσ _ A

end Ring

end Derivation
