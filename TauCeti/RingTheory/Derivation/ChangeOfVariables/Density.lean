/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ChangeOfVariables.Basic
public import TauCeti.RingTheory.Derivation.Schwarzian
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Derivation.Basic

/-!
# Differential operators between densities under a change of variables

Let `B` and `B'` be commutative semirings with derivations `D` and `D'`, and let `σ : B →+* B'`
satisfy the chain rule `D' (σ b) = v σ(D b)` for a unit `v` of `B'`, as the substitution `f ↦ f ∘ g`
of a function `g` of one variable does for `v = g'`. Let `n = m + 1` be invertible in `B'`. This
file describes how the differential operators `L` of order `n` transform, if they are regarded as
operators

`ω^((1 - n) / 2) → ω^((1 + n) / 2)`

between powers of the line bundle `ω` of differentials: `L` becomes
`v^((1 + n) / 2) L₀ v^((n - 1) / 2)`, where `L₀` is `L` in the new variable. If `n` is odd, the
exponents are integers. If `n` is even, these powers are formed with a square root of `v`, but the
operator does not depend on the root, and it is defined without one. It is `vⁿ L'`, where `L'` is
the change of variables `Derivation.OperatorRing.pullback` of `L` for `w = ((n - 1) / 2) v' / v`. If
`L` has degree at most `n` and no term of degree `n - 1`, the same holds for `vⁿ L'`.

## Main definitions

* `Derivation.densityShift m D v`: the element `(m / 2) v' / v`, for `m + 1` invertible.
* `Derivation.OperatorRing.densityPullback m`: the transformation of operators of order `m + 1` from
  densities of weight `-m / 2` to densities of weight `m / 2 + 1`, for `m + 1` invertible.

## Main results

* `Derivation.OperatorRing.densityPullback_densityPullback`: the transformations compose.
* `Derivation.OperatorRing.densityPullback_eq_of_sq_eq`: the formula in terms of a square root of
  `v`, and its independence of the root.
* `Derivation.OperatorRing.densityPullback_eq_of_eq_two_mul`: the formula for operators of odd
  order, with integer powers of `v`.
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

/-- For `m = 2 k`, `densityShift m v` is the logarithmic derivative of `vᵏ`, that is,
`k (D v / v)`. -/
theorem densityShift_of_eq_two_mul {k : ℕ} (hk : m = 2 * k) (v : Bˣ) :
    D.densityShift m v = k * D.logDeriv (.ofMul v) := by
  have h : (m + 1).choose 2 = (m + 1) * k := by
    rw [Nat.choose_two_right, hk, Nat.add_sub_cancel, mul_left_comm,
      Nat.mul_div_cancel_left _ two_pos]
  rw [densityShift_def, h, Nat.cast_mul, mul_assoc, invOf_mul_cancel_left']

end Shift

/-- The chain rule for `densityShift`. Only the value of the derivations at the unit matters. -/
theorem densityShift_map [Invertible ((m + 1 : ℕ) : B)] [Invertible ((m + 1 : ℕ) : B')]
    {v : B'} (u : Bˣ) (hu : D' (σ u) = v * σ (D u)) :
    D'.densityShift m (Units.map (σ : B →* B') u) = v * σ (D.densityShift m u) := by
  have hlog : D'.logDeriv (.ofMul (Units.map (σ : B →* B') u)) = v * σ (D.logDeriv (.ofMul u)) := by
    simpa using D.logDeriv_map D' (T := v • σ.toSemilinearMap) (u := u) (by simpa using hu)
  have h := congrArg σ (natCast_mul_densityShift (D := D) m u)
  simp only [map_mul, _root_.map_natCast] at h
  refine (isUnit_of_invertible ((m + 1 : ℕ) : B')).mul_left_cancel ?_
  rw [natCast_mul_densityShift, hlog, mul_left_comm, ← h, mul_left_comm]

namespace OperatorRing

variable [Invertible ((m + 1 : ℕ) : B')] (hσ : ∀ b, D' (σ b) = v * σ (D b))

/-- **The change of variables on operators between densities.** Let `n = m + 1` be invertible in
`B'`, and let `σ : B →+* B'` satisfy the chain rule `D' (σ b) = v * σ (D b)`. If `σ` is the
substitution of a function `g`, with `v = g'`, then a density `f (dt)^λ` of weight `λ` pulls back to
`v^λ σ(f) (dt)^λ`. An operator `L` from the densities of weight `(1 - n) / 2` to those of weight
`(1 + n) / 2` therefore becomes `v^((1 + n) / 2) L' v^((n - 1) / 2)`, where `L'` is `L` in the new
variable. This is `vⁿ` times the change of variables with `w = densityShift m v`, which needs no
square root of `v` and is taken as the definition. For the comparison see
`Derivation.OperatorRing.densityPullback_eq_of_eq_two_mul` for odd `n`, and
`Derivation.OperatorRing.densityPullback_eq_of_sq_eq` for a square root of `v`. -/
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
    C_mul_left_comm]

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
  have h := RingHom.congr_fun (map_comp_pullback hσ hτ hρ hρ' hcomm rfl (D'.densityShift m v)) L
  rw [RingHom.comp_apply, RingHom.comp_apply, hw] at h
  rw [densityPullback_apply, densityPullback_apply, map_mul, map_C, h, map_pow, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- **The transformation law in terms of a factorization `vᵐ⁺¹ = t s`.** If the unit `s` has the
logarithmic derivative `densityShift m v`, so that `s` is `v^(m / 2)` up to a constant, and
`t s = vᵐ⁺¹`, the operator `L` becomes `t L' s`, where `L'` is `L` in the new variable. The cases in
use are `s = rᵐ` for a square root `r` of `v`, and `s = vᵏ` for `m = 2 k`. -/
theorem densityPullback_eq_of_logDeriv_eq {s : B'ˣ} {t : B'}
    (hs : D'.logDeriv (.ofMul s) = D'.densityShift m v) (ht : t * s = (v : B') ^ (m + 1))
    (L : D.OperatorRing) :
    densityPullback m hσ L = C t * pullback hσ 0 L * C (s : B') := by
  rw [densityPullback_apply, ← ht, C_mul, mul_assoc, mul_assoc,
    ← C_mul_pullback_add_logDeriv hσ 0 s, hs, zero_add]

/-- If `s` has the logarithmic derivative `densityShift m v` and `t s = vᵐ⁺¹`, the transformed
operator carries `s⁻¹ σ(b)` to `t σ(L b)`. In particular, if `b` is a solution of `L b = 0`, then
`s⁻¹ σ(b)` is a solution of the transformed equation. -/
theorem densityPullback_smul_of_logDeriv_eq {s : B'ˣ} {t : B'}
    (hs : D'.logDeriv (.ofMul s) = D'.densityShift m v) (ht : t * s = (v : B') ^ (m + 1))
    (L : D.OperatorRing) (b : B) :
    densityPullback m hσ L • ((↑s⁻¹ : B') * σ b) = t * σ (L • b) := by
  rw [densityPullback_eq_of_logDeriv_eq m hσ hs ht, mul_smul, mul_smul, C_smul, C_smul, smul_eq_mul,
    smul_eq_mul, Units.mul_inv_cancel_left, pullback_smul_map]

/-- **The transformation law in terms of a square root.** If `v = r²`, the operator `L` becomes
`rᵐ⁺² L' rᵐ`, where `L'` is `L` in the new variable. This is the transformation law of an operator
from the `-m`-th to the `(m + 2)`-th power of a square root of the line bundle of differentials. The
left side does not involve `r`, so all square roots of `v` give the same operator. -/
theorem densityPullback_eq_of_sq_eq {r : B'ˣ} (hr : r ^ 2 = v) (L : D.OperatorRing) :
    densityPullback m hσ L =
      C ((r : B') ^ (m + 2)) * pullback hσ 0 L * C ((r : B') ^ m) := by
  subst hr
  simpa using densityPullback_eq_of_logDeriv_eq m hσ (s := r ^ m) (t := (r : B') ^ (m + 2))
    (by simp [densityShift_sq]) (by push_cast; ring) L

/-- If `v = r²`, the transformed operator carries `r⁻ᵐ σ(b)` to `rᵐ⁺² σ(L b)`. In particular, if `b`
is a solution of `L b = 0`, then `r⁻ᵐ σ(b)` is a solution of the transformed equation. -/
theorem densityPullback_smul_of_sq_eq {r : B'ˣ} (hr : r ^ 2 = v) (L : D.OperatorRing) (b : B) :
    densityPullback m hσ L • ((↑(r ^ m)⁻¹ : B') * σ b) = (r : B') ^ (m + 2) * σ (L • b) := by
  subst hr
  exact densityPullback_smul_of_logDeriv_eq m hσ (by simp [densityShift_sq])
    (by push_cast; ring) L b

/-- **The transformation law for operators of odd order.** If `m = 2 k`, the operator `L` becomes
`vᵏ⁺¹ L' vᵏ`, where `L'` is `L` in the new variable. This is the transformation law of an operator
from the `-k`-th to the `(k + 1)`-th power of the line bundle of differentials, and `v` does not
need a square root. -/
theorem densityPullback_eq_of_eq_two_mul {k : ℕ} (hk : m = 2 * k) (L : D.OperatorRing) :
    densityPullback m hσ L =
      C ((v : B') ^ (k + 1)) * pullback hσ 0 L * C ((v : B') ^ k) := by
  simpa using densityPullback_eq_of_logDeriv_eq m hσ (s := v ^ k) (t := (v : B') ^ (k + 1))
    (by simp [densityShift_of_eq_two_mul m hk]) (by subst hk; push_cast; ring) L

/-- If `m = 2 k`, the transformed operator carries `v⁻ᵏ σ(b)` to `vᵏ⁺¹ σ(L b)`. In particular, if
`b` is a solution of `L b = 0`, then `v⁻ᵏ σ(b)` is a solution of the transformed equation. -/
theorem densityPullback_smul_of_eq_two_mul {k : ℕ} (hk : m = 2 * k) (L : D.OperatorRing) (b : B) :
    densityPullback m hσ L • ((↑(v ^ k)⁻¹ : B') * σ b) = (v : B') ^ (k + 1) * σ (L • b) :=
  densityPullback_smul_of_logDeriv_eq m hσ (by simp [densityShift_of_eq_two_mul m hk])
    (by subst hk; push_cast; ring) L b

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
  have h : D'.logDeriv (.ofMul v) + D'.logDeriv (.ofMul v⁻¹) = 0 := by
    rw [← map_add, ← ofMul_mul, mul_inv_cancel, ofMul_one, map_zero]
  rw [densityPullback_apply, coeff_C_mul, pow_succ_mul_coeff_pullback hσ _ hdeg,
    natCast_mul_densityShift, ← mul_add, h]
  simp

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
    have hw' : w + -(2 * w) = -w := by ring
    rw [OperatorRing.X_add_C_mul_C, hinv, C_mul, ← mul_add, add_assoc, ← map_add C, hw', map_neg,
      ← sub_eq_add_neg]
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
  congr 2
  ring

end Ring

end Derivation
