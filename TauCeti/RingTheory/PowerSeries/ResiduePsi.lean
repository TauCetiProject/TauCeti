/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.RingTheory.AdicCompletion.Principal
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.PowerSeries.FrobeniusBasis
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Residue averaging on power series

The residue averaging operator on `𝔽_p⟦X⟧` is the zeroth coordinate of the inverse shifted-basis
Cartier equivalence `PowerSeries.expandOneAddXEquiv` (equivalently the alternating sum of the `p`
Cartier components, and at prime `p` equal to `PowerSeries.frobeniusCoord (ZMod p) p 0`). It is
linear and continuous for the coefficientwise topology, and is a left inverse of Frobenius. Its
semilinearity computes it on every natural power of `1 + X`: only powers divisible by `p` survive.

The operator and its identities follow Rodrigues Jacinto–Williams, *An Introduction to
$p$-adic $L$-functions*, §3.5.3–5 and Lemma 12.13. Its Cartier presentation follows
Rowland–Stipulanti–Yassawi, *An elementary proof of Bridy's theorem*, Section 3
(<https://arxiv.org/html/2308.10977v2>), and uses `PowerSeries.cartier` and
`PowerSeries.expandOneAddXEquiv`.
-/

public section

namespace TauCeti.IwasawaResidue

open PowerSeries

/-- Residue averaging modulo `p`, defined for `p ≠ 0` as the zeroth component of the inverse
shifted-basis Cartier equivalence `(expandOneAddXEquiv p _ (ZMod p)).symm` (and `0` for `p = 0`),
equivalently the alternating sum of the Cartier components. -/
noncomputable def residuePsi (p : ℕ) :
    PowerSeries (ZMod p) →ₗ[ZMod p] PowerSeries (ZMod p) :=
  if hp : p = 0 then 0 else
    (LinearMap.proj (R := ZMod p) (ι := Fin p) (φ := fun _ ↦ PowerSeries (ZMod p))
      ⟨0, Nat.pos_of_ne_zero hp⟩).comp
      (expandOneAddXEquiv p hp (ZMod p)).symm.toLinearMap

private theorem residuePsi_eq_sum (p : ℕ) (F : PowerSeries (ZMod p)) :
    residuePsi p F = ∑ i ∈ Finset.range p, (-1 : ZMod p) ^ i • cartier (ZMod p) p i F := by
  by_cases hp : p = 0
  · subst hp; simp [residuePsi]
  · simp only [residuePsi, hp, ↓reduceDIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.proj_apply, expandOneAddXEquiv_symm_apply, Nat.zero_le, ↓reduceIte,
      tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ZMod p) ^ i • cartier (ZMod p) p i F) p

/-- The coefficient formula for residue averaging. -/
@[simp]
theorem coeff_residuePsi (p n : ℕ) (F : PowerSeries (ZMod p)) :
    (residuePsi p F).coeff n =
      ∑ i ∈ Finset.range p, (-1 : ZMod p) ^ i * F.coeff (p * n + i) := by
  simp [residuePsi_eq_sum]

@[simp]
theorem residuePsi_zero (p : ℕ) : residuePsi p 0 = 0 := map_zero _

@[simp]
theorem residuePsi_add (p : ℕ) (F G : PowerSeries (ZMod p)) :
    residuePsi p (F + G) = residuePsi p F + residuePsi p G := map_add _ _ _

theorem residuePsi_smul (p : ℕ) (a : ZMod p) (F : PowerSeries (ZMod p)) :
    residuePsi p (a • F) = a • residuePsi p F := map_smul _ _ _

open scoped PowerSeries.WithPiTopology

/-- Residue averaging is continuous for the coefficientwise topology. -/
theorem continuous_residuePsi (p : ℕ) : Continuous (residuePsi p) := by
  rw [continuous_iff_continuousAt]
  intro F
  apply (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
  intro n
  simp only [coeff_residuePsi]
  exact tendsto_finsetSum _ fun i _ ↦
    tendsto_const_nhds.mul (WithPiTopology.continuous_coeff (ZMod p) (p * n + i)).continuousAt

/-- Below degree `p`, residue averaging is evaluation at `-1`, as a constant series. -/
theorem residuePsi_coe_polynomial_of_natDegree_lt (p : ℕ) (P : Polynomial (ZMod p))
    (hP : P.natDegree < p) :
    residuePsi p (P : PowerSeries (ZMod p)) = C (P.eval (-1)) := by
  ext n
  rw [coeff_residuePsi]
  rcases n with _ | n
  · simp only [Nat.mul_zero, zero_add, Polynomial.coeff_coe, coeff_C, ↓reduceIte]
    rw [Polynomial.eval_eq_sum_range' hP]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    nlinarith

variable {p : ℕ}

section Nonzero

variable [NeZero p]

/-- For nonzero `p`, residue averaging is the zeroth component of the inverse shifted-basis
Cartier equivalence `(expandOneAddXEquiv p _ (ZMod p)).symm`. -/
theorem residuePsi_eq_expandOneAddXEquiv_symm (F : PowerSeries (ZMod p)) :
    residuePsi p F =
      (expandOneAddXEquiv p (NeZero.ne p) (ZMod p)).symm F ⟨0, NeZero.pos p⟩ := by
  simp [residuePsi, NeZero.ne p]

/-- A monomial retains its quotient exponent, weighted by the parity of its residue. -/
@[simp]
theorem residuePsi_monomial (m : ℕ) (a : ZMod p) :
    residuePsi p (monomial m a) =
      monomial (m / p) ((-1 : ZMod p) ^ (m % p) * a) := by
  classical
  simp only [residuePsi_eq_sum]
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg (fun F ↦ (-1 : ZMod p) ^ i • F)
    (cartier_monomial p i m (Finset.mem_range.mp hi) a)]
  simp [Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne p)), ← map_smul]

/-- Residue averaging fixes constant series. -/
@[simp]
theorem residuePsi_C (a : ZMod p) : residuePsi p (C a) = C a := by
  simpa using residuePsi_monomial (p := p) 0 a

/-- A power of `X` retains its quotient exponent, weighted by the parity of its residue. -/
@[simp]
theorem residuePsi_X_pow (n : ℕ) :
    residuePsi p ((X : PowerSeries (ZMod p)) ^ n) =
      (-1 : ZMod p) ^ (n % p) • X ^ (n / p) := by
  simp [X_pow_eq, ← map_smul]

/-- Residue averaging fixes the constant series one. -/
@[simp]
theorem residuePsi_one : residuePsi p 1 = 1 := by
  simpa using residuePsi_monomial (p := p) 0 1

/-- Multiplication by a series expanded by `p` passes through residue averaging. -/
theorem residuePsi_expand_mul (F G : PowerSeries (ZMod p)) :
    residuePsi p (expand p (NeZero.ne p) F * G) =
      F * residuePsi p G := by
  classical
  simp only [residuePsi_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [cartier_expand_mul p i (NeZero.ne p) (Finset.mem_range.mp hi)]
  exact (mul_smul_comm _ _ _).symm

/-- Residue averaging is a left inverse to expansion by `p`. -/
@[simp]
theorem residuePsi_expand (F : PowerSeries (ZMod p)) :
    residuePsi p (expand p (NeZero.ne p) F) = F := by
  simpa using residuePsi_expand_mul F 1

end Nonzero

variable [Fact p.Prime]

/-- Over `ZMod p` for prime `p`, residue averaging equals the zeroth Frobenius coordinate. -/
theorem residuePsi_eq_frobeniusCoord_zero (F : PowerSeries (ZMod p)) :
    residuePsi p F = frobeniusCoord (ZMod p) p ⟨0, (Fact.out : p.Prime).pos⟩ F := by
  rw [residuePsi_eq_expandOneAddXEquiv_symm,
    frobeniusCoord_eq_expandOneAddXEquiv_symm p (ZMod.natCast_self p)]

/-- Residue averaging sends `X` to minus one. -/
@[simp]
theorem residuePsi_X : residuePsi p (X : PowerSeries (ZMod p)) = -1 := by
  simpa [Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,
    Nat.div_eq_of_lt (Fact.out : p.Prime).one_lt] using residuePsi_X_pow (p := p) 1

/-- Frobenius semilinearity of residue averaging over the prime field. -/
theorem residuePsi_pow_mul (F G : PowerSeries (ZMod p)) :
    residuePsi p (F ^ p * G) = F * residuePsi p G := by
  have h := FiniteField.PowerSeries.expand_card F
  simp only [ZMod.card] at h
  rw [← h]
  exact residuePsi_expand_mul F G

/-- Residue averaging is a left inverse to Frobenius. -/
@[simp]
theorem residuePsi_pow (F : PowerSeries (ZMod p)) : residuePsi p (F ^ p) = F := by
  simpa using residuePsi_pow_mul F 1

/-- Among the powers of `1 + X` with exponent below `p`, only the constant survives. -/
@[simp]
theorem residuePsi_one_add_X_pow_of_lt (i : ℕ) (hi : i < p) :
    residuePsi p ((1 + X : PowerSeries (ZMod p)) ^ i) = if i = 0 then 1 else 0 := by
  have hdeg : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ i).natDegree < p := by
    simpa using hi
  simpa [zero_pow_eq] using residuePsi_coe_polynomial_of_natDegree_lt p
    ((1 + Polynomial.X : Polynomial (ZMod p)) ^ i) hdeg

/-- Residue averaging divides an exponent of `1 + X` by `p` when divisible, and is zero
otherwise. -/
@[simp]
theorem residuePsi_one_add_X_pow (n : ℕ) :
    residuePsi p ((1 + X : PowerSeries (ZMod p)) ^ n) =
      if p ∣ n then (1 + X) ^ (n / p) else 0 := by
  conv_lhs => rw [← Nat.mod_add_div n p, pow_add, Nat.mul_comm p, pow_mul, mul_comm]
  rw [residuePsi_pow_mul, residuePsi_one_add_X_pow_of_lt _
    (Nat.mod_lt n (Fact.out : p.Prime).pos)]
  simp [Nat.dvd_iff_mod_eq_zero]

/-! These examples distinguish the weighted operator from the residue-zero Cartier operator,
and check the characteristic-two boundary. -/

example : residuePsi 3 ((X : PowerSeries (ZMod 3)) ^ 3) = X := by simp

example : residuePsi 3 ((X : PowerSeries (ZMod 3)) ^ 2) = 1 := by simp

example : residuePsi 3 (X : PowerSeries (ZMod 3)) = -1 := by simp

example : residuePsi 2 (X : PowerSeries (ZMod 2)) = 1 := by simp [X_eq]

end TauCeti.IwasawaResidue
