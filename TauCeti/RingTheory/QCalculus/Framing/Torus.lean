/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.Logarithmic
public import TauCeti.Algebra.Ring.LaurentQInteger
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Coordinate actions on the split torus

Use the group algebra of the character lattice `ι →₀ ℤ`. Each coordinate
automorphism acts diagonally, and its logarithmic derivative acts by the
signed q-integer of the corresponding exponent.
-/

public section

noncomputable section

open AddMonoidAlgebra TauCeti.QCrys

namespace TauCeti.QTorus

variable {R ι : Type*} [CommRing R] (q : Rˣ) (s : ι)

local notation "A" => AddMonoidAlgebra R (ι →₀ ℤ)

private def scaledCharacter : Multiplicative (ι →₀ ℤ) →* A where
  toFun m := single m.toAdd (↑(q ^ m.toAdd s) : R)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' m n := by simp [single_mul_single, zpow_add]

private def scale : A →ₐ[R] A :=
  lift R A (ι →₀ ℤ) (scaledCharacter q s)

private lemma scale_single (m : ι →₀ ℤ) (r : R) :
    scale q s (single m r) = single m (r * ↑(q ^ m s)) := by
  rw [scale, lift_single]
  exact smul_single r m (↑(q ^ m s) : R)

private lemma scale_inv (x : A) : scale q⁻¹ s (scale q s x) = x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m r =>
    rw [scale_single, scale_single, mul_assoc, ← Units.val_mul, ← mul_zpow, mul_inv_cancel,
      one_zpow, Units.val_one, mul_one]

/-- Scale the `s`-coordinate by the unit `q`, fixing all other coordinates. -/
def dilation : A ≃ₐ[R] A :=
  AlgEquiv.ofAlgHom (scale q s) (scale q⁻¹ s)
    (AlgHom.ext fun x ↦ by
      simpa only [AlgHom.comp_apply, AlgHom.id_apply, inv_inv] using scale_inv q⁻¹ s x)
    (AlgHom.ext (scale_inv q s))

@[simp]
lemma dilation_single (m : ι →₀ ℤ) (r : R) :
    dilation q s (single m r) = single m (r * ↑(q ^ m s)) :=
  scale_single q s m r

lemma dilation_comm (t : ι) (x : A) :
    dilation q s (dilation q t x) = dilation q t (dilation q s x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single m r => simp only [dilation_single, mul_right_comm r]

/-- Diagonal logarithmic q-differentiation, also defined at `q = 1`. -/
def logDerivative : Module.End R A :=
  Finsupp.lift A R (ι →₀ ℤ) (fun m ↦ single m (laurentQInteger q (m s))) ∘ₗ
    (coeffLinearEquiv R).toLinearMap

@[simp]
lemma logDerivative_single (m : ι →₀ ℤ) (r : R) :
    logDerivative q s (single m r) = single m (r * laurentQInteger q (m s)) := by
  change Finsupp.lift A R (ι →₀ ℤ) (fun m ↦ single m (laurentQInteger q (m s)))
    (Finsupp.single m r) = _
  simp [smul_single]

lemma sub_one_smul_logDerivative (x : A) :
    ((q : R) - 1) • logDerivative q s x = dilation q s x - x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add, hx, hy, map_add, add_sub_add_comm]
  | single m r =>
    rw [logDerivative_single, dilation_single, smul_single, smul_eq_mul,
      mul_left_comm, sub_one_mul_laurentQInteger, mul_sub, mul_one, single_sub]

lemma logDerivative_comm (t : ι) (x : A) :
    logDerivative q s (logDerivative q t x) = logDerivative q t (logDerivative q s x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single m r => simp only [logDerivative_single, mul_right_comm r]

lemma isSMulRegular_torus {r : R} (hr : IsSMulRegular R r) : IsSMulRegular A r := by
  intro x y h
  ext m
  apply hr
  exact DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff h) m

private lemma monomial_inv (m : ι →₀ ℤ) :
    (single m 1 : A) * single (-m) 1 = 1 := by
  rw [single_mul_single, add_neg_cancel, one_mul, AddMonoidAlgebra.one_def]

variable (hq : IsSMulRegular R ((q : R) - 1))

/-- The standard q-framing on the split Laurent torus. -/
def framing : QFraming ι A (q : R) where
  coord t := single (Finsupp.single t 1) 1
  gamma := dilation q
  gamma_comm := dilation_comm q
  gamma_coord_self t := by
    simp [smul_single]
  gamma_coord_of_ne h := by
    simp [Finsupp.single_eq_of_ne h.symm]
  smul_coord_mem_nonZeroDivisors t := by
    rw [← isRegular_iff_mem_nonZeroDivisors, Commute.isRegular_iff (fun b ↦ mul_comm _ b)]
    intro x y h
    beta_reduce at h
    rw [smul_mul_assoc, smul_mul_assoc] at h
    have hu : IsUnit (single (Finsupp.single t (1 : ℤ)) 1 : A) :=
      ⟨⟨_, _, monomial_inv _, by rw [mul_comm, monomial_inv]⟩, rfl⟩
    exact hu.mul_left_cancel (isSMulRegular_torus hq h)
  smul_coord_dvd t x := by
    refine ⟨single (-(Finsupp.single t 1)) 1 * logDerivative q t x, ?_⟩
    rw [smul_mul_assoc, ← mul_assoc, monomial_inv, one_mul, sub_one_smul_logDerivative]

@[simp]
lemma framing_gamma : (framing q hq).gamma s = dilation q s := (rfl)

@[simp]
lemma framing_logQDeriv : (framing q hq).logQDeriv s = logDerivative q s := by
  refine LinearMap.ext fun x ↦ ?_
  apply isSMulRegular_torus hq
  beta_reduce
  rw [QFraming.sub_one_smul_logQDeriv, sub_one_smul_logDerivative, framing_gamma]

end TauCeti.QTorus
