/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.BaseChange
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Basic

/-!
# Derivations of the rational divided power pre-envelope

Let `d` be an `R`-derivation of a commutative ring `T` and `J ⊆ T` a subset. The derivation
`d ⊗ id` of `T ⊗[ℤ] ℚ` satisfies `d (x ^ (n + 1) / (n + 1)!) = (x ^ n / n !) * d x`, so it
preserves the rational divided power pre-envelope `TauCeti.rationalPDPreEnvelope T J`. The induced
derivation is the unique extension of `d`. Since the pre-envelope has no `ℤ`-torsion, it is a
divided power derivation, by `DividedPowers.isDPDerivation_of_isSMulRegular`.

## Main definitions

* `Derivation.extendRationalPDPreEnvelope`: the extension of `d` to the pre-envelope.

## Main results

* `Derivation.coe_extendRationalPDPreEnvelope`: the extension is the restriction of `d ⊗ id`.
* `Derivation.extendRationalPDPreEnvelope_dpowGen_succ`: its values on the divided powers.
* `TauCeti.rationalPDPreEnvelope.derivation_ext`: a derivation of the pre-envelope with values in
  a `ℤ`-torsion-free module is determined by its restriction to `T`.

## References

* P. Berthelot and A. Ogus, *Notes on crystalline cohomology*, Princeton University Press, 1978,
  §§3–4.
-/

public section

open scoped Nat TensorProduct

open TauCeti TauCeti.rationalPDPreEnvelope

namespace TauCeti.rationalPDPreEnvelope

variable {R T M : Type*} [CommSemiring R] [CommRing T] [Algebra R T] {J : Set T}

/-- A derivation of the pre-envelope with values in a module without `ℤ`-torsion is determined by
its restriction to `T`. -/
@[ext]
theorem derivation_ext [AddCommGroup M] [Module R M] [Module (rationalPDPreEnvelope T J) M]
    [Module.IsTorsionFree ℤ M] {d₁ d₂ : Derivation R (rationalPDPreEnvelope T J) M}
    (h : ∀ t : T, d₁ (algebraMap T _ t) = d₂ (algebraMap T _ t)) : d₁ = d₂ := by
  ext y
  induction y using rationalPDPreEnvelope.induction with
  | algebraMap t => exact h t
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | mul y z hy hz => rw [Derivation.leibniz, Derivation.leibniz, hy, hz]
  | @dpowGen x hx n =>
    -- multiplied by `n !`, both sides are the value at `x ^ n`
    refine smul_right_injective M (Int.natCast_ne_zero.2 n.factorial_ne_zero) ?_
    have key (d : Derivation R (rationalPDPreEnvelope T J) M) :
        ((n ! : ℕ) : ℤ) • d (dpowGen hx n) = d (algebraMap T _ (x ^ n)) := by
      rw [← map_zsmul, map_pow, ← factorial_mul_dpowGen hx n, zsmul_eq_mul, Int.cast_natCast]
    simp only [key, h]

end TauCeti.rationalPDPreEnvelope

namespace Derivation

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

private theorem rTensor_dpowGen_succ (d : Derivation R T T) {J : Set T} {x : T} (hx : x ∈ J)
    (n : ℕ) : d.rTensor ℚ (dpowGen hx (n + 1)).val =
      (algebraMap T (rationalPDPreEnvelope T J) (d x) * dpowGen hx n).val := by
  have hq : ((n + 1 : ℕ) : ℚ) * ((n + 1)! : ℚ)⁻¹ = (n ! : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [val_dpowGen, rTensor_tmul, leibniz_pow, Nat.add_sub_cancel, TensorProduct.smul_tmul,
    nsmul_eq_mul, hq]
  simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]

private theorem rTensor_mem (d : Derivation R T T) (J : Set T)
    (y : rationalPDPreEnvelope T J) : d.rTensor ℚ y.val ∈ rationalPDPreEnvelope T J := by
  induction y using rationalPDPreEnvelope.induction with
  | algebraMap t =>
    simpa [Algebra.TensorProduct.algebraMap_apply] using
      (algebraMap T (rationalPDPreEnvelope T J) (d t)).property
  | add y z hy hz => simpa using add_mem hy hz
  | mul y z hy hz =>
    simpa using add_mem (mul_mem y.property hz) (mul_mem z.property hy)
  | dpowGen hx n =>
    cases n with
    | zero => simp
    | succ n => exact d.rTensor_dpowGen_succ hx n ▸ Subtype.property _

/-- The extension of a derivation `d` of `T` to the rational divided power pre-envelope of a
subset `J` of `T`, with `d (x ^ (n + 1) / (n + 1)!) = (x ^ n / n !) * d x` for `x ∈ J`. -/
noncomputable def extendRationalPDPreEnvelope (d : Derivation R T T) (J : Set T) :
    Derivation R (rationalPDPreEnvelope T J) (rationalPDPreEnvelope T J) :=
  .mk'
    { toFun y := ⟨d.rTensor ℚ y.val, d.rTensor_mem J y⟩
      map_add' y z := Subtype.ext (map_add (d.rTensor ℚ) y.val z.val)
      map_smul' r y := Subtype.ext ((d.rTensor ℚ).map_smul r y.val) }
    fun y z ↦ Subtype.ext ((d.rTensor ℚ).leibniz y.val z.val)

variable (d : Derivation R T T) {J : Set T}

/-- The extension is the restriction of the derivation `d ⊗ id` of `T ⊗[ℤ] ℚ`. -/
@[simp]
theorem coe_extendRationalPDPreEnvelope (y : rationalPDPreEnvelope T J) :
    (d.extendRationalPDPreEnvelope J y).val = d.rTensor ℚ y.val := (rfl)

/-- The extension agrees with `d` on `T`. -/
@[simp]
theorem extendRationalPDPreEnvelope_algebraMap (t : T) :
    d.extendRationalPDPreEnvelope J (algebraMap T _ t) = algebraMap T _ (d t) :=
  Subtype.ext <| by
    simp [coe_extendRationalPDPreEnvelope, Algebra.TensorProduct.algebraMap_apply]

/-- The extension maps `x ^ (n + 1) / (n + 1)!` to `(x ^ n / n !) * d x`. -/
@[simp]
theorem extendRationalPDPreEnvelope_dpowGen_succ {x : T} (hx : x ∈ J) (n : ℕ) :
    d.extendRationalPDPreEnvelope J (dpowGen hx (n + 1)) =
      algebraMap T _ (d x) * dpowGen hx n :=
  Subtype.ext <| (d.coe_extendRationalPDPreEnvelope _).trans (d.rTensor_dpowGen_succ hx n)

end Derivation
