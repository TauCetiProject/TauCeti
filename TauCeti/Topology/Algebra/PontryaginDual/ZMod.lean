/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Topology.Algebra.PontryaginDual.MulShift

/-!
# Pontryagin self-duality of finite cyclic groups

The standard pairing on residues realizes the Pontryagin self-duality of the
discrete additive group of residues modulo a nonzero natural number.
By `ZMod.pontryaginDualEquiv_map_mulCastHom`, restricting a character to the cyclic
subgroup of order `m` reduces its parameter modulo `m`.
-/

public section

open Function Multiplicative

namespace TauCeti

/-- The standard cyclic pairing realizes the Pontryagin self-duality of the additive group
of residues modulo a nonzero natural number. -/
noncomputable def _root_.ZMod.pontryaginDualEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃ₜ* PontryaginDual (Multiplicative (ZMod n)) := by
  refine AddChar.mulShiftContinuousMulEquiv ZMod.toCircle continuous_of_discreteTopology
    (ZMod.isPrimitive_toCircle n) fun χ _ ↦ ?_
  obtain ⟨a, h⟩ := (ZMod.isPrimitive_stdAddChar n).existsUnique_mulShift_eq
    (AddChar.circleEquivComplex χ) |>.exists
  use a
  ext x
  simpa [ZMod.stdAddChar_apply] using congr($h x).symm

/-- The self-duality isomorphism evaluates by the standard residue pairing. -/
@[simp]
theorem _root_.ZMod.pontryaginDualEquiv_apply_apply (n : ℕ) [NeZero n]
    (a b : Multiplicative (ZMod n)) :
    ZMod.pontryaginDualEquiv n a b = zmodPairing n a b := by
  cases a with | ofAdd x =>
  cases b with | ofAdd y =>
  simp [ZMod.pontryaginDualEquiv, zmodPairing_apply, mul_comm x y]

/-- Under cyclic self-duality, restriction along multiplication by `n / m` sends a character
parameter modulo `n` to its reduction modulo `m`. -/
theorem _root_.ZMod.pontryaginDualEquiv_map_mulCastHom {m n : ℕ} [NeZero n]
    (h : m ∣ n) (a : Multiplicative (ZMod n)) :
    let _ : NeZero m := ⟨(Nat.pos_of_dvd_of_pos h (NeZero.pos n)).ne'⟩
    PontryaginDual.map
      (⟨AddMonoidHom.toMultiplicative (ZMod.mulCastHom (n / m) (Nat.mul_div_cancel' h)),
        continuous_of_discreteTopology⟩ : Multiplicative (ZMod m) →ₜ* Multiplicative (ZMod n))
      (ZMod.pontryaginDualEquiv n a) =
      ZMod.pontryaginDualEquiv m (ofAdd (ZMod.cast a.toAdd)) := by
  intro hm
  apply PontryaginDual.ext
  intro b
  rw [PontryaginDual.map_apply, ZMod.pontryaginDualEquiv_apply_apply,
    ZMod.pontryaginDualEquiv_apply_apply]
  have he := zmodPairing_natCast_div_mul h a.toAdd b.toAdd
  rw [← ZMod.val_mulCastHom _ (Nat.mul_div_cancel' h), ZMod.natCast_zmod_val,
    ofAdd_toAdd, ofAdd_toAdd] at he
  exact he

end TauCeti
