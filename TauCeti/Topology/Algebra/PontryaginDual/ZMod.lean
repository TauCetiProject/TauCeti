/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Topology.Algebra.PontryaginDual.Pairing

/-!
# Pontryagin self-duality of finite cyclic groups

The standard pairing on residues realizes the Pontryagin self-duality of the
discrete additive group of residues modulo a nonzero natural number. It uses
`AddChar.addPairingContinuousMulEquiv` with Mathlib's `AddChar.zmodAddEquiv` and
`TauCeti.zmodPairing` for evaluation.
-/

public section

open Function Multiplicative

namespace TauCeti

/-- The standard cyclic pairing realizes the Pontryagin self-duality of the additive group
of residues modulo a nonzero natural number. -/
noncomputable def _root_.ZMod.pontryaginDualEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃ₜ* PontryaginDual (Multiplicative (ZMod n)) := by
  refine AddChar.addPairingContinuousMulEquiv ZMod.toCircle AddMonoidHom.mul
    continuous_of_discreteTopology ?_
  let e : ZMod n ≃+ AddChar (ZMod n) Circle :=
    AddChar.zmodAddEquiv.trans AddChar.circleEquivComplex.symm
  let f : AddChar (ZMod n) Circle ≃ PontryaginDual (Multiplicative (ZMod n)) :=
    { toFun := fun χ ↦ χ.toPontryaginDual continuous_of_discreteTopology
      invFun := PontryaginDual.toAddChar
      left_inv := fun χ ↦ PontryaginDual.toAddChar_toPontryaginDual χ _
      right_inv := fun χ ↦ AddChar.toPontryaginDual_toAddChar χ }
  have he : (AddChar.addPairingDual ZMod.toCircle AddMonoidHom.mul
      continuous_of_discreteTopology : Multiplicative (ZMod n) → _) =
      fun a ↦ f (e a.toAdd) := by
    funext a
    apply PontryaginDual.ext
    intro b
    cases a with | ofAdd x =>
    cases b with | ofAdd y =>
    suffices ZMod.toCircle (y * x) = AddChar.zmod n x y by simpa [e, f] using this
    rw [mul_comm y x]
    rfl
  rw [he]
  exact f.bijective.comp (e.bijective.comp toAdd.bijective)

/-- The self-duality isomorphism evaluates by the standard residue pairing. -/
@[simp]
theorem _root_.ZMod.pontryaginDualEquiv_apply_apply (n : ℕ) [NeZero n]
    (a b : Multiplicative (ZMod n)) :
    ZMod.pontryaginDualEquiv n a b = zmodPairing n a b := by
  cases a with | ofAdd x =>
  cases b with | ofAdd y =>
  simp [ZMod.pontryaginDualEquiv, zmodPairing_apply, mul_comm x y]

end TauCeti
