/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Topology.Algebra.PontryaginDual.MulShift

/-!
# Pontryagin self-duality of finite cyclic groups

The standard pairing on residues realizes the Pontryagin self-duality of the
discrete additive group of residues modulo a nonzero natural number.
-/

public section

open Function Multiplicative

namespace TauCeti

/-- The standard `Circle`-valued additive character of `ZMod n` is primitive. -/
theorem _root_.ZMod.isPrimitive_toCircle (n : ℕ) [NeZero n] :
    (ZMod.toCircle (N := n)).IsPrimitive := by
  apply AddChar.IsPrimitive.of_compMulHom (f := Circle.coeHom)
  simpa only [ZMod.stdAddChar] using ZMod.isPrimitive_stdAddChar n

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

end TauCeti
