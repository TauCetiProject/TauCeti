/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Algebra.PontryaginDual.Profinite
public import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.PontryaginDual.Pairing

/-!
# Pontryagin self-duality of finite cyclic groups

The standard pairing on residues realizes the Pontryagin self-duality of the
discrete additive group of residues modulo a nonzero natural number.
-/

public section

open Function Multiplicative

namespace TauCeti

/-- The standard cyclic pairing realizes the Pontryagin self-duality of the additive group
of residues modulo a nonzero natural number. -/
noncomputable def _root_.ZMod.pontryaginDualEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃ₜ* PontryaginDual (Multiplicative (ZMod n)) := by
  refine AddChar.addPairingContinuousMulEquiv ZMod.toCircle AddMonoidHom.mul
    continuous_of_discreteTopology ((Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · refine (injective_iff_map_eq_one _).mpr fun a ha ↦ ?_
    cases a with | ofAdd x =>
    suffices x = 0 by simp [this]
    apply ZMod.injective_toCircle (N := n)
    simpa using DFunLike.congr_fun ha (ofAdd (1 : ZMod n))
  · rw [PontryaginDual.natCard_of_finite]

/-- The self-duality isomorphism evaluates by the standard residue pairing. -/
@[simp]
theorem _root_.ZMod.pontryaginDualEquiv_apply (n : ℕ) [NeZero n]
    (a b : Multiplicative (ZMod n)) :
    ZMod.pontryaginDualEquiv n a b = zmodPairing n a b := by
  cases a with | ofAdd x =>
  cases b with | ofAdd y =>
  simp [ZMod.pontryaginDualEquiv, zmodPairing_apply, mul_comm x y]

end TauCeti
