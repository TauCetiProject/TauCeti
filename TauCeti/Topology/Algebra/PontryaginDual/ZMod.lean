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
  let f : Multiplicative (ZMod n) →* PontryaginDual (Multiplicative (ZMod n)) :=
    { toFun := fun a ↦ ⟨zmodPairing _ a, continuous_of_discreteTopology⟩
      map_one' := PontryaginDual.ext fun b ↦ DFunLike.congr_fun (map_one (zmodPairing n)) b
      map_mul' a b := PontryaginDual.ext fun c ↦
        DFunLike.congr_fun (map_mul (zmodPairing n) a b) c }
  have hf : Injective f := (injective_iff_map_eq_one f).mpr fun a ha ↦ by
    have h : zmodPairing n a (ofAdd 1) = 1 := DFunLike.congr_fun ha (ofAdd (1 : ZMod n))
    simpa using h
  exact ContinuousMulEquiv.ofBijectiveOfCompact f continuous_of_discreteTopology
    ((Nat.bijective_iff_injective_and_card f).2 ⟨hf,
      (PontryaginDual.natCard_of_finite).symm⟩)

/-- The self-duality isomorphism evaluates by the standard residue pairing. -/
@[simp]
theorem _root_.ZMod.pontryaginDualEquiv_apply (n : ℕ) [NeZero n]
    (a b : Multiplicative (ZMod n)) :
    ZMod.pontryaginDualEquiv n a b = zmodPairing n a b := by
  rw [ZMod.pontryaginDualEquiv, ContinuousMulEquiv.coe_ofBijectiveOfCompact]
  -- The local homomorphism `f` defined in the above `ZMod.pontryaginDualEquiv` sends `a` to the
  -- continuous character whose underlying monoid homomorphism is `zmodPairing n a`.
  rfl

end TauCeti
