/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiagonalFun
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction

/-!
# The topology on functions with the diagonal action

`TauCeti.DiagonalFun Y W` carries the topology of pointwise convergence, induced by
`TauCeti.DiagonalFun.equiv`, which is a homeomorphism onto `Y → W`
(`TauCeti.DiagonalFun.continuous_equiv`, `TauCeti.DiagonalFun.continuous_equiv_symm`). The
diagonal action is continuous in the function, and jointly continuous for discrete `Y`, and the
constants are a topological embedding (`TauCeti.DiagonalFun.isEmbedding_const`).

## Provenance

Adapted from `New.DiscreteModule.diagonalPermModule` in `src/Lib/General/Algebra/CartanMap.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0), which descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

namespace TauCeti.DiagonalFun

variable {G Y W : Type*} [AddCommGroup W] [TopologicalSpace W]

/-- The topology of pointwise convergence, induced by `equiv`. -/
instance : TopologicalSpace (DiagonalFun Y W) :=
  .induced equiv Pi.topologicalSpace

/-- `equiv` is continuous. -/
theorem continuous_equiv : Continuous (equiv : DiagonalFun Y W → Y → W) :=
  continuous_induced_dom

/-- The inverse of `equiv` is continuous. -/
theorem continuous_equiv_symm : Continuous (equiv.symm : (Y → W) → DiagonalFun Y W) :=
  continuous_induced_rng.2 (by
    simp only [Function.comp_def, AddEquiv.apply_symm_apply]
    exact continuous_id')

/-- A map into `DiagonalFun Y W` is continuous when its coordinates are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {φ : Z → DiagonalFun Y W} :
    Continuous φ ↔ ∀ y, Continuous fun z ↦ equiv (φ z) y :=
  continuous_induced_rng.trans continuous_pi_iff

instance [IsTopologicalAddGroup W] : IsTopologicalAddGroup (DiagonalFun Y W) :=
  isTopologicalAddGroup_induced equiv

variable [Group G] [MulAction G Y] [DistribMulAction G W]

instance [ContinuousConstSMul G W] : ContinuousConstSMul G (DiagonalFun Y W) where
  continuous_const_smul g := continuous_iff.2 fun y ↦ by
    simp only [equiv_smul_apply]
    exact ((continuous_apply (g⁻¹ • y)).comp continuous_equiv).const_smul g

/-- For discrete `Y`, the diagonal action is jointly continuous. -/
instance [TopologicalSpace G] [TopologicalSpace Y] [DiscreteTopology Y]
    [ContinuousSMul G Y] [ContinuousSMul G W] : ContinuousSMul G (DiagonalFun Y W) where
  continuous_smul := continuous_iff.2 fun y ↦ by
    simp only [equiv_smul_apply]
    refine continuous_fst.smul (continuous_iff_continuousAt.2 fun p₀ ↦ ?_)
    -- near `p₀`, `p.1⁻¹ • y = p₀.1⁻¹ • y`: the `g` with `g • (p₀.1⁻¹ • y) = y` form an open set
    have hopen : IsOpen {g : G | g • (p₀.1⁻¹ • y) = y} :=
      (continuous_id.smul continuous_const).isOpen_preimage {y} (isOpen_discrete _)
    have hev : ∀ᶠ p : G × DiagonalFun Y W in nhds p₀, p.1⁻¹ • y = p₀.1⁻¹ • y :=
      Filter.eventually_of_mem ((hopen.preimage continuous_fst).mem_nhds (smul_inv_smul p₀.1 y))
        fun p (hp : p.1 • (p₀.1⁻¹ • y) = y) ↦ by rw [inv_smul_eq_iff, hp]
    have hc : Continuous fun p : G × DiagonalFun Y W ↦ equiv p.2 (p₀.1⁻¹ • y) :=
      (continuous_apply _).comp (continuous_equiv.comp continuous_snd)
    exact hc.continuousAt.congr (hev.mono fun p hp ↦ by dsimp only; rw [hp])

/-- On a nonempty set, the constants are a topological embedding. -/
theorem isEmbedding_const [Nonempty Y] :
    Topology.IsEmbedding (const (G := G) (Y := Y) (W := W)) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hc : Continuous (const (G := G) (Y := Y) (W := W)) :=
    continuous_iff.2 fun _ ↦ by simpa only [equiv_const_apply] using continuous_id'
  have hid : (fun f : DiagonalFun Y W ↦ equiv f y) ∘ const (G := G) = id :=
    funext fun w ↦ equiv_const_apply w y
  exact Topology.IsEmbedding.of_comp hc ((continuous_apply y).comp continuous_equiv)
    (hid ▸ Topology.IsEmbedding.id)

end TauCeti.DiagonalFun
