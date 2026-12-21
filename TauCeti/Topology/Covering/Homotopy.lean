/-
Copyright (c) 2026 The Tau Ceti contributors,
  The gpt-lean-low-dimensional-topology authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The gpt-lean-low-dimensional-topology authors
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.Lifting

/-!
# Equivariant lifts of maps homotopic to the identity

Lift a homotopy starting at the identity through a covering projection. For each scalar
preserving the projection, the two ways of translating a lifted path agree at time zero
and project to the same path. Uniqueness of path lifts gives equivariance at the endpoint.

## References

The endpoint argument adapts `Geometry/Auxiliary/Topology/Covering/HomotopicIdentityLift.lean`
under `LowDimensionalTopology/` from
[lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `32410dd4a6d25ba4f63e21e4a71680a7dfb45d85` (Apache 2.0).
-/

public section

open scoped unitInterval

/-- A map homotopic to the identity lifts through a covering to a continuous map commuting
with the continuous scalar maps that preserve the projection. -/
theorem IsCoveringMap.exists_equivariant_lift_of_homotopic_id
    {G E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SMul G E] [ContinuousConstSMul G E]
    {p : E → X} (hp : IsCoveringMap p) (hsmul : ∀ (g : G) x, p (g • x) = p x)
    {f : C(X, X)} (hf : f.Homotopic (ContinuousMap.id X)) :
    ∃ F : C(E, E), (∀ x, p (F x) = f (p x)) ∧ ∀ (g : G) x, F (g • x) = g • F x := by
  obtain ⟨H⟩ := hf.symm
  let K := H.compContinuousMap ⟨p, hp.continuous⟩
  have hzero (x : E) : K (0, x) = p ((ContinuousMap.id E) x) := K.apply_zero x
  let L := hp.liftHomotopy K.toContinuousMap (ContinuousMap.id E) hzero
  have hL (t : I) (x : E) : p (L (t, x)) = H (t, p x) :=
    congr_fun (hp.liftHomotopy_lifts _ _ _) (t, x)
  have hLzero (x : E) : L (0, x) = x := hp.liftHomotopy_zero _ _ _ x
  refine ⟨L.comp ((ContinuousMap.const E 1).prodMk (ContinuousMap.id E)),
    fun x ↦ (hL 1 x).trans (H.apply_one (p x)), fun g x ↦ ?_⟩
  have hpath : (fun t : I ↦ L (t, g • x)) = fun t : I ↦ g • L (t, x) := by
    refine hp.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((continuous_const_smul g).comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun t ↦ ?_) 0 ?_
    · simp only [Function.comp_apply, hsmul, hL]
    · rw [hLzero, hLzero]
  exact congr_fun hpath 1
