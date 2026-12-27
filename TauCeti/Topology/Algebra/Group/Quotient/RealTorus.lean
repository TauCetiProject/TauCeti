/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Algebra.Group.Quotient.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Pi
import TauCeti.Topology.Covering.Prod

/-!
# Vector covers of groups with a real-vector-times-torus discrete quotient

If a topological group `G` has a discrete normal subgroup `D` with quotient `ℝ^p × 𝕋^q`, the
standard covering `(x, y) ↦ (x, exp y)` lifts to a homomorphism `ℝ^p × ℝ^q → G`. This lift is a
local homeomorphism onto the identity component of `G`, which is therefore open. Its kernel is
then discrete by `MonoidHom.discreteTopology_ker_of_isLocalHomeomorph`. No commutativity or
separation hypothesis on `G` is necessary.

This is the covering step in the classification of groups locally isomorphic to a real vector
group: classifying the discrete kernel identifies the open identity component, after which
splitting an open divisible subgroup describes the whole commutative group.

## References

* C. Chevalley, *Theory of Lie Groups I*, Princeton University Press (1946), Chapter II,
  § VII (covering groups).
-/

public section

open Multiplicative Topology

namespace Subgroup

/-- If `G ⧸ D ≃ₜ* ℝ^p × 𝕋^q` for a discrete normal subgroup `D`, the standard vector covering
of the quotient lifts to a local-homeomorphism homomorphism onto the identity component of `G`.
The displayed formula specifies the lift's composition with the quotient map. -/
theorem exists_lift_circleExp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (D : Subgroup G) [D.Normal] [DiscreteTopology D]
    (p q : ℕ) (e : G ⧸ D ≃ₜ* Multiplicative (Fin p → ℝ) × (Fin q → Circle)) :
    ∃ F : Multiplicative ((Fin p → ℝ) × (Fin q → ℝ)) →ₜ* G,
      IsLocalHomeomorph F ∧ F.range = connectedComponentOfOne G ∧
        ∀ x, e (F x : G ⧸ D) = (ofAdd x.toAdd.1, fun i ↦ Circle.exp (x.toAdd.2 i)) := by
  have : ContractibleSpace (Multiplicative ((Fin p → ℝ) × (Fin q → ℝ))) :=
    inferInstanceAs (ContractibleSpace ((Fin p → ℝ) × (Fin q → ℝ)))
  have : LocallyPathConnectedSpace (Multiplicative ((Fin p → ℝ) × (Fin q → ℝ))) :=
    inferInstanceAs (LocallyPathConnectedSpace ((Fin p → ℝ) × (Fin q → ℝ)))
  let f : Multiplicative ((Fin p → ℝ) × (Fin q → ℝ)) →ₜ*
      Multiplicative (Fin p → ℝ) × (Fin q → Circle) :=
    { toFun := fun x ↦ (ofAdd x.toAdd.1, fun i ↦ Circle.exp (x.toAdd.2 i))
      map_one' := by ext <;> simp
      map_mul' := by intros; ext <;> simp [Circle.exp_add]
      continuous_toFun := by fun_prop }
  have hf : IsLocalHomeomorph f := by
    have hc := ((Homeomorph.refl (Fin p → ℝ)).isCoveringMap.prodMap
      (IsCoveringMap.piMap fun _ : Fin q ↦ Circle.isCoveringMap_exp)).isLocalHomeomorph
    -- The type tags are transported by their canonical homeomorphisms. `f` unfolds, pointwise,
    -- to the product map in the middle, conjugated by the `Multiplicative` tag homeomorphisms.
    let h := (Homeomorph.ofAdd : (Fin p → ℝ) ≃ₜ Multiplicative (Fin p → ℝ)).prodCongr
      (Homeomorph.refl (Fin q → Circle))
    have hfeq : ⇑f = ⇑h ∘ Prod.map ⇑(Homeomorph.refl _) (Pi.map fun _ ↦ ⇑Circle.exp) ∘
        ⇑Homeomorph.ofAdd.symm := by
      funext x
      rfl
    rw [hfeq]
    exact (h.isLocalHomeomorph.comp hc).comp Homeomorph.ofAdd.symm.isLocalHomeomorph
  obtain ⟨F, hF, hlocal, hrange⟩ := D.exists_lift_isLocalHomeomorph
    (e.symm.toContinuousMonoidHom.comp f) (e.symm.toHomeomorph.isLocalHomeomorph.comp hf)
  refine ⟨F, hlocal, hrange, fun x ↦ ?_⟩
  have hx : (F x : G ⧸ D) = e.symm (f x) := DFunLike.congr_fun hF x
  exact (congrArg e hx).trans (e.apply_symm_apply (f x))

end Subgroup
