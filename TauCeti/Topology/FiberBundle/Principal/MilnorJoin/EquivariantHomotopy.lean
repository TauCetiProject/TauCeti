/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Homotopy
import TauCeti.Topology.Homotopy.Quotient

/-!
# Uniqueness of classifying maps to Milnor's classifying space

Let `X` be a space with a right action of `G`. Any two continuous equivariant maps from `X` to
Milnor's join `TauCeti.MilnorTotalSpace G` are homotopic through equivariant maps
(`TauCeti.MilnorTotalSpace.homotopicWith_of_equivariant`, in
`TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Homotopy`). For the total space `X` of a
principal `G`-bundle this gives the uniqueness of its classifying map: two maps from the base to
`TauCeti.MilnorClassifyingSpace G` that are covered by equivariant maps `X → MilnorTotalSpace G`
are homotopic (`TauCeti.MilnorClassifyingSpace.homotopic_of_equivariant`).

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, §14.4.
-/

public section

open MulOpposite

namespace TauCeti

variable {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]

/-- **Uniqueness of classifying maps.** Let `q : X → B` be a quotient map whose fibres lie in the
orbits of a right action of `G`, for instance the projection of a principal `G`-bundle. If two maps
`f' g' : B → MilnorClassifyingSpace G` are covered by equivariant maps `f g` from `X` to Milnor's
join, then they are homotopic. -/
theorem MilnorClassifyingSpace.homotopic_of_equivariant [Group G] [SMul Gᵐᵒᵖ X]
    {B : Type*} [TopologicalSpace B] {q : X → B} (hq : Topology.IsQuotientMap q)
    (hqG : ∀ x y, q x = q y → ∃ a : G, y = op a • x) {f g : C(X, MilnorTotalSpace G)}
    (hf : ∀ (a : G) x, f (op a • x) = op a • f x) (hg : ∀ (a : G) x, g (op a • x) = op a • g x)
    {f' g' : C(B, MilnorClassifyingSpace G)}
    (hf' : ∀ x, f' (q x) = milnorClassifyingSpaceProj G (f x))
    (hg' : ∀ x, g' (q x) = milnorClassifyingSpaceProj G (g x)) : f'.Homotopic g' := by
  obtain ⟨K⟩ := MilnorTotalSpace.homotopicWith_of_equivariant hf hg
  let π : C(MilnorTotalSpace G, MilnorClassifyingSpace G) :=
    ⟨milnorClassifyingSpaceProj G, continuous_milnorClassifyingSpaceProj G⟩
  refine ⟨hq.liftHomotopy ((ContinuousMap.Homotopy.refl π).comp K.toHomotopy) ?_ hf' hg'⟩
  intro s x y hxy
  obtain ⟨a, rfl⟩ := hqG x y hxy
  have h : K.toHomotopy (s, op a • x) = op a • K.toHomotopy (s, x) := by
    simpa only [ContinuousMap.Homotopy.curry_apply] using K.prop s a x
  simp only [ContinuousMap.Homotopy.comp_apply, ContinuousMap.Homotopy.refl_apply]
  rw [h]
  exact (milnorClassifyingSpaceProj_smul (op a) _).symm

end TauCeti
