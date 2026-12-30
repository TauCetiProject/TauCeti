/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
import TauCeti.Topology.Homotopy.Quotient

/-!
# Equivariant maps to Milnor's join are unique up to equivariant homotopy

Let `X` be a space with a right action of `G`. Any two continuous equivariant maps from `X` to
Milnor's join `TauCeti.MilnorTotalSpace G` are homotopic through equivariant maps
(`TauCeti.MilnorTotalSpace.homotopicWith_of_equivariant`). For the total space `X` of a principal
`G`-bundle this gives the uniqueness of its classifying map: two maps from the base to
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

namespace MilnorTotalSpace

/-- **Uniqueness of equivariant maps to Milnor's join.** Any two continuous maps from `X` to the
join of a monoid `G` that commute with the right actions of `G` are homotopic through such maps.
Nothing is assumed about the action on `X`. -/
theorem homotopicWith_of_equivariant [Monoid G] [SMul Gᵐᵒᵖ X]
    {f g : C(X, MilnorTotalSpace G)} (hf : ∀ (a : G) x, f (op a • x) = op a • f x)
    (hg : ∀ (a : G) x, g (op a • x) = op a • g x) :
    f.HomotopicWith g fun k ↦ ∀ (a : G) x, k (op a • x) = op a • k x := by
  -- Move the coordinates of `f` to odd and those of `g` to positive even indices.
  let o : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i + 1, fun i j h ↦ by simpa using h⟩
  let e : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i + 2, fun i j h ↦ by simpa using h⟩
  have ho (i) : o i = 2 * i + 1 := rfl
  have he (i) : e i = 2 * i + 2 := rfl
  have move {k : C(X, MilnorTotalSpace G)} (hk : ∀ (a : G) x, k (op a • x) = op a • k x)
      (ρ : ℕ ↪ ℕ) (hρ : ∀ i, i < ρ i) :
      k.HomotopicWith ((reindex ρ).comp k)
        fun k ↦ ∀ (a : G) x, k (op a • x) = op a • k x :=
    ⟨⟨(reindexHomotopy ρ hρ).compContinuousMap k, fun s a x ↦ by
      simp [hk, reindexHomotopy_op_smul]⟩⟩
  have hd (x : X) (i : ℕ) :
      weight i (reindex o (f x)) = 0 ∨ weight i (reindex e (g x)) = 0 := by
    by_cases h : i ∈ Set.range o
    · refine .inr (weight_reindex_of_notMem_range e ?_ _)
      rintro ⟨j, hj⟩
      obtain ⟨l, hl⟩ := h
      grind
    · exact .inl (weight_reindex_of_notMem_range o h _)
  refine ((move hf o fun i ↦ by grind).trans ?_).trans (move hg e fun i ↦ by grind).symm
  exact ⟨⟨lineHomotopy _ _ hd, fun s a x ↦
    lineHomotopy_op_smul _ _ hd (by simp [hf]) (by simp [hg]) a s x⟩⟩

end MilnorTotalSpace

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
  exact ((congrArg π (K.prop s a x)).trans (milnorClassifyingSpaceProj_smul (op a) _)).symm

end TauCeti
