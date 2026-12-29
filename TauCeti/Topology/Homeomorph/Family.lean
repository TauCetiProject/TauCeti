/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Inverses of continuous families of equivalences

For a family of equivalences from a compact space to a Hausdorff space, joint continuity of
forward evaluation implies joint continuity of inverse evaluation. This is the parametric form of
Mathlib's `Continuous.continuous_symm_of_equiv_compact_to_t2`; in particular it applies to
families of homeomorphisms. It allows inverse points to vary continuously without imposing a
topology on the type of equivalences itself. The proof uses Mathlib's compact-codomain
closed-graph criterion `continuous_of_isClosed_graph`.

The same holds without compactness of the space for families of permutations of a weakly locally
compact Hausdorff space that are all the identity outside one compact set `K`
(`TauCeti.continuous_equiv_symm_eval_of_isCompact`). Near a point `y₀`, take a compact
neighbourhood `C` of `y₀`: an inverse image of a point of `C` lies in `K` or is the point itself,
so the inverse evaluation maps `P × C` into the compact set `K ∪ C`, where the closed-graph
criterion applies again. This is the case of compactly supported diffeomorphisms of a noncompact
manifold.
-/

public section

open Set Topology

namespace TauCeti

/-- Inverse evaluation is jointly continuous for a family of equivalences from a compact space
to a Hausdorff space whose forward evaluation is jointly continuous. The parameter space is
arbitrary. -/
theorem continuous_equiv_symm_eval {P X Y : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (e : P → X ≃ Y)
    (he : Continuous fun p : P × X ↦ e p.1 p.2) :
    Continuous fun p : P × Y ↦ (e p.1).symm p.2 := by
  refine continuous_of_isClosed_graph ?_
  have hgraph : Function.graph (fun p : P × Y ↦ (e p.1).symm p.2) =
      {q | e q.1.1 q.2 = q.1.2} := by
    ext ⟨⟨p, y⟩, x⟩
    exact (e p).symm_apply_eq.trans eq_comm
  rw [hgraph]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- **Inverse evaluation of compactly supported permutations.** Let `e p` be a family of
permutations of a weakly locally compact Hausdorff space `X`, each equal to the identity outside
one compact set `K`. If forward evaluation is jointly continuous, so is inverse evaluation. The
parameter space is arbitrary. -/
theorem continuous_equiv_symm_eval_of_isCompact {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X] (e : P → X ≃ X) {K : Set X}
    (hK : IsCompact K) (hKe : ∀ p, ∀ x ∉ K, e p x = x)
    (he : Continuous fun p : P × X ↦ e p.1 p.2) :
    Continuous fun p : P × X ↦ (e p.1).symm p.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  obtain ⟨C, hC, hCq⟩ := exists_compact_mem_nhds q₀.2
  -- An inverse image of a point of `C` lies in `K` or is the point itself.
  have hmem (p : P) {y : X} (hy : y ∈ C) : (e p).symm y ∈ K ∪ C := by
    by_cases hx : (e p).symm y ∈ K
    · exact Or.inl hx
    · have hfix := hKe p _ hx
      rw [Equiv.apply_symm_apply] at hfix
      exact Or.inr (hfix ▸ hy)
  have : CompactSpace ↥(K ∪ C) := isCompact_iff_compactSpace.1 (hK.union hC)
  -- On `P × C` the inverse evaluation takes values in the compact set `K ∪ C`.
  let g : ↥((univ : Set P) ×ˢ C) → ↥(K ∪ C) := fun q ↦
    ⟨(e q.val.1).symm q.val.2, hmem _ q.property.2⟩
  have hg : Continuous g := by
    refine continuous_of_isClosed_graph ?_
    have hgraph : Function.graph g = {r | e r.1.val.1 r.2 = r.1.val.2} := by
      ext ⟨⟨⟨p, y⟩, hpy⟩, ⟨x, hx⟩⟩
      exact Subtype.ext_iff.trans ((e p).symm_apply_eq.trans eq_comm)
    have hcont : Continuous fun r : ↥((univ : Set P) ×ˢ C) × ↥(K ∪ C) ↦ e r.1.val.1 r.2 :=
      he.comp (f := fun r : ↥((univ : Set P) ×ˢ C) × ↥(K ∪ C) ↦ (r.1.val.1, r.2.val))
        (by fun_prop)
    rw [hgraph]
    exact isClosed_eq hcont (by fun_prop)
  have hon : ContinuousOn (fun p : P × X ↦ (e p.1).symm p.2) ((univ : Set P) ×ˢ C) :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_subtypeVal.comp hg)
  exact hon.continuousAt (prod_mem_nhds Filter.univ_mem hCq)

end TauCeti
