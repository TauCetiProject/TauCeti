/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Sets.Clopens
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Injectivity and surjectivity of pullback on locally constant functions

For any continuous map `φ : C(Y, X)` with dense range, pullback `LocallyConstant.comap φ` is
injective (`LocallyConstant.comap_injective_of_denseRange`).

When `Y` is compact, surjectivity of pullback `LocallyConstant.comap φ` is controlled by whether
every clopen subset of `Y` is the preimage of a clopen subset of `X`:

* `LocallyConstant.comap_injective_of_denseRange`: if `φ : C(Y, X)` has dense range, then
  `LocallyConstant.comap φ` is injective for any target type `α`.
* `LocallyConstant.comap_surjective_of_forall_isClopen_preimage`: if `Y` is compact and every
  clopen subset of `Y` is the preimage under `φ` of a clopen subset of `X`, then
  `LocallyConstant.comap φ` is surjective for any nonempty target type `α`.
* `LocallyConstant.comap_surjective_iff_forall_isClopen_preimage`: for compact `Y` and any
  nontrivial target type `α`, surjectivity of `LocallyConstant.comap φ` is equivalent to clopen
  lifting along `φ`.

* `LocallyConstant.forall_isClopen_preimage_of_comap_surjective`: for nontrivial `α`, surjectivity
  lifts clopens without compactness.
* `TopologicalSpace.Clopens.comap_bijective_of_locallyConstant_comap_bijective` and
  `LocallyConstant.connectedSpace_iff_of_comap_bijective`: bijective pullback for nontrivial
  `α` gives bijective clopen pullback and equivalence of connectedness.

## References

Peter Scholze, *Étale cohomology of diamonds* (2026), Theorem 19.5, p. 111,
for the clopen and connectedness conclusions in the geometric setting.

## Provenance

Adapted and generalized from `New.Variety.comapAddMonoidHom_surjective_of_isComparableRing` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace LocallyConstant

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `φ : C(Y, X)` has dense range, then pullback along `φ` is injective on locally constant
functions valued in any type `α`. -/
theorem comap_injective_of_denseRange (φ : C(Y, X)) (hφ : DenseRange φ) :
    Function.Injective (comap φ : LocallyConstant X α → LocallyConstant Y α) :=
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  fun g₁ g₂ h ↦ LocallyConstant.coe_injective
    (hφ.equalizer g₁.continuous g₂.continuous (congrArg DFunLike.coe h))

/-- If `Y` is compact and every clopen subset of `Y` is the preimage under `φ : C(Y, X)` of a
clopen subset of `X`, then pullback along `φ` is surjective on locally constant functions valued in
any nonempty type `α`. -/
theorem comap_surjective_of_forall_isClopen_preimage [CompactSpace Y] [Nonempty α] (φ : C(Y, X))
    (hclopen : ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U) :
    Function.Surjective (comap φ : LocallyConstant X α → LocallyConstant Y α) := by
  classical
  have hlift : ∀ (s : Finset α) (g : LocallyConstant Y α),
      (∀ y, g y ∈ s) → ∃ h : LocallyConstant X α, h.comap φ = g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      exact ⟨const _ (Classical.arbitrary α),
        ext fun y ↦ (Finset.notMem_empty _ (hg y)).elim⟩
    | @insert a s ha ih =>
      intro g hg
      rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · refine ⟨const _ a, ext fun y ↦ ?_⟩
        exact (Finset.mem_singleton.mp (hg y)).symm
      · let g' : LocallyConstant Y α := g.map fun x ↦ if x = a then b else x
        obtain ⟨h', hh'⟩ := ih g' fun y ↦ by
          by_cases hy : g y = a
          · simpa [g', hy] using hb
          · simpa [g', hy] using (Finset.mem_insert.mp (hg y)).resolve_left hy
        obtain ⟨V, hV, hVU⟩ := hclopen (g ⁻¹' {a}) (g.isLocallyConstant.isClopen_fiber a)
        refine ⟨⟨fun x ↦ if ofIsClopen hV x = 0 then a else h' x,
            (ofIsClopen hV).isLocallyConstant.comp₂ h'.isLocallyConstant fun i x ↦
              if i = 0 then a else x⟩, ext fun y ↦ ?_⟩
        have h0 : ofIsClopen hV (φ y) = 0 ↔ g y = a :=
          (Set.ext_iff.mp (ofIsClopen_fiber_zero hV) (φ y)).trans (Set.ext_iff.mp hVU y)
        by_cases hy : g y = a
        · simp [coe_comap, h0.mpr hy, hy]
        · simpa [coe_comap, mt h0.mp hy, g', hy] using DFunLike.congr_fun hh' y
  intro g
  exact hlift g.isLocallyConstant.range_finite.toFinset g
    fun y ↦ g.isLocallyConstant.range_finite.mem_toFinset.mpr ⟨y, rfl⟩

/-- Surjective pullback of locally constant functions with values in a nontrivial type lifts
every clopen subset of the source to a clopen subset of the target. -/
theorem forall_isClopen_preimage_of_comap_surjective [Nontrivial α] (φ : C(Y, X))
    (h : Function.Surjective (comap (Z := α) φ)) :
    ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U := by
  classical
  intro U hU
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨g, hg⟩ := h ((ofIsClopen hU).map fun i ↦ if i = 0 then a else b)
  refine ⟨g ⁻¹' {a}, g.isLocallyConstant.isClopen_fiber a, ?_⟩
  ext y
  have hy := DFunLike.congr_fun hg y
  rw [coe_comap_apply, map_apply, Function.comp_apply] at hy
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_singleton_iff, hy]
  have h0 : ofIsClopen hU y = 0 ↔ y ∈ U := Set.ext_iff.mp (ofIsClopen_fiber_zero hU) y
  simp [hab.symm, h0]

/-- For a continuous map `φ : C(Y, X)` out of a compact space `Y` and any nontrivial target `α`,
pullback along `φ` is surjective on `α`-valued locally constant functions if and only if every
clopen subset of `Y` is the preimage under `φ` of a clopen subset of `X`. -/
theorem comap_surjective_iff_forall_isClopen_preimage [CompactSpace Y] [Nontrivial α]
    (φ : C(Y, X)) :
    Function.Surjective (comap φ : LocallyConstant X α → LocallyConstant Y α) ↔
      ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U := by
  exact ⟨forall_isClopen_preimage_of_comap_surjective φ,
    comap_surjective_of_forall_isClopen_preimage φ⟩

end LocallyConstant

open TopologicalSpace

/-- If pullback along `φ` is bijective on locally constant functions with values in a
nontrivial type, it is bijective on clopen subsets. -/
theorem TopologicalSpace.Clopens.comap_bijective_of_locallyConstant_comap_bijective
    {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial α] (φ : C(Y, X))
    (h : Function.Bijective (LocallyConstant.comap (Z := α) φ)) :
    Function.Bijective (Clopens.comap φ) := by
  classical
  constructor
  · intro U V huv
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    let label (W : Clopens X) :=
      (LocallyConstant.ofIsClopen W.isClopen).map fun i ↦ if i = 0 then a else b
    have value (W : Clopens X) (x : X) : label W x = if x ∈ W then a else b := by
      have h0 : LocallyConstant.ofIsClopen W.isClopen x = 0 ↔ x ∈ W :=
        Set.ext_iff.mp (LocallyConstant.ofIsClopen_fiber_zero W.isClopen) x
      simp only [label, LocallyConstant.map_apply, Function.comp_apply, h0]
    have eq : label U = label V := h.1 (LocallyConstant.ext fun y ↦ by
      rw [LocallyConstant.coe_comap_apply, LocallyConstant.coe_comap_apply]
      have hy : φ y ∈ U ↔ φ y ∈ V := by
        rw [← Clopens.mem_comap (g := φ), huv, Clopens.mem_comap]
      simp only [value, hy])
    apply Clopens.ext
    ext x
    have hx := DFunLike.congr_fun eq x
    simpa [value, hab.symm] using iff_of_eq (congrArg (· = a) hx)
  · intro U
    obtain ⟨V, hV, e⟩ := LocallyConstant.forall_isClopen_preimage_of_comap_surjective
      φ h.2 U U.isClopen
    exact ⟨⟨V, hV⟩, Clopens.ext ((Clopens.coe_comap φ _).trans e)⟩

/-- If pullback along `φ` is bijective on locally constant functions with values in a
nontrivial type, the source is connected if and only if the target is connected. -/
theorem LocallyConstant.connectedSpace_iff_of_comap_bijective
    {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nontrivial α] (φ : C(Y, X))
    (h : Function.Bijective (LocallyConstant.comap (Z := α) φ)) :
    ConnectedSpace Y ↔ ConnectedSpace X := by
  have hc := Clopens.comap_bijective_of_locallyConstant_comap_bijective φ h
  rw [connectedSpace_iff_clopen, connectedSpace_iff_clopen]
  refine ⟨fun ⟨⟨y⟩, hy⟩ ↦ ⟨⟨φ y⟩, fun U hU ↦ ?_⟩, fun ⟨⟨x⟩, hx⟩ ↦ ?_⟩
  · let W : Clopens X := ⟨U, hU⟩
    rcases hy _ (Clopens.comap φ W).isClopen with e | e
    · have eq : W = ⊥ := hc.1 (Clopens.ext (by rw [Clopens.comap_bot, Clopens.coe_bot]; exact e))
      exact Or.inl (congrArg (fun V : Clopens X ↦ (V : Set X)) eq)
    · have eq : W = ⊤ := hc.1 (Clopens.ext (by rw [Clopens.comap_top, Clopens.coe_top]; exact e))
      exact Or.inr (congrArg (fun V : Clopens X ↦ (V : Set X)) eq)
  · refine ⟨?_, fun U hU ↦ ?_⟩
    · obtain ⟨a, b, hab⟩ := exists_pair_ne α
      by_contra hn
      have eq : LocallyConstant.const X a = LocallyConstant.const X b :=
        h.1 (LocallyConstant.ext fun y ↦ (hn ⟨y⟩).elim)
      exact hab (by simpa using DFunLike.congr_fun eq x)
    · obtain ⟨V, e⟩ := hc.2 ⟨U, hU⟩
      have he := congrArg (fun W : Clopens Y ↦ (W : Set Y)) e
      rw [Clopens.coe_comap] at he
      rcases hx _ V.isClopen with hv | hv
      · rw [hv, Set.preimage_empty] at he
        exact Or.inl he.symm
      · rw [hv, Set.preimage_univ] at he
        exact Or.inr he.symm
