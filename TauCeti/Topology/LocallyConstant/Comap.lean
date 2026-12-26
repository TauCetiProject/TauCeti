/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Injectivity and surjectivity of pullback on locally constant functions

For any continuous map `φ : C(Y, X)` with dense range, pullback `LocallyConstant.comap φ` is
injective (`LocallyConstant.comap_injective_of_denseRange`). Along a quotient map `f`, a function
`g` is locally constant exactly when `g ∘ f` is
(`Topology.IsQuotientMap.isLocallyConstant_comp_iff`).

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

## Provenance

Adapted and generalized from `New.Variety.comapAddMonoidHom_surjective_of_isComparableRing` in
`src/Lib/PadicComparison/Descent/TestCategory.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- Local constancy descends along quotient maps: for a quotient map `f`, the function `g` is
locally constant exactly when `g ∘ f` is. -/
theorem Topology.IsQuotientMap.isLocallyConstant_comp_iff {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsQuotientMap f) {g : Y → Z} :
    IsLocallyConstant (g ∘ f) ↔ IsLocallyConstant g :=
  forall_congr' fun s ↦ by rw [Set.preimage_comp, hf.isOpen_preimage]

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

/-- For a continuous map `φ : C(Y, X)` out of a compact space `Y` and any nontrivial target `α`,
pullback along `φ` is surjective on `α`-valued locally constant functions if and only if every
clopen subset of `Y` is the preimage under `φ` of a clopen subset of `X`. -/
theorem comap_surjective_iff_forall_isClopen_preimage [CompactSpace Y] [Nontrivial α]
    (φ : C(Y, X)) :
    Function.Surjective (comap φ : LocallyConstant X α → LocallyConstant Y α) ↔
      ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U := by
  classical
  refine ⟨fun hsurj U hU ↦ ?_, comap_surjective_of_forall_isClopen_preimage φ⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let g : LocallyConstant Y α := (ofIsClopen hU).map fun i ↦ if i = 0 then a else b
  obtain ⟨h, hh⟩ := hsurj g
  refine ⟨h ⁻¹' {a}, h.isLocallyConstant.isClopen_fiber a, ?_⟩
  ext y
  have hy := DFunLike.congr_fun hh y
  have h0 : ofIsClopen hU y = 0 ↔ y ∈ U := Set.ext_iff.mp (ofIsClopen_fiber_zero hU) y
  by_cases hyU : y ∈ U
  · simpa [coe_comap, g, h0.mpr hyU, hyU] using hy
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hyU, iff_false]
    exact fun hha ↦ hab (hha.symm.trans (by simpa [coe_comap, g, mt h0.mp hyU] using hy))

end LocallyConstant
