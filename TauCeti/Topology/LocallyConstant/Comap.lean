/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.Fiber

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

For nontrivial `α`, injective or surjective pullback on locally constant functions induces
the same property on clopen subsets, without any compactness hypothesis.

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

end LocallyConstant

open TopologicalSpace LocallyConstant

namespace TopologicalSpace.Clopens

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem exists_label (U : Clopens X) {a b : α} (hab : a ≠ b)
    [∀ x : X, Decidable (x ∈ U)] :
    ∃ f : LocallyConstant X α, f.fiberClopens a = U ∧ ∀ x, f x = if x ∈ U then a else b := by
  let f := (ofIsClopen U.isClopen).map fun i ↦ if i = 0 then a else b
  have value (x : X) : f x = if x ∈ U then a else b := by
    have h0 : ofIsClopen U.isClopen x = 0 ↔ x ∈ U :=
      Set.ext_iff.mp (ofIsClopen_fiber_zero U.isClopen) x
    simp only [f, LocallyConstant.map_apply, Function.comp_apply, h0]
  refine ⟨f, Clopens.ext (Set.ext fun x ↦ ?_), value⟩
  change x ∈ f.fiberClopens a ↔ x ∈ U
  rw [mem_fiberClopens, value]
  by_cases hx : x ∈ U <;> simp [hx, hab.symm]

/-- Injective pullback on locally constant functions with nontrivial target separates clopens. -/
theorem comap_injective_of_locallyConstant_comap_injective [Nontrivial α] (φ : C(Y, X))
    (h : Function.Injective (LocallyConstant.comap (Z := α) φ)) :
    Function.Injective (Clopens.comap φ) := by
  classical
  intro U V huv
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨f, hf, hfx⟩ := exists_label U hab
  obtain ⟨g, hg, hgx⟩ := exists_label V hab
  have eq : f = g := h (LocallyConstant.ext fun y ↦ by
    rw [LocallyConstant.coe_comap_apply, LocallyConstant.coe_comap_apply, hfx, hgx]
    have hy : φ y ∈ U ↔ φ y ∈ V := by
      rw [← Clopens.mem_comap (g := φ), huv, Clopens.mem_comap]
    simp only [hy])
  exact hf.symm.trans ((congrArg (fun k : LocallyConstant X α ↦ k.fiberClopens a) eq).trans hg)

/-- Surjective pullback on locally constant functions with nontrivial target lifts clopens. -/
theorem comap_surjective_of_locallyConstant_comap_surjective [Nontrivial α] (φ : C(Y, X))
    (h : Function.Surjective (LocallyConstant.comap (Z := α) φ)) :
    Function.Surjective (Clopens.comap φ) := by
  classical
  intro U
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨f, hf, _⟩ := exists_label U hab
  obtain ⟨g, hg⟩ := h f
  refine ⟨g.fiberClopens a, ?_⟩
  rw [preimage_fiberClopens, hg, hf]

/-- Bijective pullback on locally constant functions with nontrivial target gives a bijection
on clopen subsets. -/
theorem comap_bijective_of_locallyConstant_comap_bijective [Nontrivial α] (φ : C(Y, X))
    (h : Function.Bijective (LocallyConstant.comap (Z := α) φ)) :
    Function.Bijective (Clopens.comap φ) :=
  ⟨comap_injective_of_locallyConstant_comap_injective φ h.1,
    comap_surjective_of_locallyConstant_comap_surjective φ h.2⟩

end TopologicalSpace.Clopens

namespace LocallyConstant

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Surjective pullback of locally constant functions with values in a nontrivial type lifts
every clopen subset of the source to a clopen subset of the target. -/
theorem forall_isClopen_preimage_of_comap_surjective [Nontrivial α] (φ : C(Y, X))
    (h : Function.Surjective (comap (Z := α) φ)) :
    ∀ U : Set Y, IsClopen U → ∃ V : Set X, IsClopen V ∧ φ ⁻¹' V = U := by
  intro U hU
  obtain ⟨V, e⟩ := Clopens.comap_surjective_of_locallyConstant_comap_surjective φ h ⟨U, hU⟩
  refine ⟨V, V.isClopen, ?_⟩
  simpa only [Clopens.coe_comap, Clopens.coe_mk] using
    congrArg (fun W : Clopens Y ↦ (W : Set Y)) e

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
