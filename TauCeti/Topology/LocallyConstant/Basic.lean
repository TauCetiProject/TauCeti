/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Basic facts on locally constant functions

On an empty space there is only one locally constant function (`LocallyConstant.subsingleton`).
For a discrete codomain, locally constant functions are exactly continuous maps:
`LocallyConstant.equivContinuousMap`. More generally a continuous map to a `T₁` space whose range
is finite is locally constant (`IsLocallyConstant.of_continuous_of_finite_range`), since its range
is then a finite, hence discrete, subspace. A function on a subset that near each of its points
agrees with its value there is locally constant (`IsLocallyConstant.of_eventually_subtype`).
Two locally constant functions that agree on a dense set are equal (`IsLocallyConstant.ext_on`).
Along a quotient map `f`, a function `g` is locally constant exactly when `g ∘ f` is
(`Topology.IsQuotientMap.isLocallyConstant_comp_iff`).
Extension by one (or by zero) along an open embedding with closed range preserves local constancy
(`IsLocallyConstant.extend_one`, `IsLocallyConstant.extend_zero`).
A locally constant function, applied to each entry of a finite tuple, is locally constant
(`IsLocallyConstant.comp_left`).
-/

public section

/-- Let `f` be locally constant. For a finite type `ι`, the function `x ↦ f ∘ x` on the families
`ι → X` is locally constant. -/
theorem IsLocallyConstant.comp_left {ι X Y : Type*} [Finite ι] [TopologicalSpace X] {f : X → Y}
    (hf : IsLocallyConstant f) : IsLocallyConstant fun x : ι → X ↦ f ∘ x :=
  -- By definition, the value of this `unflip` at `x` is `f ∘ x`.
  (LocallyConstant.unflip fun i ↦
    ⟨fun x : ι → X ↦ f (x i), hf.comp_continuous (continuous_apply i)⟩).isLocallyConstant

namespace LocallyConstant

/-- On an empty space there is only one locally constant function. -/
instance subsingleton {X Y : Type*} [TopologicalSpace X] [IsEmpty X] :
    Subsingleton (LocallyConstant X Y) :=
  DFunLike.subsingleton_dom

/-- For a discrete codomain, locally constant functions are the same as continuous maps. -/
@[expose, simps apply]
def equivContinuousMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] : LocallyConstant X Y ≃ C(X, Y) where
  toFun := toContinuousMap
  invFun f := ⟨f, (IsLocallyConstant.iff_continuous f).2 f.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Passing to a continuous map and back recovers the locally constant function. -/
@[simp]
theorem equivContinuousMap_symm_toContinuousMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] (f : LocallyConstant X Y) :
    (equivContinuousMap X Y).symm f.toContinuousMap = f :=
  (rfl)

/-- The locally constant function attached to a continuous map to a discrete space has the same
underlying function. -/
@[simp]
theorem coe_equivContinuousMap_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] (f : C(X, Y)) : ⇑((equivContinuousMap X Y).symm f) = f :=
  (rfl)

/-- The locally constant function attached to a continuous map to a discrete space is that map
again as a continuous map. -/
@[simp]
theorem toContinuousMap_equivContinuousMap_symm {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] (f : C(X, Y)) :
    ((equivContinuousMap X Y).symm f).toContinuousMap = f :=
  (rfl)

end LocallyConstant

/-- Local constancy descends along quotient maps: for a quotient map `f`, the function `g` is
locally constant exactly when `g ∘ f` is. -/
theorem Topology.IsQuotientMap.isLocallyConstant_comp_iff {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsQuotientMap f) {g : Y → Z} :
    IsLocallyConstant (g ∘ f) ↔ IsLocallyConstant g := by
  simp only [IsLocallyConstant, Set.preimage_comp, hf.isOpen_preimage]

namespace IsLocallyConstant

/-- If precomposition with an open map makes a function locally constant, then the function
is constant on an open neighbourhood of every point in the image. -/
theorem exists_open_of_comp_of_isOpenMap {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (g : A → B) (d : B → C) (hg : IsOpenMap g) (x : A)
    (hd : IsLocallyConstant (d ∘ g)) :
    ∃ s : Set B, IsOpen s ∧ g x ∈ s ∧ ∀ y ∈ s, d y = d (g x) := by
  refine ⟨g '' {v | (d ∘ g) v = (d ∘ g) x}, hg _ (hd.isOpen_fiber _), ⟨x, rfl, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hv

/-- A function that is constant on the fibers of a locally constant function is locally
constant. -/
theorem of_factorsThrough {X Y Z : Type*} [TopologicalSpace X] {f : X → Y} {g : X → Z}
    (hf : IsLocallyConstant f) (h : g.FactorsThrough f) : IsLocallyConstant g := by
  refine (iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [hf.eventually_eq x] with y hy
  exact h hy

/-- Two locally constant functions that agree on a dense set are equal. -/
theorem ext_on {X Y : Type*} [TopologicalSpace X] {f g : X → Y}
    (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) {s : Set X} (hs : Dense s)
    (h : Set.EqOn f g s) : f = g :=
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  Continuous.ext_on hs hf.continuous hg.continuous h

/-- A continuous map to a `T₁` space with finite range is locally constant. -/
theorem of_continuous_of_finite_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {f : X → Y} (hf : Continuous f) (hfin : (Set.range f).Finite) :
    IsLocallyConstant f := by
  refine iff_isOpen_fiber.2 fun y ↦ ?_
  -- The fibre over `y` is the complement of the preimage of the finite, hence closed, set
  -- `range f \ {y}`.
  have hfib : f ⁻¹' {y} = (f ⁻¹' (Set.range f \ {y}))ᶜ := by
    ext x
    simp
  rw [hfib]
  exact (hfin.sdiff.isClosed.preimage hf).isOpen_compl

open scoped Topology in
/-- A function on a subset `s` is locally constant when, near each point `x` of `s` in the ambient
space, it takes the value it has at `x` at every point of `s`. -/
theorem of_eventually_subtype {X Y : Type*} [TopologicalSpace X] {s : Set X} {g : s → Y}
    (h : ∀ x : s, ∀ᶠ y in 𝓝 (x : X), ∀ hy : y ∈ s, g ⟨y, hy⟩ = g x) : IsLocallyConstant g :=
  (iff_eventually_eq g).2 fun x ↦ by
    rw [nhds_subtype]
    exact ((h x).comap Subtype.val).mono fun y hy ↦ hy y.property

/-- Extension by one along an open embedding with closed range preserves local constancy. -/
@[to_additive /-- Extension by zero along an open embedding with closed range preserves local
constancy. -/]
theorem extend_one {X Y C : Type*} [TopologicalSpace X] [TopologicalSpace Y] [One C]
    {e : X → Y} {g : X → C} (hg : IsLocallyConstant g) (he : Topology.IsOpenEmbedding e)
    (hc : IsClosed (Set.range e)) : IsLocallyConstant (Function.extend e g 1) := by
  refine (iff_eventually_eq _).mpr fun x ↦ ?_
  by_cases hx : x ∈ Set.range e
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨U, hU, hyU, hconst⟩ := (iff_exists_open g).mp hg y
    filter_upwards [(he.isOpenMap U hU).mem_nhds (Set.mem_image_of_mem e hyU)]
    rintro _ ⟨z, hz, rfl⟩
    rw [he.injective.extend_apply, he.injective.extend_apply, hconst z hz]
  · filter_upwards [hc.isOpen_compl.mem_nhds hx] with z hz
    simp only [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hx, Pi.one_apply]

end IsLocallyConstant
