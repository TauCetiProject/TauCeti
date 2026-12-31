/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
public import TauCeti.RingTheory.SimpleModule.Isotypic
import TauCeti.RepresentationTheory.Admissible.Quotient
import TauCeti.Algebra.Module.Generator
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule

/-!
# Isotypic components of a representation

For representations `ρ` on `V` and `σ` on `W` of a monoid `G`, the `σ`-isotypic component `V(σ)`
of `ρ` is the sum of the images of the `G`-equivariant maps from `σ` to `ρ`. It is stable under
`G`. Over a commutative ring `k`, if the `k[G]`-module `σ.asModule` is simple, this sum is
Mathlib's `isotypicComponent` of `σ.asModule` in `ρ.asModule`.

Over a field, for irreducible `σ`, evaluating `Hom_G(σ, ρ)` at a nonzero vector of `W` embeds
it into `V(σ)`. This bounds the multiplicity of `σ` in `ρ` by the dimension of `V(σ)`, so a
representation with finite-dimensional isotypic components has finite multiplicities. For a
`(𝔤, K)`-module `M` (`TauCeti/RepresentationTheory/GKModule/Basic.lean`), the isotypic components
of `M.ρ` are `K`-stable but not `𝔤`-stable in general, since `𝔤` moves `K`-types.

## Main definitions

* `Representation.isotypicComponent ρ σ`: the `σ`-isotypic component of `ρ`.
* `Representation.isotypicComponentSubrep ρ σ`: the isotypic component as a subrepresentation.
* `Representation.evalIntertwiningMap ρ σ w`: evaluation of `Hom_G(σ, ρ)` at `w`, with values in
  the isotypic component.
* `Representation.isotypicProjection ρ σ`: the projection of a semisimple representation onto its
  `σ`-isotypic component, for irreducible `σ`.

## Main statements

* `Representation.isotypicComponent_congr`: equivalent representations have the same isotypic
  component.
* `Representation.asModuleEquiv_mem_isotypicComponent`: over a commutative ring, the sum of
  copies of `σ.asModule` lies in the sum of the images of all intertwiners from `σ`.
* `Representation.mem_isotypicComponent_iff`: the two sums agree when `σ.asModule` is simple.
* `Representation.exists_ne_zero_of_isotypicComponent_eq_top`: a nontrivial representation that is
  its own `σ`-isotypic component receives a nonzero `G`-equivariant map from `σ`.
* `Representation.asAlgebraHom_apply_of_mem_isotypicComponent`: an element of `k[G]` acting on `σ`
  by a scalar acts by the same scalar on the `σ`-isotypic component.
* `Representation.asAlgebraHom_apply_sum_eq`: an element of `k[G]` acting as the identity on `σ i`
  and as zero on the other `σ j` projects a finite sum of vectors of the `σ j`-isotypic components
  onto its `i`-th summand.
* `Representation.isotypicComponent_eq_top_iff`: for irreducible `σ`, the isotypic component is
  everything exactly when `ρ` is semisimple and isotypic of type `σ`.
* `Representation.isotypicComponent_eq_top_of_injective`: a representation embedding into one that
  is its own `σ`-isotypic component is its own `σ`-isotypic component.
* `Representation.exists_intertwiningMap_apply_ne_zero_of_isotypicComponent_eq_top`: for
  irreducible `σ`, the equivariant maps to `σ` separate the vectors of such a representation.
* `Representation.apply_mem_isotypicComponent_comp_of_mem`: the isotypic components of the
  restriction of a representation to a factor of the group are stable under the group.
* `Representation.isotypicComponent_comp_eq_top`: the restriction of an irreducible representation
  to a factor of the group is its own `σ`-isotypic component for every `σ` that maps nontrivially
  to it.
* `Representation.isotypicProjection_apply`: the isotypic projection is the projection of the
  `k[G]`-module `ρ.asModule` along its other isotypic components.
* `Representation.isotypicProjection_apply_eq_zero_of_mem`: the isotypic projection kills the
  isotypic components of the other irreducible representations.
* `Representation.apply_isotypicProjection_apply`: the isotypic projections commute with every
  intertwining map.
* `Representation.exists_forall_asAlgebraHom_apply_eq_isotypicProjection`: on finitely many vectors
  the isotypic projection agrees with an element of `k[G]`.
* `Representation.evalIntertwiningMap_injective`: for irreducible `σ` and `w ≠ 0`, evaluation at
  `w` embeds `Hom_G(σ, ρ)` into the isotypic component `V(σ)`.
* `Representation.multiplicity_le_rank_isotypicComponent`: for irreducible `σ`, the multiplicity
  of `σ` is at most the dimension of the isotypic component.
* `Representation.hasFiniteMultiplicities_of_finiteDimensional_isotypicComponent`: a
  representation whose isotypic components are finite-dimensional has finite multiplicities.
* `Representation.HasFiniteMultiplicities.finiteDimensional_isotypicComponent`: conversely, in a
  representation with finite multiplicities the isotypic component of every finite-dimensional `σ`
  is finite-dimensional.
* `Representation.iSupIndep_isotypicComponent`: the isotypic components of pairwise inequivalent
  irreducible representations are independent.
* `Representation.exists_asAlgebraHom_eq_ite`: for finitely many pairwise inequivalent
  finite-dimensional irreducible representations, some element of `k[G]` acts as the identity on
  one of them and as zero on the others.
  `Representation.exists_asAlgebraHom_eq_one_and_eq_zero` is the same for any family of pairwise
  inequivalent irreducible representations when `k[G]` is semisimple, and
  `Representation.eq_of_nonempty_equiv_of_asAlgebraHom_eq_one_and_eq_zero` is the converse.
* `Representation.iSup_isotypicComponent_eq_top`: a semisimple representation is the sum of the
  isotypic components of a family containing every irreducible subrepresentation up to
  equivalence.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §3.3.
-/

public section

namespace Representation

variable {k G V W : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)

/-- The **`σ`-isotypic component** `V(σ)` of a representation `ρ`: the sum of the images of the
`G`-equivariant linear maps from `σ` to `ρ`. Over a commutative ring, when `σ.asModule` is
simple, it is the sum of the subrepresentations isomorphic to `σ`
(`Representation.mem_isotypicComponent_iff`). It is stable under `G`
(`Representation.isotypicComponentSubrep`). -/
def isotypicComponent : Submodule k V :=
  ⨆ f : IntertwiningMap σ ρ, LinearMap.range f.toLinearMap

/-- The isotypic component is the supremum of the ranges of the `G`-equivariant maps from `σ`. -/
theorem isotypicComponent_def :
    ρ.isotypicComponent σ = ⨆ f : IntertwiningMap σ ρ, LinearMap.range f.toLinearMap :=
  (rfl)

/-- The isotypic component is the least submodule containing the ranges of all `G`-equivariant
maps from `σ`. -/
theorem isotypicComponent_le_iff {P : Submodule k V} :
    ρ.isotypicComponent σ ≤ P ↔ ∀ f : IntertwiningMap σ ρ, LinearMap.range f.toLinearMap ≤ P := by
  rw [isotypicComponent_def, iSup_le_iff]

variable {ρ σ}

theorem range_le_isotypicComponent (f : IntertwiningMap σ ρ) :
    LinearMap.range f.toLinearMap ≤ ρ.isotypicComponent σ :=
  (ρ.isotypicComponent_le_iff σ).1 le_rfl f

theorem apply_mem_isotypicComponent (f : IntertwiningMap σ ρ) (w : W) :
    f w ∈ ρ.isotypicComponent σ :=
  range_le_isotypicComponent f ⟨w, rfl⟩

/-- An intertwining map sends isotypic components into isotypic components. -/
theorem IntertwiningMap.map_mem_isotypicComponent {V' : Type*} [AddCommMonoid V'] [Module k V']
    {ρ' : Representation k G V'} (f : IntertwiningMap ρ ρ') (σ : Representation k G W) {v : V}
    (hv : v ∈ ρ.isotypicComponent σ) : f v ∈ ρ'.isotypicComponent σ := by
  refine (ρ.isotypicComponent_le_iff σ
    (P := (ρ'.isotypicComponent σ).comap f.toLinearMap)).2 ?_ hv
  rintro φ _ ⟨w, rfl⟩
  exact apply_mem_isotypicComponent (f.comp φ) w

variable (ρ) in
/-- Equivalent representations have the same isotypic component. -/
theorem isotypicComponent_congr {W' : Type*} [AddCommMonoid W'] [Module k W']
    {τ : Representation k G W'} (e : σ.Equiv τ) :
    ρ.isotypicComponent σ = ρ.isotypicComponent τ := by
  refine le_antisymm ((ρ.isotypicComponent_le_iff σ).2 ?_) ((ρ.isotypicComponent_le_iff τ).2 ?_)
  · rintro f _ ⟨w, rfl⟩
    simpa using apply_mem_isotypicComponent (f.comp e.symm.toIntertwiningMap) (e w)
  · rintro f _ ⟨w, rfl⟩
    simpa using apply_mem_isotypicComponent (f.comp e.toIntertwiningMap) (e.symm w)

/-- A nontrivial representation that is its own `σ`-isotypic component receives a nonzero
`G`-equivariant map from `σ`. -/
theorem exists_ne_zero_of_isotypicComponent_eq_top [Nontrivial V]
    (h : ρ.isotypicComponent σ = ⊤) : ∃ f : IntertwiningMap σ ρ, f ≠ 0 := by
  by_contra! H
  have hbot : ρ.isotypicComponent σ ≤ ⊥ := (ρ.isotypicComponent_le_iff σ).2 fun f ↦ by simp [H f]
  exact top_ne_bot (le_bot_iff.1 (h ▸ hbot))

/-- The isotypic component is stable under `G`. -/
theorem apply_mem_isotypicComponent_of_mem (g : G) {v : V} (hv : v ∈ ρ.isotypicComponent σ) :
    ρ g v ∈ ρ.isotypicComponent σ := by
  refine Submodule.iSup_induction _ (motive := fun v ↦ ρ g v ∈ ρ.isotypicComponent σ) hv ?_ ?_ ?_
  · rintro f _ ⟨w, rfl⟩
    rw [IntertwiningMap.toLinearMap_apply, ← f.isIntertwining]
    exact apply_mem_isotypicComponent f _
  · simp
  · intro v v' hv hv'
    simpa using add_mem hv hv'

open scoped MonoidAlgebra in
/-- **An element of the monoid algebra acting on `σ` by a scalar acts by the same scalar on the
`σ`-isotypic component** of every representation `ρ`. -/
theorem asAlgebraHom_apply_of_mem_isotypicComponent {a : k[G]} {c : k}
    (ha : σ.asAlgebraHom a = c • 1) {v : V} (hv : v ∈ ρ.isotypicComponent σ) :
    ρ.asAlgebraHom a v = c • v := by
  rw [isotypicComponent_def] at hv
  refine Submodule.iSup_induction _ (motive := fun v ↦ ρ.asAlgebraHom a v = c • v) hv ?_ ?_ ?_
  · rintro f _ ⟨w, rfl⟩
    rw [IntertwiningMap.toLinearMap_apply, ← IntertwiningMap.apply_asAlgebraHom, ha]
    simp
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy, smul_add]

open scoped MonoidAlgebra in
/-- If an element of `k[G]` acts as the identity on `σ i` and as zero on the other `σ j`, `j ∈ s`,
it acts on `∑ j ∈ s, x j`, with `x j` in the `σ j`-isotypic component, as the projection onto the
`i`-th summand. -/
theorem asAlgebraHom_apply_sum_eq {ι : Type*} {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
    [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)} {s : Finset ι} {i : ι} (hi : i ∈ s)
    {e : k[G]} (he : (σ i).asAlgebraHom e = 1)
    (he' : ∀ j ∈ s, j ≠ i → (σ j).asAlgebraHom e = 0) (x : ∀ j, ρ.isotypicComponent (σ j)) :
    ρ.asAlgebraHom e (∑ j ∈ s, (x j : V)) = x i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 1) (by rw [he, one_smul]) (x i).property,
      one_smul]
  · intro j hj hji
    rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 0) (by rw [he' j hj hji, zero_smul])
      (x j).property, zero_smul]

open scoped MonoidAlgebra in
/-- Nonzero representations separated by elements of `k[G]` are pairwise inequivalent. This is the
converse of `Representation.exists_asAlgebraHom_eq_one_and_eq_zero`. -/
theorem eq_of_nonempty_equiv_of_asAlgebraHom_eq_one_and_eq_zero {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)] [∀ i, Nontrivial (W i)]
    {σ : ∀ i, Representation k G (W i)}
    (hσ : ∀ i, ∃ e : k[G], (σ i).asAlgebraHom e = 1 ∧ ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0)
    (i j : ι) (h : Nonempty ((σ i).Equiv (σ j))) : i = j := by
  by_contra hij
  obtain ⟨f⟩ := h
  obtain ⟨e, he, he'⟩ := hσ i
  obtain ⟨w, hw⟩ := exists_ne (0 : W i)
  have h := IntertwiningMap.apply_asAlgebraHom f.toIntertwiningMap e w
  rw [he, he' j (Ne.symm hij), one_apply_eq_self, LinearMap.zero_apply] at h
  exact hw (f.injective (h.trans (map_zero f).symm))

/-- **The isotypic components of the restriction to a factor are stable.** Let `τ` be a
representation of a monoid `G'` and `φ : G →* G'`. If `x : G'` is the product of an element
commuting with the image of `φ` and of an element of this image, then `τ x` preserves the isotypic
components of the restriction of `τ` along `φ`. If `G` is a factor of `G'`, this holds for every
`x`. -/
theorem apply_mem_isotypicComponent_comp_of_mem {G' : Type*} [Monoid G']
    {τ : Representation k G' V} {φ : G →* G'}
    {x : G'} (hx : ∃ y g, x = y * φ g ∧ ∀ h, Commute y (φ h)) {v : V}
    (hv : v ∈ isotypicComponent (τ.comp φ) σ) : τ x v ∈ isotypicComponent (τ.comp φ) σ := by
  obtain ⟨y, g, rfl, hy⟩ := hx
  -- `τ y` commutes with the action of `G`, so it is an intertwining map.
  let e : IntertwiningMap (τ.comp φ) (τ.comp φ) := ⟨τ y, fun h ↦ ((hy h).map τ).eq⟩
  rw [map_mul, mul_apply_eq_comp]
  exact e.map_mem_isotypicComponent σ
    (apply_mem_isotypicComponent_of_mem (ρ := τ.comp φ) g hv)

variable (ρ σ)

/-- The isotypic component as a subrepresentation. -/
def isotypicComponentSubrep : Subrepresentation ρ where
  toSubmodule := ρ.isotypicComponent σ
  apply_mem_toSubmodule g _ hv := apply_mem_isotypicComponent_of_mem g hv

@[simp]
theorem mem_isotypicComponentSubrep {v : V} :
    v ∈ ρ.isotypicComponentSubrep σ ↔ v ∈ ρ.isotypicComponent σ :=
  Iff.rfl

/-- The `σ`-isotypic component of `ρ`, as a representation, is its own `σ`-isotypic component. -/
@[simp]
theorem isotypicComponent_toRepresentation_isotypicComponentSubrep_eq_top :
    (ρ.isotypicComponentSubrep σ).toRepresentation.isotypicComponent σ = ⊤ := by
  let S := ρ.isotypicComponentSubrep σ
  have h : ρ.isotypicComponent σ ≤
      (S.toRepresentation.isotypicComponent σ).map S.toSubmodule.subtype :=
    (ρ.isotypicComponent_le_iff σ).2 fun f ↦ by
      rintro _ ⟨w, rfl⟩
      exact ⟨_, apply_mem_isotypicComponent (f.codRestrict S (apply_mem_isotypicComponent f)) w,
        f.codRestrict_apply_coe S _ w⟩
  refine Submodule.eq_top_iff'.2 fun v ↦ ?_
  obtain ⟨w, hw, hwv⟩ := h v.property
  rwa [← Subtype.ext hwv]

/-- Evaluation of `G`-equivariant maps `σ → ρ` at a vector `w`, which lands in the isotypic
component `V(σ)`. -/
def evalIntertwiningMap (w : W) : IntertwiningMap σ ρ →ₗ[k] ρ.isotypicComponent σ where
  toFun f := ⟨f w, apply_mem_isotypicComponent f w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalIntertwiningMap_apply_coe (w : W) (f : IntertwiningMap σ ρ) :
    (ρ.evalIntertwiningMap σ w f : V) = f w :=
  (rfl)

end CommSemiring

section CommRing

open scoped MonoidAlgebra

variable [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- The sum of the `k[G]`-submodules isomorphic to `σ.asModule` lies in the `σ`-isotypic
component of `ρ`: each copy is the image of an intertwiner. This direction does not require
`σ.asModule` to be simple. -/
theorem asModuleEquiv_mem_isotypicComponent {x : ρ.asModule}
    (hx : x ∈ _root_.isotypicComponent k[G] ρ.asModule σ.asModule) :
    ρ.asModuleEquiv x ∈ ρ.isotypicComponent σ := by
  rw [_root_.isotypicComponent, sSup_eq_iSup'] at hx
  refine Submodule.iSup_induction _
    (motive := fun y ↦ ρ.asModuleEquiv y ∈ ρ.isotypicComponent σ) hx ?_ ?_ ?_
  · rintro ⟨m, ⟨e⟩⟩ y hy
    let f := (IntertwiningMap.equivLinearMapAsModule σ ρ).symm (m.subtype ∘ₗ e.symm.toLinearMap)
    simpa only [f, IntertwiningMap.equivLinearMapAsModule_symm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Submodule.subtype_apply] using
      apply_mem_isotypicComponent f (σ.asModuleEquiv (e ⟨y, hy⟩))
  · rw [map_zero]
    exact zero_mem _
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

/-- When the `k[G]`-module `σ.asModule` is simple, every nonzero intertwiner from `σ` has
image isomorphic to `σ`. Thus the isotypic component agrees with Mathlib's `isotypicComponent`
under `Representation.asModuleEquiv`. -/
theorem mem_isotypicComponent_iff [IsSimpleModule k[G] σ.asModule] {v : V} :
    v ∈ ρ.isotypicComponent σ ↔
      ρ.asModuleEquiv.symm v ∈ _root_.isotypicComponent k[G] ρ.asModule σ.asModule := by
  constructor
  · intro hv
    refine Submodule.iSup_induction _
      (motive := fun v ↦ ρ.asModuleEquiv.symm v ∈ _root_.isotypicComponent k[G] _ _) hv ?_ ?_ ?_
    · rintro f _ ⟨w, rfl⟩
      exact (IntertwiningMap.equivLinearMapAsModule σ ρ f).apply_mem_isotypicComponent
        (σ.asModuleEquiv.symm w)
    · rw [map_zero]
      exact zero_mem _
    · intro v v' hv hv'
      rw [map_add]
      exact add_mem hv hv'
  · intro hv
    simpa only [LinearEquiv.apply_symm_apply] using asModuleEquiv_mem_isotypicComponent hv

end CommRing

section Field

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

open scoped MonoidAlgebra in
/-- **A representation is its own `σ`-isotypic component exactly when it is semisimple and isotypic
of type `σ`**, for irreducible `σ`: every simple `k[G]`-submodule of `ρ.asModule` is then isomorphic
to `σ.asModule`. -/
theorem isotypicComponent_eq_top_iff [σ.IsIrreducible] :
    ρ.isotypicComponent σ = ⊤ ↔
      ρ.IsSemisimpleRepresentation ∧ IsIsotypicOfType k[G] ρ.asModule σ.asModule := by
  have htop : ρ.isotypicComponent σ = ⊤ ↔
      _root_.isotypicComponent k[G] ρ.asModule σ.asModule = ⊤ := by
    simp only [Submodule.eq_top_iff', mem_isotypicComponent_iff]
    exact ρ.asModuleEquiv.symm.surjective.forall.symm
  rw [htop, isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  refine ⟨fun h ↦ ⟨?_, .of_isotypicComponent_eq_top h⟩, fun ⟨_, h⟩ ↦
    _root_.isotypicComponent_eq_top_iff.2 h⟩
  have : IsSemisimpleModule k[G] (⊤ : Submodule k[G] ρ.asModule) := h ▸ inferInstance
  exact .congr Submodule.topEquiv.symm

/-- **Being isotypic of type `σ` passes to subrepresentations**: if `ρ` is its own `σ`-isotypic
component, for irreducible `σ`, so is every representation that embeds into `ρ`. -/
theorem isotypicComponent_eq_top_of_injective [σ.IsIrreducible] {V' : Type*} [AddCommGroup V']
    [Module k V'] {τ : Representation k G V'} (f : IntertwiningMap τ ρ)
    (hf : Function.Injective f) (h : ρ.isotypicComponent σ = ⊤) :
    τ.isotypicComponent σ = ⊤ := by
  obtain ⟨_, h⟩ := isotypicComponent_eq_top_iff.1 h
  exact isotypicComponent_eq_top_iff.2 ⟨f.isSemisimpleRepresentation_of_injective hf,
    h.of_injective (IntertwiningMap.equivLinearMapAsModule τ ρ f) hf⟩

/-- For an injective intertwining map `f` from `ρ` to `ρ'` and an irreducible subrepresentation `U`
of `ρ`, there is an irreducible subrepresentation `U'` of `ρ'` such that `f` carries the
`U`-isotypic component of `ρ` into the `U'`-isotypic component of `ρ'`. -/
theorem IntertwiningMap.exists_isIrreducible_forall_apply_mem_isotypicComponent {V' : Type*}
    [AddCommGroup V'] [Module k V'] {ρ' : Representation k G V'} (f : IntertwiningMap ρ ρ')
    (hf : Function.Injective f) {U : Subrepresentation ρ} (hU : U.toRepresentation.IsIrreducible) :
    ∃ U' : Subrepresentation ρ', U'.toRepresentation.IsIrreducible ∧
      ∀ v ∈ ρ.isotypicComponent U.toRepresentation,
        f v ∈ ρ'.isotypicComponent U'.toRepresentation := by
  let e := (f.comp U.subtype).equivOfRange (P := (f.comp U.subtype).range)
    (hf.comp U.subtype_injective) rfl
  exact ⟨_, e.isIrreducible hU, fun v hv ↦
    (ρ'.isotypicComponent_congr e).le (f.map_mem_isotypicComponent _ hv)⟩

open scoped MonoidAlgebra in
/-- If `ρ` is its own `σ`-isotypic component, for irreducible `σ`, then the equivariant maps from
`ρ` to `σ` separate the vectors of `ρ`. -/
theorem exists_intertwiningMap_apply_ne_zero_of_isotypicComponent_eq_top [σ.IsIrreducible]
    (h : ρ.isotypicComponent σ = ⊤) {v : V} (hv : v ≠ 0) :
    ∃ f : IntertwiningMap ρ σ, f v ≠ 0 := by
  obtain ⟨_, h⟩ := isotypicComponent_eq_top_iff.1 h
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).1 ‹_›
  obtain ⟨ι, ⟨e⟩⟩ := h.linearEquiv_finsupp
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1
    (e.map_ne_zero_iff.2 (ρ.asModuleEquiv.symm.map_ne_zero_iff.2 hv))
  let p : (ι →₀ σ.asModule) →ₗ[k[G]] σ.asModule :=
    FunLike.evalLinearMap k[G] (ι →₀ σ.asModule) i
  refine ⟨(IntertwiningMap.equivLinearMapAsModule ρ σ).symm (p ∘ₗ e.toLinearMap), ?_⟩
  rwa [IntertwiningMap.equivLinearMapAsModule_symm_apply, σ.asModuleEquiv.map_ne_zero_iff,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply]

/-- **The restriction of an irreducible representation to a factor is the sum of the images of any
`σ` that maps nontrivially to it.** Let `τ` be an irreducible representation of a monoid `G'` which
is the product of the centralizer of the image of `φ : G →* G'` and this image. If `σ` maps
nontrivially to the restriction of `τ` along `φ`, then this restriction is its own `σ`-isotypic
component. For irreducible `σ` this means that the restriction is semisimple and isotypic of type
`σ` (`Representation.isotypicComponent_eq_top_iff`). -/
theorem isotypicComponent_comp_eq_top {G' : Type*} [Monoid G'] {τ : Representation k G' V}
    [τ.IsIrreducible] {φ : G →* G'}
    (hφ : ∀ x, ∃ y g, x = y * φ g ∧ ∀ h, Commute y (φ h))
    {f : IntertwiningMap σ (τ.comp φ)} (hf : f ≠ 0) :
    isotypicComponent (τ.comp φ) σ = ⊤ := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hf
  refine eq_top_iff.2 ?_
  rw [← IsIrreducible.iSup_map_eq_top (ρ := τ)
    ((Submodule.ne_bot_iff _).2 ⟨f w, apply_mem_isotypicComponent f w, hw⟩), iSup_le_iff]
  rintro x _ ⟨v, hv, rfl⟩
  exact apply_mem_isotypicComponent_comp_of_mem (hφ x) hv

/-- For irreducible `σ`, evaluation at a nonzero vector is injective on `Hom_G(σ, ρ)`: a nonzero
equivariant map from an irreducible representation is injective. -/
theorem evalIntertwiningMap_injective [σ.IsIrreducible] {w : W} (hw : w ≠ 0) :
    Function.Injective (ρ.evalIntertwiningMap σ w) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  rcases IsIrreducible.injective_or_eq_zero f with hinj | h0
  · exact absurd (hinj (by simpa using congrArg Subtype.val hf)) hw
  · exact h0

/-- For irreducible `σ`, a finite-dimensional isotypic component `V(σ)` makes `Hom_G(σ, ρ)`
finite-dimensional. -/
theorem finiteDimensional_intertwiningMap_of_finiteDimensional_isotypicComponent
    [σ.IsIrreducible] [FiniteDimensional k (ρ.isotypicComponent σ)] :
    FiniteDimensional k (IntertwiningMap σ ρ) := by
  have := Representation.IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact Module.Finite.of_injective _ (evalIntertwiningMap_injective (ρ := ρ) hw)

/-- For irreducible `σ`, the multiplicity of `σ` in `ρ` is at most the dimension of the isotypic
component. -/
theorem multiplicity_le_rank_isotypicComponent [σ.IsIrreducible] :
    ρ.multiplicity σ ≤ (Module.rank k (ρ.isotypicComponent σ)).toENat := by
  have := Representation.IsIrreducible.nontrivial (ρ := σ) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have h := OrderHomClass.mono Cardinal.toENat
    (LinearMap.lift_rank_le_of_injective _ (evalIntertwiningMap_injective (ρ := ρ) (σ := σ) hw))
  rwa [Cardinal.toENat_lift, Cardinal.toENat_lift, ← multiplicity_def] at h

/-- A representation whose isotypic components are finite-dimensional has finite
multiplicities. -/
theorem hasFiniteMultiplicities_of_finiteDimensional_isotypicComponent
    (h : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      FiniteDimensional k (ρ.isotypicComponent U.toRepresentation)) :
    ρ.HasFiniteMultiplicities :=
  ρ.hasFiniteMultiplicities_iff.2 fun U hU ↦
    have := h U hU
    finiteDimensional_intertwiningMap_of_finiteDimensional_isotypicComponent
      (σ := U.toRepresentation)

/-- **Isotypic components are finite-dimensional.** If `ρ` has finite multiplicities, then the sum
of the images of the intertwining maps from a finite-dimensional `σ`, irreducible or not, is
finite-dimensional. -/
theorem HasFiniteMultiplicities.finiteDimensional_isotypicComponent
    (hρ : ρ.HasFiniteMultiplicities) [FiniteDimensional k W] (σ : Representation k G W) :
    FiniteDimensional k (ρ.isotypicComponent σ) := by
  have := hρ.finiteDimensional_of_finiteDimensional σ
  have : FiniteDimensional k (Submodule.map₂ (IntertwiningMap.toLinearMapl σ ρ) ⊤ ⊤) :=
    Module.Finite.iff_fg.2 (Module.Finite.fg_top.map₂ _ Module.Finite.fg_top)
  refine Submodule.finiteDimensional_of_le (S₂ := .map₂ (IntertwiningMap.toLinearMapl σ ρ) ⊤ ⊤)
    ((ρ.isotypicComponent_le_iff σ).2 ?_)
  rintro f _ ⟨w, rfl⟩
  exact Submodule.apply_mem_map₂ (IntertwiningMap.toLinearMapl σ ρ) (Submodule.mem_top (x := f))
    Submodule.mem_top

section Family

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {σ : ∀ i, Representation k G (W i)}

open scoped MonoidAlgebra in
/-- **The isotypic components of pairwise inequivalent irreducible representations are
independent.** This is `TauCeti.iSupIndep_isotypicComponent` for the modules over the group
algebra. -/
theorem iSupIndep_isotypicComponent [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) :
    iSupIndep fun i ↦ ρ.isotypicComponent (σ i) := by
  have h := TauCeti.iSupIndep_isotypicComponent k[G] ρ.asModule (fun i ↦ (σ i).asModule)
    fun i j hij ↦ hσ i j (TauCeti.Representation.nonempty_equiv_iff.2 hij)
  have hres : iSupIndep fun i ↦
      (_root_.isotypicComponent k[G] ρ.asModule (σ i).asModule).restrictScalars k := fun i ↦ by
    simpa only [← Submodule.restrictScalars_iSup, Submodule.disjoint_restrictScalars_iff]
      using h i
  convert hres.map_orderIso (Submodule.orderIsoMapComap ρ.asModuleEquiv) with i
  ext v
  simp only [Function.comp_apply, Submodule.orderIsoMapComap_apply, mem_isotypicComponent_iff,
    Submodule.mem_map_equiv]
  exact (Submodule.restrictScalars_mem k _ _).symm

open scoped MonoidAlgebra in
/-- **Separating pairwise inequivalent irreducible representations.** For finitely many pairwise
inequivalent finite-dimensional irreducible representations `σ j`, some element of `k[G]` acts as
the identity on `σ i` and as zero on every other `σ j`
(`IsSemisimpleModule.exists_forall_smul_eq_ite_of_pairwise` for the `k[G]`-modules `σ j`). By
`Representation.asAlgebraHom_apply_of_mem_isotypicComponent`, it then acts on any representation `ρ`
as the identity on the `σ i`-isotypic component and as zero on the other `σ j`-isotypic components,
so as the projection onto the `σ i`-isotypic component when `ρ` is the sum of these components. -/
theorem exists_asAlgebraHom_eq_ite [Finite ι] [DecidableEq ι] [∀ i, (σ i).IsIrreducible]
    [∀ i, FiniteDimensional k (W i)] (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) (i : ι) :
    ∃ e : k[G], ∀ j, (σ j).asAlgebraHom e = if i = j then 1 else 0 := by
  have (j : ι) : IsSimpleModule k[G] (σ j).asModule :=
    (irreducible_iff_isSimpleModule_asModule (σ j)).1 inferInstance
  have : Module.Finite (Module.End k[G] (∀ j, (σ j).asModule)) (∀ j, (σ j).asModule) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨e, he⟩ := IsSemisimpleModule.exists_forall_smul_eq_ite_of_pairwise
    (T := fun j ↦ (σ j).asModule) (fun i j hij ↦
      ⟨fun f ↦ hij (hσ i j (TauCeti.Representation.nonempty_equiv_iff.2 ⟨f⟩))⟩) i
  refine ⟨e, fun j ↦ ?_⟩
  split_ifs with hij
  · exact (asAlgebraHom_eq_one_iff_forall_smul_eq_self _).2 fun m ↦ by rw [he, ite_eq_left hij]
  · exact (mem_annihilator_asModule_iff _).1 <| Module.mem_annihilator.2 fun m ↦ by
      rw [he, ite_eq_right hij]

open scoped MonoidAlgebra in
/-- **Separating irreducible representations of a semisimple group algebra.** When `k[G]` is
semisimple, for pairwise inequivalent irreducible representations `σ j`, finitely many or not and of
any dimension, some element of `k[G]` acts as the identity on `σ i` and as zero on every other
`σ j`. -/
theorem exists_asAlgebraHom_eq_one_and_eq_zero [IsSemisimpleRing k[G]] [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) (i : ι) :
    ∃ e : k[G], (σ i).asAlgebraHom e = 1 ∧ ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0 := by
  classical
  obtain ⟨e, he⟩ :=
    IsSemisimpleModule.exists_forall_smul_eq_ite (R := k[G]) (M := k[G]) (σ i).asModule
  have key (j : ι) (y : (σ j).asModule) :
      e • y = if Nonempty ((σ i).asModule ≃ₗ[k[G]] (σ j).asModule) then y else 0 := by
    have : IsSimpleModule k[G] (σ j).asModule :=
      (irreducible_iff_isSimpleModule_asModule (σ j)).1 inferInstance
    obtain ⟨I, ⟨f⟩⟩ :=
      IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule k[G] (σ j).asModule
    exact IsSemisimpleModule.smul_eq_ite_of_injective he (I.subtype ∘ₗ f.toLinearMap)
      (I.subtype_injective.comp f.injective) y
  refine ⟨e, (asAlgebraHom_eq_one_iff_forall_smul_eq_self _).2 fun m ↦ ?_, fun j hji ↦
    (mem_annihilator_asModule_iff _).1 <| Module.mem_annihilator.2 fun m ↦ ?_⟩
  · rw [key, ite_eq_left ⟨LinearEquiv.refl _ _⟩]
  · rw [key, ite_eq_right fun h ↦
      hji (hσ i j (TauCeti.Representation.nonempty_equiv_iff.2 h)).symm]

/-- **A semisimple representation is the sum of the isotypic components** of a family of
representations to one of which each irreducible subrepresentation is equivalent. -/
theorem iSup_isotypicComponent_eq_top [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    ⨆ i, ρ.isotypicComponent (σ i) = ⊤ := by
  rw [eq_top_iff, ← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›]
  refine iSup_le fun U ↦ ?_
  obtain ⟨i, ⟨e⟩⟩ := hσ U (isIrreducible_toRepresentation_of_isAtom U.property)
  refine le_iSup_of_le i fun v hv ↦ ?_
  have hf := apply_mem_isotypicComponent ((U.val.subtype).comp e.symm.toIntertwiningMap)
    (e ⟨v, hv⟩)
  simpa using hf

end Family

section Projection

open scoped MonoidAlgebra

variable (ρ σ) [ρ.IsSemisimpleRepresentation] [σ.IsIrreducible]

/-- **The projection of a semisimple representation onto its `σ`-isotypic component**, for
irreducible `σ`: the `G`-equivariant projection along the sum of the other isotypic components. No
finiteness is assumed of `ρ` or `σ`. -/
noncomputable def isotypicProjection : IntertwiningMap ρ ρ :=
  (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm <|
    (_root_.isotypicComponent k[G] ρ.asModule σ.asModule).projection _
      (IsSemisimpleModule.isCompl_isotypicComponent_sSup_sdiff σ.asModule)

/-- The isotypic projection is Mathlib's `Submodule.projection` of the `k[G]`-module `ρ.asModule`
onto its isotypic component of type `σ.asModule`, along the sum of its other isotypic components. -/
theorem isotypicProjection_apply (v : V) :
    ρ.isotypicProjection σ v = ρ.asModuleEquiv
      ((_root_.isotypicComponent k[G] ρ.asModule σ.asModule).projection _
        (IsSemisimpleModule.isCompl_isotypicComponent_sSup_sdiff σ.asModule)
          (ρ.asModuleEquiv.symm v)) :=
  IntertwiningMap.equivLinearMapAsModule_symm_apply _ v

/-- The isotypic projection takes values in the isotypic component. -/
@[simp]
theorem isotypicProjection_apply_mem (v : V) :
    ρ.isotypicProjection σ v ∈ ρ.isotypicComponent σ := by
  rw [isotypicProjection_apply]
  exact asModuleEquiv_mem_isotypicComponent (Submodule.projection_apply_mem _ _)

/-- The isotypic projection fixes exactly the vectors of the isotypic component. -/
@[simp]
theorem isotypicProjection_apply_eq_self_iff {v : V} :
    ρ.isotypicProjection σ v = v ↔ v ∈ ρ.isotypicComponent σ := by
  refine ⟨fun h ↦ h ▸ ρ.isotypicProjection_apply_mem σ v, fun hv ↦ ?_⟩
  rw [isotypicProjection_apply, Submodule.projection_apply_of_mem_left _
    (mem_isotypicComponent_iff.1 hv), LinearEquiv.apply_symm_apply]

/-- The isotypic projection is idempotent. -/
@[simp]
theorem isotypicProjection_apply_isotypicProjection_apply (v : V) :
    ρ.isotypicProjection σ (ρ.isotypicProjection σ v) = ρ.isotypicProjection σ v :=
  (ρ.isotypicProjection_apply_eq_self_iff σ).2 (ρ.isotypicProjection_apply_mem σ v)

variable {ρ σ}

/-- The `σ`-isotypic projection is zero on the `σ'`-isotypic component, for every irreducible `σ'`
which is not equivalent to `σ`. -/
theorem isotypicProjection_apply_eq_zero_of_mem {W' : Type*} [AddCommGroup W'] [Module k W']
    {σ' : Representation k G W'} [σ'.IsIrreducible] (h : IsEmpty (σ.Equiv σ')) {v : V}
    (hv : v ∈ ρ.isotypicComponent σ') : ρ.isotypicProjection σ v = 0 := by
  have hv' := mem_isotypicComponent_iff.1 hv
  rw [isotypicProjection_apply, LinearEquiv.map_eq_zero_iff, Submodule.projection_apply_eq_zero_iff]
  by_cases hbot : _root_.isotypicComponent k[G] ρ.asModule σ'.asModule = ⊥
  · rw [hbot, Submodule.mem_bot] at hv'
    exact hv' ▸ zero_mem _
  · refine le_sSup (Set.mem_sdiff_of_mem
      (TauCeti.isotypicComponent_mem_isotypicComponents_iff.2 hbot) fun heq ↦ hbot ?_) hv'
    have hdisj := TauCeti.disjoint_isotypicComponent k[G] ρ.asModule σ.asModule σ'.asModule
      fun e ↦ h.false (TauCeti.Representation.nonempty_equiv_iff.2 e).some
    rwa [← Set.mem_singleton_iff.1 heq, disjoint_self] at hdisj

omit [ρ.IsSemisimpleRepresentation] in
/-- An intertwining map followed by the `σ`-isotypic projection kills the isotypic components of the
irreducible subrepresentations which are not equivalent to `σ`. -/
private theorem isotypicProjection_apply_eq_zero_of_mem_iSup {V' : Type*} [AddCommGroup V']
    [Module k V'] {ρ' : Representation k G V'} [ρ'.IsSemisimpleRepresentation]
    (f : IntertwiningMap ρ ρ') {v : V} (hv : v ∈ ⨆ U : {U : Subrepresentation ρ //
          U.toRepresentation.IsIrreducible ∧ IsEmpty (σ.Equiv U.toRepresentation)},
        ρ.isotypicComponent U.val.toRepresentation) : ρ'.isotypicProjection σ (f v) = 0 := by
  induction hv using Submodule.iSup_induction' with
  | mem U x hx =>
    have := U.property.1
    exact isotypicProjection_apply_eq_zero_of_mem U.property.2
      (f.map_mem_isotypicComponent _ hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- A vector differs from its `σ`-isotypic projection by an element of the sum of the isotypic
components of the irreducible subrepresentations which are not equivalent to `σ`. -/
private theorem sub_isotypicProjection_apply_mem_iSup (v : V) :
    v - ρ.isotypicProjection σ v ∈ ⨆ U : {U : Subrepresentation ρ //
          U.toRepresentation.IsIrreducible ∧ IsEmpty (σ.Equiv U.toRepresentation)},
        ρ.isotypicComponent U.val.toRepresentation := by
  have htop := iSup_isotypicComponent_eq_top (ρ := ρ) (σ := fun U : {U : Subrepresentation ρ //
    U.toRepresentation.IsIrreducible} ↦ U.val.toRepresentation) fun U hU ↦ ⟨⟨U, hU⟩, ⟨.refl _⟩⟩
  have hv := Submodule.eq_top_iff'.1 htop v
  induction hv using Submodule.iSup_induction' with
  | mem U x hx =>
    have := U.property
    obtain hU | ⟨⟨e⟩⟩ := isEmpty_or_nonempty (σ.Equiv U.val.toRepresentation)
    · rw [isotypicProjection_apply_eq_zero_of_mem hU hx, sub_zero]
      exact Submodule.mem_iSup_of_mem ⟨U.val, U.property, hU⟩ hx
    · rw [(ρ.isotypicProjection_apply_eq_self_iff σ).2 ((ρ.isotypicComponent_congr e).ge hx),
        sub_self]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy

/-- The kernel of the `σ`-isotypic projection is the sum of the isotypic components of the
irreducible subrepresentations which are not equivalent to `σ`. -/
theorem isotypicProjection_apply_eq_zero_iff {v : V} :
    ρ.isotypicProjection σ v = 0 ↔
      v ∈ ⨆ U : {U : Subrepresentation ρ //
          U.toRepresentation.IsIrreducible ∧ IsEmpty (σ.Equiv U.toRepresentation)},
        ρ.isotypicComponent U.val.toRepresentation :=
  ⟨fun h ↦ by
    simpa only [h, sub_zero] using sub_isotypicProjection_apply_mem_iSup (ρ := ρ) (σ := σ) v,
    fun hv ↦ by simpa using isotypicProjection_apply_eq_zero_of_mem_iSup (.id ρ) hv⟩

variable (σ)

/-- The isotypic projections of semisimple representations commute with every intertwining map. -/
theorem apply_isotypicProjection_apply {V' : Type*} [AddCommGroup V'] [Module k V']
    {ρ' : Representation k G V'} [ρ'.IsSemisimpleRepresentation] (f : IntertwiningMap ρ ρ')
    (v : V) : f (ρ.isotypicProjection σ v) = ρ'.isotypicProjection σ (f v) := by
  -- `f` maps the kernel into the kernel, since it preserves the other isotypic components.
  have h : ρ'.isotypicProjection σ (f (v - ρ.isotypicProjection σ v)) = 0 :=
    isotypicProjection_apply_eq_zero_of_mem_iSup f (sub_isotypicProjection_apply_mem_iSup v)
  rw [map_sub, map_sub, (ρ'.isotypicProjection_apply_eq_self_iff σ).2
    (f.map_mem_isotypicComponent σ (ρ.isotypicProjection_apply_mem σ v))] at h
  exact (sub_eq_zero.1 h).symm

/-- **The isotypic projection is locally given by the monoid algebra**: on any finite set of
vectors it agrees with some element of `k[G]`, by Jacobson density. -/
theorem exists_forall_asAlgebraHom_apply_eq_isotypicProjection (s : Finset V) :
    ∃ a : k[G], ∀ v ∈ s, ρ.asAlgebraHom a v = ρ.isotypicProjection σ v := by
  classical
  obtain ⟨a, ha⟩ := jacobson_density
    ((Submodule.IsFullyInvariant.isotypicComponent k[G] ρ.asModule σ.asModule).projectionModuleEnd
      (isFullyInvariant_iff_sSup_isotypicComponents.2 ⟨_, Set.sdiff_subset, rfl⟩)
      (IsSemisimpleModule.isCompl_isotypicComponent_sSup_sdiff σ.asModule))
    (s.image ρ.asModuleEquiv.symm)
  refine ⟨a, fun v hv ↦ ?_⟩
  have h := ha _ (Finset.mem_image_of_mem _ hv)
  rw [Submodule.IsFullyInvariant.projectionModuleEnd_apply] at h
  rw [isotypicProjection_apply, h, asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]

end Projection

end Field

end Representation
