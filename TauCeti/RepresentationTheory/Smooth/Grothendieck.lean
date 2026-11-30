/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.AB
public import TauCeti.RepresentationTheory.Smooth.Invariants
import Mathlib.CategoryTheory.Generator.Preadditive

/-!
# Smooth representations form a Grothendieck abelian category

Let `G` be a topological group with separately continuous multiplication and `A` a ring. For every
carrier universe `w`, `SmoothRep.{w} A G` satisfies Grothendieck's axioms `AB5OfSize.{w, w}` and
`AB4OfSize.{w}` (`TauCeti.RepresentationTheory.Smooth.AB`).

Whenever `A` and `G` are `w`-small (in particular for `w = max u v`, and in `SmoothRep.{0}` when
`A, G : Type 0`), every open subgroup `U` has a `w`-small coset permutation model
`SmoothRep.cosetRep.{w} A U` equivariantly equivalent to `A[G ⧸ U]` (`SmoothRep.cosetRepEquiv`),
whose universal property lifts `Representation.cosetLift` and
`Representation.ofMulActionQuotientMapEquiv` from
`TauCeti/RepresentationTheory/OfMulAction/Coset/Lift.lean`
(`TauCeti.RepresentationTheory.Smooth.Invariants`). For any family `{U_i}` of open subgroups such
that every open subgroup of `G` contains some `U_i`, the objects `cosetRep.{w} A (U_i)` form a
separating family in `SmoothRep.{w} A G` (`SmoothRep.isSeparating_of_cofinal`). In particular:

* for any `w`-small neighborhood basis `𝒰` of `1` consisting of open subgroups, the coproduct
  `∐ U ∈ 𝒰, cosetRep.{w} A U` is a separator of `SmoothRep.{w} A G`
  (`SmoothRep.isSeparator_coproduct_of_basis`);
* when `G` is locally profinite, the coproduct over compact open subgroups is a separator of
  `SmoothRep.{w} A G` (`SmoothRep.isSeparator_coproduct_compactOpen`);
* in all cases with `A` and `G` `w`-small, `SmoothRep.{w} A G` has a separator
  (`SmoothRep.hasSeparator`) and is a Grothendieck abelian category
  (`SmoothRep.isGrothendieckAbelian`).

## Main results

* `TauCeti.SmoothRep.isSeparating_of_equiv`, `TauCeti.SmoothRep.isSeparating_of_cofinal`,
  `TauCeti.SmoothRep.isSeparating_of_basis`: separating families of coset permutation objects in
  `SmoothRep.{w} A G`.
* `TauCeti.SmoothRep.isSeparator_coproduct_of_basis`,
  `TauCeti.SmoothRep.isSeparator_coproduct_compactOpen`,
  `TauCeti.SmoothRep.isSeparator_coproduct_openSubgroup`: `∐ U ∈ 𝒰, cosetRep.{w} A U` is a
  separator for any `w`-small open-subgroup neighborhood basis `𝒰` of `1`, and in particular for
  compact open subgroups when `G` is locally profinite (`[Small.{w} A] [Small.{w} G]`).
* `TauCeti.SmoothRep.hasSeparator`, `TauCeti.SmoothRep.isGrothendieckAbelian`: whenever `A` and `G`
  are `w`-small, `SmoothRep.{w} A G` has a separator and is a Grothendieck abelian category
  `IsGrothendieckAbelian.{w} (SmoothRep.{w} A G)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1–2.
-/

public section

open CategoryTheory Limits Representation
open scoped MonoidAlgebra Topology

universe w u v

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]

/-- Any family `F : κ → SmoothRep.{w} A G` equipped with equivariant linear equivalences to coset
permutation representations `{A[G ⧸ U_i]}` is separating whenever every open subgroup `K` of `G`
contains some `U_i`. -/
theorem isSeparating_of_equiv {κ : Type*} (U : κ → OpenSubgroup G)
    (hU : ∀ K : OpenSubgroup G, ∃ i, U i ≤ K) (F : κ → SmoothRep.{w} A G)
    (e : ∀ i, (F i).obj.ρ.Equiv (ofMulAction A G (G ⧸ (U i : Subgroup G)))) :
    ObjectProperty.IsSeparating (C := SmoothRep.{w} A G) (.ofObj F) := by
  rw [Preadditive.isSeparating_iff]
  intro X Y f hf
  refine ObjectProperty.hom_ext _ <| _root_.Rep.hom_ext <|
    Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨i, hle⟩ := hU ⟨X.obj.ρ.stabilizer x, IsSmooth.isOpen_stabilizer x⟩
  let h : F i ⟶ X := ObjectProperty.homMk
    (_root_.Rep.ofHom ((X.obj.ρ.cosetLift (U i : Subgroup G) x hle).comp
      (e i).toIntertwiningMap))
  have h0 : h ≫ f = 0 := hf _ (ObjectProperty.ofObj_apply _ i) h
  have happ : (h ≫ f).hom.hom
      ((e i).symm (MonoidAlgebra.single ((1 : G) : G ⧸ (U i : Subgroup G)) 1)) = 0 := by
    rw [h0]
    rfl
  rw [ObjectProperty.FullSubcategory.comp_hom, _root_.Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply] at happ
  have hh : h.hom.hom
      ((e i).symm (MonoidAlgebra.single ((1 : G) : G ⧸ (U i : Subgroup G)) 1)) = x := by
    dsimp only [h]
    simp only [ObjectProperty.homMk_hom, _root_.Rep.hom_ofHom,
      Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.apply_symm_apply, Representation.cosetLift_single, map_one,
      one_apply_eq_self, one_smul]
  rw [hh] at happ
  exact happ

variable [SeparatelyContinuousMul G]

/-- Any family `{U_i}` of open subgroups such that every open subgroup of `G` contains some `U_i`
(i.e. cofinal in reverse inclusion) gives a separating family `{cosetRep.{w} A (U_i)}` in
`SmoothRep.{w} A G` whenever `A` and `G` are `w`-small. -/
theorem isSeparating_of_cofinal [Small.{w} A] [Small.{w} G] {κ : Type*} (U : κ → OpenSubgroup G)
    (hU : ∀ K : OpenSubgroup G, ∃ i, U i ≤ K) :
    ObjectProperty.IsSeparating (C := SmoothRep.{w} A G)
      (.ofObj fun i ↦ cosetRep.{w} A (U i)) :=
  isSeparating_of_equiv A G U hU (fun i ↦ cosetRep.{w} A (U i))
    fun i ↦ cosetRepEquiv.{w} A (U i)

/-- Any neighborhood basis of `1` consisting of open subgroups yields a separating family
`{cosetRep.{w} A (U_i)}` in `SmoothRep.{w} A G` whenever `A` and `G` are `w`-small. -/
theorem isSeparating_of_basis [Small.{w} A] [Small.{w} G] {κ : Type*} (p : κ → Prop)
    (U : κ → OpenSubgroup G) (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ ((U i : Subgroup G) : Set G)) :
    ObjectProperty.IsSeparating (C := SmoothRep.{w} A G)
      (.ofObj fun i : Subtype p ↦ cosetRep.{w} A (U i.val)) :=
  isSeparating_of_cofinal A G (fun i : Subtype p ↦ U i.val) fun K ↦ by
    obtain ⟨i, hi, hsub⟩ := hU.mem_iff.1 (K.isOpen.mem_nhds (one_mem _))
    exact ⟨⟨i, hi⟩, hsub⟩

/-- **Basis generator of `SmoothRep.{w} A G`**: when `A` and `G` are `w`-small, for any `w`-small
neighborhood basis `𝒰` of `1` consisting of open subgroups, the coproduct
`∐ U ∈ 𝒰, cosetRep.{w} A U` is a separator of `SmoothRep.{w} A G`. -/
theorem isSeparator_coproduct_of_basis [Small.{w} A] [Small.{w} G] {κ : Type*} (p : κ → Prop)
    (U : κ → OpenSubgroup G) (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ ((U i : Subgroup G) : Set G))
    [Small.{w} (Subtype p)] :
    IsSeparator (C := SmoothRep.{w} A G)
      (∐ fun i : Subtype p ↦ cosetRep.{w} A (U i.val)) :=
  (isSeparating_of_basis A G p U hU).isSeparator_coproduct

/-- **Compact open generator for locally profinite groups**: when `G` is locally profinite and
`A` and `G` are `w`-small, the coproduct `∐ U, cosetRep.{w} A U` over all compact open subgroups
`U` is a separator of `SmoothRep.{w} A G`. -/
theorem isSeparator_coproduct_compactOpen [Small.{w} A] [Small.{w} G]
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] :
    IsSeparator (C := SmoothRep.{w} A G)
      (∐ fun U : {U : OpenSubgroup G // IsCompact (U : Set G)} ↦ cosetRep.{w} A U.val) :=
  isSeparator_coproduct_of_basis A G (fun U : OpenSubgroup G ↦ IsCompact (U : Set G)) id
    NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup

/-- When `A` and `G` are `w`-small, the coproduct `∐ U, cosetRep.{w} A U` over all open
subgroups `U` is a separator of `SmoothRep.{w} A G`. -/
theorem isSeparator_coproduct_openSubgroup [Small.{w} A] [Small.{w} G] :
    IsSeparator (C := SmoothRep.{w} A G)
      (∐ fun U : OpenSubgroup G ↦ cosetRep.{w} A U) :=
  (isSeparating_of_cofinal A G id fun K ↦ ⟨K, le_rfl⟩).isSeparator_coproduct

instance hasSeparator [Small.{w} A] [Small.{w} G] : HasSeparator (SmoothRep.{w} A G) :=
  ⟨_, isSeparator_coproduct_openSubgroup A G⟩

/-- **Smooth representations form a Grothendieck abelian category**, whenever `A` and `G` are
`w`-small (in particular in `SmoothRep.{max u v} A G`, and in `SmoothRep.{0} A G` when
`A, G : Type 0`). -/
instance isGrothendieckAbelian [Small.{w} A] [Small.{w} G] :
    IsGrothendieckAbelian.{w} (SmoothRep.{w} A G) where

end SmoothRep

end TauCeti
