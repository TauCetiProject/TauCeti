/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Shrink
public import TauCeti.RepresentationTheory.Smooth.Abelian

/-!
# Invariants of smooth representations under subgroups

For a subgroup `U` of a topological group `G`, in practice a compact open subgroup of a locally
profinite group, the `U`-invariants of a representation `V` of `G` are Mathlib's invariants of the
restriction, `V^U = (ρ.comp U.subtype).invariants`. On smooth representations this is the functor
`TauCeti.SmoothRep.invariantsFunctor U : SmoothRep A G ⥤ ModuleCat A`: the inclusion into
`Rep A G`, then restriction to `U`, then Mathlib's `Rep.invariantsFunctor`. It is `A`-linear and
left exact, since the inclusion of the smooth representations preserves kernels and the other two
functors preserve limits.

For every open subgroup `U` of `G`, the permutation representation `A[G ⧸ U]` is smooth, and when
`A` and `G` are `w`-small, transporting `A[G ⧸ U]` via `Representation.shrink.{w}` yields the
resized smooth coset representation `TauCeti.SmoothRep.cosetRep.{w} A U` in `SmoothRep.{w} A G`.
Lifting `Representation.cosetLift` and `Representation.ofMulActionQuotientMapEquiv` (from
`TauCeti/RepresentationTheory/OfMulAction/Coset/Lift.lean`) across the shrink equivalence gives
`TauCeti.SmoothRep.cosetLift` and the linear equivalence `TauCeti.SmoothRep.cosetHomEquiv`
identifying `Hom(cosetRep A U, V)` with `V^U` over a commutative ring.

Invariants may be taken in stages. For a normal subgroup `S` of `G`, the `G`-invariants of `V` are
the `G ⧸ S`-invariants of the representation `Representation.quotientToInvariants ρ S` on `V^S`.
Applied to the restriction to `U`, for `U' ≤ U` with `U'` normal in `U`, this is
`V^U = (V^{U'})^{U/U'}`: the invariants of the restriction of `ρ|_U` to `U'.subgroupOf U` are the
`U'`-invariants of `ρ` (`Representation.invariants_comp_subtype_subgroupOf`). These statements
use no topology, so they live with the other generic results on invariants in
`TauCeti.RepresentationTheory.Invariants`, as
`Representation.map_subtype_invariants_quotientToInvariants` and
`Representation.quotientToInvariantsInvariantsEquiv`.

## Main definitions

* `TauCeti.SmoothRep.invariantsFunctor U`: the functor `V ↦ V^U` on smooth representations,
  with `TauCeti.SmoothRep.invariantsFunctor_obj` and
  `TauCeti.SmoothRep.coe_invariantsFunctor_map_hom_apply` describing its objects and maps.
* `TauCeti.SmoothRep.cosetRep A U`: the resized smooth permutation representation `A[G ⧸ U]` in
  `SmoothRep.{w} A G` when `A` and `G` are `w`-small.
* `TauCeti.SmoothRep.cosetRepEquiv A U`: the canonical equivariant equivalence between
  `cosetRep.{w} A U` and `Representation.ofMulAction A G (G ⧸ (U : Subgroup G))`.
* `TauCeti.SmoothRep.cosetLift`: the morphism `cosetRep.{w} A U ⟶ V` attached to a vector fixed
  by `U`.
* `TauCeti.SmoothRep.cosetHomEquiv`: `Hom_G(cosetRep.{w} A U, V) ≃ₗ[A] V^U` for commutative `A`.

## Main results

* `TauCeti.SmoothRep.preservesFiniteLimits_invariantsFunctor`: taking `U`-invariants of smooth
  representations is left exact.
* `TauCeti.SmoothRep.cosetLift_hom_hom`, `TauCeti.SmoothRep.eq_cosetLift`: comparison with
  `Representation.cosetLift` and uniqueness in `SmoothRep.{w}`.
* `TauCeti.SmoothRep.cosetHomEquiv_comp`: naturality of `cosetHomEquiv` under postcomposition.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.2, Proposition 6(1) and its proof, p. 14.
-/

public section

open CategoryTheory Limits Representation
open scoped MonoidAlgebra

universe w u v

namespace TauCeti

namespace SmoothRep

section Invariants

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The functor `V ↦ V^U` of `U`-invariants on smooth representations, for a subgroup `U` of `G`
(in practice compact open): the inclusion into `Rep A G`, then restriction to `U`, then Mathlib's
`Rep.invariantsFunctor`. Morphisms act by restriction. -/
noncomputable abbrev invariantsFunctor (U : Subgroup G) : SmoothRep.{w} A G ⥤ ModuleCat.{w} A :=
  ι A G ⋙ Rep.resFunctor U.subtype ⋙ Rep.invariantsFunctor A U

variable {A}

/-- The object `(invariantsFunctor A U).obj V` is the module `V^U` of `U`-invariants of `V`.
Not a simp lemma: `simp` unfolds the abbreviation `invariantsFunctor` through
`Functor.comp_obj` first. -/
theorem invariantsFunctor_obj (U : Subgroup G) (V : SmoothRep.{w} A G) :
    (invariantsFunctor A U).obj V =
      ModuleCat.of A (Representation.invariants (V.obj.ρ.comp U.subtype)) :=
  rfl

/-- The map induced by `invariantsFunctor A U` on `U`-invariants is the restriction of the
underlying map of representations. Not a simp lemma: `simp` unfolds the abbreviation
`invariantsFunctor` through `Functor.comp_map` first, so use it with `rw` or as a term. -/
theorem coe_invariantsFunctor_map_hom_apply (U : Subgroup G) {V W : SmoothRep.{w} A G}
    (f : V ⟶ W) (v : Representation.invariants (V.obj.ρ.comp U.subtype)) :
    Subtype.val (((invariantsFunctor A U).map f).hom v) = f.hom.hom v :=
  rfl

/-- **Invariants are left exact.** The inclusion `SmoothRep A G ⥤ Rep A G` preserves kernels,
hence finite limits, while restriction preserves limits and Mathlib's invariants functor is a
right adjoint. -/
instance preservesFiniteLimits_invariantsFunctor [SeparatelyContinuousMul G] (U : Subgroup G) :
    PreservesFiniteLimits (invariantsFunctor.{w} A U) :=
  haveI : PreservesFiniteLimits (ι.{w} A G) := Functor.preservesFiniteLimits_of_preservesKernels _
  inferInstance

end Invariants

section Cosets

variable (A : Type u) [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Small.{w} A] [Small.{w} G]

/-- The smooth permutation representation `A[G ⧸ U]` resized into `SmoothRep.{w} A G` via
`Representation.shrink.{w}` whenever `A` and `G` are `w`-small. -/
noncomputable def cosetRep (U : OpenSubgroup G) : SmoothRep.{w} A G :=
  have : Small.{w} (G ⧸ (U : Subgroup G)) := small_of_surjective QuotientGroup.mk_surjective
  have : Small.{w} (MonoidAlgebra A (G ⧸ (U : Subgroup G))) := inferInstance
  have : IsSmooth ((ofMulAction A G (G ⧸ (U : Subgroup G))).shrink.{w}) :=
    ((ofMulAction A G (G ⧸ (U : Subgroup G))).shrinkEquiv.{w}).isSmooth_iff.2 inferInstance
  of ((ofMulAction A G (G ⧸ (U : Subgroup G))).shrink.{w})

/-- The canonical equivariant equivalence between `cosetRep.{w} A U` and
`Representation.ofMulAction A G (G ⧸ (U : Subgroup G))`. -/
noncomputable def cosetRepEquiv (U : OpenSubgroup G) :
    (cosetRep.{w} A U).obj.ρ.Equiv (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
  have : Small.{w} (G ⧸ (U : Subgroup G)) := small_of_surjective QuotientGroup.mk_surjective
  have : Small.{w} (MonoidAlgebra A (G ⧸ (U : Subgroup G))) := inferInstance
  (ofMulAction A G (G ⧸ (U : Subgroup G))).shrinkEquiv.{w}

variable {A}

/-- In the standard universe `max u v`, `cosetRep.{max u v} A U` is canonically isomorphic to
`SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))`. -/
noncomputable def cosetRepIso (U : OpenSubgroup G) :
    cosetRep.{max u v} A U ≅ of (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
  mkIso (cosetRepEquiv.{max u v} A U).toLinearEquiv
    (cosetRepEquiv.{max u v} A U).toIntertwiningMap.isIntertwining'

/-- For a vector `v` of a smooth representation `V` in `SmoothRep.{w} A G` fixed by an open
subgroup `U`, the canonical morphism `cosetRep.{w} A U ⟶ V` sending the basis vector of the coset
`U` to `v`. -/
noncomputable def cosetLift (U : OpenSubgroup G) {V : SmoothRep.{w} A G} (v : V.obj)
    (hU : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    cosetRep.{w} A U ⟶ V :=
  ObjectProperty.homMk
    (_root_.Rep.ofHom ((V.obj.ρ.cosetLift (U : Subgroup G) v hU).comp
      (cosetRepEquiv A U).toIntertwiningMap))

/-- Underlying intertwining map of `cosetLift U v hU`, in terms of `Representation.cosetLift`. -/
theorem cosetLift_hom_hom (U : OpenSubgroup G) {V : SmoothRep.{w} A G} (v : V.obj)
    (hU : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    (cosetLift U v hU).hom.hom =
      (V.obj.ρ.cosetLift (U : Subgroup G) v hU).comp (cosetRepEquiv A U).toIntertwiningMap :=
  _root_.Rep.hom_ofHom _

@[simp]
theorem cosetLift_hom_hom_apply (U : OpenSubgroup G) {V : SmoothRep.{w} A G} (v : V.obj)
    (hU : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) (g : G) (c : A) :
    (cosetLift U v hU).hom.hom
        ((cosetRepEquiv A U).symm (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) c)) =
      c • V.obj.ρ g v := by
  rw [cosetLift_hom_hom, Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply,
    Representation.cosetLift_single]

/-- The image of the coset-`U` basis vector under any morphism `cosetRep.{w} A U ⟶ V` is fixed by
`U`. -/
theorem le_stabilizer_cosetRep (U : OpenSubgroup G) {V : SmoothRep.{w} A G}
    (f : cosetRep.{w} A U ⟶ V) :
    (U : Subgroup G) ≤ V.obj.ρ.stabilizer
      (f.hom.hom ((cosetRepEquiv A U).symm
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1))) :=
  (f.hom.hom.comp (cosetRepEquiv A U).symm.toIntertwiningMap).le_stabilizer_apply_single_one

/-- **Uniqueness of `cosetLift`**: every morphism `cosetRep.{w} A U ⟶ V` is the coset lift of its
value on the basis vector of the coset `U`. -/
theorem eq_cosetLift (U : OpenSubgroup G) {V : SmoothRep.{w} A G} (f : cosetRep.{w} A U ⟶ V) :
    f = cosetLift U _ (le_stabilizer_cosetRep U f) := by
  refine ObjectProperty.hom_ext _ <| _root_.Rep.hom_ext ?_
  rw [cosetLift_hom_hom]
  have hf := (f.hom.hom.comp (cosetRepEquiv A U).symm.toIntertwiningMap).eq_cosetLift
  refine Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (cosetRepEquiv A U).symm.surjective x
  have hy := congrArg (fun m ↦ m y) hf
  change f.hom.hom ((cosetRepEquiv A U).symm y) = _ at hy
  simp only [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.Equiv.toLinearEquiv_apply, Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply]
  exact hy

end Cosets

section CommCosets

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Small.{w} A] [Small.{w} G]

private noncomputable def precompCosetRepEquiv (U : OpenSubgroup G) (V : SmoothRep.{w} A G) :
    ((cosetRep.{w} A U).obj.ρ.IntertwiningMap V.obj.ρ) ≃ₗ[A]
      (ofMulAction A G (G ⧸ (U : Subgroup G))).IntertwiningMap V.obj.ρ :=
  LinearEquiv.ofLinearMap
    ((Representation.IntertwiningMap.llcomp _ _ _).flip (cosetRepEquiv A U).symm.toIntertwiningMap)
    ((Representation.IntertwiningMap.llcomp _ _ _).flip (cosetRepEquiv A U).toIntertwiningMap)
    (LinearMap.ext fun f ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
      change (f.comp (cosetRepEquiv A U).toIntertwiningMap).comp
          (cosetRepEquiv A U).symm.toIntertwiningMap x = f x
      simp)
    (LinearMap.ext fun f ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
      change (f.comp (cosetRepEquiv A U).symm.toIntertwiningMap).comp
          (cosetRepEquiv A U).toIntertwiningMap x = f x
      simp)

/-- **Universal property of `cosetRep.{w} A U` in `SmoothRep.{w}`**: morphisms
`cosetRep.{w} A U ⟶ V` correspond `A`-linearly to the `U`-invariant vectors `V^U`, via evaluation
at the basis vector of the coset `U`. -/
noncomputable def cosetHomEquiv (U : OpenSubgroup G) (V : SmoothRep.{w} A G) :
    (cosetRep.{w} A U ⟶ V) ≃ₗ[A]
      Representation.invariants (V.obj.ρ.comp (U : Subgroup G).subtype) :=
  ((InducedCategory.homLinearEquiv.trans (_root_.Rep.homLinearEquiv _ _)).trans
    (precompCosetRepEquiv U V)).trans
    (V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G))

@[simp]
theorem coe_cosetHomEquiv_apply (U : OpenSubgroup G) (V : SmoothRep.{w} A G)
    (f : cosetRep.{w} A U ⟶ V) :
    (cosetHomEquiv U V f : V.obj) =
      f.hom.hom ((cosetRepEquiv A U).symm
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)) := by
  have h1 : (cosetHomEquiv U V f : V.obj) =
      (V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)
        (precompCosetRepEquiv U V
          ((_root_.Rep.homLinearEquiv _ _) (InducedCategory.homLinearEquiv (R := A) f))) : V.obj) :=
    rfl
  rw [h1, Representation.coe_ofMulActionQuotientMapEquiv_apply]
  rfl

@[simp]
theorem cosetHomEquiv_symm_apply_single (U : OpenSubgroup G) (V : SmoothRep.{w} A G)
    (v : Representation.invariants (V.obj.ρ.comp (U : Subgroup G).subtype)) (g : G) (c : A) :
    ((cosetHomEquiv U V).symm v).hom.hom
        ((cosetRepEquiv A U).symm (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) c)) =
      c • V.obj.ρ g v := by
  change ((V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)).symm v).comp
      (cosetRepEquiv A U).toIntertwiningMap
        ((cosetRepEquiv A U).symm (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) c)) =
      c • V.obj.ρ g v
  rw [Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.apply_symm_apply,
    Representation.ofMulActionQuotientMapEquiv_symm_apply_single]

/-- Naturality of `cosetHomEquiv` under postcomposition: composing `f : cosetRep A U ⟶ V` with
`g : V ⟶ W` applies the induced map on `U`-invariants `(invariantsFunctor A U).map g`. -/
theorem cosetHomEquiv_comp (U : OpenSubgroup G) {V W : SmoothRep.{w} A G}
    (f : cosetRep.{w} A U ⟶ V) (g : V ⟶ W) :
    cosetHomEquiv U W (f ≫ g) = ((invariantsFunctor A (U : Subgroup G)).map g).hom
      (cosetHomEquiv U V f) := by
  apply Subtype.ext
  rw [coe_cosetHomEquiv_apply, coe_invariantsFunctor_map_hom_apply, coe_cosetHomEquiv_apply]
  rfl

end CommCosets

end SmoothRep

end TauCeti
