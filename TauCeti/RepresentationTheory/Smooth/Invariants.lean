/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Smooth.Abelian
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Invariants of smooth representations under subgroups

For a subgroup `U` of a topological group `G`, in practice a compact open subgroup of a locally
profinite group, the `U`-invariants of a representation `V` of `G` are Mathlib's invariants of the
restriction, `V^U = (ρ.comp U.subtype).invariants`. On smooth representations this is the functor
`TauCeti.SmoothRep.invariantsFunctor U : SmoothRep A G ⥤ ModuleCat A`: the inclusion into
`Rep A G`, then restriction to `U`, then Mathlib's `Rep.invariantsFunctor`. It is `A`-linear and
left exact, since the inclusion of the smooth representations preserves kernels and the other two
functors preserve limits.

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

* `TauCeti.Representation.invariantsConjLinearEquiv ρ U g` restricts `ρ g` to a linear
  equivalence from `V^U` to `V^{gUg⁻¹}`, using `Representation.map_invariants_comp_subtype`.
  The action on vectors is given by `TauCeti.Representation.invariantsConjLinearEquiv_apply`.
* `TauCeti.SmoothRep.invariantsFunctor U`: the functor `V ↦ V^U` on smooth representations,
  with `TauCeti.SmoothRep.invariantsFunctor_obj` and
  `TauCeti.SmoothRep.coe_invariantsFunctor_map_hom_apply` describing its objects and maps.

## Main results

* `TauCeti.SmoothRep.preservesFiniteLimits_invariantsFunctor`: taking `U`-invariants of smooth
  representations is left exact.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.2, Proposition 6(1) and its proof, p. 14.
-/

public section

open CategoryTheory Limits

universe w u v

namespace TauCeti

namespace Representation

open _root_.Representation (invariants)

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]

/-- The linear map underlying the action of `g` in a representation is `ρ g`. -/
theorem toLinearEquiv_asGroupHom (ρ : _root_.Representation A G V) (g : G) :
    (LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g) : V →ₗ[A] V) = ρ g := by
  ext v
  exact (congrFun (LinearMap.GeneralLinearGroup.coe_toLinearEquiv (ρ.asGroupHom g)) v).trans
    (congrArg (fun f : V →ₗ[A] V ↦ f v) (ρ.asGroupHom_apply g))

/-- The action of `g` on a representation `ρ` identifies the `U`-invariants with the
`gUg⁻¹`-invariants, with inverse induced by the action of `g⁻¹`. -/
noncomputable def invariantsConjLinearEquiv (ρ : _root_.Representation A G V) (U : Subgroup G)
    (g : G) :
    invariants (ρ.comp U.subtype) ≃ₗ[A] invariants (ρ.comp (U.map (MulAut.conj g)).subtype) :=
  let e : V ≃ₗ[A] V := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)
  have he : (e : V →ₗ[A] V) = ρ g := toLinearEquiv_asGroupHom ρ g
  e.ofSubmodules _ _ (he.symm ▸ ρ.map_invariants_comp_subtype g U)

/-- On underlying vectors, `invariantsConjLinearEquiv` acts by `ρ g`. -/
@[simp]
theorem invariantsConjLinearEquiv_apply (ρ : _root_.Representation A G V) {U : Subgroup G}
    (g : G) (x : invariants (ρ.comp U.subtype)) :
    (invariantsConjLinearEquiv ρ U g x : V) = ρ g x := by
  calc
    (invariantsConjLinearEquiv ρ U g x : V) =
        LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g) x :=
      LinearEquiv.ofSubmodules_apply _ _ x
    _ = ρ g x := DFunLike.congr_fun (toLinearEquiv_asGroupHom ρ g) x.val

/-- On underlying vectors, the inverse of `invariantsConjLinearEquiv` acts by `ρ g⁻¹`. -/
@[simp]
theorem invariantsConjLinearEquiv_symm_apply (ρ : _root_.Representation A G V) {U : Subgroup G}
    (g : G) (y : invariants (ρ.comp (U.map (MulAut.conj g)).subtype)) :
    ((invariantsConjLinearEquiv ρ U g).symm y : V) = ρ g⁻¹ y := by
  symm
  apply ρ.inv_apply_eq_iff.mpr
  rw [← invariantsConjLinearEquiv_apply, LinearEquiv.apply_symm_apply]

end Representation

namespace SmoothRep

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

end SmoothRep

end TauCeti
