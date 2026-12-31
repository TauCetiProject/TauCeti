/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.CategoryTheory.Generator.Simple
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.Algebra.Category.ModuleCat.Artinian
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Semisimple.Split
import TauCeti.CategoryTheory.Subobject.Functor
import TauCeti.RepresentationTheory.Augmentation.Semisimple
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Finite-dimensional representations of a finite group form a finite semisimple category

Let `k` be a field and `G` a group. If the order of `G` is finite and invertible in `k`, then every
finite-dimensional representation of `G` is a finite biproduct of simple ones, by Maschke's theorem.
For a finite group the converse holds too, because the regular representation is not semisimple if
the order of the group is zero in `k`.

For a finite monoid `G` and any commutative ring `k`, the regular representation is a separator of
`FDRep k G`, the category of representations on finitely generated modules. If `k` is Artinian, for
example a field of any characteristic, there are therefore finitely many isomorphism classes of
simple representations.

## Main results

* `FDRep.instIsFiniteSemisimpleCategory`: `FDRep k G` is finite semisimple if the order of
  `G` is finite and invertible in `k`.
* `FDRep.isFiniteSemisimpleCategory_iff`: for a finite group this condition is necessary.
* `FDRep.isSemisimpleRepresentation_ρ`: if monomorphisms of `FDRep k G` split, all
  finite-dimensional representations are semisimple.
* `FDRep.isSeparator_ofShrink_leftRegular`: the regular representation of a finite monoid is
  a separator.
* `FDRep.isArtinianObject`: representations on finitely generated modules over a commutative
  Artinian ring are Artinian objects.
* `FDRep.finite_simpleClasses`: over a commutative Artinian ring, a finite monoid has finitely many
  classes of simple representations.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Chapter 1.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

open scoped MonoidAlgebra

namespace FDRep

universe u v

section Monoid

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

variable (k G) in
/-- **The regular representation of a finite monoid is a separator** of the category of
representations on finitely generated modules. -/
theorem isSeparator_ofShrink_leftRegular [Finite G] :
    IsSeparator (FDRep.ofShrink (Representation.leftRegular k G)) := by
  refine (Preadditive.isSeparator_iff _).2 fun X Y f hf ↦ ?_
  ext x
  -- The vector `x` is the image of `1` under a morphism from the regular representation.
  let e := FDRep.ofShrinkEquiv (Representation.leftRegular k G)
  let φ := ((Representation.leftRegularMapEquiv X.ρ).symm x).comp e.toIntertwiningMap
  have hφ : φ (e.symm (.single 1 1)) = x := by simp [φ, e]
  let h : FDRep.ofShrink (Representation.leftRegular k G) ⟶ X :=
    forget₂HomLinearEquiv _ _ (Rep.ofHom φ)
  -- A morphism of `FDRep k G` is applied to vectors through its underlying linear map.
  have hx : h.hom.hom.hom (e.symm (.single 1 1)) = x :=
    (forget₂HomLinearEquiv_apply _ _ (Rep.ofHom φ) _).trans hφ
  have := congrArg (fun g ↦ g.hom.hom.hom (e.symm (.single 1 1))) (hf h)
  simpa [hx] using this

/-- Representations on finitely generated modules over a commutative Artinian ring are Artinian
objects. -/
instance isArtinianObject [IsArtinianRing k] (X : FDRep k G) : IsArtinianObject X := by
  let F := Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have : IsArtinian k (F.obj X) := inferInstanceAs (IsArtinian k X)
  exact F.isArtinianObject_of_obj X

/-- **A finite monoid has finitely many isomorphism classes of simple representations** over a
commutative Artinian ring, for example over a field of any characteristic. -/
instance finite_simpleClasses [IsArtinianRing k] [Finite G] : Finite (SimpleClasses (FDRep k G)) :=
  (isSeparator_ofShrink_leftRegular k G).finite_simpleClasses

end Monoid

section Field

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- **If monomorphisms of finite-dimensional representations split, these representations are
semisimple.** This applies if `FDRep k G` is finite semisimple. -/
theorem isSemisimpleRepresentation_ρ [SplitMonoCategory (FDRep k G)] (X : FDRep k G) :
    Representation.IsSemisimpleRepresentation X.ρ := by
  refine Representation.isSemisimpleRepresentation_iff_forall_exists_equivariant_projection.2
    fun S ↦ ?_
  -- A retraction of the inclusion of `S` is an equivariant projection onto `S`.
  let i : FDRep.of S.toRepresentation ⟶ X := forget₂HomLinearEquiv _ _ (Rep.ofHom S.subtype)
  -- A morphism of `FDRep k G` is applied to vectors through its underlying linear map.
  have hi (x : S.toSubmodule) : i.hom.hom.hom x = S.subtype x :=
    forget₂HomLinearEquiv_apply (FDRep.of S.toRepresentation) X (Rep.ofHom S.subtype) x
  have : Mono i := ConcreteCategory.mono_of_injective i fun x y h ↦
    S.subtype_injective ((hi x).symm.trans (h.trans (hi y)))
  have := isSplitMono_of_mono i
  refine ⟨(retraction i).hom.hom.hom, fun x ↦ ?_, fun g w ↦ ?_⟩
  · have h := congrArg (fun f ↦ f.hom.hom.hom x) (IsSplitMono.id i)
    rw [comp_hom_hom_hom_apply, hi] at h
    simpa using h
  · simpa using congrArg Subtype.val (LinearMap.congr_fun (hom_hom_hom_comm (retraction i) g) w)

end Field

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- **Maschke's theorem**: if the order of `G` is finite and invertible in `k`, the category of
finite-dimensional representations is finite semisimple. -/
instance instIsFiniteSemisimpleCategory [NeZero (Nat.card G : k)] :
    IsFiniteSemisimpleCategory (FDRep k G) :=
  have : SplitMonoCategory (FDRep k G) := ⟨fun f _ ↦
    have ⟨s⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact (cokernelSequence_shortExact f)
    s.isSplitMono_f⟩
  .of_faithful (forget₂ (FDRep k G) (FGModuleCat k))

variable (k G) in
/-- For a finite group, the category of finite-dimensional representations is finite semisimple if
and only if the order of the group is invertible in the field. -/
theorem isFiniteSemisimpleCategory_iff [Finite G] :
    IsFiniteSemisimpleCategory (FDRep k G) ↔ (Nat.card G : k) ≠ 0 := by
  refine ⟨fun _ h₀ ↦ Representation.not_isSemisimpleRepresentation_leftRegular h₀ ?_,
    fun h ↦ have : NeZero (Nat.card G : k) := ⟨h⟩; inferInstance⟩
  exact (FDRep.ofShrinkEquiv (Representation.leftRegular k G)).isSemisimpleRepresentation_iff.1
    (isSemisimpleRepresentation_ρ _)

end FDRep
