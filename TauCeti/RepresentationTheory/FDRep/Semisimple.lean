/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.CategoryTheory.Generator.Simple
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.Algebra.Category.ModuleCat.Artinian
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Semisimple.Split
import TauCeti.CategoryTheory.Subobject.Functor
import TauCeti.RepresentationTheory.Maschke

/-!
# Finite-dimensional representations of a finite group form a finite semisimple category

Let `k` be a field and `G` a group. If the order of `G` is finite and invertible in `k`, then every
finite-dimensional representation of `G` is a finite biproduct of simple ones, by Maschke's theorem.
For a finite group the converse holds too. For every finite monoid `G`, without a condition on the
characteristic, the regular representation is a separator of `FDRep k G`, and so there are finitely
many isomorphism classes of simple representations.

## Main results

* `FDRep.instIsFiniteSemisimpleCategory`: `FDRep k G` is finite semisimple if the order of
  `G` is finite and invertible in `k`.
* `FDRep.isFiniteSemisimpleCategory_iff`: for a finite group this condition is necessary.
* `FDRep.isSeparator_ofShrink_leftRegular`: the regular representation of a finite monoid is
  a separator.
* `FDRep.finite_simpleClasses`: a finite monoid has finitely many classes of simple
  representations.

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

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- The morphism of `FDRep k G` given by an intertwining map. -/
private def homMk {X Y : FDRep k G} (f : Representation.IntertwiningMap X.ρ Y.ρ) : X ⟶ Y :=
  FDRep.forget₂HomLinearEquiv X Y (Rep.ofHom f)

private theorem homMk_apply {X Y : FDRep k G} (f : Representation.IntertwiningMap X.ρ Y.ρ) (x : X) :
    (homMk f).hom.hom.hom x = f x :=
  FDRep.forget₂HomLinearEquiv_apply X Y (Rep.ofHom f) x

variable (k G) in
/-- **The regular representation of a finite monoid is a separator** of the category of
finite-dimensional representations. -/
theorem isSeparator_ofShrink_leftRegular [Finite G] :
    IsSeparator (FDRep.ofShrink (Representation.leftRegular k G)) := by
  refine (Preadditive.isSeparator_iff _).2 fun X Y f hf ↦ ?_
  ext x
  -- The vector `x` is the image of `1` under a morphism from the regular representation.
  let e := FDRep.ofShrinkEquiv (Representation.leftRegular k G)
  let h : FDRep.ofShrink (Representation.leftRegular k G) ⟶ X :=
    homMk (((Representation.leftRegularMapEquiv X.ρ).symm x).comp e.toIntertwiningMap)
  have hx : h.hom.hom.hom (e.symm (.single 1 1)) = x := by
    rw [homMk_apply]
    simp [e]
  have := congrArg (fun g ↦ g.hom.hom.hom (e.symm (.single 1 1))) (hf h)
  simpa [hx] using this

/-- Finite-dimensional representations are Artinian objects. -/
instance isArtinianObject (X : FDRep k G) : IsArtinianObject X := by
  let F := Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have : IsArtinian k (F.obj X) := inferInstanceAs (IsArtinian k X)
  exact F.isArtinianObject_of_obj X

/-- **A finite monoid has finitely many isomorphism classes of simple finite-dimensional
representations** over a field, of any characteristic. -/
instance finite_simpleClasses [Finite G] : Finite (SimpleClasses (FDRep k G)) :=
  (isSeparator_ofShrink_leftRegular k G).finite_simpleClasses

end Monoid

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
  refine ⟨fun _ h₀ ↦ ?_, fun h ↦ have : NeZero (Nat.card G : k) := ⟨h⟩; inferInstance⟩
  have := Fintype.ofFinite G
  let R := FDRep.ofShrink (Representation.leftRegular k G)
  let e := FDRep.ofShrinkEquiv (Representation.leftRegular k G)
  let T := FDRep.of (Representation.trivial k G k)
  -- The sum of the group elements spans a trivial subrepresentation of the regular one.
  let z : k[G] := ∑ g : G, .single g 1
  have hz (g : G) : Representation.leftRegular k G g z = z := by
    simp only [z, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ by simp
  let i : T ⟶ R := homMk (X := T) (Y := R)
    ⟨LinearMap.toSpanSingleton k R (e.symm z), fun g ↦ LinearMap.ext_ring <| by
      have h := Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g z
      rw [hz] at h
      simpa [T] using h⟩
  have hi : i.hom.hom.hom (1 : k) = e.symm z :=
    (homMk_apply _ _).trans (LinearMap.toSpanSingleton_apply_one k R _)
  have hz₀ : z ≠ 0 := fun h ↦ by
    simpa [z, Finsupp.single_apply] using congrArg (fun x : k[G] ↦ x.coeff 1) h
  have : Mono i := (forget₂ (FDRep k G) (Rep k G)).mono_of_mono_map <|
    (Rep.mono_iff_injective _).2 <|
      smul_left_injective k ((map_ne_zero_iff e.symm.toLinearEquiv e.symm.injective).2 hz₀)
  have := isSplitMono_of_mono i
  -- A retraction is constant on the group elements, so it maps their sum to a multiple of `|G|`.
  let r : R ⟶ T := retraction i
  let l : k[G] →ₗ[k] k := r.hom.hom.hom ∘ₗ e.symm.toLinearEquiv.toLinearMap
  have hr (g : G) : l (.single g 1) = l (.single 1 1) := by
    have h : e.symm (.single g 1) = R.ρ g (e.symm (.single 1 1)) := by
      simpa using Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g
        (MonoidAlgebra.single 1 1)
    have h' := LinearMap.congr_fun (FDRep.hom_hom_hom_comm r g) (e.symm (.single 1 1))
    exact ((congrArg r.hom.hom.hom h).trans h').trans (by simp [T, l])
  have h₁ : l z = 1 := by
    have h := congrArg (fun f : T ⟶ T ↦ f.hom.hom.hom (1 : k)) (IsSplitMono.id i)
    rw [FDRep.comp_hom_hom_hom_apply, hi] at h
    exact h
  refine one_ne_zero (α := k) (h₁.symm.trans ?_)
  simp only [z, map_sum, hr, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, h₀, zero_mul]

end FDRep
