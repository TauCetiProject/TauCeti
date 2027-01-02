/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.CategoryTheory.Preadditive.VonNeumannRegular
public import TauCeti.CategoryTheory.SingleObj
public import TauCeti.Logic.Small.Opposite

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Jacobson.Radical
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.VonNeumannRegular
import TauCeti.CategoryTheory.Preadditive.Radical.SingleObj
import TauCeti.RingTheory.Semisimple.Regular

/-!
# Von Neumann regular rings and their one-object categories

A ring is von Neumann regular when each element `a` has an inner inverse `b`
satisfying `a * b * a = a`. The categorical criterion applies to both
`SingleObj A` and `SingleObj Aᵐᵒᵖ`, the latter being the source category
for left modules (and likewise to its small model,
`TauCeti.isVonNeumannRegularCategory_smallModel_singleObj_mulOpposite_iff`).
In particular, regularity is preserved by
reversing multiplication, and regular rings have zero Jacobson radical. Regularity is also preserved
by lifting to a higher universe along `ULift`. Over a regular
ring, every finitely generated submodule of a projective module is a direct summand
(`Submodule.FG.exists_isCompl`), and hence projective (`Submodule.FG.projective`);
both are deduced from the statement for modules over `SingleObj Aᵐᵒᵖ`, after factoring the
inclusion through a finite free module in the universe of the ring. A ring without zero divisors
is regular exactly when its nonzero elements are units
(`TauCeti.isVonNeumannRegularRing_iff_forall_isUnit`).

See T. Y. Lam, *A First Course in Noncommutative Rings*, §4, (4.23)–(4.24), and
R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 37.4, p. 315,
for direct summands of projective modules.

The comparison between ring regularity and regularity of `SingleObj A` adapts the argument from
[Tau Ceti PR #47044](https://github.com/TauCetiProject/TauCeti/pull/47044).
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

/-- A von Neumann regular ring has an inner inverse for every element. -/
class IsVonNeumannRegularRing (A : Type*) [Ring A] : Prop where
  exists_mul_mul_eq_self (a : A) : ∃ b : A, a * b * a = a

/-- The one-object category of a ring is regular exactly when the ring is. -/
@[simp] theorem isVonNeumannRegularCategory_singleObj_iff (A : Type*) [Ring A] :
    IsVonNeumannRegularCategory (SingleObj A) ↔ IsVonNeumannRegularRing A := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_⟩, fun h ↦ ⟨fun {_ _} f ↦ ?_⟩⟩
  · obtain ⟨b, hb⟩ := h.exists_comp_comp_eq_self
      (X := SingleObj.star A) (Y := SingleObj.star A) a
    exact ⟨b, by simpa only [SingleObj.comp_as_mul, mul_assoc] using hb⟩
  · obtain ⟨g, hg⟩ := h.exists_mul_mul_eq_self f
    exact ⟨g, by simpa only [SingleObj.comp_as_mul, mul_assoc] using hg⟩

/-- The one-object category associated to left modules is regular exactly when the ring is. -/
theorem isVonNeumannRegularCategory_singleObj_mulOpposite_iff (A : Type*) [Ring A] :
    IsVonNeumannRegularCategory (SingleObj Aᵐᵒᵖ) ↔ IsVonNeumannRegularRing A := by
  rw [← isVonNeumannRegularCategory_singleObj_iff]
  exact (SingleObj.mulOppositeEquiv A).isVonNeumannRegularCategory_iff.trans
    IsVonNeumannRegularCategory.op_iff

/-- The small model of the one-object category `SingleObj Aᵐᵒᵖ`, whose modules are the left
`A`-modules, is von Neumann regular exactly when `A` is. -/
@[simp]
theorem isVonNeumannRegularCategory_smallModel_singleObj_mulOpposite_iff
    (A : Type u) [Ring A] [Small.{v} A] :
    IsVonNeumannRegularCategory (SmallModel.{v} (SingleObj Aᵐᵒᵖ)) ↔ IsVonNeumannRegularRing A :=
  (equivSmallModel.{v} (SingleObj Aᵐᵒᵖ)).isVonNeumannRegularCategory_iff.symm.trans
    (isVonNeumannRegularCategory_singleObj_mulOpposite_iff A)

/-- A ring is von Neumann regular exactly when every finitely presented left module
in the ring universe is projective. -/
theorem isVonNeumannRegularRing_iff_finitelyPresented_projective (A : Type u) [Ring A] :
    IsVonNeumannRegularRing A ↔
      ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.FinitePresentation A M →
        Module.Projective A M := by
  let E := moduleCatEquivModCat.{u} A
  rw [← isVonNeumannRegularCategory_singleObj_mulOpposite_iff,
    ModCat.isVonNeumannRegularCategory_iff_finitelyPresented_projective]
  constructor
  · intro h M _ _ hM
    let N := ModuleCat.of A M
    apply (IsProjective.iff_projective M).mpr
    exact (E.map_projective_iff N).mp
      (h _ ((ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff N).mpr hM))
  · intro h F hF
    let M := E.inverse.obj F
    let e : E.functor.obj M ≅ F := E.counitIso.app F
    have hF' : IsFinitelyPresentedFunctor (E.functor.obj M).obj :=
      (isFinitelyPresentedFunctor (SingleObj Aᵐᵒᵖ)).prop_of_iso
        ((additiveFunctor _ _).ι.mapIso e.symm) hF
    have : Module.Projective A M :=
      h M ((ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff M).mp hF')
    exact Projective.of_iso e ((E.map_projective_iff M).mpr inferInstance)

namespace IsVonNeumannRegularRing

variable {A : Type*} [Ring A]

/-- Von Neumann regularity is invariant under reversing multiplication. -/
@[simp] theorem mulOpposite_iff : IsVonNeumannRegularRing Aᵐᵒᵖ ↔ IsVonNeumannRegularRing A :=
  (isVonNeumannRegularCategory_singleObj_iff Aᵐᵒᵖ).symm.trans
    (isVonNeumannRegularCategory_singleObj_mulOpposite_iff A)

/-- Reversing multiplication preserves von Neumann regularity. -/
instance mulOpposite [IsVonNeumannRegularRing A] : IsVonNeumannRegularRing Aᵐᵒᵖ :=
  mulOpposite_iff.mpr inferInstance

/-- Lifting a von Neumann regular ring to a higher universe preserves regularity. -/
instance ulift [IsVonNeumannRegularRing A] : IsVonNeumannRegularRing (ULift A) :=
  ⟨fun a ↦
    have ⟨b, hb⟩ := exists_mul_mul_eq_self a.down
    ⟨ULift.up b, ULift.ext hb⟩⟩

/-- The one-object category of a von Neumann regular ring is von Neumann regular. -/
instance singleObj [IsVonNeumannRegularRing A] : IsVonNeumannRegularCategory (SingleObj A) :=
  (isVonNeumannRegularCategory_singleObj_iff A).mpr inferInstance

/-- The Jacobson radical of a von Neumann regular ring is zero. -/
@[simp] theorem jacobson_eq_bot [IsVonNeumannRegularRing A] : Ring.jacobson A = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ (Submodule.mem_bot A).mpr ?_
  have hr :=
    (mem_jacobsonRadical_singleObj_iff (X := SingleObj.star A) (Y := SingleObj.star A) a).mpr ha
  -- The hom group of `SingleObj A` is `A` with its own addition, so the zero morphism is
  -- definitionally `0 : A` and `hr : a = 0` in the hom group closes the goal `a = 0` in `A`.
  rwa [IsVonNeumannRegularCategory.jacobsonRadical_eq_bot, AddSubgroup.mem_bot] at hr

end IsVonNeumannRegularRing

/-- A finitely generated left ideal in a von Neumann regular ring is generated by an idempotent. -/
theorem _root_.Ideal.exists_isIdempotentElem_span_singleton_eq_of_fg {A : Type*} [Ring A]
    [IsVonNeumannRegularRing A] (I : Ideal A) (hI : I.FG) :
    ∃ e : A, IsIdempotentElem e ∧ Ideal.span {e} = I := by
  obtain ⟨n, β, hβ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  let X := SingleObj.star A
  let b (j : Fin n) : X ⟶ X := β j
  obtain ⟨g, hg⟩ := IsVonNeumannRegularCategory.exists_sum_comp_comp_eq_self
    (Y := fun _ ↦ X) b
  let e : A := ∑ j, g j * β j
  have hfix (j : Fin n) : β j * e = β j := by
    simpa only [b, e, SingleObj.comp_as_mul] using hg j
  have he : IsIdempotentElem e := calc
    e * e = (∑ j, g j * β j) * e := rfl
    _ = ∑ j, g j * (β j * e) := by simp only [Finset.sum_mul, mul_assoc]
    _ = e := by simp only [hfix, e]
  refine ⟨e, he, le_antisymm ((Ideal.span_singleton_le_iff_mem I).mpr ?_) ?_⟩
  · exact I.sum_mem fun j _ ↦
      I.mul_mem_left (g j) (hβ ▸ Submodule.subset_span (Set.mem_range_self j))
  · rw [← hβ]
    exact Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
      Ideal.mem_span_singleton'.mpr ⟨β j, (hfix j).trans hj⟩

section Projective

variable {A : Type u} [Ring A] [IsVonNeumannRegularRing A]

/-- Over a von Neumann regular ring, the inclusion of a finitely generated submodule of a
projective module in the universe of the ring has a linear retraction. -/
private theorem exists_comp_subtype_eq_id_aux {P : Type u} [AddCommGroup P] [Module A P]
    [Module.Projective A P] {N : Submodule A P} (hN : N.FG) :
    ∃ r : P →ₗ[A] N, r ∘ₗ N.subtype = LinearMap.id := by
  have := (isVonNeumannRegularCategory_singleObj_mulOpposite_iff A).mpr ‹_›
  have : Module.Finite A N := Module.Finite.iff_fg.mpr hN
  let E := moduleCatEquivModCat.{u} A
  let i : ModuleCat.of A N ⟶ ModuleCat.of A P := ModuleCat.ofHom N.subtype
  have : Mono i := ModuleCat.mono_as_hom'_subtype (X := ModuleCat.of A P) N
  have := Module.projective_iff_projective_singleObj.mp ‹Module.Projective A P›
  have hs := ModCat.isSplitMono_of_isFinitelyGeneratedFunctor (E.functor.map i)
    ((ModuleCat.isFinitelyGeneratedFunctor_moduleCatEquivModCat_iff _).mpr ‹_›)
  have : IsSplitMono i := (E.functor.isSplitMono_iff i).mp hs
  exact ⟨(retraction i).hom, congrArg ModuleCat.Hom.hom (IsSplitMono.id i)⟩

/-- Over a von Neumann regular ring, the inclusion of a finitely generated submodule of a
projective module has a linear retraction. The inclusion factors, by maps fixing the submodule,
through a finite free module `Fin n → A` in the universe of the ring. -/
private theorem exists_comp_subtype_eq_id {P : Type v} [AddCommGroup P] [Module A P]
    [Module.Projective A P] {N : Submodule A P} (hN : N.FG) :
    ∃ r : P →ₗ[A] N, r ∘ₗ N.subtype = LinearMap.id := by
  have : Module.Finite A N := Module.Finite.iff_fg.mpr hN
  obtain ⟨n, σ, τ, hτσ⟩ := N.subtype.exists_comp_comp_eq_self_of_projective
  have hστ (x : P) (hx : x ∈ N) : τ (σ x) = x := LinearMap.congr_fun hτσ ⟨x, hx⟩
  -- Split `N` off `Fin n → A` and carry the retraction back along `σ` and `τ`.
  obtain ⟨ρ, hρ⟩ := exists_comp_subtype_eq_id_aux (hN.map σ)
  have hτ : ∀ y ∈ N.map σ, τ y ∈ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hστ x hx).symm ▸ hx
  refine ⟨τ.restrict hτ ∘ₗ ρ ∘ₗ σ, LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  have := LinearMap.congr_fun hρ ⟨σ x, Submodule.mem_map_of_mem x.property⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
  simp [LinearMap.restrict_apply, this, hστ x x.property]

variable {P : Type v} [AddCommGroup P] [Module A P] [Module.Projective A P] {N : Submodule A P}

/-- **Finitely generated submodules of projective modules are direct summands** over a von
Neumann regular ring. -/
theorem _root_.Submodule.FG.exists_isCompl (hN : N.FG) : ∃ N' : Submodule A P, IsCompl N N' :=
  have ⟨r, hr⟩ := exists_comp_subtype_eq_id hN
  ⟨LinearMap.ker r, LinearMap.isCompl_of_proj fun x ↦ LinearMap.congr_fun hr x⟩

/-- Over a von Neumann regular ring, a finitely generated submodule of a projective module is
projective. -/
theorem _root_.Submodule.FG.projective (hN : N.FG) : Module.Projective A N :=
  have ⟨r, hr⟩ := exists_comp_subtype_eq_id hN
  .of_split N.subtype r hr

end Projective

/-- Boolean rings are von Neumann regular. -/
instance {A : Type*} [BooleanRing A] : IsVonNeumannRegularRing A := by
  apply (isVonNeumannRegularCategory_singleObj_iff A).mp
  constructor
  intro X Y f
  exact ⟨1, by simp only [SingleObj.comp_as_mul, mul_one, BooleanRing.mul_self]⟩

/-- Semisimple rings are von Neumann regular. -/
instance (priority := 100) {A : Type*} [Ring A] [IsSemisimpleRing A] :
    IsVonNeumannRegularRing A :=
  ⟨IsSemisimpleRing.exists_mul_mul_eq_self⟩

/-- A ring without zero divisors is von Neumann regular exactly when its nonzero elements are
units, that is, when it is a division ring or the zero ring. -/
theorem isVonNeumannRegularRing_iff_forall_isUnit {A : Type*} [Ring A] [NoZeroDivisors A] :
    IsVonNeumannRegularRing A ↔ ∀ a : A, a ≠ 0 → IsUnit a := by
  refine ⟨fun h a ha ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · -- Cancelling `a` on the left in `a * (b * a) = a` gives `b * a = 1`.
    obtain ⟨b, hb⟩ := h.exists_mul_mul_eq_self a
    exact IsUnit.of_mul_eq_one_right b ((mul_eq_left₀ ha).mp (by rw [← mul_assoc, hb]))
  · obtain rfl | ha := eq_or_ne a 0
    · exact ⟨0, by rw [mul_zero]⟩
    · obtain ⟨u, rfl⟩ := h a ha
      exact ⟨↑u⁻¹, by rw [Units.mul_inv, one_mul]⟩

end TauCeti
