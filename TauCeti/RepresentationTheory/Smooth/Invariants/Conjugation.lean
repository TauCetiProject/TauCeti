/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Invariants under conjugation

`Representation.invariantsMapEquivConjugate` upgrades
`Representation.map_invariants_comp_subtype` to a linear equivalence given by the action of a
group element. `TauCeti.SmoothRep.invariantsFunctor_map_conjugate` expresses its naturality
on the `TauCeti.SmoothRep.invariantsFunctor` of smooth representations.
-/

public section

open CategoryTheory

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]

/-- The action of `g` gives a linear equivalence from the `U`-invariants to the
`gUg⁻¹`-invariants, with no topology on the group required. -/
noncomputable def invariantsMapEquivConjugate (ρ : Representation A G V)
    (g : G) (U : Subgroup G) :
    invariants (ρ.comp U.subtype) ≃ₗ[A]
      invariants (ρ.comp (U.map (MulAut.conj g)).subtype) :=
  let e : V ≃ₗ[A] V := LinearMap.GeneralLinearGroup.generalLinearEquiv A V (ρ.asGroupHom g)
  e.ofSubmodules _ _ (by
    rw [LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, ρ.asGroupHom_apply]
    exact ρ.map_invariants_comp_subtype g U)

/-- On underlying vectors, `invariantsMapEquivConjugate` acts by `ρ g`. -/
@[simp]
theorem invariantsMapEquivConjugate_apply (ρ : Representation A G V) (g : G)
    (U : Subgroup G) (x : invariants (ρ.comp U.subtype)) :
    ↑(invariantsMapEquivConjugate ρ g U x) = ρ g x := by
  -- `ofSubmodules` evaluates on the subtype by its ambient linear map, here `ρ g`.
  rfl

/-- The inverse of `invariantsMapEquivConjugate` acts on underlying vectors by `ρ g⁻¹`. -/
@[simp]
theorem invariantsMapEquivConjugate_symm_apply (ρ : Representation A G V) (g : G)
    (U : Subgroup G)
    (x : invariants (ρ.comp (U.map (MulAut.conj g)).subtype)) :
    ↑((invariantsMapEquivConjugate ρ g U).symm x) = ρ g⁻¹ x := by
  -- Its inverse map is the inverse ambient equivalence, `ρ g⁻¹` by the representation law.
  rfl

end Representation

namespace TauCeti

namespace SmoothRep

universe u v

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The conjugation equivalences on subgroup invariants are natural in smooth representation
morphisms: restricting `f` and then acting by `g` equals acting by `g` and then restricting `f`
to the conjugate subgroup. -/
@[reassoc]
theorem invariantsFunctor_map_conjugate {V W : SmoothRep A G} (f : V ⟶ W)
    (g : G) (U : Subgroup G) :
    (invariantsFunctor A U).map f ≫
        (Representation.invariantsMapEquivConjugate W.obj.ρ g U).toModuleIso.hom =
      (Representation.invariantsMapEquivConjugate V.obj.ρ g U).toModuleIso.hom ≫
        (invariantsFunctor A (U.map (MulAut.conj g))).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun
    (x : Representation.invariants (V.obj.ρ.comp U.subtype)) ↦ Subtype.ext ?_)
  have h : f.hom.hom (V.obj.ρ g x) = W.obj.ρ g (f.hom.hom x) :=
    Rep.hom_comm_apply f.hom g x
  have hnat :
      (Representation.invariantsMapEquivConjugate W.obj.ρ g U
        (((invariantsFunctor A U).map f).hom x) : W.obj) =
        Subtype.val (((invariantsFunctor A (U.map (MulAut.conj g))).map f).hom
          (Representation.invariantsMapEquivConjugate V.obj.ρ g U x)) := by
    simpa only [Representation.invariantsMapEquivConjugate_apply,
      coe_invariantsFunctor_map_hom_apply] using h.symm
  exact hnat

end SmoothRep

end TauCeti
