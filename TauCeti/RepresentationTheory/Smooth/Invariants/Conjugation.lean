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

`TauCeti.SmoothRep.invariantsConjLinearEquiv_naturality` expresses naturality of the
linear equivalence `Representation.invariantsConjLinearEquiv` given by the action of a group
element.
-/

public section

open CategoryTheory

namespace TauCeti

namespace SmoothRep

universe u v

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

/-- The conjugation equivalences on subgroup invariants are natural in smooth representation
morphisms: restricting `f` and then acting by `g` equals acting by `g` and then restricting `f`
to the conjugate subgroup. -/
@[reassoc]
theorem invariantsConjLinearEquiv_naturality {V W : SmoothRep A G} (f : V ⟶ W)
    (g : G) (U : Subgroup G) :
    (invariantsFunctor A U).map f ≫
        (Representation.invariantsConjLinearEquiv W.obj.ρ U g).toModuleIso.hom =
      (Representation.invariantsConjLinearEquiv V.obj.ρ U g).toModuleIso.hom ≫
        (invariantsFunctor A (U.map (MulAut.conj g))).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun
    (x : Representation.invariants (V.obj.ρ.comp U.subtype)) ↦ Subtype.ext ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  -- State the values in the underlying representation so both computation lemmas match.
  change (W.obj.ρ.invariantsConjLinearEquiv U g
    (((invariantsFunctor A U).map f).hom x) : W.obj) =
    Subtype.val (((invariantsFunctor A (U.map (MulAut.conj g))).map f).hom
      (V.obj.ρ.invariantsConjLinearEquiv U g x))
  simpa only [Representation.invariantsConjLinearEquiv_apply,
    coe_invariantsFunctor_map_hom_apply] using (Rep.hom_comm_apply f.hom g x).symm

end SmoothRep

end TauCeti
