/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Trivial
public import TauCeti.RepresentationTheory.Smooth.Induction.Exact
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Frobenius reciprocity on `Ext` of smooth representations

Let `U` be an open subgroup of a topological group `G` with separately continuous multiplication,
`A` a commutative ring and `V` a smooth representation of `G` over `A`. The permutation
representation `A[G ⧸ U]` is compactly induced from the trivial representation of `U`. Compact
induction from `U` and restriction to `U` are exact and adjoint, so `Extⁿ(A[G ⧸ U], V)` over `G` is
`Extⁿ(A, V)` over `U`. The subgroup `U` need not be compact.

## Main definitions

* `OpenSubgroup.extOfMulActionQuotientEquiv`: the isomorphism
  `Extⁿ(A[G ⧸ U], V) ≃ₗ[A] Extⁿ(A, V)`, over `G` on the left and over `U` on the right.

## Main results

* `OpenSubgroup.extOfMulActionQuotientEquiv_apply`: its value, by the adjunction on `Ext`.
* `OpenSubgroup.extOfMulActionQuotientEquiv_mk₀`: its value in degree zero.
* `OpenSubgroup.extOfMulActionQuotientEquiv_comp_mk₀`: it is natural in `V`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity for compact induction).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w w' u v

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (U : OpenSubgroup G)

-- These two instances need the public import of `Smooth.Induction.Exact`: with a private import,
-- instance search in this file does not find them.
attribute [local instance] OpenSubgroup.preservesFiniteLimits_cIndFunctor_openSubgroup
  OpenSubgroup.preservesFiniteColimits_cIndFunctor_openSubgroup

variable [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- **Frobenius reciprocity on `Ext`**: for an open subgroup `U` of `G` and a smooth representation
`V` of `G`, the `A`-linear isomorphism from `Extⁿ(A[G ⧸ U], V)` over `G` to `Extⁿ(A, V)`
over `U`. -/
noncomputable def _root_.OpenSubgroup.extOfMulActionQuotientEquiv
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))] :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      Ext.{w'} (of (trivial A (U : Subgroup G) (ULift.{v} A))) ((resFunctor.{max u v} A
        (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ : (U : Subgroup G) →ₜ* G)).obj V) n :=
  (extLinearEquivOfIso A (cIndTrivialIso A U).symm (Iso.refl V) n).trans
    ((cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extLinearEquiv A)

/-- The isomorphism `OpenSubgroup.extOfMulActionQuotientEquiv` uses
`c-Ind_U^G A ≅ A[G ⧸ U]` and the adjunction on `Ext`. -/
theorem _root_.OpenSubgroup.extOfMulActionQuotientEquiv_apply
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))]
    (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    OpenSubgroup.extOfMulActionQuotientEquiv.{w, w'} U V n x =
      (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv
        ((Ext.mk₀ (cIndTrivialIso A U).hom).comp x (zero_add n)) := by
  have h : extLinearEquivOfIso A (cIndTrivialIso A U).symm (Iso.refl V) n x =
      (Ext.mk₀ (cIndTrivialIso A U).hom).comp x (zero_add n) := by
    rw [extLinearEquivOfIso_apply, Iso.refl_hom, Ext.comp_mk₀_id, Iso.symm_inv]
  exact congrArg (cIndResAdjunction.{u, v, max u v} (A := A) U.isOpen).extEquiv h

/-- **Frobenius reciprocity on `Ext` in degree zero**: the class of `f : A[G ⧸ U] ⟶ V` goes to the
class of the composite of `f` with the embedding of `A` in `c-Ind_U^G A ≅ A[G ⧸ U]` at the identity
coset. -/
@[simp]
theorem _root_.OpenSubgroup.extOfMulActionQuotientEquiv_mk₀
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))]
    (f : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    OpenSubgroup.extOfMulActionQuotientEquiv.{w, w'} U V 0 (Ext.mk₀ f) =
      Ext.mk₀ (cIndUnit.{u, v, max u v} U.isOpen _ ≫ (resFunctor.{max u v} A
        (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ : (U : Subgroup G) →ₜ* G)).map
          ((cIndTrivialIso A U).hom ≫ f)) := by
  rw [OpenSubgroup.extOfMulActionQuotientEquiv_apply, Ext.mk₀_comp_mk₀, Adjunction.extEquiv_mk₀,
    cIndResAdjunction_homEquiv_apply]

/-- Frobenius reciprocity on `Ext` is natural in the representation `V` of `G`. -/
theorem _root_.OpenSubgroup.extOfMulActionQuotientEquiv_comp_mk₀
    [HasExt.{w'} (SmoothRep.{max u v} A (U : Subgroup G))] {W : SmoothRep.{max u v} A G}
    (f : V ⟶ W) (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    OpenSubgroup.extOfMulActionQuotientEquiv.{w, w'} U W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (OpenSubgroup.extOfMulActionQuotientEquiv.{w, w'} U V n x).comp
        (Ext.mk₀ ((resFunctor.{max u v} A
        (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ : (U : Subgroup G) →ₜ* G)).map f))
        (add_zero n) := by
  rw [OpenSubgroup.extOfMulActionQuotientEquiv_apply,
    OpenSubgroup.extOfMulActionQuotientEquiv_apply,
    ← Ext.comp_assoc_of_third_deg_zero, Adjunction.extEquiv_naturality_right₀]

end TauCeti.SmoothRep
