/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.StandardCover

/-!
# Division endomorphisms of standard modules

The action of an endomorphism of a standard module on its simple head defines a surjective
ring homomorphism. Its kernel consists exactly of the nonunits. For finite-length standards
the map is an isomorphism precisely when the head has multiplicity one.

The family predicate `HasDivisionStandardEnds` is the endomorphism condition in the
module-theoretic definition of quasiheredity. It makes sense independently of any flag
condition, also when different simple labels belong to the same stratum.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- The division condition on standard endomorphisms, without a splitness assumption. -/
def HasDivisionStandardEnds : Prop :=
  ∀ i, (¬ IsZero (standardQuotient D.P i)) ∧
    ∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f

variable [@Std.Refl I (· ≤ ·)]

private noncomputable def headAction (f : End (standardQuotient D.P i)) : End (D.L i) :=
  End.of (ModuleCat.ofHom (((D.cover i).homEquivOfIsSemisimpleModule ℕ).symm
    (standardQuotientπ D.P i ≫ f.asHom ≫ standardHead D i).hom))

private theorem headAction_spec (f : End (standardQuotient D.P i)) :
    standardHead D i ≫ (headAction D i f).asHom = f.asHom ≫ standardHead D i := by
  rw [← cancel_epi (standardQuotientπ D.P i), ← Category.assoc, standardQuotientπ_standardHead]
  exact ModuleCat.hom_ext ((D.cover i).homEquivOfIsSemisimpleModule_symm_comp (k := ℕ) _)

/-- The action of endomorphisms of the standard module on its simple head. -/
noncomputable def standardHeadEndHom : End (standardQuotient D.P i) →+* End (D.L i) where
  toFun := headAction D i
  map_zero' := by
    apply End.ext
    rw [← cancel_epi (standardHead D i), headAction_spec]
    simp
  map_one' := by
    apply End.ext
    rw [← cancel_epi (standardHead D i), headAction_spec]
    simp
  map_add' f g := by
    apply End.ext
    rw [← cancel_epi (standardHead D i), headAction_spec]
    simp [Preadditive.comp_add, Preadditive.add_comp, headAction_spec]
  map_mul' f g := by
    apply End.ext
    rw [← cancel_epi (standardHead D i), headAction_spec, End.mul_asHom, End.mul_asHom,
      ← Category.assoc, headAction_spec]
    simp only [Category.assoc, headAction_spec]

/-- Projection to the simple head intertwines the two actions. -/
@[reassoc (attr := simp)]
theorem standardHead_standardHeadEndHom_asHom (f : End (standardQuotient D.P i)) :
    standardHead D i ≫ (standardHeadEndHom D i f).asHom = f.asHom ≫ standardHead D i :=
  headAction_spec D i f

/-- Every endomorphism of the simple lifts to the standard, by projectivity in the lower
support category. -/
theorem standardHeadEndHom_surjective : Function.Surjective (standardHeadEndHom D i) := by
  intro g
  have := (isEssentialEpi_standardHeadInLower D i).epi
  let a : standardInLower D i ⟶ simpleInLower D i :=
    ObjectProperty.homMk (standardHead D i ≫ g.asHom)
  obtain ⟨f, hf⟩ := Projective.factors a (standardHeadInLower D i)
  refine ⟨End.of f.hom, End.ext ((cancel_epi (standardHead D i)).1 ?_)⟩
  rw [standardHead_standardHeadEndHom_asHom]
  exact congrArg InducedCategory.Hom.hom hf

/-- The kernel of the action on the head consists of the nonunits. -/
theorem standardHeadEndHom_eq_zero_iff (f : End (standardQuotient D.P i)) :
    standardHeadEndHom D i f = 0 ↔ ¬ IsUnit f := by
  rw [isUnit_iff_isIso, isIso_iff_comp_standardHead_ne_zero, not_ne_iff,
    ← standardHead_standardHeadEndHom_asHom, comp_eq_zero_iff_of_epi]
  exact ⟨fun h ↦ congrArg End.asHom h, fun h ↦ End.ext h⟩

section Multiplicity

variable [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]

/-- The action on the head is faithful precisely when the head occurs only once. -/
theorem standardHeadEndHom_injective_iff :
    Function.Injective (standardHeadEndHom D i) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  rw [injective_iff_map_eq_zero, ← forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one]
  constructor
  · intro h f hf
    by_contra hn
    have hz := (standardHeadEndHom_eq_zero_iff D i (End.of f)).2
      (mt (isUnit_iff_isIso _).1 hn)
    exact hf (congrArg End.asHom (h _ hz))
  · intro h f hf
    apply End.ext
    by_contra hne
    exact (standardHeadEndHom_eq_zero_iff D i f).1 hf
      ((isUnit_iff_isIso f).2 (h f.asHom hne))

/-- The standard and its simple head have canonically isomorphic endomorphism rings under
the multiplicity-one hypothesis. -/
@[expose]
noncomputable def standardHeadEndEquiv
    (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1) :
    End (standardQuotient D.P i) ≃+* End (D.L i) :=
  RingEquiv.ofBijective (standardHeadEndHom D i)
    ⟨(standardHeadEndHom_injective_iff D i).2 h, standardHeadEndHom_surjective D i⟩

/-- The canonical isomorphism acts by the homomorphism induced on heads. -/
@[simp]
theorem standardHeadEndEquiv_apply
    (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1)
    (f : End (standardQuotient D.P i)) :
    standardHeadEndEquiv D i h f = standardHeadEndHom D i f :=
  rfl

end Multiplicity

/-- For finite-length standards the division condition amounts to ones on the diagonal
of the composition multiplicity matrix. -/
theorem hasDivisionStandardEnds_iff_jordanHolderMultiplicity_eq_one
    [∀ i, IsNoetherian R (standardQuotient D.P i)]
    [∀ i, IsArtinian R (standardQuotient D.P i)] :
    HasDivisionStandardEnds D ↔
      ∀ i, jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  refine forall_congr' fun i ↦ ?_
  rw [← forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one D i]
  exact and_iff_right fun h ↦ Simple.not_isZero (D.L i)
    (IsZero.of_epi_eq_zero (standardHead D i) (h.eq_of_src _ _))

end TauCeti.StratifiedAlgebras
