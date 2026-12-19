/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Head
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
public import TauCeti.CategoryTheory.Abelian.Projective.SimpleHead

/-!
# Maps between proper standards

The comparison induces an additive Hom equivalence for targets with strictly lower
radical. The simple head detects maps to a proper standard from all labels outside
its strict lower set. This gives a ring isomorphism on endomorphisms without a
finite-length or splitness assumption. As for `standardHeadEndHom`, the ring map
comes from `IsEssentialEpi.simpleHeadEndHom`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  (D : LabelledCovers.{u, v} R I) (i : I)

section Lift

variable (N : ModuleCat.{v} R)
  (h : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R N)))

/-- Descent along the comparison to a target with strictly lower radical. -/
noncomputable def properStandardLift (g : standardQuotient D.P i ⟶ N) :
    properStandard D i ⟶ N :=
  (existsUnique_properStandardπ_comp_eq D i h g).choose

/-- Precomposing a descended morphism recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem properStandardπ_lift (g : standardQuotient D.P i ⟶ N) :
    properStandardπ D i ≫ properStandardLift D i N h g = g :=
  (existsUnique_properStandardπ_comp_eq D i h g).choose_spec.1

/-- Precomposition with the comparison is an additive equivalence on Hom groups
when the radical of the target is supported strictly below the label. -/
noncomputable def properStandardHomEquiv :
    (properStandard D i ⟶ N) ≃+ (standardQuotient D.P i ⟶ N) where
  toFun f := properStandardπ D i ≫ f
  invFun := properStandardLift D i N h
  left_inv _ := (cancel_epi (properStandardπ D i)).1 (properStandardπ_lift D i N h _)
  right_inv := properStandardπ_lift D i N h
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

/-- The forward Hom equivalence is precomposition. -/
@[simp]
theorem properStandardHomEquiv_apply (f : properStandard D i ⟶ N) :
    properStandardHomEquiv D i N h f = properStandardπ D i ≫ f := by
  rfl

/-- The inverse Hom equivalence is descent. -/
@[simp]
theorem properStandardHomEquiv_symm_apply (g : standardQuotient D.P i ⟶ N) :
    (properStandardHomEquiv D i N h).symm g = properStandardLift D i N h g := by
  rfl

/-- Descent commutes with postcomposition between admissible targets. -/
theorem properStandardLift_comp {M : ModuleCat.{v} R}
    (hM : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R M)))
    (f : standardQuotient D.P i ⟶ N) (g : N ⟶ M) :
    properStandardLift D i N h f ≫ g = properStandardLift D i M hM (f ≫ g) := by
  apply (cancel_epi (properStandardπ D i)).1
  simp

end Lift

/-- A map from a standard to a proper standard vanishes if it induces zero on the
target head and the source label is not strictly lower. -/
theorem eq_zero_of_comp_properStandardHead {j : I} (hji : ¬ j < i)
    {f : standardQuotient D.P j ⟶ properStandard D i} (hf : f ≫ properStandardHead D i = 0) :
    f = 0 := by
  have h := supportedOn_jacobson_properStandard D i
  rw [← ker_properStandardHead] at h
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (properStandardHead D i))
    f hf
  have hz := (D.supportedOn_iff _ _).1 h j hji (standardQuotientπ D.P j ≫ g)
  have hg0 : g = 0 := (comp_eq_zero_iff_of_epi (standardQuotientπ D.P j)).1 hz
  rw [← hg, hg0, zero_comp]

/-- Every nonzero map from a standard to a proper standard at a different label
strictly increases the label, even for preorders. -/
theorem lt_of_standardQuotient_hom_properStandard_ne_zero {j : I} (hne : j ≠ i)
    {f : standardQuotient D.P j ⟶ properStandard D i} (hf : f ≠ 0) : j < i := by
  by_contra hji
  apply hf
  exact eq_zero_of_comp_properStandardHead D i hji
    (hom_standardQuotient_simple_eq_zero D j hne (f ≫ properStandardHead D i))

/-- The proper standards in a stratum are pairwise Hom-orthogonal. More generally
every nonzero map between distinct labels strictly increases the label. -/
theorem lt_of_properStandard_hom_ne_zero {j : I} (hne : j ≠ i)
    {f : properStandard D j ⟶ properStandard D i} (hf : f ≠ 0) : j < i :=
  lt_of_standardQuotient_hom_properStandard_ne_zero D i hne
    (mt (comp_eq_zero_iff_of_epi (properStandardπ D j)).1 hf)

/-- The action of endomorphisms of the proper standard on its simple head. -/
noncomputable def properStandardHeadEndHom : End (properStandard D i) →+* End (D.L i) :=
  (isEssentialEpi_properStandardHead D i).simpleHeadEndHom

/-- The head projection intertwines an endomorphism with its action on the head. -/
@[reassoc (attr := simp)]
theorem properStandardHead_properStandardHeadEndHom_asHom (f : End (properStandard D i)) :
    properStandardHead D i ≫ (properStandardHeadEndHom D i f).asHom =
      f.asHom ≫ properStandardHead D i :=
  (isEssentialEpi_properStandardHead D i).comp_simpleHeadEndHom f

/-- Endomorphisms of a proper standard act faithfully on its head. -/
theorem properStandardHeadEndHom_injective :
    Function.Injective (properStandardHeadEndHom D i) := by
  rw [properStandardHeadEndHom, injective_iff_map_eq_zero]
  intro f hf
  apply End.ext
  rw [End.zero_asHom, ← comp_eq_zero_iff_of_epi (properStandardπ D i)]
  apply eq_zero_of_comp_properStandardHead D i (lt_irrefl i)
  rwa [Category.assoc, comp_eq_zero_iff_of_epi,
    ← (isEssentialEpi_properStandardHead D i).simpleHeadEndHom_eq_zero_iff_comp_eq_zero]

/-- Every endomorphism of the simple head acts on the proper standard. -/
theorem properStandardHeadEndHom_surjective :
    Function.Surjective (properStandardHeadEndHom D i) := by
  apply (isEssentialEpi_properStandardHead D i).simpleHeadEndHom_surjective_of_lift
  intro g
  obtain ⟨f, rfl⟩ := standardHeadEndHom_surjective D i le_rfl g
  refine ⟨End.of (properStandardLift D i _ (supportedOn_jacobson_properStandard D i)
    (f.asHom ≫ properStandardπ D i)), ?_⟩
  apply (cancel_epi (properStandardπ D i)).1
  simp

/-- The head identifies the endomorphism ring of a proper standard with that of
its labelled simple. In particular no commutativity of the division ring is needed. -/
noncomputable def properStandardHeadEndEquiv : End (properStandard D i) ≃+* End (D.L i) :=
  RingEquiv.ofBijective (properStandardHeadEndHom D i)
    ⟨properStandardHeadEndHom_injective D i, properStandardHeadEndHom_surjective D i⟩

/-- The two endomorphisms correspond via the head projection. -/
@[reassoc (attr := simp)]
theorem properStandardHead_properStandardHeadEndEquiv_asHom (f : End (properStandard D i)) :
    properStandardHead D i ≫ (properStandardHeadEndEquiv D i f).asHom =
      f.asHom ≫ properStandardHead D i :=
  properStandardHead_properStandardHeadEndHom_asHom D i f

/-- Every nonzero endomorphism of a proper standard is invertible. -/
theorem isIso_of_properStandard_end_ne_zero (f : properStandard D i ⟶ properStandard D i)
    (hf : f ≠ 0) : IsIso f := by
  let e := properStandardHeadEndEquiv D i
  have h : e (End.of f) ≠ 0 := e.map_ne_zero_iff.mpr (fun hz ↦ hf (congrArg End.asHom hz))
  have hu : IsUnit (e (End.of f)) := isUnit_iff_ne_zero.mpr h
  exact (isUnit_iff_isIso (End.of f)).1 (by simpa using hu.map e.symm)

end TauCeti.StratifiedAlgebras
