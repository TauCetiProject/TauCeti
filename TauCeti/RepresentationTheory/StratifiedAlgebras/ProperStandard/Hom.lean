/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Head
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.End
public import TauCeti.CategoryTheory.Abelian.Projective.SimpleHead
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Maps between proper standards

The comparison induces an additive Hom equivalence for targets with strictly lower
radical. The simple head detects maps to a proper standard from modules filtered
by quotients of projectives outside its strict lower set. In particular it detects
maps from standards at those labels. This gives a ring isomorphism on endomorphisms
without a finite-length or splitness assumption. As for `standardHeadEndHom`, the
ring map comes from `IsEssentialEpi.simpleHeadEndHom`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  (D : LabelledCovers.{u, v} R I) (i : I)

section Lift

variable (N : ModuleCat.{v} R)
  (h : D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R N)))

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

/-- The head detects maps to the proper standard from any module filtered by quotients
of labelled projectives outside the strictly lower strata. Different factors can use the
same projective, and zero factors need no tests. -/
theorem eq_zero_of_comp_properStandardHead_of_hasFiniteFlag
    {E : ExactStructure (ModuleCat.{v} R)} {J : Type*} {W : J → ModuleCat.{v} R} {s : Set J}
    {M : ModuleCat.{v} R} (hM : E.hasFiniteFlag (ObjectProperty.ofObjOn W s) M)
    (label : J → I) (hs : ∀ j ∈ s, ¬ IsZero (W j) → ¬ label j < i)
    (hq : ∀ j ∈ s, ¬ IsZero (W j) → ∃ q : D.P (label j) ⟶ W j, Epi q)
    {f : M ⟶ properStandard D i} (hf : f ≫ properStandardHead D i = 0) : f = 0 := by
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (properStandardHead D i))
    f hf
  have hr := supportedOn_jacobson_properStandard D i
  rw [← ker_properStandardHead] at hr
  have hg0 : g = 0 := hM.hom_eq_zero_of_quotients (P := fun j ↦ D.P (label j)) hq
    (fun j hj hn ↦ (D.supportedOn_iff _ _).mp hr (label j) (hs j hj hn)) g
  rw [← hg, hg0, zero_comp]

/-- A map from a standard to a proper standard vanishes if it induces zero on the
target head and the source label is not strictly lower. -/
theorem eq_zero_of_comp_properStandardHead {j : I} (hji : ¬ j < i)
    {f : standardQuotient D.P j ⟶ properStandard D i} (hf : f ≫ properStandardHead D i = 0) :
    f = 0 := by
  refine eq_zero_of_comp_properStandardHead_of_hasFiniteFlag D i
    (filteredBy_apply (L := standardQuotient D.P) (Set.mem_singleton j)) id ?_
    (fun k _ _ ↦ ⟨standardQuotientπ D.P k, inferInstance⟩) hf
  intro k hk _
  rwa [Set.mem_singleton_iff.mp hk]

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

private theorem simpleHeadEndHom_properStandard_injective :
    Function.Injective (isEssentialEpi_properStandardHead D i).simpleHeadEndHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply End.ext
  rw [End.zero_asHom, ← comp_eq_zero_iff_of_epi (properStandardπ D i)]
  apply eq_zero_of_comp_properStandardHead D i (lt_irrefl i)
  rwa [Category.assoc, comp_eq_zero_iff_of_epi,
    ← (isEssentialEpi_properStandardHead D i).simpleHeadEndHom_eq_zero_iff_comp_eq_zero]

private theorem simpleHeadEndHom_properStandard_surjective :
    Function.Surjective (isEssentialEpi_properStandardHead D i).simpleHeadEndHom := by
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
  RingEquiv.ofBijective (isEssentialEpi_properStandardHead D i).simpleHeadEndHom
    ⟨simpleHeadEndHom_properStandard_injective D i, simpleHeadEndHom_properStandard_surjective D i⟩

/-- The two endomorphisms correspond via the head projection. -/
@[reassoc (attr := simp)]
theorem properStandardHead_properStandardHeadEndEquiv_asHom (f : End (properStandard D i)) :
    properStandardHead D i ≫ (properStandardHeadEndEquiv D i f).asHom =
      f.asHom ≫ properStandardHead D i :=
  (isEssentialEpi_properStandardHead D i).comp_simpleHeadEndHom f

/-- Every nonzero endomorphism of a proper standard is invertible. -/
theorem isIso_of_properStandard_end_ne_zero (f : properStandard D i ⟶ properStandard D i)
    (hf : f ≠ 0) : IsIso f := by
  let e := properStandardHeadEndEquiv D i
  have h : e (End.of f) ≠ 0 := by
    apply e.map_ne_zero_iff.mpr
    rw [Ne, End.ext_iff, End.zero_asHom]
    exact hf
  have hu : IsUnit (e (End.of f)) := isUnit_iff_ne_zero.mpr h
  exact (isUnit_iff_isIso (End.of f)).1 (by simpa using hu.map e.symm)

/-- Every nonzero map from the standard to its proper standard has the same kernel. -/
theorem ker_eq_properStandardKernel_of_ne_zero
    {q : standardQuotient D.P i ⟶ properStandard D i} (hq : q ≠ 0) :
    LinearMap.ker q.hom = properStandardKernel D i := by
  obtain ⟨f, hf, -⟩ := existsUnique_properStandardπ_comp_eq D i
    (supportedOn_jacobson_properStandard D i) q
  have := isIso_of_properStandard_end_ne_zero D i f
    (fun h ↦ hq (by rw [← hf, h, comp_zero]))
  rw [← hf, ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot _
    ((ModuleCat.mono_iff_ker_eq_bot f).mp inferInstance), ker_properStandardπ]

end TauCeti.StratifiedAlgebras
