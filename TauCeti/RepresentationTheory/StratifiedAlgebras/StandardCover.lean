/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.StandardHead
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Support
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Standard modules as projective covers on lower sets

The standard module at `i` is projective in the Serre subcategory supported at labels
`j ≤ i`. Its head map is a projective cover there, so an endomorphism is invertible precisely
when its composite with the head map is nonzero. In particular, for finite-length standards,
the division-endomorphism condition for quasiheredity amounts to multiplicity one for the
corresponding simple. No splitting field is needed.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- The standard module as an object in the full subcategory supported at labels `j ≤ i`. -/
@[expose, implicit_reducible]
noncomputable def standardInLower : (D.supportedOn {j | j ≤ i}).FullSubcategory :=
  ⟨standardQuotient D.P i, supportedOn_standardQuotient D i⟩

@[simp]
theorem standardInLower_obj : (standardInLower D i).obj = standardQuotient D.P i := rfl

/-- In the lower subcategory the standard module is projective: it is the reflection
of the original projective. -/
instance : Projective (standardInLower D i) :=
  (Module.traceQuotientReflector (fun j : {j // ¬j ≤ i} ↦ D.P j)).projective_obj (D.P i)

variable [@Std.Refl I (· ≤ ·)]

/-- The labelled simple viewed in its lower support category. -/
@[expose, implicit_reducible]
def simpleInLower : (D.supportedOn {j | j ≤ i}).FullSubcategory :=
  ⟨D.L i, (D.supportedOn_simple_iff _ i).2 (Std.le_refl i)⟩

@[simp]
theorem simpleInLower_obj : (simpleInLower D i).obj = D.L i := rfl

instance : Simple (simpleInLower D i) := by
  let Q := D.supportedOn {j | j ≤ i}
  have := Q.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Simple (Q.ι.obj (simpleInLower D i)) := D.simple i
  exact Q.ι.simple_of_simple_obj _

/-- The standard head map in the lower support category. -/
@[expose]
noncomputable def standardHeadInLower : standardInLower D i ⟶ simpleInLower D i :=
  ObjectProperty.homMk (standardHead D i)

@[simp]
theorem standardHeadInLower_hom : (standardHeadInLower D i).hom = standardHead D i := rfl

/-- In the lower support category, the head map from the projective standard is a
projective cover. Essentiality follows from that of the underlying module map. -/
theorem isEssentialEpi_standardHeadInLower : IsEssentialEpi (standardHeadInLower D i) := by
  let Q := D.supportedOn {j | j ≤ i}
  have := Q.preservesEpimorphisms_ι_of_isNormalMonoCategory
  refine ⟨Q.ι.epi_of_epi_map (isEssentialEpi_standardHead D i).epi, ?_⟩
  intro X f hf
  exact Q.ι.epi_of_epi_map ((isEssentialEpi_standardHead D i).epi_of_epi_comp f.hom
    (Q.ι.map_epi (f ≫ standardHeadInLower D i)))

/-- A standard endomorphism is invertible exactly when it survives projection to the head.
This holds without a finite-length hypothesis. -/
theorem isIso_iff_comp_standardHead_ne_zero
    (f : standardQuotient D.P i ⟶ standardQuotient D.P i) :
    IsIso f ↔ f ≫ standardHead D i ≠ 0 := by
  constructor
  · intro _ h
    exact Simple.not_isZero (D.L i) (Limits.IsZero.of_epi_eq_zero _ h)
  · intro h
    let Q := D.supportedOn {j | j ≤ i}
    let g : standardInLower D i ⟶ standardInLower D i := ObjectProperty.homMk f
    have : Epi g := Q.ι.epi_of_epi_map
      ((isEssentialEpi_standardHead D i).epi_of_epi_comp f (epi_of_ne_zero_to_simple h))
    have := (isEssentialEpi_standardHeadInLower D i).isIso_of_epi_end g
    exact Q.ι.map_isIso g

section Multiplicity

variable [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]

/-- The diagonal multiplicity counts the head once and all further occurrences in the radical. -/
theorem jordanHolderMultiplicity_standardQuotient :
    jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) =
      jordanHolderMultiplicity R (Module.jacobson R (standardQuotient D.P i)) (D.L i) + 1 := by
  let p := (standardHead D i).hom
  rw [← ker_standardHead, jordanHolderMultiplicity_eq_add_of_exact
    (LinearMap.ker p).subtype p (Submodule.injective_subtype _)
    ((ModuleCat.epi_iff_surjective _).1 inferInstance) (LinearMap.exact_subtype_ker_map p),
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl R _)]

/-- **Division-endomorphism criterion.** Every nonzero endomorphism of the standard module is
invertible if and only if its head occurs exactly once as a composition factor.
Indeed, a further occurrence gives a nonzero map into the radical, and every noninvertible
endomorphism has image in the radical. -/
theorem forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one :
    (∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  let K := LinearMap.ker (standardHead D i).hom
  let M := ModuleCat.of R K
  let k : M ⟶ standardQuotient D.P i := ModuleCat.ofHom K.subtype
  have hk : Mono k := (ModuleCat.mono_iff_injective k).2 K.injective_subtype
  have hM := (D.supportedOn {j | j ≤ i}).prop_of_mono k (supportedOn_standardQuotient D i)
  rw [jordanHolderMultiplicity_standardQuotient, ← ker_standardHead,
    show ∀ n : ℕ, n + 1 = 1 ↔ n = 0 from fun _ ↦ Nat.succ_inj]
  change _ ↔ jordanHolderMultiplicity R M (D.L i) = 0
  rw [← not_ne_iff, jordanHolderMultiplicity_ne_zero_iff_exists_standardQuotient_hom D i hM]
  constructor
  · rintro h ⟨f, hf⟩
    have hne : f ≫ k ≠ 0 := mt (comp_eq_zero_iff_of_mono k).1 hf
    apply (isIso_iff_comp_standardHead_ne_zero D i _).1 (h _ hne)
    have hk0 : k ≫ standardHead D i = 0 := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x ↦ x.property
    rw [Category.assoc, hk0, Limits.comp_zero]
  · intro h f hf
    apply (isIso_iff_comp_standardHead_ne_zero D i f).2
    intro e
    have he : ∀ x, f.hom x ∈ K := fun x ↦ DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x
    let g : standardQuotient D.P i ⟶ M := ModuleCat.ofHom (f.hom.codRestrict K he)
    exact h ⟨g, fun hg ↦ hf ((show f = g ≫ k from rfl).trans (by rw [hg, Limits.zero_comp]))⟩

end Multiplicity

end TauCeti.StratifiedAlgebras
