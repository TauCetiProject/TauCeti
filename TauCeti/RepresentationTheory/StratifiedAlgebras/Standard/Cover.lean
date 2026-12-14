/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Standard modules as projective covers on lower sets

The standard module at `i` is projective in the Serre subcategory supported at labels
`j ≤ i` for any relation. For a reflexive relation its head map is a projective cover there.
An endomorphism is then invertible exactly when its composite with the head map is nonzero.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  Lemma 1.6(i)–(ii). We prove the division criterion over an arbitrary ring with labelled
  covers, requiring finite length only for the standard module in question.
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

/-- The standard module is projective among modules supported at labels `j ≤ i`. -/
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
noncomputable def standardHeadInLower : standardInLower D i ⟶ simpleInLower D i :=
  ObjectProperty.homMk (standardHead D i)

@[simp]
theorem standardHeadInLower_hom : (standardHeadInLower D i).hom = standardHead D i := by
  simp [standardHeadInLower]

instance : Epi (standardHeadInLower D i) := by
  apply (D.supportedOn {j | j ≤ i}).ι.epi_of_epi_map
  rw [ObjectProperty.ι_map, standardHeadInLower_hom]
  infer_instance

/-- The map from the standard to its labelled simple is an essential epimorphism in the
lower support category. Together with projectivity this makes it a projective cover there. -/
theorem isEssentialEpi_standardHeadInLower : IsEssentialEpi (standardHeadInLower D i) := by
  let Q := D.supportedOn {j | j ≤ i}
  have := Q.preservesEpimorphisms_ι_of_isNormalMonoCategory
  refine ⟨inferInstance, ?_⟩
  intro X f hf
  have h := Q.ι.map_epi (f ≫ standardHeadInLower D i)
  rw [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
    standardHeadInLower_hom] at h
  apply Q.ι.epi_of_epi_map
  rw [ObjectProperty.ι_map]
  exact (isEssentialEpi_standardHead D i).epi_of_epi_comp f.hom h

/-- A standard endomorphism is invertible exactly when it survives projection to the head.
This holds without a finite-length hypothesis. -/
theorem isIso_iff_comp_standardHead_ne_zero
    (f : standardQuotient D.P i ⟶ standardQuotient D.P i) :
    IsIso f ↔ f ≫ standardHead D i ≠ 0 := by
  let Q := D.supportedOn {j | j ≤ i}
  let g : standardInLower D i ⟶ standardInLower D i := ObjectProperty.homMk f
  have h := (isIso_iff_of_reflects_iso g Q.ι).trans
    ((isEssentialEpi_standardHeadInLower D i).isIso_iff_comp_ne_zero g)
  simpa only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom, g,
    ObjectProperty.homMk_hom, standardHeadInLower_hom] using
    h.trans (not_congr Q.ι.map_eq_zero_iff.symm)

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

/-- **Division-endomorphism criterion** (Dlab–Ringel, Lemma 1.6(i)–(ii)).
Every nonzero endomorphism of a finite-length standard module is invertible if and only if
its head occurs exactly once as a composition factor. -/
theorem forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one :
    (∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  let K := LinearMap.ker (standardHead D i).hom
  let M := ModuleCat.of R K
  let k : M ⟶ standardQuotient D.P i := ModuleCat.ofHom K.subtype
  have hk : Mono k := (ModuleCat.mono_iff_injective k).2 K.injective_subtype
  have hM := (D.supportedOn {j | j ≤ i}).prop_of_mono k (supportedOn_standardQuotient D i)
  have hcount : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) =
      jordanHolderMultiplicity R M (D.L i) + 1 := by
    rw [jordanHolderMultiplicity_standardQuotient, ← ker_standardHead]
  simp only [hcount, Nat.add_eq_right]
  rw [← not_ne_iff, jordanHolderMultiplicity_ne_zero_iff_exists_standardQuotient_hom D i hM]
  constructor
  · rintro h ⟨f, hf⟩
    have hne : f ≫ k ≠ 0 := mt (comp_eq_zero_iff_of_mono k).1 hf
    apply (isIso_iff_comp_standardHead_ne_zero D i _).1 (h _ hne)
    have hk0 : k ≫ standardHead D i = 0 :=
      ModuleCat.hom_ext (LinearMap.comp_ker_subtype _)
    rw [Category.assoc, hk0, Limits.comp_zero]
  · intro h f hf
    apply (isIso_iff_comp_standardHead_ne_zero D i f).2
    intro e
    obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (standardHead D i)) f e
    have hne : g ≠ 0 := by
      intro hz
      apply hf
      rw [← hg, hz, Limits.zero_comp]
    exact h ⟨g, hne⟩

end Multiplicity

end TauCeti.StratifiedAlgebras
