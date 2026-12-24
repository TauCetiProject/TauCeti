/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Reflection
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Standard modules as projective covers on lower sets

The standard module at `i` is projective in the Serre subcategory supported at labels
`j ≤ i` for any relation. If `i ≤ i`, its head map is a projective cover there.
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

-- The bundles keep their carriers definitionally so that a morphism in the lower
-- category has the original module morphism as its underlying map.
/-- The standard module as an object in the full subcategory supported at labels `j ≤ i`. -/
noncomputable abbrev standardInLower : (D.supportedOn {j | j ≤ i}).FullSubcategory :=
  ⟨standardQuotient D.P i, supportedOn_standardQuotient D i⟩

@[simp]
theorem standardInLower_obj : (standardInLower D i).obj = standardQuotient D.P i := rfl

/-- The standard module is projective among modules supported at labels `j ≤ i`. -/
instance : Projective (standardInLower D i) := by
  let P := fun j : {j // ¬j ≤ i} ↦ D.P j
  refine Projective.of_iso ?_ ((Module.traceQuotientReflector P).projective_obj (D.P i))
  exact (D.supportedOn {j | j ≤ i}).isoMk
    (eqToIso (Module.traceQuotientReflector_obj_obj P (D.P i)))

variable (hi : i ≤ i)

/-- The labelled simple viewed in its lower support category. -/
abbrev simpleInLower : (D.supportedOn {j | j ≤ i}).FullSubcategory :=
  ⟨D.L i, (D.supportedOn_simple_iff _ i).2 hi⟩

@[simp]
theorem simpleInLower_obj : (simpleInLower D i hi).obj = D.L i := rfl

instance : Simple (simpleInLower D i hi) := by
  let Q := D.supportedOn {j | j ≤ i}
  have := Q.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Simple (Q.ι.obj (simpleInLower D i hi)) := by
    rw [ObjectProperty.ι_obj, simpleInLower_obj]
    infer_instance
  exact Q.ι.simple_of_simple_obj _

/-- The standard head map in the lower support category. -/
noncomputable def standardHeadInLower : standardInLower D i ⟶ simpleInLower D i hi :=
  ObjectProperty.homMk (standardHead D i hi)

@[simp]
theorem standardHeadInLower_hom :
    (standardHeadInLower D i hi).hom = standardHead D i hi := by
  rw [standardHeadInLower, ObjectProperty.homMk_hom]

instance : Epi (standardHeadInLower D i hi) := by
  apply (D.supportedOn {j | j ≤ i}).ι.epi_of_epi_map
  rw [ObjectProperty.ι_map, standardHeadInLower_hom]
  infer_instance

/-- The map from the standard to its labelled simple is an essential epimorphism in the
lower support category. Together with projectivity this makes it a projective cover there. -/
theorem isEssentialEpi_standardHeadInLower :
    IsEssentialEpi (standardHeadInLower D i hi) := by
  let Q := D.supportedOn {j | j ≤ i}
  have := Q.preservesEpimorphisms_ι_of_isNormalMonoCategory
  refine ⟨inferInstance, ?_⟩
  intro X f hf
  have h := Q.ι.map_epi (f ≫ standardHeadInLower D i hi)
  rw [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom, standardHeadInLower_hom] at h
  apply Q.ι.epi_of_epi_map
  rw [ObjectProperty.ι_map]
  exact (isEssentialEpi_standardHead D i hi).epi_of_epi_comp f.hom h

/-- A standard endomorphism is invertible exactly when it survives projection to the head.
This holds without a finite-length hypothesis. -/
theorem isIso_iff_comp_standardHead_ne_zero
    (f : standardQuotient D.P i ⟶ standardQuotient D.P i) :
    IsIso f ↔ f ≫ standardHead D i hi ≠ 0 := by
  let Q := D.supportedOn {j | j ≤ i}
  let g : standardInLower D i ⟶ standardInLower D i := ObjectProperty.homMk f
  calc
    IsIso f ↔ IsIso g := ObjectProperty.isIso_hom_iff g
    _ ↔ g ≫ standardHeadInLower D i hi ≠ 0 :=
      (isEssentialEpi_standardHeadInLower D i hi).isIso_iff_comp_ne_zero g
    _ ↔ f ≫ standardHead D i hi ≠ 0 := by
      refine not_congr (Q.ι.map_eq_zero_iff.symm.trans ?_)
      simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
        standardHeadInLower_hom, g, ObjectProperty.homMk_hom]

section Multiplicity

variable [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]

include hi in
/-- **Division-endomorphism criterion** (Dlab–Ringel, Lemma 1.6(i)–(ii)).
Every nonzero endomorphism of a finite-length standard module is invertible if and only if
its head occurs exactly once as a composition factor. -/
theorem forall_isIso_of_ne_zero_iff_jordanHolderMultiplicity_eq_one :
    (∀ f : standardQuotient D.P i ⟶ standardQuotient D.P i, f ≠ 0 → IsIso f) ↔
      jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) = 1 := by
  let K := LinearMap.ker (standardHead D i hi).hom
  let M := ModuleCat.of R K
  let k : M ⟶ standardQuotient D.P i := ModuleCat.ofHom K.subtype
  have hk : Mono k := (ModuleCat.mono_iff_injective k).2 K.injective_subtype
  have hM := (D.supportedOn {j | j ≤ i}).prop_of_mono k (supportedOn_standardQuotient D i)
  have hcount : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) =
      jordanHolderMultiplicity R M (D.L i) + 1 := by
    rw [jordanHolderMultiplicity_standardQuotient D i hi, ← ker_standardHead D i hi]
  simp only [hcount, Nat.add_eq_right]
  rw [← not_ne_iff, jordanHolderMultiplicity_ne_zero_iff_exists_standardQuotient_hom D i hM]
  constructor
  · rintro h ⟨f, hf⟩
    have hne : f ≫ k ≠ 0 := mt (comp_eq_zero_iff_of_mono k).1 hf
    apply (isIso_iff_comp_standardHead_ne_zero D i hi _).1 (h _ hne)
    have hk0 : k ≫ standardHead D i hi = 0 :=
      ModuleCat.hom_ext (LinearMap.comp_ker_subtype _)
    rw [Category.assoc, hk0, Limits.comp_zero]
  · intro h f hf
    apply (isIso_iff_comp_standardHead_ne_zero D i hi f).2
    intro e
    obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (standardHead D i hi)) f e
    have hne : g ≠ 0 := by
      intro hz
      apply hf
      rw [← hg, hz, Limits.zero_comp]
    exact h ⟨g, hne⟩

end Multiplicity

end TauCeti.StratifiedAlgebras
