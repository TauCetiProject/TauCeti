/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import TauCeti.Algebra.Module.ProjectiveCover.CompositionFactor
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.Algebra.Module.Trace.Reflection
public import TauCeti.RepresentationTheory.StratifiedAlgebras.StandardQuotient

/-!
# Simple support and standard quotients

For a family of labelled projective covers, the modules supported on a set of labels form
a Serre class. Membership excludes simple subquotients with labels outside the set. On modules of
finite length this says exactly that the Jordan–Hölder multiplicities outside the set vanish.

For an ordered family the standard quotient is the largest quotient of the covering projective
supported on the lower set of its label. The test for a quotient map requires surjectivity:
for a general map the support condition describes its image.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

namespace LabelledCovers

/-- The Serre class of modules supported on `s`, tested by maps from the projective covers
outside `s`. This definition also applies to modules without a composition series. -/
abbrev supportedOn (s : Set I) : ObjectProperty (ModuleCat.{v} R) :=
  (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ D.P j).rightOrthogonal

/-- A module is supported on `s` if and only if the excluded projectives have no nonzero
maps to it. -/
theorem supportedOn_iff (s : Set I) (M : ModuleCat.{v} R) :
    D.supportedOn s M ↔ ∀ j, j ∉ s → ∀ f : D.P j ⟶ M, f = 0 := by
  rw [supportedOn, ObjectProperty.rightOrthogonal_ofObj_iff]
  exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j j.property⟩

/-- The support test detects precisely the excluded simple subquotients, with no length bound. -/
theorem supportedOn_iff_forall_subquotient (s : Set I) (M : ModuleCat.{v} R) :
    D.supportedOn s M ↔
      ∀ j, (∃ (N : Submodule R M) (q : N →ₗ[R] D.L j), Function.Surjective q) → j ∈ s := by
  rw [D.supportedOn_iff]
  apply forall_congr'
  intro j
  rw [(D.cover j).exists_surjective_submodule_iff_exists_ne_zero]
  constructor
  · rintro h ⟨f, hf⟩
    by_contra hj
    exact hf (congrArg ModuleCat.Hom.hom (h hj (ModuleCat.ofHom f)))
  · intro h hj f
    by_contra hf
    exact hj (h ⟨f.hom, fun e ↦ hf (ModuleCat.hom_ext e)⟩)

/-- The support test on finite-length modules is a composition-factor criterion. -/
theorem supportedOn_iff_jordanHolderMultiplicity (s : Set I) (M : ModuleCat.{v} R)
    [IsNoetherian R M] [IsArtinian R M] :
    D.supportedOn s M ↔
      ∀ j, jordanHolderMultiplicity R M (D.L j) ≠ 0 → j ∈ s := by
  rw [D.supportedOn_iff_forall_subquotient]
  apply forall_congr'
  intro j
  rw [(D.cover j).exists_surjective_submodule_iff_exists_ne_zero,
    (D.cover j).jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]

/-- The simple objects selected by the support condition recover the given set of labels. -/
@[simp]
theorem supportedOn_simple_iff (s : Set I) (i : I) : D.supportedOn s (D.L i) ↔ i ∈ s := by
  rw [D.supportedOn_iff]
  refine ⟨fun h ↦ Classical.byContradiction fun hi ↦ D.projection_ne_zero i (h i hi _), ?_⟩
  intro hi j hj f
  by_contra hf
  have hji := D.distinct j i ((D.nonempty_iso_simple_iff_exists_ne_zero j _).2 ⟨f, hf⟩)
  exact hj (hji.symm ▸ hi)

/-- The ordering of the support subcategories recovers inclusion of sets of labels. -/
@[simp]
theorem supportedOn_le_supportedOn_iff (s t : Set I) :
    D.supportedOn s ≤ D.supportedOn t ↔ s ⊆ t := by
  constructor
  · exact fun h i hi ↦ (D.supportedOn_simple_iff t i).1
      (h _ ((D.supportedOn_simple_iff s i).2 hi))
  · intro h M hM
    exact (D.supportedOn_iff t M).2 fun j hj ↦
      (D.supportedOn_iff s M).1 hM j (mt (@h j) hj)

/-- Intersecting allowed sets imposes both support conditions. -/
theorem supportedOn_inter (s t : Set I) :
    D.supportedOn (s ∩ t) = D.supportedOn s ⊓ D.supportedOn t := by
  ext M
  simp only [ObjectProperty.prop_inf_iff, D.supportedOn_iff_forall_subquotient,
    Set.mem_inter_iff, forall_and]

end LabelledCovers

namespace StratifiedAlgebras

variable [LE I] (i : I)

/-- The standard quotient is supported on the lower set of its label. -/
theorem supportedOn_standardQuotient :
    D.supportedOn {j | j ≤ i} (standardQuotient D.P i) :=
  (D.supportedOn_iff _ _).2 fun j hj ↦ hom_standardQuotient_eq_zero D.P i j hj

/-- An epimorphism presents a quotient supported at labels at most `i` if and only if
it kills the standard kernel. Here `j ≰ i` also excludes labels incomparable with `i`. -/
theorem standardKernel_le_ker_iff_supportedOn {N : ModuleCat.{v} R} (g : D.P i ⟶ N) [Epi g] :
    standardKernel D.P i ≤ LinearMap.ker g.hom ↔ D.supportedOn {j | j ≤ i} N := by
  rw [standardKernel_le_ker_iff, D.supportedOn_iff]
  constructor
  · intro h j hj f
    obtain ⟨a, rfl⟩ := Projective.factors f g
    exact h j hj a
  · exact fun h j hj f ↦ h j hj (f ≫ g)

/-- For an arbitrary map out of a covering projective it is the image, rather than the whole
target, that must be supported on the lower set. -/
theorem standardKernel_le_ker_iff_supportedOn_range {N : ModuleCat.{v} R} (g : D.P i ⟶ N) :
    standardKernel D.P i ≤ LinearMap.ker g.hom ↔
      D.supportedOn {j | j ≤ i} (ModuleCat.of R (LinearMap.range g.hom)) := by
  let q : D.P i ⟶ ModuleCat.of R (LinearMap.range g.hom) := ModuleCat.ofHom g.hom.rangeRestrict
  have : Epi q := (ModuleCat.epi_iff_surjective q).2 g.hom.surjective_rangeRestrict
  rw [← standardKernel_le_ker_iff_supportedOn D i q]
  exact iff_of_eq (congrArg (standardKernel D.P i ≤ ·) g.hom.ker_rangeRestrict.symm)

/-- **Composition-factor characterization of the largest allowed quotient.** A finite-length
quotient of the covering projective factors through the standard projection exactly when
every composition factor has label at most `i`. -/
theorem standardKernel_le_ker_iff_jordanHolderMultiplicity {N : ModuleCat.{v} R}
    [IsNoetherian R N] [IsArtinian R N] (g : D.P i ⟶ N) [Epi g] :
    standardKernel D.P i ≤ LinearMap.ker g.hom ↔
      ∀ j, jordanHolderMultiplicity R N (D.L j) ≠ 0 → j ≤ i := by
  exact (standardKernel_le_ker_iff_supportedOn D i g).trans
    (D.supportedOn_iff_jordanHolderMultiplicity _ N)

/-- On the lower support category, a finite-length module contains the simple at `i` as
a composition factor precisely when it receives a nonzero map from the standard at `i`. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_standardQuotient_hom {M : ModuleCat.{v} R}
    [IsNoetherian R M] [IsArtinian R M] (hM : D.supportedOn {j | j ≤ i} M) :
    jordanHolderMultiplicity R M (D.L i) ≠ 0 ↔ ∃ f : standardQuotient D.P i ⟶ M, f ≠ 0 := by
  rw [(D.cover i).jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
  let e := (standardQuotientHomEquiv D.P i M
    ((D.supportedOn_iff _ _).1 hM)).trans ModuleCat.homAddEquiv
  exact e.symm.toEquiv.exists_congr fun _ ↦ e.symm.map_ne_zero_iff.symm

end StratifiedAlgebras

end TauCeti
