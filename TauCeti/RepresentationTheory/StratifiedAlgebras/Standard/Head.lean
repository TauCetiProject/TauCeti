/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Support
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Simple heads of standard modules

At each label `i` satisfying `i ≤ i`, the standard module has a simple head with the same
label. Its head map is an essential epimorphism with kernel the Jacobson radical.
Consequently these standards are indecomposable and have distinct isomorphism classes.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  Lemma 1.1. The simple-head property here holds for labelled covers over an arbitrary ring.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I]
  (D : LabelledCovers.{u, v} R I) (i : I)

variable (hi : i ≤ i)

/-- The map from the standard module at `i` to the simple with the same label. -/
noncomputable def standardHead : standardQuotient D.P i ⟶ D.L i :=
  standardQuotientLift D.P i (D.L i)
    ((D.supportedOn_iff _ _).1 ((D.supportedOn_simple_iff {j | j ≤ i} i).2 hi))
    (D.projection i)

/-- The projection onto the standard module followed by its head recovers the chosen cover. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardHead :
    standardQuotientπ D.P i ≫ standardHead D i hi = D.projection i :=
  standardQuotientπ_lift D.P i _ _ (D.projection i)

private theorem ker_projection_eq_comap_standardHead :
    LinearMap.ker (D.projection i).hom =
      (LinearMap.ker (standardHead D i hi).hom).comap (standardQuotientπ D.P i).hom := by
  rw [← LinearMap.ker_comp, ← ModuleCat.hom_comp, standardQuotientπ_standardHead]

include hi in
/-- The canonical projection from the labelled projective onto its standard module is a
projective cover. -/
theorem isProjectiveCover_standardQuotientπ : IsProjectiveCover (standardQuotientπ D.P i).hom := by
  have cover := D.cover i
  rw [← standardQuotientπ_standardHead D i hi, ModuleCat.hom_comp] at cover
  exact cover.of_comp ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The head map has superfluous kernel. -/
theorem isSuperfluous_ker_standardHead :
    IsSuperfluous (LinearMap.ker (standardHead D i hi).hom) := by
  have h := (D.cover i).isSuperfluous_ker.map (standardQuotientπ D.P i).hom
  have hsurj := (isProjectiveCover_standardQuotientπ D i hi).surjective
  rwa [ker_projection_eq_comap_standardHead,
    Submodule.map_comap_eq_of_surjective hsurj] at h

instance : Epi (standardHead D i hi) := by
  have : Epi (standardQuotientπ D.P i ≫ standardHead D i hi) := by
    rw [standardQuotientπ_standardHead]
    infer_instance
  exact epi_of_epi (standardQuotientπ D.P i) _

/-- The head map is an essential epimorphism in the ambient category of modules. -/
theorem isEssentialEpi_standardHead : IsEssentialEpi (standardHead D i hi) where
  epi := inferInstance
  epi_of_epi_comp g h := by
    rw [ModuleCat.epi_iff_surjective] at h ⊢
    exact (isSuperfluous_ker_standardHead D i hi).surjective_of_surjective_comp
      (by simpa only [ModuleCat.hom_comp] using h)

/-- The head map kills precisely the Jacobson radical of the standard module. -/
@[simp↓]
theorem ker_standardHead :
    LinearMap.ker (standardHead D i hi).hom = Module.jacobson R (standardQuotient D.P i) :=
  le_antisymm (isSuperfluous_ker_standardHead D i hi).le_jacobson
    (IsSemisimpleModule.jacobson_le_ker R R _ _ (standardHead D i hi).hom)

section Multiplicity

variable [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]

include hi in
/-- For a finite-length standard the diagonal multiplicity counts the head once and all
further occurrences in the radical. -/
theorem jordanHolderMultiplicity_standardQuotient :
    jordanHolderMultiplicity R (standardQuotient D.P i) (D.L i) =
      jordanHolderMultiplicity R (Module.jacobson R (standardQuotient D.P i)) (D.L i) + 1 := by
  let p := (standardHead D i hi).hom
  rw [← ker_standardHead D i hi, jordanHolderMultiplicity_eq_add_of_exact
    (LinearMap.ker p).subtype p (Submodule.injective_subtype _)
    ((ModuleCat.epi_iff_surjective _).1 inferInstance) (LinearMap.exact_subtype_ker_map p),
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl R _)]

end Multiplicity

/-- The radical quotient of the standard module is canonically isomorphic to its labelled simple. -/
noncomputable def standardHeadIso :
    ModuleCat.of R (standardQuotient D.P i ⧸ Module.jacobson R (standardQuotient D.P i)) ≅ D.L i :=
  ((Submodule.quotEquivOfEq _ _ (ker_standardHead D i hi).symm).trans
    ((standardHead D i hi).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).1 inferInstance))).toModuleIso

/-- Under the radical-quotient isomorphism the quotient map is the standard head map. -/
@[reassoc (attr := simp)]
theorem mkQ_standardHeadIso_hom :
    ModuleCat.ofHom (Module.jacobson R (standardQuotient D.P i)).mkQ ≫
      (standardHeadIso D i hi).hom = standardHead D i hi := by
  apply ModuleCat.hom_ext
  ext x
  simp [standardHeadIso]

include hi in
/-- A simple object is isomorphic to the labelled head exactly when it receives a nonzero map
from the standard module. -/
theorem nonempty_iso_simple_iff_exists_ne_zero_standardQuotient (S : ModuleCat.{v} R) [Simple S] :
    Nonempty (D.L i ≅ S) ↔ ∃ f : standardQuotient D.P i ⟶ S, f ≠ 0 :=
  (isEssentialEpi_standardHead D i hi).nonempty_iso_iff_exists_ne_zero S

include hi in
/-- The standard module at a label `i` satisfying `i ≤ i` is indecomposable. -/
theorem isIndecomposableModule_standardQuotient :
    IsIndecomposableModule R (standardQuotient D.P i) :=
  isIndecomposableModule_of_isSuperfluous_ker
    ((ModuleCat.epi_iff_surjective (standardHead D i hi)).1 inferInstance)
    (isSuperfluous_ker_standardHead D i hi)

/-- The standard at a label vanishes exactly when the label is excluded from its own
lower set. -/
@[simp↓]
theorem isZero_standardQuotient_iff : IsZero (standardQuotient D.P i) ↔ ¬ i ≤ i := by
  constructor
  · exact fun h hi ↦ Simple.not_isZero (D.L i)
      (IsZero.of_epi_eq_zero (standardHead D i hi) (h.eq_of_src _ _))
  · exact fun h ↦ IsZero.of_epi_eq_zero (standardQuotientπ D.P i)
      (hom_standardQuotient_eq_zero D.P i i h _)

include hi in
/-- A standard at a label `i` satisfying `i ≤ i` determines its label up to equality.
Any isomorphic standard is also nonzero, so its label satisfies `j ≤ j` as well. -/
@[simp]
theorem nonempty_iso_standardQuotient_iff (j : I) :
    Nonempty (standardQuotient D.P i ≅ standardQuotient D.P j) ↔ i = j := by
  constructor
  · rintro ⟨e⟩
    have hj : j ≤ j := by
      by_contra h
      exact (isZero_standardQuotient_iff D i).1
        (((isZero_standardQuotient_iff D j).2 h).of_iso e) hi
    apply D.distinct i j
    exact (nonempty_iso_simple_iff_exists_ne_zero_standardQuotient D i hi (D.L j)).2
      ⟨e.hom ≫ standardHead D j hj, fun h ↦ Simple.not_isZero (D.L j) (IsZero.of_epi_eq_zero _ h)⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

end TauCeti.StratifiedAlgebras
