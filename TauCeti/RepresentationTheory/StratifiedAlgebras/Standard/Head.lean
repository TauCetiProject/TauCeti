/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Support

/-!
# Simple heads of standard modules

For a reflexive relation on the labels, the standard module has a simple head with the
same label. Its head map is an essential epimorphism with kernel the Jacobson radical.
Consequently standards are indecomposable and have distinct isomorphism classes.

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

variable [@Std.Refl I (· ≤ ·)]

/-- The map from the standard module at `i` to the simple with the same label. -/
noncomputable def standardHead : standardQuotient D.P i ⟶ D.L i :=
  standardQuotientLift D.P i (D.L i)
    ((D.supportedOn_iff _ _).1 ((D.supportedOn_simple_iff {j | j ≤ i} i).2 (Std.le_refl i)))
    (D.projection i)

/-- The projection onto the standard module followed by its head recovers the chosen cover. -/
@[reassoc (attr := simp)]
theorem standardQuotientπ_standardHead :
    standardQuotientπ D.P i ≫ standardHead D i = D.projection i :=
  standardQuotientπ_lift D.P i _ _ (D.projection i)

private theorem ker_projection_eq_comap_standardHead :
    LinearMap.ker (D.projection i).hom =
      (LinearMap.ker (standardHead D i).hom).comap (standardQuotientπ D.P i).hom := by
  rw [← LinearMap.ker_comp, ← ModuleCat.hom_comp, standardQuotientπ_standardHead]

/-- The canonical projection from the labelled projective onto its standard module is a
projective cover. -/
theorem isProjectiveCover_standardQuotientπ : IsProjectiveCover (standardQuotientπ D.P i).hom := by
  have cover := D.cover i
  rw [← standardQuotientπ_standardHead D i, ModuleCat.hom_comp] at cover
  exact cover.of_comp ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The head map has superfluous kernel. -/
theorem isSuperfluous_ker_standardHead : IsSuperfluous (LinearMap.ker (standardHead D i).hom) := by
  have h := (D.cover i).isSuperfluous_ker.map (standardQuotientπ D.P i).hom
  rwa [ker_projection_eq_comap_standardHead,
    Submodule.map_comap_eq_of_surjective (isProjectiveCover_standardQuotientπ D i).surjective] at h

instance : Epi (standardHead D i) := by
  have : Epi (standardQuotientπ D.P i ≫ standardHead D i) := by
    rw [standardQuotientπ_standardHead]
    infer_instance
  exact epi_of_epi (standardQuotientπ D.P i) _

/-- The head map is an essential epimorphism in the ambient category of modules. -/
theorem isEssentialEpi_standardHead : IsEssentialEpi (standardHead D i) where
  epi := inferInstance
  epi_of_epi_comp g h := by
    rw [ModuleCat.epi_iff_surjective] at h ⊢
    exact (isSuperfluous_ker_standardHead D i).surjective_of_surjective_comp
      (by simpa only [ModuleCat.hom_comp] using h)

/-- The head map kills precisely the Jacobson radical of the standard module. -/
theorem ker_standardHead :
    LinearMap.ker (standardHead D i).hom = Module.jacobson R (standardQuotient D.P i) :=
  le_antisymm (isSuperfluous_ker_standardHead D i).le_jacobson
    (IsSemisimpleModule.jacobson_le_ker R R _ _ (standardHead D i).hom)

/-- The radical quotient of the standard module is canonically isomorphic to its labelled simple. -/
noncomputable def standardHeadIso :
    ModuleCat.of R (standardQuotient D.P i ⧸ Module.jacobson R (standardQuotient D.P i)) ≅ D.L i :=
  ((Submodule.quotEquivOfEq _ _ (ker_standardHead D i).symm).trans
    ((standardHead D i).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).1 inferInstance))).toModuleIso

/-- Under the radical-quotient isomorphism the quotient map is the standard head map. -/
@[reassoc (attr := simp)]
theorem mkQ_standardHeadIso_hom :
    ModuleCat.ofHom (Module.jacobson R (standardQuotient D.P i)).mkQ ≫
      (standardHeadIso D i).hom = standardHead D i := by
  apply ModuleCat.hom_ext
  ext x
  simp [standardHeadIso]

/-- A simple object is isomorphic to the labelled head exactly when it receives a nonzero map
from the standard module. -/
theorem nonempty_iso_simple_iff_exists_ne_zero_standardQuotient (S : ModuleCat.{v} R) [Simple S] :
    Nonempty (D.L i ≅ S) ↔ ∃ f : standardQuotient D.P i ⟶ S, f ≠ 0 := by
  constructor
  · rintro ⟨e⟩
    exact ⟨standardHead D i ≫ e.hom, fun h ↦ Simple.not_isZero S (IsZero.of_epi_eq_zero _ h)⟩
  · rintro ⟨f, hf⟩
    exact (D.nonempty_iso_simple_iff_exists_ne_zero i S).2
      ⟨standardQuotientπ D.P i ≫ f, fun h ↦ hf ((comp_eq_zero_iff_of_epi _).1 h)⟩

/-- Each standard module for a reflexive relation is indecomposable. -/
theorem isIndecomposableModule_standardQuotient :
    IsIndecomposableModule R (standardQuotient D.P i) :=
  isIndecomposableModule_of_isSuperfluous_ker
    ((ModuleCat.epi_iff_surjective (standardHead D i)).1 inferInstance)
    (isSuperfluous_ker_standardHead D i)

/-- Isomorphic standard modules have the same label, including for preorders. -/
@[simp]
theorem nonempty_iso_standardQuotient_iff (j : I) :
    Nonempty (standardQuotient D.P i ≅ standardQuotient D.P j) ↔ i = j := by
  constructor
  · rintro ⟨e⟩
    apply D.distinct i j
    exact (nonempty_iso_simple_iff_exists_ne_zero_standardQuotient D i (D.L j)).2
      ⟨e.hom ≫ standardHead D j, fun h ↦ Simple.not_isZero (D.L j) (IsZero.of_epi_eq_zero _ h)⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

end TauCeti.StratifiedAlgebras
