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
Every map from a standard to a differently labelled simple vanishes.

The radical of any quotient of a standard is the image of the radical of the standard.
For a nonzero finite-length quotient, Jordan–Hölder multiplicities detect whether the
radical is supported strictly below the label. For a partial order this is equivalent
to diagonal multiplicity one.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  Lemma 1.1. The simple-head property here holds for labelled covers over an arbitrary ring.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

section Relation

variable {R : Type u} [Ring R] {I : Type w} [LE I]
  (D : LabelledCovers.{u, v} R I) (i : I)

/-- An excluded projective has no nonzero map into the radical of the standard. -/
theorem hom_jacobson_standardQuotient_eq_zero (P : I → ModuleCat.{v} R) (i j : I)
    (hji : ¬ j ≤ i) [Projective (P j)]
    (f : P j ⟶ ModuleCat.of R (Module.jacobson R (standardQuotient P i))) : f = 0 := by
  let J := Module.jacobson R (standardQuotient P i)
  let k : ModuleCat.of R J ⟶ standardQuotient P i := ModuleCat.ofHom J.subtype
  have : Mono k := (ModuleCat.mono_iff_injective k).2 J.injective_subtype
  exact (comp_eq_zero_iff_of_mono k).1 (hom_standardQuotient_eq_zero P i j hji _)

/-- A map from a standard to a simple with a different label vanishes. -/
theorem hom_standardQuotient_simple_eq_zero {j : I} (hne : i ≠ j)
    (f : standardQuotient D.P i ⟶ D.L j) : f = 0 := by
  apply (comp_eq_zero_iff_of_epi (standardQuotientπ D.P i)).1
  exact (D.supportedOn_iff {j} _).1 ((D.supportedOn_simple_iff {j} j).2 rfl) i hne _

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

/-- The head projection vanishes on the radical of the standard. -/
@[reassoc (attr := simp↓)]
theorem ofHom_jacobson_subtype_standardHead :
    ModuleCat.ofHom (Module.jacobson R (standardQuotient D.P i)).subtype ≫
      standardHead D i hi = 0 := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
  exact LinearMap.range_le_ker_iff.mp
    ((Submodule.range_subtype _).le.trans (ker_standardHead D i hi).ge)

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
    exact ((isEssentialEpi_standardHead D i hi).nonempty_iso_iff_exists_ne_zero (D.L j)).2
      ⟨e.hom ≫ standardHead D j hj, fun h ↦ Simple.not_isZero (D.L j) (IsZero.of_epi_eq_zero _ h)⟩
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The radical of a quotient of a standard is the image of the radical of the standard. -/
theorem map_jacobson_of_standardQuotient {M : ModuleCat.{v} R}
    (q : standardQuotient D.P i ⟶ M) [Epi q] :
    (Module.jacobson R (standardQuotient D.P i)).map q.hom = Module.jacobson R M := by
  by_cases hq : q = 0
  · have := ModuleCat.isZero_iff_subsingleton.1 (IsZero.of_epi_eq_zero q hq)
    exact Subsingleton.elim _ _
  have hi : i ≤ i := by
    by_contra h
    exact hq (((isZero_standardQuotient_iff D i).2 h).eq_of_src _ _)
  apply Module.map_jacobson_of_ker_le ((ModuleCat.epi_iff_surjective q).1 inferInstance)
  rw [← ker_standardHead D i hi]
  exact le_ker_of_ne_top_of_isSuperfluous_ker (isSuperfluous_ker_standardHead D i hi)
    (LinearMap.ker_eq_top.not.mpr fun h ↦ hq (ModuleCat.hom_ext h))

end Relation

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I) (i : I)
  {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]

/-- For a nonzero quotient of a standard, strictly lower radical support is equivalent
to the head being the only composition factor outside the strictly lower set. -/
theorem supportedOn_jacobson_iff_jordanHolderMultiplicity_of_standardQuotient
    [Preorder I] (q : standardQuotient D.P i ⟶ M) [Epi q] (hq : q ≠ 0) :
    D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R M)) ↔
      jordanHolderMultiplicity R M (D.L i) = 1 ∧
        ∀ j, ¬ j < i → j ≠ i → jordanHolderMultiplicity R M (D.L j) = 0 := by
  obtain ⟨p, hp, he⟩ := (isEssentialEpi_standardHead D i le_rfl).exists_comp_eq_of_epi q hq
  have := he.epi
  rw [← map_jacobson_of_standardQuotient D i q, ← ker_standardHead D i le_rfl,
    ← hp, ModuleCat.hom_comp, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective ((ModuleCat.epi_iff_surjective q).1 inferInstance)]
  exact D.supportedOn_ker_iff_jordanHolderMultiplicity i p (s := {j | j < i}) (lt_irrefl i)

/-- For a partial order, multiplicity one of the head suffices to detect strictly
lower radical support on a nonzero finite-length quotient of a standard. -/
theorem supportedOn_jacobson_iff_jordanHolderMultiplicity_eq_one_of_standardQuotient
    [PartialOrder I] (q : standardQuotient D.P i ⟶ M) [Epi q] (hq : q ≠ 0) :
    D.supportedOn {j | j < i} (ModuleCat.of R (Module.jacobson R M)) ↔
      jordanHolderMultiplicity R M (D.L i) = 1 := by
  rw [supportedOn_jacobson_iff_jordanHolderMultiplicity_of_standardQuotient D i q hq]
  refine and_iff_left_of_imp fun _ j hj hne ↦ ?_
  have h := (D.supportedOn {j | j ≤ i}).prop_of_epi q (supportedOn_standardQuotient D i)
  by_contra hne'
  exact hj (lt_of_le_of_ne ((D.supportedOn_iff_jordanHolderMultiplicity _ _).1 h j hne') hne)

end TauCeti.StratifiedAlgebras
