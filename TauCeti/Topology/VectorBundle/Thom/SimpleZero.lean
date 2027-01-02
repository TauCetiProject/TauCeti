/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Class
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Topology.IsLocalHomeomorph.Lifting
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The mod-two Euler number of a section with a single simple zero

Over the field of two elements a Thom class reads as the unique nonzero fibre class
in every trivialization. When the section has one zero and its fibre coordinate is
an open embedding near that zero, excision identifies its local pullback with the
nonzero class of the punctured model fibre.
-/

public section

open Bundle CategoryTheory Module AlgebraicTopology Set Topology

noncomputable section

namespace TauCeti

local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

private theorem eq_of_ne_zero_of_span {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} (hu : Submodule.span (ZMod 2) {u} = ⊤) (hv : v ≠ 0) : u = v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
    (show v ∈ Submodule.span (ZMod 2) {u} by rw [hu]; exact Submodule.mem_top)
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl | rfl
  · exact (hv (zero_smul _ _)).elim
  · exact (one_smul _ _).symm

private theorem exists_pairing_eq_one {P : TopPair.{0}} {n : ℕ}
    (z : ↥(P.singularHomology R₂ n)) (hz : z ≠ 0) :
    ∃ a : P.singularCohomology R₂ (ZMod 2) R₂ n,
      a ≠ 0 ∧ P.singularKronecker (ZMod 2) n a z = (1 : ZMod 2) := by
  have hP : ∀ m, CategoryTheory.Projective (P.singularHomology R₂ m) := fun _ ↦
    ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hz
  obtain ⟨a, ha⟩ := (P.singularKronecker_bijective_of_projective_homology R₂ R₂ n).2
    (ModuleCat.ofHom φ)
  have he : P.singularKronecker (ZMod 2) n a z = (1 : ZMod 2) := by
    rw [ha]
    exact hφ
  exact ⟨a, fun h ↦ by rw [h, map_zero] at he; exact zero_ne_one he, he⟩

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {u : (thomPair F E).singularCohomology R₂ (ZMod 2) R₂ (finrank ℝ F)}

/-- In a linear trivialization a mod-two Thom class is the pullback of any nonzero
class of the model fibre pair in the rank degree. -/
theorem IsThomClass.restrict_eq_of_ne_zero (hu : IsThomClass F E u)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet)
    {g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      R₂ (ZMod 2) R₂ (finrank ℝ F)} (hg : g ≠ 0) :
    TopPair.singularCohomologyMap
      (thomPairOverMap F E (subset_univ W) ≫ (thomPairOverUnivIso F E).hom) _ u =
    TopPair.singularCohomologyMap
      ((e.thomPairOverIso ℝ hW).hom ≫ prodThomPairSnd W F) _ g := by
  rw [isThomClass_iff] at hu
  have := hu.1
  apply e.singularCohomology_thomPairOver_ext hW
  intro b hb
  rw [← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairOverMap_comp_thomPairOverMap_assoc,
    fiberThomPairOverMap_comp_thomPairOverUnivIso_hom,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom_assoc ℝ hW hb,
    prodThomPairFiberMap_comp_prodThomPairSnd, Category.comp_id]
  apply eq_of_ne_zero_of_span (hu.2 b)
  let φ := (e.continuousLinearEquivAt ℝ b (hW hb)).complZeroPairIso
  intro h
  apply hg
  have hh := congrArg (TopPair.singularCohomologyMap (R := R₂) (k := ZMod 2)
    (M := R₂) φ.inv (finrank ℝ F)) h
  simp only [← TopPair.singularCohomologyMap_comp_apply, φ, Iso.inv_hom_id,
    TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply, map_zero] at hh
  exact hh

/-- If a map to the total space lies over a trivializing set and its fibre coordinate
is an open embedding taking the given zero set onto zero, the pullback of a mod-two
Thom class evaluates to one on each nonzero relative homology class. -/
theorem IsThomClass.singularKronecker_of_isOpenEmbedding (hu : IsThomClass F E u)
    {X : Type} [TopologicalSpace X] (f : C(X, TotalSpace F E))
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (hf : ∀ x, (f x).proj ∈ e.baseSet)
    {S : Set X} (hS : ∀ x ∉ S, (f x).snd ≠ 0) (σ : C(X, F))
    (hσ : ∀ x, σ x = (e (f x)).2) (he : IsOpenEmbedding σ)
    (hp : σ ⁻¹' {0} = S)
    (z : ↥((TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularHomology R₂ (finrank ℝ F)))
    (hz : z ≠ 0) :
    (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularKronecker (ZMod 2) (finrank ℝ F)
      (TopPair.singularCohomologyMap (thomPairMapOfNeZero f hS) _ u) z = (1 : ZMod 2) := by
  have h0 : 0 ∈ range σ := by
    by_contra h
    have hempty : S = ∅ := by
      rw [← hp]
      exact Set.eq_empty_of_forall_notMem fun x hx ↦ h ⟨x, hx⟩
    clear hp
    subst S
    apply hz
    exact (ModuleCat.subsingleton_of_isZero
      (isZero_localHomology_empty (M := X) R₂ (finrank ℝ F))).elim _ _
  let ψ := TopPair.ofSubsetMap (TopCat.ofHom σ)
    (mapsTo_compl_of_eq_trivialization_snd f hf hS e (subset_refl _) hσ)
  have hi : IsIso (TopPair.singularHomologyMap ψ R₂ (finrank ℝ F)) := by
    have h := isIso_localHomologyMap R₂ σ he hp isClosed_singleton
      (singleton_subset_iff.mpr h0) (finrank ℝ F)
    rw [localHomologyMap_def] at h
    exact h
  have hn := (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap ψ R₂ (finrank ℝ F))).1).2 hz
  obtain ⟨g, hg, hgz⟩ := exists_pairing_eq_one _ hn
  rw [← thomPairOverMapOfNeZero_comp f hf hS, TopPair.singularCohomologyMap_comp_apply,
    hu.restrict_eq_of_ne_zero e (subset_refl _) hg,
    ← TopPair.singularCohomologyMap_comp_apply,
    thomPairOverMapOfNeZero_comp_thomPairOverIso f hf hS e (subset_refl _) σ hσ,
    TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply]
  exact hgz

variable [T1Space B] [VectorBundle ℝ F E] {z : B} {s : ∀ b, E b}

/-- A single zero where the section in linear coordinates is a local homeomorphism
contributes one to the mod-two Euler pairing. It suffices that the homology class
restricts nontrivially at this point. -/
theorem IsThomClass.singularKronecker_eulerClass_eq_one (hu : IsThomClass F E u)
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hzero : ∀ b, s b = 0 ↔ b = z)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (hez : z ∈ e.baseSet)
    (hloc : IsLocalHomeomorphOn (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) {z})
    (μ : ↥(((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) (finrank ℝ F)).obj R₂).obj
      (TopCat.of B)))
    (hμ : (TopPair.ofSubset ({z}ᶜ : Set (TopCat.of B))).singularHomologyπ R₂ (finrank ℝ F) μ ≠ 0) :
    (TopCat.of B).singularKronecker (ZMod 2) (finrank ℝ F)
      (eulerClass R₂ (ZMod 2) R₂ F E (finrank ℝ F) u) μ = (1 : ZMod 2) := by
  obtain ⟨φ, hz, hU, hφ⟩ := hloc.exists_openPartialHomeomorph_source_subset
    e.open_baseSet (mem_singleton z) hez
  let ι : C(φ.source, B) := ⟨Subtype.val, continuous_subtypeVal⟩
  let T := ι ⁻¹' {z}
  have hi := isIso_localHomologyMap R₂ ι φ.open_source.isOpenEmbedding_subtypeVal
    (show ι ⁻¹' {z} = T from rfl) isClosed_singleton
    (singleton_subset_iff.mpr ⟨⟨z, hz⟩, rfl⟩) (finrank ℝ F)
  rw [localHomologyMap_def] at hi
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom ι)
      (show MapsTo (TopCat.ofHom ι) (Tᶜ : Set (TopCat.of φ.source))
        ({z}ᶜ : Set (TopCat.of B)) from fun _ hx ↦ hx)) R₂ (finrank ℝ F))).2
    ((TopPair.ofSubset ({z}ᶜ : Set (TopCat.of B))).singularHomologyπ R₂ (finrank ℝ F) μ)
  have hy0 : y ≠ 0 := fun h ↦ hμ (by rw [← hy, h, map_zero])
  have hS : ∀ b ∉ ({z} : Set B), s b ≠ 0 := fun b h ↦ mt (hzero b).mp h
  let f : C(B, TotalSpace F E) := ⟨_, hs⟩
  have ht : ∀ x ∉ T, ((f.comp ι) x).snd ≠ 0 := fun x hx ↦ hS (ι x) hx
  have hσ : IsOpenEmbedding (fiberCoord hs e hU) := by
    rw [show ⇑(fiberCoord hs e hU) = φ.source.domRestrict φ from
      funext fun x ↦ (fiberCoord_apply hs e hU x).trans (hφ x.property)]
    exact φ.isOpenEmbedding_restrict
  rw [eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero F E hs hS,
    ConcreteCategory.comp_apply]
  refine (TopPair.singularKronecker_singularCohomologyπ_apply
    (TopPair.ofSubset ({z}ᶜ : Set (TopCat.of B))) _ _ _ μ).trans ?_
  rw [← hy, ← ConcreteCategory.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq f hS ι _ rfl ht]
  apply hu.singularKronecker_of_isOpenEmbedding (f.comp ι) e (fun x ↦ hU x.property) ht
    (fiberCoord hs e hU) (fiberCoord_apply hs e hU) hσ _ y hy0
  exact Set.ext fun x ↦ (fiberCoord_eq_zero_iff hs e hU x).trans (hzero x.val)

/-- The same Euler pairing stated in any degree equal to the rank. This form avoids
transporting the homology and cohomology classes along the rank equality. -/
theorem singularKronecker_eulerClass_eq_one_of_finrank_eq [FiniteDimensional ℝ F]
    {d : ℕ} (hF : finrank ℝ F = d)
    {w : (thomPair F E).singularCohomology R₂ (ZMod 2) R₂ d}
    (hw : ∀ b, Submodule.span (ZMod 2)
      {TopPair.singularCohomologyMap (fiberThomPairMap F E b) d w} = ⊤)
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hzero : ∀ b, s b = 0 ↔ b = z)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (hez : z ∈ e.baseSet)
    (hloc : IsLocalHomeomorphOn (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) {z})
    (μ : ↥(((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d).obj R₂).obj (TopCat.of B)))
    (hμ : (TopPair.ofSubset ({z}ᶜ : Set (TopCat.of B))).singularHomologyπ R₂ d μ ≠ 0) :
    (TopCat.of B).singularKronecker (ZMod 2) d (eulerClass R₂ (ZMod 2) R₂ F E d w) μ =
      (1 : ZMod 2) := by
  subst d
  exact (isThomClass_iff.mpr ⟨inferInstance, hw⟩).singularKronecker_eulerClass_eq_one
    hs hzero e hez hloc μ hμ

end TauCeti

end
