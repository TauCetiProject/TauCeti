/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.OfLT
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support

/-!
# Pseudocostandards

The pseudocostandard excludes strictly higher labels. The costandard also excludes
incomparable labels and therefore includes into the pseudocostandard.
Where this inclusion is an isomorphism, any refinement preserving strict comparisons
leaves the costandard unchanged inside its ambient module.

The definitions dualize `pseudostandardQuotient` and `pseudostandardComparison`
from `Standard.Pseudostandard`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}

section Strict

variable [LT I] (E : I → ModuleCat.{v} R) (i : I)

/-- The cotrace in the ambient module at `i` obtained by excluding strictly higher labels. -/
abbrev pseudocostandard : ModuleCat.{v} R :=
  @costandard R _ I (LE.ofLT I) E i

/-- Inclusion of the pseudocostandard into the ambient module. -/
def pseudocostandardι : pseudocostandard E i ⟶ E i :=
  @costandardι R _ I (LE.ofLT I) E i

instance : Mono (pseudocostandardι E i) := by
  let := LE.ofLT I
  exact inferInstanceAs (Mono (costandardι E i))

-- The cotrace occurs in the domain of the inclusion, so we retain the definitional
-- form `¬¬ i < j` of the index `¬ (LE.ofLT I).le j i`.
/-- The underlying inclusion is the subtype map for the cotrace. -/
@[simp↓]
theorem pseudocostandardι_hom :
    (pseudocostandardι E i).hom =
      (Module.cotraceFamily R (fun j : {j // ¬¬ i < j} ↦ ↥(E j)) (E i)).subtype :=
  @costandardι_hom R _ I (LE.ofLT I) E i

/-- The image is the cotrace against precisely the strictly higher labels. -/
@[simp↓]
theorem range_pseudocostandardι :
    LinearMap.range (pseudocostandardι E i).hom =
      Module.cotraceFamily R (fun j : {j // i < j} ↦ ↥(E j)) (E i) := by
  rw [pseudocostandardι_hom, Submodule.range_subtype]
  ext x
  simp only [Module.mem_cotraceFamily_iff, Subtype.forall, not_not]

/-- Every map from the ambient module at `i` to one at a strictly higher label kills the
pseudocostandard at `i`. -/
theorem pseudocostandardι_comp_eq_zero {j : I} (hij : i < j) (f : E i ⟶ E j) :
    pseudocostandardι E i ≫ f = 0 :=
  @costandardι_comp_eq_zero R _ I (LE.ofLT I) E i j
    (by simpa only [LE.ofLT_le_iff, not_not] using hij) f

/-- Every morphism from the pseudocostandard to the ambient module of a strictly
higher label vanishes when that target is injective. -/
theorem pseudocostandard_hom_eq_zero {j : I} (hij : i < j) [Injective (E j)]
    (f : pseudocostandard E i ⟶ E j) : f = 0 :=
  @costandard_hom_eq_zero R _ I (LE.ofLT I) E i j
    (by simpa only [LE.ofLT_le_iff, not_not] using hij) _ f

/-- Maps into the ambient module land in the pseudocostandard precisely when their
composites into all strictly higher ambient modules vanish. -/
theorem existsUnique_comp_pseudocostandardι_iff {M : ModuleCat.{v} R} (g : M ⟶ E i) :
    (∃! f : M ⟶ pseudocostandard E i, f ≫ pseudocostandardι E i = g) ↔
      ∀ j, i < j → ∀ f : E i ⟶ E j, g ≫ f = 0 := by
  simpa only [pseudocostandardι, LE.ofLT_le_iff, not_not] using
    @existsUnique_comp_costandardι_iff R _ I (LE.ofLT I) E i M g

variable {E} {D : LabelledCovers.{u, v} R I}

/-- The pseudocostandard has no strictly higher labels. Only the ambient modules
at those higher labels need to be injective and to contain their simples. -/
theorem supportedOn_pseudocostandard
    (hu : ∀ j, i < j → ∃ u : D.L j ⟶ E j, Mono u)
    (hE : ∀ j, i < j → Injective (E j)) :
    D.supportedOn {j | ¬ i < j} (pseudocostandard E i) := by
  let := LE.ofLT I
  simpa only [LE.ofLT_le_iff] using supportedOn_costandard_of_mono (D := D) (E := E) i
    (fun j hj ↦ hu j (by simpa only [LE.ofLT_le_iff, not_not] using hj))
    (fun j hj ↦ hE j (by simpa only [LE.ofLT_le_iff, not_not] using hj))

end Strict

variable [r : Preorder I] (E : I → ModuleCat.{v} R) (i : I)

/-- The costandard cotrace lies in the pseudocostandard cotrace, since every strictly
higher label is excluded when forming the costandard. -/
theorem costandardCotrace_le_pseudocostandardCotrace :
    Module.cotraceFamily R (fun j : {j // ¬ j ≤ i} ↦ ↥(E j)) (E i) ≤
      Module.cotraceFamily R (fun j : {j // ¬¬ i < j} ↦ ↥(E j)) (E i) := by
  intro x hx
  simp only [Module.mem_cotraceFamily_iff, Subtype.forall, not_not] at hx ⊢
  exact fun j hj ↦ hx j hj.not_ge

-- The target submodule is part of the type of the inclusion and its underlying
-- linear map. Unfolding `¬ (LE.ofLT I).le j i` gives the same index `¬¬ i < j` in both.
/-- Every costandard lies in the corresponding pseudocostandard. -/
def pseudocostandardComparison : costandard E i ⟶ pseudocostandard E i :=
  ModuleCat.ofHom (Submodule.inclusion (costandardCotrace_le_pseudocostandardCotrace E i))

/-- The underlying linear map of the comparison is the inclusion of cotraces. -/
@[simp]
theorem pseudocostandardComparison_hom :
    (pseudocostandardComparison E i).hom =
      Submodule.inclusion (costandardCotrace_le_pseudocostandardCotrace E i) :=
  ModuleCat.hom_ofHom _

/-- The comparison identifies the two inclusions. -/
@[reassoc (attr := simp)]
theorem pseudocostandardComparison_ι :
    pseudocostandardComparison E i ≫ pseudocostandardι E i = costandardι E i := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, pseudocostandardComparison_hom, pseudocostandardι_hom,
    costandardι_hom, Submodule.subtype_comp_inclusion]

instance : Mono (pseudocostandardComparison E i) :=
  mono_of_mono_fac (pseudocostandardComparison_ι E i)

/-- The comparison is invertible exactly when the pseudocostandard inclusion
factors through the costandard. -/
theorem isIso_pseudocostandardComparison_iff :
    IsIso (pseudocostandardComparison E i) ↔
      ∃ g : pseudocostandard E i ⟶ costandard E i, g ≫ costandardι E i = pseudocostandardι E i := by
  constructor
  · intro h
    exact ⟨inv (pseudocostandardComparison E i), by
      rw [← pseudocostandardComparison_ι, IsIso.inv_hom_id_assoc]⟩
  · rintro ⟨g, hg⟩
    by_contra hn
    exact (Subobject.mk_lt_mk_of_comm _ (pseudocostandardComparison_ι E i) hn).not_ge
      (Subobject.mk_le_mk_of_comm g hg)

/-- If the comparison at `i` is invertible, any relation whose lower set at `i` contains
the original one and excludes all strictly higher labels gives the same costandard. -/
theorem exists_costandard_iso_of_isIso_pseudocostandardComparison
    [IsIso (pseudocostandardComparison E i)] (s : I → I → Prop)
    (hle : ∀ j, j ≤ i → s j i) (hlt : ∀ j, i < j → ¬ s j i) :
    ∃ e : costandard E i ≅ @costandard R _ I ⟨s⟩ E i,
      e.hom ≫ @costandardι R _ I ⟨s⟩ E i = costandardι E i := by
  obtain ⟨a, ha, -⟩ :=
    (@existsUnique_comp_costandardι_iff R _ I ⟨s⟩ E i _ (costandardι E i)).mpr
      (fun j hj f ↦ costandardι_comp_eq_zero E i (fun h ↦ hj (hle j h)) f)
  obtain ⟨b, hb, -⟩ :=
    (existsUnique_comp_pseudocostandardι_iff E i (@costandardι R _ I ⟨s⟩ E i)).mpr
      (fun j hij f ↦ @costandardι_comp_eq_zero R _ I ⟨s⟩ E i j
        (hlt j hij) f)
  -- The refined costandard lies between the original costandard and its pseudocostandard.
  have he : Subobject.mk (costandardι E i) = Subobject.mk (@costandardι R _ I ⟨s⟩ E i) := by
    refine le_antisymm (Subobject.mk_le_mk_of_comm a ha) ?_
    rw [Subobject.mk_eq_mk_of_comm _ _ (asIso (pseudocostandardComparison E i))
      (pseudocostandardComparison_ι E i)]
    exact Subobject.mk_le_mk_of_comm b hb
  exact ⟨Subobject.isoOfMkEqMk _ _ he, by simp⟩

end TauCeti.StratifiedAlgebras
