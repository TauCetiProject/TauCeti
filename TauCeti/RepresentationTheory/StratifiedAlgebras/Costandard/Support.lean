/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Support
public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Envelope
import TauCeti.CategoryTheory.Abelian.SimpleDetection

/-!
# Support and composition factors of costandards

Projective covers detect the support bound for a costandard without a length assumption.
Mutual support bounds identify costandards inside the same ambient module.

A finite-length submodule of the i-th ambient module lies in the costandard precisely
when its composition factors among the listed simples have labels at most i. For a
finite-length module supported in this sense, maps to the costandard detect the i-th
simple. The containment test uses injective envelopes of simples at excluded labels.
The Hom criterion needs an injective envelope at i, but only essential images of the
listed simples at excluded labels.

## References

* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), §1,
  definition of costandards and the dual of Lemma 1.2(a).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

section ProjectiveSupport

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))

include hι in
/-- Each labelled socle lies in the costandard submodule of its envelope. -/
theorem socle_comp_eq_zero_of_not_le [r : LE I] [Std.Refl r.le] (i j : I)
    (hj : ¬ j ≤ i) (f : E i ⟶ E j) :
    ι i ≫ f = 0 :=
  socle_comp_eq_zero_of_not_le_of_distinct D.distinct hι i (Std.Refl.refl i) j hj f

/-- A projective cover at an excluded label has no nonzero maps to the costandard.
Only that label needs an injective containing its simple. -/
theorem hom_costandard_eq_zero_of_mono [LE I] (D : LabelledCovers.{u, v} R I)
    {i j : I} [Injective (E i)] (u : D.L i ⟶ E i) [Mono u] (hij : ¬ i ≤ j)
    (f : D.P i ⟶ costandard E j) : f = 0 := by
  by_contra hf
  obtain ⟨g, hg⟩ := (D.cover i).isEssentialEpi.exists_ne_zero_of_mono u ⟨f, hf⟩
  exact hg (costandard_hom_eq_zero E j i hij g)

/-- The costandard at `i` is supported on the labels at most `i` if the ambient modules
at excluded labels are injective and contain their labelled simples. -/
theorem supportedOn_costandard_of_mono [LE I] (i : I)
    (hu : ∀ j, ¬ j ≤ i → ∃ u : D.L j ⟶ E j, Mono u)
    (hE : ∀ j, ¬ j ≤ i → Injective (E j)) :
    D.supportedOn {j | j ≤ i} (costandard E i) := by
  refine (D.supportedOn_iff _ _).mpr fun j hj ↦ ?_
  obtain ⟨u, hmono⟩ := hu j hj
  have := hE j hj
  exact hom_costandard_eq_zero_of_mono D u hj

include hι in
/-- For a family of injective envelopes the projective support of a costandard is contained
in the lower set of its label. -/
theorem supportedOn_costandard [r : LE I] [∀ i, Injective (E i)] (i : I) :
    D.supportedOn {j | r.le j i} (costandard E i) :=
  supportedOn_costandard_of_mono i (fun j _ ↦ ⟨ι j, (hι j).mono⟩) (fun _ _ ↦ inferInstance)

variable [r : LE I]

local notation "Nₛ[" s "]" => @costandard R _ I ⟨s⟩ E
local notation "ιₛ[" s "]" => @costandardι R _ I ⟨s⟩ E

include hι in
/-- Mutual support bounds give an isomorphism identifying both inclusions
into the same ambient module. -/
theorem exists_costandard_iso_of_supportedOn (s : I → I → Prop) (i : I)
    (hr : D.supportedOn {j | s j i} (costandard E i))
    (hs : D.supportedOn {j | j ≤ i} (Nₛ[s] i)) :
    ∃ e : costandard E i ≅ Nₛ[s] i,
      e.hom ≫ ιₛ[s] i = costandardι E i := by
  obtain ⟨a, ha, -⟩ := ((letI : LE I := ⟨s⟩; existsUnique_comp_costandardι_iff E i _)
    (costandardι E i)).mpr fun j hj f ↦
      D.hom_eq_zero_of_supportedOn (hι j) hr hj (_ ≫ f)
  obtain ⟨b, hb, -⟩ := (existsUnique_comp_costandardι_iff E i _
    (ιₛ[s] i)).mpr fun j hj f ↦
      D.hom_eq_zero_of_supportedOn (hι j) hs hj (_ ≫ f)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono (costandardι E i), Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono (ιₛ[s] i), Category.assoc, ha, hb, Category.id_comp]

end ProjectiveSupport

variable {R : Type u} [Ring R] {I : Type w} [LE I] {L E : I → ModuleCat.{v} R}
  (i : I) {ι : ∀ j, ¬j ≤ i → (L j ⟶ E j)}
  (hL : ∀ j, ¬j ≤ i → Simple (L j)) (hι : ∀ j hj, IsInjectiveEnvelope (ι j hj).hom)

include hL hι in
/-- A finite-length submodule of the ambient module lies in the costandard exactly when
all its composition factors among the listed simples have allowed labels. -/
theorem le_range_costandardι_iff_jordanHolderMultiplicity (p : Submodule R (E i))
    [IsNoetherian R p] [IsArtinian R p] :
    p ≤ LinearMap.range (costandardι E i).hom ↔
      ∀ j, jordanHolderMultiplicity R p (L j) ≠ 0 → j ≤ i := by
  simp only [costandardι_hom, Submodule.range_subtype]
  exact Module.le_cotraceFamily_iff_jordanHolderMultiplicity {j | j ≤ i} hL hι (E i) p

include hL hι in
/-- For a map to the ambient module it suffices to test the composition factors of its image.
Only that image needs to have finite length. -/
theorem existsUnique_comp_costandardι_iff_jordanHolderMultiplicity {M : ModuleCat.{v} R}
    (g : M ⟶ E i) [IsNoetherian R (LinearMap.range g.hom)]
    [IsArtinian R (LinearMap.range g.hom)] :
    (∃! f : M ⟶ costandard E i, f ≫ costandardι E i = g) ↔
      ∀ j, jordanHolderMultiplicity R (LinearMap.range g.hom) (L j) ≠ 0 → j ≤ i := by
  rw [← le_range_costandardι_iff_jordanHolderMultiplicity i hL hι, costandardι_hom,
    Submodule.range_subtype, ← cotraceι_eq_costandardι,
    Module.range_le_cotraceFamily_iff_existsUnique]

/-- A composition factor of the costandard cannot map nontrivially to an excluded
injective. Only the target at the tested label needs to be injective. -/
theorem le_of_jordanHolderMultiplicity_costandard_ne_zero {j : I} [Injective (E j)]
    {S : ModuleCat.{v} R} {e : S ⟶ E j} (he : e ≠ 0)
    [IsNoetherian R (costandard E i)] [IsArtinian R (costandard E i)]
    (h : jordanHolderMultiplicity R (costandard E i) S ≠ 0) : j ≤ i := by
  have := Module.injective_module_of_injective_object R (E j)
  have he' : e.hom ≠ 0 := fun h ↦ he (ModuleCat.hom_ext h)
  obtain ⟨f, hf⟩ := exists_ne_zero_of_jordanHolderMultiplicity_ne_zero he' h
  by_contra hji
  exact hf (congrArg ModuleCat.Hom.hom (costandard_hom_eq_zero E i j hji (ModuleCat.ofHom f)))

/-- A nonzero map to a costandard detects a composition factor even without a support
hypothesis on the source. -/
theorem jordanHolderMultiplicity_ne_zero_of_costandard_hom_ne_zero
    {S M : ModuleCat.{v} R} [Simple S] {e : S ⟶ E i} (he : IsEssential (LinearMap.range e.hom))
    [IsNoetherian R M] [IsArtinian R M] {f : M ⟶ costandard E i} (hf : f ≠ 0) :
    jordanHolderMultiplicity R M S ≠ 0 := by
  apply he.jordanHolderMultiplicity_ne_zero_of_ne_zero (f := (f ≫ costandardι E i).hom)
  exact fun h ↦ hf (Limits.zero_of_comp_mono (costandardι E i) (ModuleCat.hom_ext h))

include hL in
/-- On the lower support category, a finite-length module maps nontrivially to the
costandard exactly when the simple at its label occurs as a composition factor.
At excluded labels, the images of the listed simples need only be essential. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_costandard_hom_ne_zero
    (hess : ∀ j hj, IsEssential (LinearMap.range (ι j hj).hom)) [Simple (L i)]
    {u : L i ⟶ E i} (hu : IsInjectiveEnvelope u.hom)
    {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]
    (hM : ∀ j, jordanHolderMultiplicity R M (L j) ≠ 0 → j ≤ i) :
    jordanHolderMultiplicity R M (L i) ≠ 0 ↔ ∃ f : M ⟶ costandard E i, f ≠ 0 := by
  have h : ∀ j, ¬j ≤ i → ∀ f : M ⟶ E j, f = 0 := by
    intro j hj f
    have := hL j hj
    by_contra hf
    have hf' : f.hom ≠ 0 := fun hz ↦ hf (ModuleCat.hom_ext hz)
    exact hj (hM j ((hess j hj).jordanHolderMultiplicity_ne_zero_of_ne_zero hf'))
  rw [hu.jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
  let e := (costandardHomEquiv E i M h).trans ModuleCat.homAddEquiv
  exact e.symm.toEquiv.exists_congr fun _ ↦ e.symm.map_ne_zero_iff.symm

end TauCeti.StratifiedAlgebras
