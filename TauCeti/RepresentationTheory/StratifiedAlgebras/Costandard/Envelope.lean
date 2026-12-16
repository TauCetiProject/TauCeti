/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.ModuleCat
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Basic
public import TauCeti.RingTheory.SimpleModule.Essential
public import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Costandard modules inside essential extensions

The ambient modules need only be essential extensions of the given simples here.
If every copy of the i-th simple is allowed at i, its embedding into the ambient module
restricts to an essential embedding into the costandard. This describes the socle and
implies indecomposability. For distinct representatives the condition reduces to i ≤ i.

Isomorphisms between representatives extend to isomorphisms of their injective envelopes,
which restrict to isomorphisms of the costandards. There is no assertion of uniqueness.

## References

* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), §1,
  dual of the simple-head assertion in Lemma 1.1.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

section Comparison

variable {R : Type u} [Ring R] {I : Type w} [LE I] {L L' E E' : I → ModuleCat.{v} R}

/-- Transport costandards along pointwise isomorphisms of the ambient modules. -/
def costandardIso (e : ∀ j, E j ≅ E' j) (i : I) : costandard E i ≅ costandard E' i :=
  Module.cotraceSubmoduleIso (fun j : {j // ¬j ≤ i} ↦ e j) (e i)

/-- Transport is compatible with the costandard inclusions. -/
@[reassoc (attr := simp)]
theorem costandardIso_hom_ι (e : ∀ j, E j ≅ E' j) (i : I) :
    (costandardIso e i).hom ≫ costandardι E' i = costandardι E i ≫ (e i).hom := by
  rw [costandardIso, ← cotraceι_eq_costandardι, ← cotraceι_eq_costandardι,
    Module.cotraceSubmoduleIso_hom_ι]

/-- The isomorphism classes of the costandards are independent of the chosen representatives
and of their injective envelopes. The comparisons for all labels can be chosen simultaneously. -/
theorem exists_iso_costandard {ι : ∀ j, L j ⟶ E j} {ι' : ∀ j, L' j ⟶ E' j}
    (hι : ∀ j, IsInjectiveEnvelope (ι j).hom) (hι' : ∀ j, IsInjectiveEnvelope (ι' j).hom)
    (a : ∀ j, L j ≅ L' j) :
    ∃ (e : ∀ j, E j ≅ E' j) (b : ∀ i, costandard E i ≅ costandard E' i),
      (∀ j, ι j ≫ (e j).hom = (a j).hom ≫ ι' j) ∧
      ∀ i, (b i).hom ≫ costandardι E' i = costandardι E i ≫ (e i).hom := by
  have : ∀ j, Injective (E j) := fun j ↦ (hι j).injective_obj
  have : ∀ j, Injective (E' j) := fun j ↦ (hι' j).injective_obj
  choose e he using fun j ↦ (hι j).isEssentialMono.exists_iso
    ((isEssentialMono_of_isIso (a j).hom).comp (hι' j).isEssentialMono)
  exact ⟨e, costandardIso e, he, costandardIso_hom_ι e⟩

end Comparison

variable {R : Type u} [Ring R] {I : Type w} [LE I] {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} [∀ j, Simple (L j)] (hι : ∀ j, IsEssentialMono (ι j)) (i : I)

include hι in
/-- The simple at i is left orthogonal to the excluded family precisely when every
representative isomorphic to it has allowed label. -/
theorem hom_eq_zero_of_not_le_iff :
    (∀ j, ¬j ≤ i → ∀ f : L i ⟶ E j, f = 0) ↔
      ∀ j, Nonempty (L i ≅ L j) → j ≤ i := by
  have h := Module.leftOrthogonal_ofObj_compl_iff_exists_linearMap E {j | j ≤ i} (L i)
  rw [leftOrthogonal_ofObj_iff, Subtype.forall] at h
  refine h.trans (forall_congr' fun j ↦ imp_congr ?_ Iff.rfl)
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).1 (hι j)
  rw [← hess.nonempty_linearEquiv_iff_exists_ne_zero hinj]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩⟩

variable (hi : ∀ j, Nonempty (L i ≅ L j) → j ≤ i)

/-- The simple embedding, restricted to the costandard. -/
def costandardSocleι (hι : ∀ j, IsEssentialMono (ι j))
    (hi : ∀ j, Nonempty (L i ≅ L j) → j ≤ i) : L i ⟶ costandard E i :=
  (costandardHomEquiv E i (L i) ((hom_eq_zero_of_not_le_iff hι i).2 hi)).symm (ι i)

/-- Restricting the simple embedding preserves its composite into the ambient module. -/
@[reassoc (attr := simp)]
theorem costandardSocleι_ι :
    costandardSocleι i hι hi ≫ costandardι E i = ι i := by
  rw [costandardSocleι, costandardHomEquiv_symm_apply_ι]

instance : Mono (costandardSocleι i hι hi) := by
  have : Mono (costandardSocleι i hι hi ≫ costandardι E i) := by
    rw [costandardSocleι_ι]
    exact (hι i).mono
  exact mono_of_mono _ (costandardι E i)

/-- The simple submodule remains essential after restriction. -/
theorem isEssentialMono_costandardSocleι : IsEssentialMono (costandardSocleι i hι hi) := by
  have h := ((ModuleCat.isEssentialMono_iff _).1 (hι i)).2.comap (costandardι E i).hom
  have hinj := (ModuleCat.mono_iff_injective (costandardι E i)).1 inferInstance
  rw [← costandardSocleι_ι hι i hi, ModuleCat.hom_comp, LinearMap.range_comp,
    Submodule.comap_map_eq_of_injective hinj] at h
  exact (ModuleCat.isEssentialMono_iff _).2
    ⟨(ModuleCat.mono_iff_injective _).1 inferInstance, h⟩

/-- The range of the restricted embedding is simple. -/
instance : IsSimpleModule R (LinearMap.range (costandardSocleι i hι hi).hom) :=
  IsSimpleModule.congr (LinearEquiv.ofInjective _
    ((ModuleCat.mono_iff_injective (costandardSocleι i hι hi)).1 inferInstance)).symm

/-- The socle of the costandard is the given copy of the simple. -/
theorem range_costandardSocleι :
    LinearMap.range (costandardSocleι i hι hi).hom = socle R (costandard E i) :=
  ((ModuleCat.isEssentialMono_iff _).1
    (isEssentialMono_costandardSocleι hι i hi)).2.eq_socle_of_isSimpleModule inferInstance

include hι hi in
/-- An essential simple socle forces the costandard to be indecomposable. -/
theorem isIndecomposableModule_costandard : IsIndecomposableModule R (costandard E i) :=
  ((ModuleCat.isEssentialMono_iff _).1
    (isEssentialMono_costandardSocleι hι i hi)).2.isIndecomposableModule_of_isAtom
      (isSimpleModule_iff_isAtom.mp inferInstance)

end TauCeti.StratifiedAlgebras
