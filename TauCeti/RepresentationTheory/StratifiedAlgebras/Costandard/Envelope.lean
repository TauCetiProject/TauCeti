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
import TauCeti.Algebra.Module.Cotrace.Support

/-!
# Costandard modules inside essential extensions

To test orthogonality of a simple, only the excluded modules need to be essential
extensions of the given simples.
Whenever a map from a semisimple module has essential image and factors through the
costandard, its image there is the socle.
An essential embedding `u : S ⟶ E i` of a simple restricts to an essential embedding
into the costandard when `u ≫ f = 0` for every map `f : E i ⟶ E j` with `¬j ≤ i`.
Its image is then the socle and the costandard is indecomposable. If the excluded
modules are essential extensions of simples, it suffices that every representative
isomorphic to `S` has an allowed label.
By `forall_hom_eq_zero_of_not_le_iff_forall_nonempty_iso_le`, every map from `S` to an
excluded module is then zero.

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
  (i : I) {S : ModuleCat.{v} R}

/-- A simple is left orthogonal to the excluded family precisely when every
representative isomorphic to it has allowed label. -/
theorem forall_hom_eq_zero_of_not_le_iff_forall_nonempty_iso_le [Simple S]
    {ι : ∀ j, ¬j ≤ i → (L j ⟶ E j)}
    (hL : ∀ j, ¬j ≤ i → Simple (L j)) (hι : ∀ j hj, IsEssentialMono (ι j hj)) :
    (∀ j, ¬j ≤ i → ∀ f : S ⟶ E j, f = 0) ↔
      ∀ j, Nonempty (S ≅ L j) → j ≤ i := by
  have h := leftOrthogonal_ofObj_iff (fun j : {j // ¬j ≤ i} ↦ E j) S
  rw [Subtype.forall] at h
  refine h.symm.trans (Module.leftOrthogonal_ofObj_compl_iff_of_iff E {j | j ≤ i} S ?_)
  intro j hj
  have := hL j hj
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).1 (hι j hj)
  rw [← hess.nonempty_linearEquiv_iff_exists_ne_zero hinj]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toModuleIso⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv⟩⟩

/-- A simple not isomorphic to the distinguished simple of an essential
extension has no nonzero map into that extension. -/
theorem hom_eq_zero_of_not_iso_of_isEssentialMono {T M : ModuleCat.{v} R}
    [Simple S] [Simple T] {v : T ⟶ M} (hv : IsEssentialMono v)
    (hne : ¬Nonempty (S ≅ T)) (f : S ⟶ M) : f = 0 := by
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).mp hv
  by_contra hf
  obtain ⟨e⟩ := (hess.nonempty_linearEquiv_iff_exists_ne_zero hinj S).mpr
    ⟨f.hom, fun he ↦ hf (ModuleCat.hom_ext he)⟩
  exact hne ⟨e.toModuleIso⟩

/-- A marked simple is annihilated by maps to excluded essential extensions
when each isomorphic representative has an allowed label. -/
theorem comp_eq_zero_of_not_le_of_isEssentialMono [Simple S] (u : S ⟶ E i)
    {ι : ∀ j, ¬j ≤ i → (L j ⟶ E j)}
    (hL : ∀ j, ¬j ≤ i → Simple (L j)) (hι : ∀ j hj, IsEssentialMono (ι j hj))
    (hd : ∀ j, Nonempty (S ≅ L j) → j ≤ i) :
    ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, u ≫ f = 0 :=
  fun j hj f ↦ (forall_hom_eq_zero_of_not_le_iff_forall_nonempty_iso_le
    i hL hι).mpr hd j hj (u ≫ f)

variable (u : S ⟶ E i) (h : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, u ≫ f = 0)

/-- Restricting the codomain to the costandard preserves essentiality of the image. -/
theorem isEssential_range_costandardLift (hu : IsEssential (LinearMap.range u.hom)) :
    IsEssential (LinearMap.range (costandardLift E i u h).hom) := by
  rw [costandardLift_hom, LinearMap.range_codRestrict]
  exact hu.comap _

/-- An essential embedding remains essential after restriction to the costandard. -/
theorem isEssentialMono_costandardLift (hu : IsEssentialMono u) :
    IsEssentialMono (costandardLift E i u h) := by
  have := hu.mono
  exact (ModuleCat.isEssentialMono_iff _).2
    ⟨(ModuleCat.mono_iff_injective _).1 inferInstance,
      isEssential_range_costandardLift i u h ((ModuleCat.isEssentialMono_iff _).1 hu).2⟩

/-- The essential image of a semisimple module in the costandard is its entire socle. -/
theorem range_costandardLift_eq_socle [IsSemisimpleModule R S]
    (hu : IsEssential (LinearMap.range u.hom)) :
    LinearMap.range (costandardLift E i u h).hom = socle R (costandard E i) :=
  (isEssential_range_costandardLift i u h hu).eq_socle_of_isSemisimpleModule
    (IsSemisimpleModule.range _)

variable [Simple S]

/-- The range of the restricted embedding is simple. -/
instance [Mono u] : IsSimpleModule R (LinearMap.range (costandardLift E i u h).hom) :=
  IsSimpleModule.congr (LinearEquiv.ofInjective _
    ((ModuleCat.mono_iff_injective (costandardLift E i u h)).1 inferInstance)).symm

include h in
/-- An essential simple socle forces the costandard to be indecomposable. -/
theorem isIndecomposableModule_costandard (hu : IsEssentialMono u) :
    IsIndecomposableModule R (costandard E i) := by
  have := hu.mono
  exact ((ModuleCat.isEssentialMono_iff _).1
    (isEssentialMono_costandardLift i u h hu)).2.isIndecomposableModule_of_isAtom
      (isSimpleModule_iff_isAtom.mp inferInstance)

end TauCeti.StratifiedAlgebras
