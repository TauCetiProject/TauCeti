/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Spectral.ConstructibleTopology

/-!
# Automorphisms and the topology of the prime spectrum

A group acting by semiring automorphisms acts on the prime spectrum by homeomorphisms.
Only continuity for each fixed group element is asserted; no topology on the acting group
is needed. In particular, the action induces an action on connected components.

For a self-map `f` of a commutative ring, such as the action of a group element, the primes `P` with
`f x ∈ P ↔ x ∈ P` form a constructible set for each `x`. Hence such a prime exists for all `x` in a
set as soon as one exists for each finite subset (`Ideal.exists_isPrime_mem_forall_apply_mem_iff`).
-/

public section

namespace PrimeSpectrum

variable {G R : Type*} [Group G] [CommSemiring R] [MulSemiringAction G R]

/-- Each semiring automorphism acts continuously on the prime spectrum. -/
instance : ContinuousConstSMul G (PrimeSpectrum R) where
  continuous_const_smul g :=
    (continuous_comap ((MulSemiringAction.toRingAut G R g).symm : R →+* R)).congr fun p ↦ by
      ext1
      rw [asIdeal_smul, Ideal.pointwise_smul_eq_comap, comap_asIdeal]

open Topology in
/-- **Compactness for primes stable on a set.** Let `a` be an element and `f` a self-map of a
commutative ring `A`. If for every finite subset `t` of `X` some prime containing `a` satisfies
`f x ∈ P ↔ x ∈ P` for all `x ∈ t`, then some prime containing `a` does so for all `x ∈ X`. -/
theorem _root_.Ideal.exists_isPrime_mem_forall_apply_mem_iff {A : Type*} [CommRing A] (a : A)
    (f : A → A) (X : Set A) (h : ∀ t : Finset A, ↑t ⊆ X →
      ∃ P : Ideal A, P.IsPrime ∧ a ∈ P ∧ ∀ x ∈ t, f x ∈ P ↔ x ∈ P) :
    ∃ P : Ideal A, P.IsPrime ∧ a ∈ P ∧ ∀ x ∈ X, f x ∈ P ↔ x ∈ P := by
  -- Each condition cuts out a constructible subset of `Spec A`.
  let T (x : Option X) : Set (PrimeSpectrum A) := x.elim (basicOpen a)ᶜ fun x ↦
    (basicOpen (f x) ∩ basicOpen x.val) ∪ ((basicOpen (f x))ᶜ ∩ (basicOpen x.val)ᶜ)
  have hT (x : X) (P : PrimeSpectrum A) :
      P ∈ T (some x) ↔ (f x ∈ P.asIdeal ↔ x.val ∈ P.asIdeal) := by
    simp only [T, Option.elim_some, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      SetLike.mem_coe, mem_basicOpen]
    tauto
  have ha (P : PrimeSpectrum A) : P ∈ T none ↔ a ∈ P.asIdeal := by
    simp only [T, Option.elim_none, Set.mem_compl_iff, SetLike.mem_coe, mem_basicOpen, not_not]
  obtain ⟨P, hP⟩ := IsConstructible.nonempty_iInter (T := T)
    (Option.forall.2 ⟨isConstructible_basicOpen.compl, fun _ ↦
      (isConstructible_basicOpen.inter isConstructible_basicOpen).union
        (isConstructible_basicOpen.compl.inter isConstructible_basicOpen.compl)⟩)
    fun t ↦ by
      classical
      obtain ⟨P, hP, haP, hPt⟩ := h (t.eraseNone.image Subtype.val) (by simp)
      refine ⟨⟨P, hP⟩, Set.mem_iInter₂.2 (Option.forall.2 ⟨fun _ ↦ (ha _).2 haP, fun x hx ↦ ?_⟩)⟩
      exact (hT x _).2 (hPt _ (Finset.mem_image_of_mem _ (Finset.mem_eraseNone.2 hx)))
  rw [Set.mem_iInter] at hP
  exact ⟨P.asIdeal, P.isPrime, (ha P).1 (hP none), fun x hx ↦ (hT ⟨x, hx⟩ P).1 (hP (some ⟨x, hx⟩))⟩

end PrimeSpectrum
