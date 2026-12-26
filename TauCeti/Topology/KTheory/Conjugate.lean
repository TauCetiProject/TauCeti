/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Complexification
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Conjugate

/-!
# Conjugation on complex topological `K⁰`

Taking the conjugate bundle `E ↦ conj E` is the bundle operation of the continuous coordinate
functor `TauCeti.CoordinateFunctor.conjugate`, which conjugates the entries of complex matrices. It
preserves Whitney sums, tensor products and the trivial line, and applying it twice gives back the
original bundle, so it descends to an involutive ring automorphism
`TauCeti.TopologicalKZero.conjugate` of complex `K⁰(X)`, with `conjugate [E] = [conj E]`
(`TauCeti.TopologicalKZero.conjugate_of`). It preserves ranks, fixes the classes of trivial bundles
and commutes with pullback along every continuous map.

Conjugation is related to complexification `c : KO⁰(X) →+* K⁰(X)` and realification
`r : K⁰(X) →+ KO⁰(X)` by three identities, which hold because the corresponding bundles are
isomorphic:

* `r (conj a) = r a` (`TauCeti.TopologicalKZero.realify_conjugate`);
* `conj (c a) = c a` (`TauCeti.TopologicalKZero.conjugate_complexify`);
* `c (r a) = a + conj a` (`TauCeti.TopologicalKZero.complexify_realify`).

The base is an arbitrary topological space and ranks need not be bounded.

## Main definitions

* `TauCeti.TopologicalKZero.conjugate`: the involution `[E] ↦ [conj E]` of the ring `K⁰(X)`.

## Main results

* `TauCeti.TopologicalKZero.conjugate_conjugate` and `TauCeti.TopologicalKZero.conjugate_symm`:
  conjugation is an involution.
* `TauCeti.TopologicalKZero.complexify_realify`: `c (r a) = a + conj a`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2 and §2.1, for bundle operations induced by
  continuous functors and the ring `K(X)`.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §14,
  Lemma 14.9, for the conjugate bundle, and §15 for `E_ℝ ⊗ ℂ ≅ E ⊕ conj E`.
-/

public section

namespace TauCeti.TopologicalKZero

open FiniteRankAtlas

universe u w

variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Conjugation `[E] ↦ [conj E]` on complex `K⁰`, as a ring endomorphism. -/
private noncomputable def conjugateRingHom : TopologicalKZero ℂ X →+* TopologicalKZero ℂ X :=
  CoordinateFunctor.conjugate.kZeroRingHom X (CoordinateFunctor.rank_conjugate 1)
    fun A D ↦ ⟨conjugateTensorIso A D⟩

private theorem conjugateRingHom_apply (a : TopologicalKZero ℂ X) :
    conjugateRingHom X a = CoordinateFunctor.conjugate.kZeroMap X a :=
  CoordinateFunctor.conjugate.kZeroRingHom_apply X _ _ a

private theorem conjugateRingHom_comp_conjugateRingHom :
    (conjugateRingHom X).comp (conjugateRingHom X) = RingHom.id _ :=
  SplitK0.ringHom_ext fun A ↦ by
    simp only [RingHom.comp_apply, conjugateRingHom_apply, CoordinateFunctor.kZeroMap_of,
      RingHom.id_apply]
    exact SplitK0.of_congr (doubleConjugateIso A)

variable (X) in
/-- **Conjugation on complex `K⁰`.** The involutive ring automorphism of `K⁰(X)` sending the class
of a complex bundle to the class of its conjugate bundle
(`TauCeti.TopologicalKZero.conjugate_of`). -/
noncomputable def conjugate : TopologicalKZero ℂ X ≃+* TopologicalKZero ℂ X :=
  RingEquiv.ofRingHom (conjugateRingHom X) (conjugateRingHom X)
    conjugateRingHom_comp_conjugateRingHom conjugateRingHom_comp_conjugateRingHom

/-- Conjugation on `K⁰` is the map `TauCeti.CoordinateFunctor.kZeroMap` induced by the coordinate
functor `TauCeti.CoordinateFunctor.conjugate`. -/
theorem conjugate_eq_kZeroMap (a : TopologicalKZero ℂ X) :
    conjugate X a = CoordinateFunctor.conjugate.kZeroMap X a := by
  rw [conjugate, RingEquiv.ofRingHom_apply, conjugateRingHom_apply]

/-- The conjugate of the class of a bundle is the class of the conjugate bundle. -/
@[simp]
theorem conjugate_of (A : FiniteRankAtlas ℂ X) :
    conjugate X (SplitK0.of A) = SplitK0.of (CoordinateFunctor.conjugate.mapAtlas A) :=
  (conjugate_eq_kZeroMap _).trans (CoordinateFunctor.conjugate.kZeroMap_of A)

/-- Conjugation on `K⁰` is its own inverse. -/
@[simp]
theorem conjugate_symm : (conjugate X).symm = conjugate X :=
  RingEquiv.ofRingHom_symm _ _ _ _

/-- Conjugation on `K⁰` is an involution. -/
@[simp]
theorem conjugate_conjugate (a : TopologicalKZero ℂ X) : conjugate X (conjugate X a) = a := by
  have h := (conjugate X).symm_apply_apply a
  rwa [conjugate_symm] at h

/-- Conjugation on `K⁰` preserves ranks. -/
@[simp]
theorem rankHom_conjugate (a : TopologicalKZero ℂ X) :
    rankHom ℂ X (conjugate X a) = rankHom ℂ X a := by
  rw [conjugate_eq_kZeroMap, CoordinateFunctor.conjugate.rankHom_kZeroMap 1
    (fun n ↦ (CoordinateFunctor.rank_conjugate n).trans (one_mul n).symm), one_smul]

/-- Conjugation on `K⁰` fixes the differences of trivial bundles. -/
@[simp]
theorem conjugate_trivialHom (r : LocallyConstant X ℤ) :
    conjugate X (trivialHom ℂ X r) = trivialHom ℂ X r := by
  rw [conjugate_eq_kZeroMap, CoordinateFunctor.conjugate.kZeroMap_trivialHom 1
    (fun n ↦ (CoordinateFunctor.rank_conjugate n).trans (one_mul n).symm), one_smul]

/-- Conjugation on `K⁰` commutes with pullback along every continuous map. -/
@[simp]
theorem pullback_conjugate (f : C(X, Y)) (a : TopologicalKZero ℂ Y) :
    pullback ℂ f (conjugate Y a) = conjugate X (pullback ℂ f a) := by
  rw [conjugate_eq_kZeroMap, conjugate_eq_kZeroMap, CoordinateFunctor.pullback_kZeroMap]

/-- The complexification of a class of real bundles is fixed by conjugation. -/
@[simp]
theorem conjugate_complexify (a : TopologicalKZero ℝ X) :
    conjugate X (complexify X a) = complexify X a := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A => rw [complexify_of, conjugate_of, SplitK0.of_congr (conjugateComplexifyIso A)]
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- A class of complex bundles and its conjugate have the same realification. -/
@[simp]
theorem realify_conjugate (a : TopologicalKZero ℂ X) :
    realify X (conjugate X a) = realify X a := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A =>
    rw [conjugate_of, realify_of, realify_of, SplitK0.of_congr (realifyConjugateIso A)]
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

/-- **Complexification after realification is `1 + conj`**: the complexification of the real bundle
underlying `E` is `E ⊕ conj E`. -/
@[simp]
theorem complexify_realify (a : TopologicalKZero ℂ X) :
    complexify X (realify X a) = a + conjugate X a := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero, add_zero]
  | of A =>
    rw [realify_of, complexify_of, SplitK0.of_congr (complexifyRealifyIso A), of_whitneySum,
      conjugate_of]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    exact add_add_add_comm _ _ _ _
  | neg a ha => simp only [map_neg, ha, neg_add]

end TauCeti.TopologicalKZero
