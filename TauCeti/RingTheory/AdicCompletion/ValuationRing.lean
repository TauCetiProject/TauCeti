/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.Valuation.FinsetDvd
import TauCeti.RingTheory.Valuation.AdicSeparated

/-!
# Adic completions of pre-valuation rings

This file provides the `PreValuationRing` instance for the `I`-adic completion of a
`PreValuationRing` `R` in two cases: `R` is `I`-adically precomplete, or `I` is principal.

For a principal ideal `(t)`, every nonzero element of the completion `R̂` is associated to an
element of `R`, so ideals of `R̂` are detected on `R` and the Krull dimension does not grow. When
`t` is a regular nonunit, `R̂` is moreover a domain, hence a valuation ring.

For a valuation domain `V` of rank at most one and a nonzero nonunit `t`, this makes the
`t`-adic completion `V̂` a valuation domain of rank exactly one, into which `V` embeds by an
injective local homomorphism, that is, by an extension of valuation rings. By
`IsAdicComplete.span_singleton_iff_of_krullDimLE_one` the resulting notion of completeness does
not depend on `t`. If `V` is absolutely integrally closed, so is `V̂`: roots of a monic polynomial
over `V̂` are limits of roots of its approximations over `V`. Complete absolutely integrally closed
valuation domains of rank one are the test rings of the arc-topology in its variants for an
element or an ideal, and completion is how a general test is replaced by a complete one.

## Main results

* `AdicCompletion.preValuationRing_of_isPrecomplete`: instance showing the `I`-adic completion of
  an `I`-adically precomplete `PreValuationRing` is a `PreValuationRing`.
* `AdicCompletion.exists_associated_algebraMap`: if `R` is a `PreValuationRing`, every nonzero
  element of the `(t)`-adic completion of `R` is associated to an element of `R`.
* `AdicCompletion.preValuationRing_span_singleton`: instance showing the `(t)`-adic completion of a
  `PreValuationRing` is a `PreValuationRing`.
* `AdicCompletion.comap_algebraMap_le_comap_iff`: inclusion of ideals of the `(t)`-adic completion
  of a `PreValuationRing` is detected on their preimages.
* `AdicCompletion.ringKrullDim_span_singleton_le`, `AdicCompletion.krullDimLE_span_singleton`: the
  `(t)`-adic completion of a `PreValuationRing` has at most its Krull dimension.
* `AdicCompletion.isDomain_span_singleton`, `AdicCompletion.valuationRing_span_singleton`: for a
  regular nonunit `t`, the `(t)`-adic completion of a `PreValuationRing` is a valuation domain.
* `AdicCompletion.algebraMap_injective_of_krullDimLE_one`,
  `AdicCompletion.isLocalHom_algebraMap_span_singleton`: for a nonunit `t`, the map to the
  `(t)`-adic completion is injective on a domain of dimension at most one, and local on a local
  ring.
* `AdicCompletion.ringKrullDim_span_singleton_eq_one`: the completion of a valuation domain of rank
  at most one at a nonzero nonunit has rank exactly one.
* `AdicCompletion.isAbsolutelyIntegrallyClosed_span_singleton`: instance showing the `(t)`-adic
  completion of an absolutely integrally closed valuation domain is absolutely integrally closed.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), 1899–1988,
  arXiv:1807.04725v4, Proposition 6.2.

## Provenance

`AdicCompletion.preValuationRing_of_isPrecomplete` is adapted and generalized from
`New.Variety.isCell_principalCompletion` in
`src/Lib/PadicComparison/Descent/TestCovers.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `b504dd34faadc6232ff7f2655016741b82a431ec`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal

namespace AdicCompletion

variable {R : Type*} [CommRing R]

/-- The `I`-adic completion of an `I`-adically precomplete `PreValuationRing` is a
`PreValuationRing`. -/
instance preValuationRing_of_isPrecomplete [PreValuationRing R] (I : Ideal R)
    [IsPrecomplete I R] : PreValuationRing (AdicCompletion I R) :=
  (algebraMap_surjective I).preValuationRing (algebraMap R (AdicCompletion I R)).toMulHom

section SpanSingleton

variable [PreValuationRing R] {t : R}

/-- If divisibility in `R` is total, every nonzero element of the `(t)`-adic completion of `R` is
associated to an element of `R`. -/
theorem exists_associated_algebraMap {x : AdicCompletion (span {t}) R} (hx : x ≠ 0) :
    ∃ a : R, Associated (algebraMap R _ a) x := by
  obtain ⟨n, hn⟩ : ∃ n, ¬algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x := by
    by_contra! h
    exact hx (IsHausdorff.eq_zero_of_forall_pow_dvd (algebraMap R _ t) h)
  obtain ⟨a, s, hs⟩ := exists_algebraMap_pow_dvd_sub x (n + 1)
  obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a (t ^ n)
  · have hu : IsUnit (algebraMap R (AdicCompletion (span {t}) R) t * (algebraMap R _ c * s) + 1) :=
      Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _ (mem_span_singleton_self _)) _
    refine ⟨a, hu.unit, ?_⟩
    have hc' := congrArg (algebraMap R (AdicCompletion (span {t}) R)) hc
    rw [map_mul, map_pow] at hc'
    rw [IsUnit.unit_spec]
    linear_combination -hs + algebraMap R (AdicCompletion (span {t}) R) t * s * hc'
  · refine (hn ?_).elim
    have h₁ : algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ algebraMap R _ a :=
      algebraMap_pow_dvd_algebraMap_iff.mpr ⟨c, hc.symm⟩
    have h₂ : algebraMap R (AdicCompletion (span {t}) R) t ^ n ∣ x - algebraMap R _ a :=
      (pow_dvd_pow _ n.le_succ).trans ⟨s, hs⟩
    simpa using dvd_add h₂ h₁

/-- If divisibility in `R` is total, then it is total in the `(t)`-adic completion of `R`. -/
instance preValuationRing_span_singleton : PreValuationRing (AdicCompletion (span {t}) R) where
  cond' x y := by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, .inr (mul_zero y)⟩
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, .inl (mul_zero x)⟩
    obtain ⟨a, ha⟩ := exists_associated_algebraMap hx
    obtain ⟨b, hb⟩ := exists_associated_algebraMap hy
    obtain ⟨c, hc | hc⟩ := PreValuationRing.cond a b
    · obtain ⟨d, hd⟩ := (ha.dvd_iff_dvd_left.mp
        ((map_dvd (algebraMap R (AdicCompletion (span {t}) R)) ⟨c, hc.symm⟩))).trans hb.dvd
      exact ⟨d, .inl hd.symm⟩
    · obtain ⟨d, hd⟩ := (hb.dvd_iff_dvd_left.mp
        ((map_dvd (algebraMap R (AdicCompletion (span {t}) R)) ⟨c, hc.symm⟩))).trans ha.dvd
      exact ⟨d, .inr hd.symm⟩

/-- In the `(t)`-adic completion of a ring with total divisibility, inclusion of ideals is detected
on their preimages in the ring. -/
theorem comap_algebraMap_le_comap_iff {P Q : Ideal (AdicCompletion (span {t}) R)} :
    P.comap (algebraMap R _) ≤ Q.comap (algebraMap R _) ↔ P ≤ Q := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Ideal.comap_mono h⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact Q.zero_mem
  obtain ⟨a, ha⟩ := exists_associated_algebraMap hx0
  exact (Q.mem_iff_of_associated ha).mp (h ((P.mem_iff_of_associated ha).mpr hx))

/-- The `(t)`-adic completion of a ring with total divisibility has at most the Krull dimension of
the ring. -/
theorem ringKrullDim_span_singleton_le :
    ringKrullDim (AdicCompletion (span {t}) R) ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono
    (fun P ↦ ⟨P.asIdeal.comap (algebraMap R (AdicCompletion (span {t}) R)), inferInstance⟩)
    (Monotone.strictMono_of_injective (fun _ _ h ↦ Ideal.comap_mono h) fun _ _ h ↦
      PrimeSpectrum.ext <| le_antisymm
        (comap_algebraMap_le_comap_iff.mp (congrArg PrimeSpectrum.asIdeal h).le)
        (comap_algebraMap_le_comap_iff.mp (congrArg PrimeSpectrum.asIdeal h).ge))

/-- The `(t)`-adic completion of a ring with total divisibility of dimension at most `n` has
dimension at most `n`. -/
instance krullDimLE_span_singleton {n : ℕ} [Ring.KrullDimLE n R] :
    Ring.KrullDimLE n (AdicCompletion (span {t}) R) :=
  Ring.krullDimLE_iff.mpr (ringKrullDim_span_singleton_le.trans (Ring.krullDimLE_iff.mp ‹_›))

/-- The `(t)`-adic completion of a ring with total divisibility is a domain when `t` is a regular
nonunit. -/
theorem isDomain_span_singleton (ht : IsRegular t) (ht' : ¬IsUnit t) :
    IsDomain (AdicCompletion (span {t}) R) := by
  have : Nontrivial (AdicCompletion (span {t}) R) := by
    rw [← not_subsingleton_iff_nontrivial, Ideal.subsingleton_adicCompletion_iff,
      Ideal.span_singleton_eq_top]
    exact ht'
  have : NoZeroDivisors (AdicCompletion (span {t}) R) :=
    ht.adicCompletion.noZeroDivisors_of_isHausdorff
  exact NoZeroDivisors.to_isDomain _

/-- A `(t)`-adic completion of a ring with total divisibility which is a domain is a valuation
ring. By `AdicCompletion.isDomain_span_singleton` this applies when `t` is a regular nonunit. -/
instance valuationRing_span_singleton [IsDomain (AdicCompletion (span {t}) R)] :
    ValuationRing (AdicCompletion (span {t}) R) where

end SpanSingleton

section RankOne

variable {V : Type*} [CommRing V] [IsDomain V] {t : V}

/-- The map from a domain of dimension at most one to its `(t)`-adic completion is injective when
`t` is a nonunit. -/
theorem algebraMap_injective_of_krullDimLE_one [Ring.KrullDimLE 1 V] (ht : ¬IsUnit t) :
    Function.Injective (algebraMap V (AdicCompletion (span {t}) V)) :=
  have := IsHausdorff.span_singleton_of_krullDimLE_one ht
  of_injective (span {t}) V

/-- The map from a local ring to its `(t)`-adic completion is a local homomorphism when `t` is a
nonunit. -/
theorem isLocalHom_algebraMap_span_singleton {R : Type*} [CommRing R] [IsLocalRing R] {t : R}
    (ht : ¬IsUnit t) : IsLocalHom (algebraMap R (AdicCompletion (span {t}) R)) :=
  isLocalHom_algebraMap_of_le_jacobson <| (span_singleton_le_iff_mem _).mpr <|
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr ht

variable [ValuationRing V] [Ring.KrullDimLE 1 V]

/-- The `(t)`-adic completion of a valuation domain of rank at most one has Krull dimension exactly
one when `t` is a nonzero nonunit. -/
theorem ringKrullDim_span_singleton_eq_one (ht0 : t ≠ 0) (ht : ¬IsUnit t) :
    ringKrullDim (AdicCompletion (span {t}) V) = 1 := by
  have := isDomain_span_singleton (isRegular_iff_ne_zero.mpr ht0) ht
  set τ := algebraMap V (AdicCompletion (span {t}) V) t
  have hτ0 : τ ≠ 0 := (map_ne_zero_iff _ (algebraMap_injective_of_krullDimLE_one ht)).mpr ht0
  have hτ : ¬IsUnit τ :=
    IsAdicComplete.not_isUnit_of_mem (I := span {τ}) (mem_span_singleton_self τ)
  -- `τ` is a nonzero nonunit, so the completion is not a field.
  have hfield : ¬IsField (AdicCompletion (span {t}) V) := fun h ↦
    have ⟨_, hb⟩ := h.mul_inv_cancel hτ0
    hτ (IsUnit.of_mul_eq_one _ hb)
  refine ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mpr
    ⟨hfield, fun x hx ↦ Ring.KrullDimLE.maximalIdeal_le_radical ?_⟩
  rwa [ne_eq, span_singleton_eq_bot]

end RankOne

section RootApproximation

open Polynomial TauCeti

variable {R : Type*} [CommRing R] [Nontrivial R] {t : R}

/-- A monic polynomial over the `(t)`-adic completion agrees modulo `t ^ n`, at every point, with
the image of a monic polynomial over the ring of the same degree. -/
private theorem exists_monic_eval_sub_dvd {P : (AdicCompletion (span {t}) R)[X]} (hP : P.Monic)
    (n : ℕ) : ∃ Q : R[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      ∀ x, algebraMap R _ t ^ n ∣ P.eval x - (Q.map (algebraMap R _)).eval x := by
  set I := span {algebraMap R (AdicCompletion (span {t}) R) t ^ n}
  rcases subsingleton_or_nontrivial (AdicCompletion (span {t}) R ⧸ I) with h | h
  · -- `t ^ n` is a unit of the completion, so any monic polynomial of the right degree will do.
    have hI : I = ⊤ := Ideal.Quotient.subsingleton_iff.mp h
    exact ⟨X ^ P.natDegree, monic_X_pow _, natDegree_X_pow _, fun _ ↦
      (span_singleton_eq_top.mp hI).dvd⟩
  -- Otherwise lift the reduction of `P` modulo `t ^ n` along the surjection from `R`.
  have hπ : Function.Surjective
      ((Ideal.Quotient.mk I).comp (algebraMap R (AdicCompletion (span {t}) R))) := fun y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := exists_algebraMap_pow_dvd_sub x n
    exact ⟨a, Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (dvd_sub_comm.mp ha))⟩
  obtain ⟨Q, hQ, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (Polynomial.map_surjective _ hπ (P.map (Ideal.Quotient.mk I)))) (hP.map _)
  refine ⟨Q, hmon, hdeg.trans (hP.natDegree_map _), fun x ↦ ?_⟩
  rw [← mem_span_singleton, ← Ideal.Quotient.eq, ← eval₂_hom, ← eval₂_hom, ← eval_map, ← eval_map,
    Polynomial.map_map, hQ]

variable [PreValuationRing R] [IsDomain (AdicCompletion (span {t}) R)]

/-- One step of the approximation of a root: if `t ^ (d * k)` divides `P(α)` for a monic `P` of
degree `d > 0` over the completion of an absolutely integrally closed ring, then some `β` with
`t ^ k ∣ β - α` has `t ^ (d * (k + 1)) ∣ P(β)`. -/
private theorem exists_pow_dvd_sub_and_pow_dvd_eval [IsAbsolutelyIntegrallyClosed R]
    {P : (AdicCompletion (span {t}) R)[X]} (hP : P.Monic) (hd : 0 < P.natDegree)
    {α : AdicCompletion (span {t}) R} {k : ℕ}
    (hα : algebraMap R _ t ^ (P.natDegree * k) ∣ P.eval α) :
    ∃ β, algebraMap R _ t ^ k ∣ β - α ∧ algebraMap R _ t ^ (P.natDegree * (k + 1)) ∣ P.eval β := by
  classical
  set τ := algebraMap R (AdicCompletion (span {t}) R) t
  set d := P.natDegree
  obtain ⟨Q, hQm, hQd, hQ⟩ := exists_monic_eval_sub_dvd hP (d * (k + 1))
  -- The image `Q'` of `Q` in the completion splits, with `d` roots.
  set Q' := Q.map (algebraMap R (AdicCompletion (span {t}) R))
  have hQ's : Q'.Splits := (IsAbsolutelyIntegrallyClosed.splits hQm).map _
  have hQ'm : Q'.Monic := hQm.map _
  have hcard : Q'.roots.card = d := by
    rw [← hQ's.natDegree_eq_card_roots, hQm.natDegree_map, hQd]
  -- Choose the root `β` closest to `α`: every `α - r` over the roots `r` divides `α - β`.
  have hne : Q'.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ne_eq, ← Multiset.card_eq_zero, hcard]
    exact hd.ne'
  obtain ⟨β, hβ, hβmax⟩ := PreValuationRing.exists_mem_forall_dvd' hne (α - ·)
  rw [Multiset.mem_toFinset] at hβ
  refine ⟨β, ?_, ?_⟩
  · have h₁ : τ ^ (d * k) ∣ (Q'.roots.map (α - ·)).prod := by
      have h := (pow_dvd_pow τ (Nat.mul_le_mul_left d k.le_succ)).trans (hQ α)
      rw [← hQ's.eval_eq_prod_roots_of_monic hQ'm]
      simpa using dvd_sub hα h
    have h₂ : (Q'.roots.map (α - ·)).prod ∣ (α - β) ^ d :=
      calc (Q'.roots.map (α - ·)).prod ∣ (Q'.roots.map fun _ ↦ α - β).prod :=
            Multiset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ hβmax r (Multiset.mem_toFinset.mpr hr)
        _ = (α - β) ^ d := by rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    have h₃ : (τ ^ k) ^ d ∣ (α - β) ^ d := by
      rw [← pow_mul, mul_comm]
      exact h₁.trans h₂
    exact dvd_sub_comm.mp ((IsIntegrallyClosed.pow_dvd_pow_iff hd.ne').mp h₃)
  · have h₀ : Q'.eval β = 0 := (mem_roots hQ'm.ne_zero).mp hβ
    simpa [h₀] using hQ β

end RootApproximation

section AbsolutelyIntegrallyClosed

open Polynomial TauCeti

variable {R : Type*} [CommRing R] {t : R}

/-- The `(t)`-adic completion of an absolutely integrally closed valuation domain is absolutely
integrally closed. -/
instance isAbsolutelyIntegrallyClosed_span_singleton [IsDomain R] [ValuationRing R]
    [IsAbsolutelyIntegrallyClosed R] :
    IsAbsolutelyIntegrallyClosed (AdicCompletion (span {t}) R) := by
  -- A root of a monic `P` of degree `d` is the limit of roots of monic approximations of `P` over
  -- `R`, each chosen closest to the previous one.
  rcases eq_or_ne t 0 with rfl | ht0
  · exact .of_surjective _ (algebraMap_surjective (span {0}))
  by_cases ht : IsUnit t
  · have : Subsingleton (AdicCompletion (span {t}) R) :=
      Ideal.subsingleton_adicCompletion_iff.mpr (span_singleton_eq_top.mpr ht)
    exact .of_subsingleton
  have := isDomain_span_singleton (isRegular_iff_ne_zero.mpr ht0) ht
  refine ⟨fun P hP hd ↦ ?_⟩
  set τ := algebraMap R (AdicCompletion (span {t}) R) t
  set d := P.natDegree
  -- Approximate roots: `u k` is a point at which `P` is divisible by `τ ^ (d * k)`, and
  -- consecutive points agree modulo `τ ^ k`.
  choose f hf₁ hf₂ using fun k (α : AdicCompletion (span {t}) R) (h : τ ^ (d * k) ∣ P.eval α) ↦
    exists_pow_dvd_sub_and_pow_dvd_eval hP hd h
  let u : (k : ℕ) → {α // τ ^ (d * k) ∣ P.eval α} := fun k ↦
    Nat.rec ⟨0, by simp⟩ (fun k a ↦ ⟨f k a.val a.property, hf₂ k a.val a.property⟩) k
  obtain ⟨L, hL⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem (I := span {τ})
    (u := fun k ↦ (u k).val) fun k ↦
      (Ideal.mem_span_singleton_pow_smul_top_iff τ _ k).mpr (hf₁ k (u k).val (u k).property)
  -- The limit `L` is a root, as `P(L)` is divisible by every power of `τ`.
  refine ⟨L, IsHausdorff.eq_zero_of_forall_pow_dvd τ fun k ↦ ?_⟩
  have h₁ : τ ^ k ∣ P.eval (u k).val :=
    (pow_dvd_pow τ (Nat.le_mul_of_pos_left k hd)).trans (u k).property
  have h₂ : τ ^ k ∣ P.eval (u k).val - P.eval L :=
    ((Ideal.mem_span_singleton_pow_smul_top_iff τ _ k).mp (hL k)).trans (sub_dvd_eval_sub _ _ P)
  simpa using dvd_sub h₁ h₂

end AbsolutelyIntegrallyClosed

end AdicCompletion
