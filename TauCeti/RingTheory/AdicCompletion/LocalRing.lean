/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.RegularLocalRing.Flat

import TauCeti.RingTheory.AdicCompletion.Localization.Basic
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Dimension, regularity and depth of the completion of a local ring

Let `R` be a Noetherian local ring with maximal ideal `𝔪`, let `I ⊆ 𝔪` be an ideal and let `R̂` be
the `I`-adic completion of `R`. Then `R̂` is a Noetherian local ring, flat over `R`, with maximal
ideal `𝔪 R̂` and the same residue field. This file shows that `R̂` has the same Krull dimension as
`R`, that `R̂` is regular if and only if `R` is, and that `R̂` is Cohen–Macaulay if and only if `R`
is. For `I = 𝔪` these, together with Mathlib's
`AdicCompletion.spanFinrank_maximalIdeal_eq`, are among the invariants of a local ring that are
unchanged by completion.

Descent of regularity from `R̂` to `R` lets regularity be tested on complete local rings, where the
Cohen structure theorem presents them as quotients of power series rings over a field or, in mixed
characteristic, over a complete discrete valuation ring. Completions along smaller ideals occur as
the completed localisations `lim_n (A ⧸ Iⁿ)_𝔭` of an adic ring `A` with ideal of definition `I` at
an open prime `𝔭`, which have the dimension, regularity and Cohen–Macaulayness of `A_𝔭`.

## Main results

* `TauCeti.AdicCompletion.isLocalHom_evalOneₐ`, `TauCeti.AdicCompletion.isUnit_algebraMap_iff`: for
  any ideal `I` of a commutative ring, units of the completion along `I` are detected modulo `I`.
* `TauCeti.AdicCompletion.isLocalRing_of_le`: the completion of a local ring along an
  ideal `I ⊆ 𝔪` is a local ring.
* `TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le`: its maximal ideal is `𝔪 R̂`.
* `TauCeti.AdicCompletion.isLocalRing_of_isMaximal`,
  `TauCeti.AdicCompletion.maximalIdeal_eq_map_of_isMaximal`: the completion of any commutative ring
  at a finitely generated maximal ideal `J` is a local ring with maximal ideal `J R̂`, and
  `TauCeti.AdicCompletion.isAdicComplete_maximalIdeal_of_isMaximal`: it is complete for it.
* `TauCeti.AdicCompletion.algebraMap_residueField_surjective_of_isMaximal`: a ring that surjects
  onto `A ⧸ J` surjects onto the residue field of the completion of `A` at `J`.
* `TauCeti.AdicCompletion.exists_maximalIdeal_eq_map_sup_span_of_isMaximal`: generators of the
  maximal ideal of the completion at `J`, from generators of that of the localization at `J`.
* `TauCeti.AdicCompletion.ringKrullDim_eq`: `R̂` and `R` have the same Krull dimension.
* `TauCeti.AdicCompletion.isRegularLocalRing_iff`: `R̂` is regular if and only if `R` is.
* `TauCeti.AdicCompletion.isCohenMacaulay_iff`: `R̂` is Cohen–Macaulay if and only if `R` is.
* `TauCeti.AdicCompletion.isRegularLocalRing_iff_of_isMaximal`: completing a Noetherian ring `R` at
  a maximal ideal `p` is regular if and only if any localization `Rₚ` of `R` at `p` is regular.

## References

* [Stacks Project, Lemma 15.44.1](https://stacks.math.columbia.edu/tag/07NV), the dimension of
  the completion.
* [Stacks Project, Lemma 15.44.4](https://stacks.math.columbia.edu/tag/07NY), regularity of the
  completion.
* H. Matsumura, *Commutative Ring Theory*, Corollary of Theorem 23.3, for the Cohen–Macaulay
  property along a flat local homomorphism whose closed fibre is a field.
-/

public section

universe u

open IsLocalRing

namespace TauCeti.AdicCompletion

/-- The projection `R̂ → R ⧸ I` from the completion of a commutative ring along any ideal `I` is a
local homomorphism: an element that is invertible modulo `I` is invertible modulo every `I ^ n`, and
the inverses are compatible. -/
theorem isLocalHom_evalOneₐ {R : Type*} [CommRing R] (I : Ideal R) :
    IsLocalHom (AdicCompletion.evalOneₐ I).toRingHom where
  map_nonunit x hx := by
    have hu (n : ℕ) : IsUnit (x.val n) := by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
      have h₁ : (AdicCompletion.evalOneₐ I).toRingHom x = Ideal.Quotient.mk I r := by
        have h := x.property (Nat.le_add_left 1 n)
        rw [← hr] at h
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AdicCompletion.factorₐ_evalₐ_one,
          ← AdicCompletion.factor_eval_eq_evalₐ I x (by simp)]
        exact congr(Ideal.Quotient.factor _ (Ideal.Quotient.factor (by simp) $h)).symm
      rw [h₁, Ideal.Quotient.isUnit_mk_iff] at hx
      rw [← x.property n.le_succ, ← hr]
      refine Ideal.Quotient.isUnit_mk_iff.mpr ?_
      rw [smul_eq_mul, Ideal.mul_top]
      exact Ideal.sup_pow_eq_top hx
    refine IsUnit.of_mul_eq_one ⟨fun n ↦ Ring.inverse (x.val n), fun {m n} h ↦ ?_⟩
      (AdicCompletion.ext fun n ↦ Ring.mul_inverse_cancel _ (hu n))
    exact ((hu n).map_ringInverse (AdicCompletion.transitionMapₐ I h)).trans
      congr(Ring.inverse $(x.property h))

/-- **Units of a completion are detected modulo the ideal**: an element of `R` becomes a unit in the
`I`-adic completion exactly when it is a unit modulo `I`. -/
theorem isUnit_algebraMap_iff {R : Type*} [CommRing R] {I : Ideal R} {x : R} :
    IsUnit (algebraMap R (AdicCompletion I R) x) ↔ IsUnit (Ideal.Quotient.mk I x) := by
  have := isLocalHom_evalOneₐ I
  rw [← isUnit_map_iff (AdicCompletion.evalOneₐ I).toRingHom,
    ← AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk, RingHom.comp_apply]

section

variable {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}

/-- The completion of a local ring along an ideal contained in the maximal ideal is a local ring:
units are detected by the projection to the local ring `R ⧸ I`. -/
theorem isLocalRing_of_le (hI : I ≤ maximalIdeal R) :
    IsLocalRing (AdicCompletion I R) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have := isLocalHom_evalOneₐ I
  exact (AdicCompletion.evalOneₐ I).toRingHom.domain_isLocalRing

/-- The maximal ideal of the completion of a local ring along a finitely generated ideal `I ⊆ 𝔪`
is generated by the maximal ideal `𝔪` of the ring. -/
theorem maximalIdeal_eq_map_of_le (hI : I ≤ maximalIdeal R) (fg : I.FG) :
    haveI := isLocalRing_of_le hI
    maximalIdeal (AdicCompletion I R) = (maximalIdeal R).map (algebraMap R (AdicCompletion I R)) :=
  haveI := isLocalRing_of_le hI
  (eq_maximalIdeal (AdicCompletion.isMaximal_map_of_le I _ hI fg)).symm

end

section IsMaximal

variable {R : Type*} [CommRing R] (J : Ideal R) [J.IsMaximal]

/-- The completion of a commutative ring at a finitely generated maximal ideal `J` is a local ring:
it is complete along the maximal ideal `J R̂`, which therefore lies in its Jacobson radical. -/
theorem isLocalRing_of_isMaximal (fg : J.FG) : IsLocalRing (AdicCompletion J R) :=
  have := AdicCompletion.isMaximal_map_of_le J J le_rfl fg
  have := AdicCompletion.isAdicComplete_self J fg
  isLocalRing_of_isAdicComplete_maximal (J.map (algebraMap R (AdicCompletion J R)))

/-- The maximal ideal of the completion of a commutative ring at a finitely generated maximal ideal
`J` is `J R̂`. -/
theorem maximalIdeal_eq_map_of_isMaximal (fg : J.FG) :
    haveI := isLocalRing_of_isMaximal J fg
    maximalIdeal (AdicCompletion J R) = J.map (algebraMap R (AdicCompletion J R)) :=
  haveI := isLocalRing_of_isMaximal J fg
  (eq_maximalIdeal (AdicCompletion.isMaximal_map_of_le J J le_rfl fg)).symm

/-- The completion of a commutative ring at a finitely generated maximal ideal is complete for its
maximal ideal. -/
theorem isAdicComplete_maximalIdeal_of_isMaximal (fg : J.FG) :
    haveI := isLocalRing_of_isMaximal J fg
    IsAdicComplete (maximalIdeal (AdicCompletion J R)) (AdicCompletion J R) :=
  haveI := isLocalRing_of_isMaximal J fg
  (maximalIdeal_eq_map_of_isMaximal J fg).symm ▸ AdicCompletion.isAdicComplete_self J fg

end IsMaximal

/-- If the `R`-algebra `A` is such that `R` surjects onto `A ⧸ J`, for a finitely generated maximal
ideal `J`, then `R` surjects onto the residue field of the completion of `A` at `J`. -/
theorem algebraMap_residueField_surjective_of_isMaximal {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (J : Ideal A) [J.IsMaximal] (fg : J.FG)
    (h : Function.Surjective (algebraMap R (A ⧸ J))) :
    haveI := isLocalRing_of_isMaximal J fg
    Function.Surjective (algebraMap R (ResidueField (AdicCompletion J A))) := by
  have := isLocalRing_of_isMaximal J fg
  intro z
  obtain ⟨z, rfl⟩ := residue_surjective z
  obtain ⟨r, hr⟩ := h (AdicCompletion.evalOneₐ J z)
  -- `z` and the image of `r` agree modulo `J`, so they differ by an element of the maximal ideal.
  have hz : algebraMap R (AdicCompletion J A) r - z ∈ maximalIdeal (AdicCompletion J A) := by
    rw [maximalIdeal_eq_map_of_isMaximal J fg, ← AdicCompletion.ker_evalOneₐ_eq_map J fg]
    simp [← hr]
  refine ⟨r, ?_⟩
  rwa [IsScalarTower.algebraMap_apply R (AdicCompletion J A), ResidueField.algebraMap_eq,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

/-- Let `J` be a finitely generated maximal ideal of an `R`-algebra `A`. If the maximal ideal of a
localization `S` of `A` at `J` is generated by the image of an ideal `I` of `R` and a family of
further elements, then so is the maximal ideal of the completion of `A` at `J`, with a family
indexed by the same type. -/
theorem exists_maximalIdeal_eq_map_sup_span_of_isMaximal {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (J : Ideal A) [J.IsMaximal] (fg : J.FG) (S : Type*) [CommRing S]
    [Algebra A S] [Algebra R S] [IsScalarTower R A S] [IsLocalization.AtPrime S J] [IsLocalRing S]
    {I : Ideal R} {ι : Type*} {y : ι → S}
    (hy : maximalIdeal S = I.map (algebraMap R S) ⊔ Ideal.span (Set.range y)) :
    haveI := isLocalRing_of_isMaximal J fg
    ∃ z : ι → AdicCompletion J A, maximalIdeal (AdicCompletion J A) =
      I.map (algebraMap R (AdicCompletion J A)) ⊔ Ideal.span (Set.range z) := by
  have := isLocalRing_of_isMaximal J fg
  let e := _root_.AdicCompletion.equivMaximalIdealOfAtPrime J S
  let ψ : S →ₐ[A] AdicCompletion J A :=
    (e.symm : AdicCompletion (maximalIdeal S) S →ₐ[A] _).comp (IsScalarTower.toAlgHom A S _)
  have hψ : (maximalIdeal S).map ψ = maximalIdeal (AdicCompletion J A) := by
    rw [maximalIdeal_eq_map_of_isMaximal J fg, ← IsLocalization.AtPrime.map_eq_maximalIdeal J S,
      Ideal.map_map, ψ.comp_algebraMap]
  have hI : (I.map (algebraMap R S)).map ψ = I.map (algebraMap R (AdicCompletion J A)) := by
    rw [Ideal.map_map, IsScalarTower.algebraMap_eq R A S, ← RingHom.comp_assoc,
      ψ.comp_algebraMap, ← IsScalarTower.algebraMap_eq]
  exact ⟨ψ ∘ y, by rw [← hψ, hy, Ideal.map_sup, hI, Ideal.map_span, Set.range_comp,
    RingHom.coe_coe]⟩

section

variable {R : Type*} [CommRing R] [IsLocalRing R] {I : Ideal R}

variable [IsNoetherianRing R]

/-- The completion of a Noetherian local ring along an ideal contained in the maximal ideal has
the same Krull dimension as the ring. -/
@[stacks 07NV]
theorem ringKrullDim_eq (hI : I ≤ maximalIdeal R) :
    ringKrullDim (AdicCompletion I R) = ringKrullDim R :=
  haveI := isLocalRing_of_le hI
  ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
    (maximalIdeal_eq_map_of_le hI (IsNoetherian.noetherian I)).symm

/-- The completion of a Noetherian local ring along an ideal contained in the maximal ideal is
regular if and only if the ring is. -/
@[stacks 07NY]
theorem isRegularLocalRing_iff (hI : I ≤ maximalIdeal R) :
    IsRegularLocalRing (AdicCompletion I R) ↔ IsRegularLocalRing R :=
  haveI := isLocalRing_of_le hI
  isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq
    (maximalIdeal_eq_map_of_le hI (IsNoetherian.noetherian I)).symm

/-- The completion of a Noetherian local ring along an ideal contained in the maximal ideal is
Cohen–Macaulay if and only if the ring is: the completion is flat with closed fibre its residue
field. -/
theorem isCohenMacaulay_iff {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    haveI := isLocalRing_of_le hI
    Module.IsCohenMacaulay (AdicCompletion I R) (AdicCompletion I R) ↔
      Module.IsCohenMacaulay R R :=
  haveI := isLocalRing_of_le hI
  Module.isCohenMacaulay_self_iff_of_flat_of_map_maximalIdeal_eq
    (maximalIdeal_eq_map_of_le hI (IsNoetherian.noetherian I)).symm

end

/-- The completion of a regular local ring at its maximal ideal is regular. -/
instance {R : Type*} [CommRing R] [IsRegularLocalRing R] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) :=
  (isRegularLocalRing_iff le_rfl).mpr ‹_›

/-- Completing a Noetherian ring `R` at a maximal ideal `p` yields a regular local ring if and only
if any localization `Rₚ` of `R` at `p` is a regular local ring. -/
theorem isRegularLocalRing_iff_of_isMaximal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsMaximal] (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ] :
    IsRegularLocalRing (AdicCompletion p R) ↔ IsRegularLocalRing Rₚ := by
  have : IsNoetherianRing Rₚ := IsLocalization.isNoetherianRing p.primeCompl Rₚ ‹_›
  let e := (_root_.AdicCompletion.equivMaximalIdealOfAtPrime p Rₚ).toRingEquiv
  exact ⟨fun _ ↦ (isRegularLocalRing_iff le_rfl).mp (.of_ringEquiv e),
    fun _ ↦ .of_ringEquiv (R := AdicCompletion (maximalIdeal Rₚ) Rₚ) e.symm⟩

end TauCeti.AdicCompletion
