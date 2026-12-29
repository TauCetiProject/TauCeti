/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Tower
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Flat.Jacobson
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Surjective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Detecting flatness by completing the target

For an algebra `S` over a commutative ring `R`, with `S` Noetherian and local,
flatness over `R` is equivalent to flatness of the maximal-ideal completion of `S`
over `R`. Only the target is completed: `R` need not be local or Noetherian.

This criterion allows one to establish flatness of a local analytic algebra over
its base by identifying its completion with a flat formal algebra. The formal
presentation is a separate input; no analytic-to-formal comparison is assumed here.

In particular, a local homomorphism `A → B` of Noetherian local rings inducing bijections
`A ⧸ 𝔪_A ^ k → B ⧸ 𝔪_B ^ k` for every `k` is faithfully flat: the completion of `B` is that of
`A`, which is flat over `A`. This is how the algebraic local ring of a complex scheme at a closed
point compares with the analytic one. Conversely, a flat local homomorphism `A → B` of local
rings, not necessarily Noetherian, induces such bijections as soon as every element of `B` is
congruent modulo `𝔪_A B` to an element of the image of `A`: then `𝔪_A B = 𝔪_B`, the jets are
onto by successive approximation, and they are injective because `B` is faithfully flat over `A`.
This is how a base change along a flat map that is onto modulo an ideal keeps the completed local
rings above that ideal (Stacks, Lemma 54.11.1 (0BG5)).

More generally, an adic completion of a ring along an ideal in its Jacobson radical
is faithfully flat as soon as it is flat, which Mathlib supplies for Noetherian rings.
The completion has the same quotient by the ideal as the ring, so every maximal ideal
extends to a proper ideal of the completion. The flatness hypothesis is kept separate
because it can hold without Noetherianity of the ring itself: for instance, the
completion of a henselization is flat over it before the henselization is known to be
Noetherian.

## Main results

* `AdicCompletion.faithfullyFlat_of_le_jacobson`: a flat adic completion along an ideal
  in the Jacobson radical is faithfully flat.
* `AdicCompletion.faithfullyFlat_of_isLocalRing`: the maximal-ideal completion of a
  Noetherian local ring is faithfully flat.
* `AdicCompletion.flat_iff_of_isLocalRing`: completing a Noetherian local target detects
  flatness over any base.
* `Module.FaithfullyFlat.of_bijective_quotientMap_maximalIdeal_pow`: a local homomorphism of
  Noetherian local rings which is bijective modulo every power of the maximal ideals is faithfully
  flat, since both rings then have the same completion.
* `Ideal.quotientMap_maximalIdeal_pow_bijective_of_flat`: conversely, a flat local homomorphism
  `A → B` such that `A` maps onto `B ⧸ 𝔪_A B` is bijective modulo every power of the maximal
  ideals.

## References

* Stacks Project, Lemma 10.39.10, Tag 039V (flatness in a faithfully flat tower).
* Atiyah and Macdonald, *Introduction to Commutative Algebra*, Chapter 10
  (completion of Noetherian local rings).
* [Stacks Project, Lemma 54.11.1 (0BG5)](https://stacks.math.columbia.edu/tag/0BG5), whose proof
  compares the jets of a local ring and of its base change to a completion.
-/

public section

namespace AdicCompletion

/-- An adic completion along an ideal in the Jacobson radical is faithfully flat once it is
flat, for instance over a Noetherian ring. -/
theorem faithfullyFlat_of_le_jacobson {S : Type*} [CommRing S] {J : Ideal S}
    [Module.Flat S (AdicCompletion J S)] (hJ : J ≤ Ring.jacobson S) :
    Module.FaithfullyFlat S (AdicCompletion J S) :=
  .of_le_jacobson_of_algHom ((Ideal.pow_le_self one_ne_zero).trans hJ) (evalₐ J 1)

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [IsNoetherianRing S] [IsLocalRing S]

/-- The maximal-ideal completion of a Noetherian local ring is faithfully flat over it. -/
instance faithfullyFlat_of_isLocalRing :
    Module.FaithfullyFlat S (AdicCompletion (IsLocalRing.maximalIdeal S) S) :=
  faithfullyFlat_of_le_jacobson (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge

/-- Completing a Noetherian local target detects flatness over any base ring.
The base is unchanged, and need not be local or Noetherian. -/
theorem flat_iff_of_isLocalRing :
    Module.Flat R (AdicCompletion (IsLocalRing.maximalIdeal S) S) ↔ Module.Flat R S :=
  (Module.Flat.iff_of_faithfullyFlat R S _).symm

end AdicCompletion

open IsLocalRing in
/-- **Faithful flatness from agreement of jets.** A local homomorphism `A → B` of Noetherian local
rings which induces bijections `A ⧸ 𝔪_A ^ k → B ⧸ 𝔪_B ^ k` for every `k` is faithfully flat: the
completion of `B` is the completion of `A`, which is flat over `A`, and completing the Noetherian
local ring `B` detects flatness. -/
theorem Module.FaithfullyFlat.of_bijective_quotientMap_maximalIdeal_pow {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [IsLocalHom (algebraMap A B)]
    (h : ∀ k, Function.Bijective (Ideal.quotientMap (maximalIdeal B ^ k) (algebraMap A B)
      ((Ideal.pow_right_mono (maximalIdeal_comap (algebraMap A B)).ge k).trans
        (Ideal.le_comap_pow _ k)))) :
    Module.FaithfullyFlat A B := by
  let e := AdicCompletion.mapEquivOfBijective (Algebra.ofId A B)
    (maximalIdeal_comap (algebraMap A B)).ge h
  have : Module.Flat A B := (AdicCompletion.flat_iff_of_isLocalRing A B).mp
    (Module.Flat.of_linearEquiv e.symm.toLinearEquiv)
  exact .of_flat_of_isLocalHom

open IsLocalRing in
/-- **Agreement of jets along a flat local homomorphism.** Let `A → B` be a flat local
homomorphism of local rings such that every element of `B` is congruent modulo `𝔪_A B` to an
element of the image of `A`. Then `A ⧸ 𝔪_A ^ k → B ⧸ 𝔪_B ^ k` is bijective for every `k`. For
Noetherian rings, `Module.FaithfullyFlat.of_bijective_quotientMap_maximalIdeal_pow` is a converse.
-/
theorem Ideal.quotientMap_maximalIdeal_pow_bijective_of_flat {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (h : Function.Surjective ((Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))).comp
      (algebraMap A B))) (k : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal B ^ k) (algebraMap A B)
      ((Ideal.pow_right_mono (maximalIdeal_comap (algebraMap A B)).ge k).trans
        (Ideal.le_comap_pow _ k))) := by
  -- The maximal ideal of `A` generates that of `B`: if `a ≡ b` modulo `𝔪_A B` with `b ∈ 𝔪_B`,
  -- then `a ∈ 𝔪_A` since the homomorphism is local.
  have hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    have hJ : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
      Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap _).ge
    refine le_antisymm hJ fun y hy ↦ ?_
    obtain ⟨x, hx⟩ := h (Ideal.Quotient.mk _ y)
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at hx
    have hx' : x ∈ maximalIdeal A := by
      rw [← maximalIdeal_comap (algebraMap A B), Ideal.mem_comap,
        ← sub_add_cancel (algebraMap A B x) y]
      exact add_mem (hJ hx) hy
    simpa using Ideal.sub_mem _ (Ideal.mem_map_of_mem _ hx') hx
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  refine ⟨Ideal.quotientMap_injective' ?_, fun q ↦ ?_⟩
  · -- Faithful flatness: `𝔪_A ^ k B ∩ A = 𝔪_A ^ k`.
    rw [← hmax, ← Ideal.map_pow, Ideal.comap_map_eq_self_of_faithfullyFlat]
  · -- Successive approximation: `A` maps onto `B ⧸ (𝔪_A B) ^ k`.
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨x, hx⟩ := Ideal.mk_map_pow_comp_surjective h k (Ideal.Quotient.mk _ y)
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [hmax] at hx
    rw [Ideal.quotientMap_mk]
    exact hx
