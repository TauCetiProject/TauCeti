/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.SerreCondition.Normal
public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.Depth.Flat

import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Normality along flat maps that are surjective modulo an ideal

Let `A → B` be a flat ring map with `B` Noetherian, and `I` an ideal of `A` such that
`A ⧸ I → B ⧸ I B` is surjective. Then every prime `Q` of `B` containing `I B` is extended from the
prime `p = Q ∩ A`, so the maximal ideal of `A_p` generates that of `B_Q`, and the flat local
homomorphism `A_p → B_Q` has the residue field of `B_Q` as closed fibre. Such a homomorphism
preserves and reflects regularity and keeps the dimension and the depth. By Serre's criterion,
`B` is therefore normal as soon as `A` is normal at the primes containing `I` and `B` is normal
at the primes not containing `I B`.

The typical example is the base change `A → A ⊗[R] R̂` of an `R`-algebra `A` to the completion
`R̂` of a Noetherian ring `R` along an ideal `J`, with `I = J A`. The completion is flat over `R`
and `R ⧸ J → R̂ ⧸ J R̂` is bijective (`AdicCompletion.quotientMap_algebraMap_bijective_one`), and
surjectivity modulo `J` survives base change (`Ideal.quotientMap_tensorProduct_surjective`).
For a model `A` over a discrete valuation ring `R`, with `J` the maximal ideal of `R`, this
reduces normality of the base change of a normal model to the completion of `R` to normality of
its generic fibre. Normality of such base changes is how one passes from a normal model over a
possibly non-excellent discrete valuation ring to excellent rings, whose normal local rings have
normal completions, as Lipman's resolution of singularities by normalized blowups requires.

## Main results

* `TauCeti.isRegularLocalRing_localization_iff_of_quotientMap_surjective`,
  `TauCeti.ringKrullDim_localization_eq_of_quotientMap_surjective` and
  `TauCeti.depth_localization_eq_of_quotientMap_surjective`: at a prime `Q` of `B` containing
  `I B`, lying over `p`, the local ring `B_Q` is regular exactly when `A_p` is, and has the same
  dimension and depth. The maximal ideal of `A_p` generates that of `B_Q`
  (`Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective`).
* `TauCeti.forall_isDomain_and_isIntegrallyClosed_of_quotientMap_surjective`: if `A` is normal at
  the primes containing `I` and `B` is normal at the primes not containing `I B`, then `B` is
  normal.

## References

* [Stacks Project, Lemma 10.157.4](https://stacks.math.columbia.edu/tag/031S), Serre's criterion
  for normality.
* [Stacks Project, Lemma 55.8.2](https://stacks.math.columbia.edu/tag/0C2T), for the use of normal
  completed local rings in constructing regular models.
* H. Matsumura, *Commutative Ring Theory*, Theorems 15.1, 23.3 and 23.7, for dimension, depth and
  regularity along flat local homomorphisms.
-/

public section

universe u

open IsLocalRing

namespace TauCeti

section Flat

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  [IsNoetherianRing B] {I : Ideal A}
  (hI : Function.Surjective
    (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map))
  (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)]
  (hQ : I.map (algebraMap A B) ≤ Q)

include hI hQ

/-- Let `A → B` be flat with `B` Noetherian and `A ⧸ I → B ⧸ IB` surjective. At a prime `Q` of
`B` containing `IB`, lying over `p`, the local ring `B_Q` is regular if and only if `A_p` is. -/
theorem isRegularLocalRing_localization_iff_of_quotientMap_surjective :
    IsRegularLocalRing (Localization.AtPrime Q) ↔ IsRegularLocalRing (Localization.AtPrime p) :=
  isRegularLocalRing_iff_of_flat_of_map_maximalIdeal_eq
    (Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective hI p Q hQ)

/-- Let `A → B` be flat with `B` Noetherian and `A ⧸ I → B ⧸ IB` surjective. At a prime `Q` of
`B` containing `IB`, lying over `p`, the local rings `B_Q` and `A_p` have the same dimension. -/
theorem ringKrullDim_localization_eq_of_quotientMap_surjective :
    ringKrullDim (Localization.AtPrime Q) = ringKrullDim (Localization.AtPrime p) :=
  ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
    (Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective hI p Q hQ)

end Flat

/-! The flat depth formula needs `A` and `B` in the same universe. -/

section Depth

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
  [IsNoetherianRing B] {I : Ideal A}
  (hI : Function.Surjective
    (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map))
  (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)]
  (hQ : I.map (algebraMap A B) ≤ Q)

include hI hQ

/-- Let `A → B` be flat with `B` Noetherian and `A ⧸ I → B ⧸ IB` surjective. At a prime `Q` of
`B` containing `IB`, lying over `p`, the local rings `B_Q` and `A_p` have the same depth. -/
theorem depth_localization_eq_of_quotientMap_surjective :
    depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) =
      depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) :=
  depth_eq_of_flat_of_map_maximalIdeal_eq
    (Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective hI p Q hQ)

omit [Q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime Q)] in
/-- Let `A → B` be flat with `B` Noetherian and `A ⧸ I → B ⧸ IB` surjective. At a prime `Q` of
`B` containing `IB`, if `A` is normal at the prime below `Q` then `B_Q` is regular in dimension
at most one and has depth at least `min (2, dim B_Q)`. -/
private theorem serre_localization_of_quotientMap_surjective
    (hA : IsDomain (Localization.AtPrime (Q.under A)) ∧
      IsIntegrallyClosed (Localization.AtPrime (Q.under A))) :
    ((Q.height ≤ 1) → IsRegularLocalRing (Localization.AtPrime Q)) ∧
      min 2 (ringKrullDim (Localization.AtPrime Q)) ≤
        (depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) :
          WithBot ℕ∞) := by
  let := Localization.AtPrime.algebraOfLiesOver (Q.under A) Q
  obtain ⟨_, _⟩ := hA
  have h := Ideal.map_maximalIdeal_localization_eq_of_quotientMap_surjective hI (Q.under A) Q hQ
  have : IsLocalHom (algebraMap (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q)) :=
    ((local_hom_tfae _).out 1 3).mpr h.le
  have : Module.FaithfullyFlat (Localization.AtPrime (Q.under A)) (Localization.AtPrime Q) :=
    .of_flat_of_isLocalHom
  have : IsNoetherianRing (Localization.AtPrime (Q.under A)) := .of_faithfullyFlat
    (Localization.AtPrime Q)
  have hdim := ringKrullDim_localization_eq_of_quotientMap_surjective hI (Q.under A) Q hQ
  refine ⟨fun hQ₁ ↦ ?_, ?_⟩
  · refine (isRegularLocalRing_localization_iff_of_quotientMap_surjective hI (Q.under A) Q
      hQ).mpr
      (IsLocalRing.isRegularLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_one ?_)
    rw [← hdim, IsLocalization.AtPrime.ringKrullDim_eq_height Q]
    exact_mod_cast hQ₁
  · rw [hdim, depth_localization_eq_of_quotientMap_surjective hI (Q.under A) Q hQ]
    exact IsLocalRing.min_two_ringKrullDim_le_depth_of_isIntegrallyClosed

end Depth

/-- **Normality along a flat map that is surjective modulo an ideal.** Let `A → B` be flat with
`B` Noetherian and `A ⧸ I → B ⧸ IB` surjective. If `A` is normal at every prime containing `I`
and `B` is normal at every prime not containing `IB`, then `B` is normal: every localization of
`B` at a prime is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_of_quotientMap_surjective {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [IsNoetherianRing B] {I : Ideal A}
    (hI : Function.Surjective
      (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map))
    (hA : ∀ (p : Ideal A) [p.IsPrime], I ≤ p →
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (hB : ∀ (Q : Ideal B) [Q.IsPrime], ¬ I.map (algebraMap A B) ≤ Q →
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)) :
    ∀ (Q : Ideal B) [Q.IsPrime],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  -- Serre's criterion: check `(R_1)` and `(S_2)` at every prime `Q` of `B`.
  have key (Q : Ideal B) [Q.IsPrime] :
      ((Q.height ≤ 1) → IsRegularLocalRing (Localization.AtPrime Q)) ∧
        min 2 (ringKrullDim (Localization.AtPrime Q)) ≤
          (depth (ModuleCat.of (Localization.AtPrime Q) (Localization.AtPrime Q)) :
            WithBot ℕ∞) := by
    by_cases hQ : I.map (algebraMap A B) ≤ Q
    · -- Above `I`, the local rings of `B` and `A` have the same regularity, dimension and depth.
      exact serre_localization_of_quotientMap_surjective hI Q hQ
        (hA _ (Ideal.map_le_iff_le_comap.mp hQ))
    · -- Away from `I`, `B` is normal by hypothesis.
      obtain ⟨_, _⟩ := hB Q hQ
      refine ⟨fun hQ₁ ↦
        IsLocalRing.isRegularLocalRing_of_isIntegrallyClosed_of_ringKrullDim_le_one ?_,
        IsLocalRing.min_two_ringKrullDim_le_depth_of_isIntegrallyClosed⟩
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q]
      exact_mod_cast hQ₁
  exact forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
    ⟨Ring.satisfiesSerreR_iff.mpr fun Q _ hQ ↦ (key Q).1 (by exact_mod_cast hQ),
      Module.satisfiesSerreS_self_iff.mpr fun Q _ ↦ by exact_mod_cast (key Q).2⟩

end TauCeti
