/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Ideal.AffineBlowup.RegularPair
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.Localization.Tower
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.Locus
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Regularity of the affine blowup algebra of a regular pair

Let `a, g` be a weakly regular sequence on a Noetherian ring `R`, and let `S` be a localization
of `R` away from `a`. The affine blowup algebra `R[g/a] = R[(a, g)/a] ⊆ S`, the chart `D₊(a)` of
the blowup of `Spec R` along `V(a, g)`, is a regular ring as soon as `S` and `R ⧸ (a, g)` are:

* away from `a`, the chart is `S` itself, since `R[g/a]` is an intermediate ring of `S`;
* along `a`, the element `a` is a nonzerodivisor of `R[g/a]` and the quotient
  `R[g/a] ⧸ (a) ≅ R[X] ⧸ (aX - g, a) = R[X] ⧸ (a, g)` is the polynomial ring `(R ⧸ (a, g))[X]`
  (`Ideal.affineBlowupQuotEquivPolynomial`),
  which is regular; regularity then lifts along the nonzerodivisor `a`.

The main instance is the blowup of a two-dimensional regular local ring `A` at its closed point.
If `x, y` generate the maximal ideal `𝔪` of `A`, then `x, y` is a regular sequence, `A_x` is
regular and `A ⧸ 𝔪` is a field, so the chart `A[𝔪/x]` is a regular ring. The charts of `x` and
of `y` cover the blowup of `Spec A` at its closed point, so this blowup is a regular scheme; this is
the local computation behind the regularity of the blowup of a regular two-dimensional scheme at a
closed point, in `TauCeti/AlgebraicGeometry/Blowup/Regular.lean`. The local rings of the chart at
the closed points of the exceptional line are moreover two-dimensional, so blowing up such a point
again stays in the same setting.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.isRegularRing_affineBlowup`: for a weakly regular sequence
  `a, g` on a Noetherian ring with `R_a` and `R ⧸ (a, g)` regular, the affine blowup algebra
  `R[(a, g)/a]` is a regular ring.
* `RingTheory.Sequence.IsWeaklyRegular.height_eq_two_of_isMaximal`: when `a, g` generate a maximal
  ideal of a Noetherian ring `R`, every maximal ideal of `R[(a, g)/a]` containing `a` has height
  two, so the local rings of the blowup at closed points of the exceptional divisor are again
  two-dimensional.
* `TauCeti.IsRegularLocalRing.isRegularRing_affineBlowup_maximalIdeal`: for a regular local ring
  `A` of dimension two and an element `x` of a pair generating its maximal ideal `𝔪`, the affine
  blowup algebra `A[𝔪/x]` is a regular ring.

## References

* The Stacks Project, Lemma 10.106.7 (00NU), for lifting regularity along a nonzerodivisor, and
  Lemma 10.106.3 (00NQ), for regular systems of parameters as regular sequences.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 8.1
  (blowing up), where blowups of regular schemes along regular centres are shown to be regular.
-/

public section

open Polynomial RingTheory.Sequence IsLocalRing

namespace RingTheory.Sequence.IsWeaklyRegular

variable {R : Type*} [CommRing R] {a g : R}

variable (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away a S]

/-- **The chart of a blowup along a regular pair is regular.** Let `a, g` be a weakly regular
sequence on a Noetherian ring `R`, and let `S` be a localization of `R` away from `a`. If `S` and
`R ⧸ (a, g)` are regular rings, then so is the affine blowup algebra `R[(a, g)/a] ⊆ S`, the chart
`D₊(a)` of the blowup of `Spec R` along `V(a, g)`. -/
theorem isRegularRing_affineBlowup [IsNoetherianRing R] (hag : IsWeaklyRegular R [a, g])
    [IsRegularRing S] [IsRegularRing (R ⧸ Ideal.span {a, g})] :
    IsRegularRing ((Ideal.span {a, g}).affineBlowup a S) := by
  set T := (Ideal.span {a, g}).affineBlowup a S
  have : IsNoetherianRing T :=
    isNoetherianRing_of_ringEquiv _ (Ideal.adjoinRootEquivAffineBlowup S hag).toRingEquiv
  -- `T ⧸ (a)` is the regular polynomial ring `(R ⧸ (a, g))[X]`.
  have : IsRegularRing (T ⧸ Ideal.span {algebraMap R T a}) :=
    .of_ringEquiv (Ideal.affineBlowupQuotEquivPolynomial S hag).toRingEquiv.symm
  let M := Algebra.algebraMapSubmonoid T (Submonoid.powers a)
  have : IsLocalization M S := IsLocalization.isLocalization_algebraMapSubmonoid_of_injective
    (Submonoid.powers a) Subtype.val_injective
  rw [← TauCeti.Excellence.regularLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro p
  by_cases hp : algebraMap R T a ∈ p.asIdeal
  · -- Along `a`, regularity lifts from the regular quotient `T ⧸ (a)`.
    have ha := (Ideal.isRegular_algebraMap_affineBlowup (I := Ideal.span {a, g}) (a := a)
      (S := S)).mem_nonZeroDivisors
    exact TauCeti.Excellence.mem_regularLocus.mpr <|
      TauCeti.IsRegularLocalRing.localization_of_isRegularRing_quotient ha p.asIdeal hp
  · -- Away from `a`, the prime `p` comes from the regular localization `S` of `T`.
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap T S)) := by
      rw [PrimeSpectrum.localization_comap_range S M, Set.mem_ofPred_eq, Set.disjoint_left]
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ hn
      exact hp (p.isPrime.mem_of_pow_mem n (by simpa using hn))
    rw [← Set.mem_preimage, M.preimage_comap_regularLocus,
      TauCeti.Excellence.regularLocus_eq_univ]
    trivial

/-- **Closed points of the exceptional fibre have height two.** Let `a, g` be a weakly regular
sequence on a Noetherian ring `R` generating a maximal ideal, and let `S` be a localization of `R`
away from `a`. Every maximal ideal `q` of the chart `R[(a, g)/a]` that contains `a`, a closed point
of the exceptional divisor of the blowup of `Spec R` at `V(a, g)`, has height two. Indeed `(a)` is
a prime of height one, as `R[(a, g)/a] ⧸ (a)` is the polynomial ring `(R ⧸ (a, g))[X]` over a field
and `a` is a nonzerodivisor, and `q ⊋ (a)` lies above a closed point of this affine line. -/
theorem height_eq_two_of_isMaximal [IsNoetherianRing R] (hag : IsWeaklyRegular R [a, g])
    [(Ideal.span {a, g}).IsMaximal] (q : Ideal ((Ideal.span {a, g}).affineBlowup a S))
    [q.IsMaximal] (hq : algebraMap R ((Ideal.span {a, g}).affineBlowup a S) a ∈ q) :
    q.height = 2 := by
  have : IsNoetherianRing ((Ideal.span {a, g}).affineBlowup a S) :=
    isNoetherianRing_of_ringEquiv _ (Ideal.adjoinRootEquivAffineBlowup S hag).toRingEquiv
  let := Ideal.Quotient.field (Ideal.span {a, g})
  let e := (Ideal.affineBlowupQuotEquivPolynomial S hag).toRingEquiv
  -- The exceptional divisor `(a)` is prime, as its quotient is the affine line over a field.
  have : (Ideal.span {algebraMap R ((Ideal.span {a, g}).affineBlowup a S) a}).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact e.toMulEquiv.isDomain _
  -- It is strictly contained in `q`, since the affine line is not a field.
  have hlt : Ideal.span {algebraMap R ((Ideal.span {a, g}).affineBlowup a S) a} < q := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hq) fun h ↦ ?_
    have hmax := h ▸ ‹q.IsMaximal›
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient] at hmax
    exact Polynomial.not_isField _ (e.symm.toMulEquiv.isField hmax)
  have ha := (Ideal.isRegular_algebraMap_affineBlowup (I := Ideal.span {a, g}) (a := a)
    (S := S)).mem_nonZeroDivisors
  have hone := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors ha
    fun hu ↦ Ideal.IsPrime.ne_top' (q.eq_top_of_isUnit_mem hq hu)
  refine le_antisymm ?_ ?_
  · -- Krull: `ht q ≤ dim (R[(a, g)/a] ⧸ (a)) + 1 = dim (R ⧸ (a, g))[X] + 1 = 2`.
    have h := Ideal.height_le_ringKrullDim_quotient_add_one hq
    rw [ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, ← WithBot.coe_one, ← WithBot.coe_add,
      WithBot.coe_le_coe, one_add_one_eq_two] at h
    exact h
  · have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rwa [hone, one_add_one_eq_two] at h

end RingTheory.Sequence.IsWeaklyRegular

namespace TauCeti.IsRegularLocalRing

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]

/-- **Blowing up the closed point of a regular surface: the charts are regular.** Let `A` be a
regular local ring of dimension two whose maximal ideal `𝔪` is generated by `x` and `y`, and let
`S` be a localization of `A` away from `x`. Then the affine blowup algebra `A[𝔪/x] ⊆ S`, the
chart `D₊(x)` of the blowup of `Spec A` at its closed point, is a regular ring. -/
theorem isRegularRing_affineBlowup_maximalIdeal (hdim : ringKrullDim A = 2) {x y : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A) (S : Type*) [CommRing S] [Algebra A S]
    [IsLocalization.Away x S] : IsRegularRing ((maximalIdeal A).affineBlowup x S) := by
  -- A pair generating the maximal ideal of a two-dimensional regular local ring is regular.
  have hreg : IsRegular A [x, y] := isRegular_of_ofList_eq_maximalIdeal
    (by simpa [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_insert] using hxy)
    (by simp [spanFinrank_maximalIdeal_eq_two hdim])
  have : IsRegularRing S := IsRegularRing.of_isLocalization (Submonoid.powers x) S
  have : IsRegularRing (A ⧸ Ideal.span {x, y}) := by
    rw [hxy]
    let := Ideal.Quotient.field (maximalIdeal A)
    infer_instance
  rw [← hxy]
  exact hreg.toIsWeaklyRegular.isRegularRing_affineBlowup S

end TauCeti.IsRegularLocalRing
