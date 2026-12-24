/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import TauCeti.RingTheory.Localization.Ideal

/-!
# Spreading out reduced Gröbner bases from a localization

Let `B` be a commutative ring, `L` its localization at a submonoid `M` of nonzerodivisors (for
instance the fraction field of a domain), and `J` an ideal of `B[σ]`. A finite reduced monic
Gröbner basis of the extended ideal `J L[σ]` involves only finitely many denominators, both in its
coefficients and in its expressions in terms of elements of `J`. Inverting a single element
`s ∈ M` clears all of them, and the basis then lifts to a reduced monic Gröbner basis of the
extended ideal `J B[1/s][σ]`. Since `B[1/s] → L` is injective, being reduced and a Gröbner basis
can be read off after mapping to `L` (`MonomialOrder.isReducedGroebnerBasis_map_iff`).

So a polynomial family in finitely many variables over an integral domain has, on a nonempty basic
open subset of the parameter space, a single reduced monic Gröbner basis with coefficients in
`B[1/s]`. Its image along any coefficient map from `B[1/s]` to a nontrivial ring, for instance to
the residue field of a prime not containing `s`, is the reduced monic Gröbner basis of the
extended ideal there, with the same leading exponents
(`MonomialOrder.IsReducedGroebnerBasis.map` and
`MonomialOrder.IsReducedGroebnerBasis.image_degree_eq_of_map`). Each basis element is moreover
`s⁻¹` times the image of an element of `J`, which keeps track of the basis as polynomials over `B`.

## Main results

* `MonomialOrder.IsReducedGroebnerBasis.exists_isReducedGroebnerBasis_away`: a finite reduced
  monic Gröbner basis of `J L[σ]` lifts to a reduced monic Gröbner basis of `J B[1/s][σ]` for some
  `s ∈ M`, whose elements times `s` are images of elements of `J`.
* `MonomialOrder.exists_isReducedGroebnerBasis_away`: over an integral domain `B`, in finitely
  many variables, every ideal `J` of `B[σ]` has a finite reduced monic Gröbner basis after
  inverting some nonzero `s ∈ B`.

## References

* Michael Wibmer, *Gröbner bases for families of affine or projective schemes*, J. Symbolic
  Comput. 42 (2007), 803-834 (arXiv:math/0608019v1). Spreading out a Gröbner basis from the
  generic point of a component of the parameter space is the inductive step in the construction
  of comprehensive Gröbner systems; compare the proof of Theorem 11 there.
* Volker Weispfenning, *Comprehensive Gröbner bases*, J. Symbolic Comput. 14 (1992), 1-29.
-/

public section

open MvPolynomial

namespace MonomialOrder

variable {σ B : Type*} [CommRing B] {m : MonomialOrder σ}

variable {M : Submonoid B} {L : Type*} [CommRing L] [Algebra B L] [IsLocalization M L]
  {J : Ideal (MvPolynomial σ B)} {G : Set (MvPolynomial σ L)}

/-- **Spreading out a reduced Gröbner basis.** Let `L` be the localization of `B` at a submonoid
`M` of nonzerodivisors and `G` a finite reduced monic Gröbner basis of the extension of `J` to
`L[σ]`. Then for some `s ∈ M` there is a finite reduced monic Gröbner basis `H` of the extension
of `J` to `B[1/s][σ]` such that

* `s` times each element of `H` is the image of an element of `J`;
* the image of `H` in `L[σ]` is `G`, along the coefficient map `B[1/s] → L` (which exists and
  is unique, as the image of `s` in `L` is a unit). -/
theorem IsReducedGroebnerBasis.exists_isReducedGroebnerBasis_away (hM : M ≤ nonZeroDivisors B)
    (hG : m.IsReducedGroebnerBasis G (J.map (MvPolynomial.map (algebraMap B L))))
    (hfin : G.Finite) :
    ∃ s ∈ M, ∃ H : Set (MvPolynomial σ (Localization.Away s)), H.Finite ∧
      m.IsReducedGroebnerBasis H (J.map (MvPolynomial.map (algebraMap B _))) ∧
      (∀ h ∈ H, ∃ f ∈ J, MvPolynomial.map (algebraMap B _) f = C (algebraMap B _ s) * h) ∧
      ∀ ψ : Localization.Away s →+* L, ψ.comp (algebraMap B _) = algebraMap B L →
        MvPolynomial.map ψ '' H = G := by
  obtain ⟨s, hs, hnum⟩ := exists_map_eq_C_mul_of_subset_map (M := M) hfin
    hG.isGroebnerBasis.subset
  choose! f hfJ hf using hnum
  set S := Localization.Away s
  -- The lift of `g ∈ G` is `s⁻¹` times the image in `B[1/s][σ]` of its numerator `f g ∈ J`.
  obtain ⟨lift, hlift⟩ : ∃ lift : MvPolynomial σ L → MvPolynomial σ S, ∀ g,
      lift g = C (IsLocalization.Away.invSelf s) * MvPolynomial.map (algebraMap B S) (f g) :=
    ⟨_, fun _ ↦ rfl⟩
  have himage (ψ : S →+* L) (hψ : ψ.comp (algebraMap B S) = algebraMap B L) :
      MvPolynomial.map ψ '' (lift '' G) = G := by
    -- The image of `s⁻¹` under `ψ` is the inverse of `s` in `L`.
    have hunit : ψ (IsLocalization.Away.invSelf s) * algebraMap B L s = 1 := by
      rw [← hψ, RingHom.comp_apply, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    rw [Set.image_image]
    refine (Set.image_congr fun g hg ↦ ?_).trans (Set.image_id' G)
    rw [hlift, map_mul, map_C, map_map, hψ, hf g hg, ← mul_assoc, ← C_mul, hunit, C_1, one_mul]
  -- The coefficient map `B[1/s] → L` is injective, since `B → L` is.
  let ψ : S →+* L := IsLocalization.Away.lift s (IsLocalization.map_units L ⟨s, hs⟩)
  have hψ : ψ.comp (algebraMap B S) = algebraMap B L := IsLocalization.Away.lift_comp s _
  have hψinj : Function.Injective ψ :=
    IsLocalization.injective_of_map_algebraMap_zero (M := .powers s) S ψ fun x hx ↦ by
      rw [← RingHom.comp_apply, hψ, ← map_zero (algebraMap B L)] at hx
      rw [IsLocalization.injective L hM hx, map_zero]
  have hJ : (J.map (MvPolynomial.map (algebraMap B S))).map (MvPolynomial.map ψ) =
      J.map (MvPolynomial.map (algebraMap B L)) := by
    rw [Ideal.map_map, ← hψ]
    exact congrArg (J.map ·) (RingHom.ext fun p ↦ map_map _ _ p)
  have hsub : lift '' G ⊆ J.map (MvPolynomial.map (algebraMap B S)) := by
    rintro _ ⟨g, hg, rfl⟩
    rw [hlift]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hfJ g hg))
  refine ⟨s, hs, lift '' G, hfin.image lift,
    (isReducedGroebnerBasis_map_iff hψinj hsub).1 (by rwa [himage ψ hψ, hJ]), ?_, himage⟩
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨f g, hfJ g hg, ?_⟩
  rw [hlift, ← mul_assoc, ← C_mul, IsLocalization.Away.mul_invSelf, C_1, one_mul]

/-- **Spreading out the generic reduced Gröbner basis.** Over an integral domain `B`, in finitely
many variables, every ideal `J` of `B[σ]` has a finite reduced monic Gröbner basis `H` after
inverting some nonzero `s ∈ B`, and `s` times each element of `H` is the image of an element of
`J`. The image of `H` in the fraction field of `B`, or in any other nontrivial ring receiving
`B[1/s]`, is the reduced monic Gröbner basis of the extended ideal there
(`MonomialOrder.IsReducedGroebnerBasis.map`). -/
theorem exists_isReducedGroebnerBasis_away [IsDomain B] [Finite σ] (m : MonomialOrder σ)
    (J : Ideal (MvPolynomial σ B)) :
    ∃ s : B, s ≠ 0 ∧ ∃ H : Set (MvPolynomial σ (Localization.Away s)), H.Finite ∧
      m.IsReducedGroebnerBasis H (J.map (map (algebraMap B (Localization.Away s)))) ∧
      ∀ h ∈ H, ∃ f ∈ J,
        map (algebraMap B (Localization.Away s)) f =
          C (algebraMap B (Localization.Away s) s) * h := by
  obtain ⟨G, hG⟩ := exists_isReducedGroebnerBasis m (J.map (map (algebraMap B (FractionRing B))))
  obtain ⟨s, hs, H, hH, hred, hnum, -⟩ :=
    hG.exists_isReducedGroebnerBasis_away le_rfl hG.finite
  exact ⟨s, nonZeroDivisors.ne_zero hs, H, hH, hred, hnum⟩

end MonomialOrder
