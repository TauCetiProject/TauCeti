/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Jacobson.Ring
public import TauCeti.RingTheory.Ideal.Height

/-!
# Inverting an element of the Jacobson radical of a Noetherian ring

Let `R` be a Noetherian ring and `x` an element of its Jacobson radical. Then the localization
`R[1/x]` is a Jacobson ring: every prime ideal of `R[1/x]` is an intersection of maximal ideals.
Unlike Mathlib's `isJacobsonRing_localization`, this does not ask `R` to be Jacobson, and a local
ring of positive dimension never is.

For a Noetherian local ring `R` and `x` in its maximal ideal, `Spec R[1/x]` is the complement of
`V(x)` in the punctured spectrum. The main example is the generic fibre `A[1/ϖ]` of a complete
Noetherian local algebra `A` over a complete discrete valuation ring with uniformizer `ϖ`, such as
a local Galois deformation ring. There an element of `A[1/ϖ]` lying in every maximal ideal is
nilpotent, which is how Zariski density of a set of closed points of the generic fibre is detected.

The maximal ideals of `R[1/x]` come from the primes `q` of `R` with `x ∉ q` such that every prime
strictly containing `q` contains `x`. Given a prime `p` of `R` with `x ∉ p` and an element `r ∉ p`,
a prime `q ⊇ p` maximal among those not containing `x * r` is of this kind. Indeed, the nonzero
element `x * r` of the Noetherian domain `R ⧸ q` lies in all of its nonzero primes, so `R ⧸ q` has
dimension at most one by `TauCeti.krullDimLE_one_of_mem_of_ne_bot`. Every prime strictly containing
`q` is then maximal, and so contains `x`.

## Main results

* `TauCeti.isJacobsonRing_localization_of_mem_jacobson`: the localization of a Noetherian ring at
  an element of its Jacobson radical is a Jacobson ring.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique IV*, troisième partie,
  Publ. Math. IHÉS 28 (1966), §10.5, for Jacobson preschemes and the punctured spectrum of a
  Noetherian local ring.
* G. Böckle, A. Iyengar and V. Paškūnas, *On local Galois deformation rings* (2023), §3, for the
  generic fibres of complete local Noetherian algebras.
-/

public section

namespace TauCeti

open Ideal

variable {R : Type*} [CommRing R]

/-- The preimage in `R` of a nonzero ideal of `R ⧸ q` strictly contains `q`. -/
private theorem lt_comap_mk {q : Ideal R} {P : Ideal (R ⧸ q)} (hP : P ≠ ⊥) :
    q < P.comap (Ideal.Quotient.mk q) := by
  simpa [← RingHom.ker_eq_comap_bot] using
    (Ideal.orderEmbeddingOfSurjective _ Ideal.Quotient.mk_surjective).strictMono
      (bot_lt_iff_ne_bot.mpr hP)

/-- If `R ⧸ q` has dimension at most one, every prime strictly containing `q` is maximal. -/
private theorem isMaximal_of_lt {q Q : Ideal R} [q.IsPrime] [Ring.KrullDimLE 1 (R ⧸ q)]
    [Q.IsPrime] (h : q < Q) : Q.IsMaximal := by
  have := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le h.le)
  have := (Q.map (Ideal.Quotient.mk q)).isMaximal_of_isPrime_of_ne_bot
    (by simpa [Ideal.map_eq_bot_iff_le_ker] using h.not_ge)
  simpa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, h.le] using
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      (K := Q.map (Ideal.Quotient.mk q))

variable [IsNoetherianRing R] {x : R}

/-- Let `x` lie in the Jacobson radical of a Noetherian ring `R`, and let `p` be a prime not
containing `x` or `r`. Then some prime `q ⊇ p` contains neither `x` nor `r`, while every prime
strictly containing `q` contains `x`. -/
private theorem exists_le_isPrime_forall_lt_mem (hx : x ∈ Ring.jacobson R) {p : Ideal R}
    [p.IsPrime] (hxp : x ∉ p) {r : R} (hrp : r ∉ p) :
    ∃ q : Ideal R, q.IsPrime ∧ p ≤ q ∧ x ∉ q ∧ r ∉ q ∧
      ∀ Q : Ideal R, Q.IsPrime → q < Q → x ∈ Q := by
  -- Take `q` maximal among the primes containing `p` but not `x * r`.
  obtain ⟨q, ⟨hq, hpq, hxrq⟩, hqmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {q : Ideal R | q.IsPrime ∧ p ≤ q ∧ x * r ∉ q}
    ⟨p, ‹_›, le_rfl, fun h ↦ (‹p.IsPrime›.mem_or_mem h).elim hxp hrp⟩
  refine ⟨q, hq, hpq, fun h ↦ hxrq (mul_mem_right _ _ h), fun h ↦ hxrq (mul_mem_left _ _ h),
    fun Q hQ hqQ ↦ ?_⟩
  -- Every prime strictly containing `q` contains `x * r`, so `R ⧸ q` has dimension at most one.
  have : Ring.KrullDimLE 1 (R ⧸ q) := by
    refine krullDimLE_one_of_mem_of_ne_bot (f := Ideal.Quotient.mk q (x * r))
      (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]) fun P hP hP0 ↦ ?_
    by_contra h
    exact hqmax _ ⟨hP.comap _, hpq.trans (lt_comap_mk hP0).le, h⟩ (lt_comap_mk hP0)
  -- Hence `Q` is maximal, and it contains the Jacobson radical.
  have := isMaximal_of_lt hqQ
  exact Ring.jacobson_le_of_isMaximal Q hx

/-- The localization of a Noetherian ring `R` at an element `x` of its Jacobson radical is a
Jacobson ring. This applies to a Noetherian local ring and any `x` in its maximal ideal, by
`IsLocalRing.maximalIdeal_le_jacobson`. -/
theorem isJacobsonRing_localization_of_mem_jacobson (hx : x ∈ Ring.jacobson R) (S : Type*)
    [CommRing S] [Algebra R S] [IsLocalization.Away x S] : IsJacobsonRing S := by
  rw [isJacobsonRing_iff_prime_eq]
  refine fun P hP ↦ le_antisymm (fun s hs ↦ ?_) le_jacobson
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers x) s
  rw [IsLocalization.mk'_mem_iff] at hs ⊢
  have hp := (IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers x) S P).mp hP
  have := hp.1
  have hxp : x ∉ P.under R :=
    (disjoint_powers_iff_notMem_of_isPrime x).mp hp.2
  by_contra hr
  obtain ⟨q, hq, hpq, hxq, hrq, hqmax⟩ :=
    exists_le_isPrime_forall_lt_mem hx hxp (r := r) (by rwa [Ideal.mem_comap])
  have hdisj : Disjoint (Submonoid.powers x : Set R) q :=
    (disjoint_powers_iff_notMem_of_isPrime x).mpr hxq
  -- The extension of `q` to `S` is a maximal ideal containing `P`.
  have hQ : (q.map (algebraMap R S)).IsMaximal := by
    refine ⟨⟨(IsLocalization.isPrime_of_isPrime_disjoint _ S q hq hdisj).ne_top,
      fun J hJ ↦ ?_⟩⟩
    by_contra hJt
    obtain ⟨M, hM, hJM⟩ := J.exists_le_maximal hJt
    have hM' := (IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers x) S M).mp
      hM.isPrime
    refine (disjoint_powers_iff_notMem_of_isPrime x).mp hM'.2 (hqmax _ hM'.1 ?_)
    rw [← IsLocalization.under_map_of_isPrime_disjoint _ S hq hdisj]
    exact ((IsLocalization.orderEmbedding (Submonoid.powers x) S).strictMono
      (hJ.trans_le hJM))
  have hPQ : P ≤ q.map (algebraMap R S) :=
    (IsLocalization.map_under (Submonoid.powers x) S P).ge.trans (Ideal.map_mono hpq)
  have := (Ideal.mem_sInf.mp hs) ⟨hPQ, hQ⟩
  rw [← Ideal.mem_comap, ← Ideal.under_def,
    IsLocalization.under_map_of_isPrime_disjoint _ S hq hdisj] at this
  exact hrq this

end TauCeti
