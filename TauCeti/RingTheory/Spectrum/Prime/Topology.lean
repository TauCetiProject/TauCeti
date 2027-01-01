/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Topology of prime spectra

The spectrum of a quotient ring `R / I` is homeomorphic to the zero locus of `I` in `Spec R`.
The homeomorphism `PrimeSpectrum.quotientHomeomorphZeroLocus` acts by contraction along the quotient
map. This identifies quotient spectra with closed subsets without any connectedness hypothesis.

An injective homomorphism of commutative semirings induces a dense map on prime spectra.
For a reduced source ring, the converse holds. These facts supply the coordinate-ring criterion for
dominance used in dominant affine group quotients. Since a continuous map with dense range
carries preconnectedness to its target, connectedness of prime spectra descends along a
homomorphism with nil kernel, and in particular along an injective one.

A subset of the prime spectrum containing every minimal prime is dense, since every point of an
open set specializes from a minimal prime in that open set
(`PrimeSpectrum.exists_mem_minimalPrimes_le_of_isOpen`). This is how
generic properties, such as freeness of a module at the minimal primes of a reduced ring, are
turned into dense subsets of the spectrum. In particular the basic open set `D(a)` of a
nonzerodivisor `a` is dense, since minimal primes consist of zero divisors. Conversely, in a
Noetherian ring `A` with `A / (a)` reduced, `a` is a nonzerodivisor as soon as `D(a)` is dense
(`PrimeSpectrum.mem_nonZeroDivisors_iff_dense_basicOpen`). Over a discrete valuation ring this is
the affine case of flatness of a scheme with reduced special fibre and dense generic fibre. A basic
open set `D(f)` is the whole spectrum exactly when `f` is a unit. More generally, the map on prime
spectra of a ring homomorphism `f` has its image in `D(a)` exactly when `f a` is a unit
(`PrimeSpectrum.range_comap_subset_basicOpen_iff`).

Since `D(a)` is dense for a nonzerodivisor `a`, its preimage under an open map of spectra is
dense. If the source spectrum is reduced, the image of `a` under the corresponding ring map
is therefore a nonzerodivisor (`IsOpenMap.algebraMap_mem_nonZeroDivisors`).

An idempotent has empty basic open set exactly when it is zero
(`PrimeSpectrum.basicOpen_eq_bot_iff_of_isIdempotentElem`), since an idempotent lying in every
prime ideal is nilpotent. This is the prime-spectrum counterpart of
`MaximalSpectrum.basicOpen_eq_bot_iff_of_isIdempotentElem`.

When there are finitely many minimal primes, every dense open contains them all and remains
nonempty after any nontrivial localization. Dually, a zero locus `V(s)` is then nowhere dense
exactly when `s` lies in no minimal prime (`PrimeSpectrum.isNowhereDense_zeroLocus_iff`).

The irreducible components of a closed subset `V(I)` correspond to the minimal primes over `I`.
This is `PrimeSpectrum.vanishingIdeal_image_mem_minimalPrimes_iff`, the relative version of
Mathlib's `PrimeSpectrum.vanishingIdeal_mem_minimalPrimes`.
A bijection on minimal primes induces a bijection on irreducible components by taking closures
of images under the spectral map.

An open subset of the prime spectrum of a commutative ring containing the zero locus of an ideal
contained in the Jacobson radical is the whole spectrum: every prime ideal is contained in a
maximal ideal, which is a point of that zero locus, and an open set contains every point that
specializes to one of its points. For the maximal ideal of a local ring, whose zero locus is the
closed point, this is Mathlib's `IsLocalRing.closedPoint_mem_iff`. More generally, for a closed
map `f : X → Spec R`, every point of `X` specializes to a point lying over that zero locus
(`IsClosedMap.exists_specializes_le_asIdeal`), since closed maps lift specializations.

For a localization away from `r`, `PrimeSpectrum` is preconnected precisely when the basic open
set `D(r)` is preconnected. The set of all prime ideals that do not contain a subset `s` is the
complement `(zeroLocus s)ᶜ` (`PrimeSpectrum.eq_compl_zeroLocus_of_iff_exists_notMem`).

A reduced commutative ring whose prime spectrum is irreducible is a domain
(`PrimeSpectrum.isDomain_of_isReduced_of_irreducibleSpace`), the converse of Mathlib's instance
`PrimeSpectrum.irreducibleSpace`.

In a commutative semiring of Krull dimension at most zero every prime ideal is maximal, so the prime
spectrum is a `T₁` space. Hence basic open sets are closed
(`PrimeSpectrum.isClopen_basicOpen_of_krullDimLE_zero`), and the spectrum is totally separated
(`PrimeSpectrum.totallySeparatedSpace_of_krullDimLE_zero`).
-/

public section

namespace RingHom

variable {R S : Type*}

/-- An injective homomorphism of commutative semirings induces a dense map on prime spectra. -/
theorem denseRange_comap_of_injective [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) :
    DenseRange (PrimeSpectrum.comap f) := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    RingHom.ker, Ideal.comap_bot_of_injective f hf]
  exact bot_le

/-- A ring homomorphism from a reduced ring is injective exactly when its spectral
comap has dense range. -/
theorem denseRange_comap_iff_injective [CommRing R] [CommSemiring S] [IsReduced R] (f : R →+* S) :
    DenseRange (PrimeSpectrum.comap f) ↔ Function.Injective f := by
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, RingHom.injective_iff_ker_eq_bot,
    nilradical_eq_zero, Ideal.zero_eq_bot, le_bot_iff]

/-- Connectedness of prime spectra descends along a homomorphism of commutative semirings whose
kernel consists of nilpotent elements, i.e. one for which `Spec S → Spec R` has dense range. -/
theorem connectedSpace_primeSpectrum_of_ker_le_nilradical [CommSemiring R] [CommSemiring S]
    [ConnectedSpace (PrimeSpectrum S)] (f : R →+* S) (hf : RingHom.ker f ≤ nilradical R) :
    ConnectedSpace (PrimeSpectrum R) :=
  have := ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr hf).preconnectedSpace
    (PrimeSpectrum.continuous_comap f)
  { toNonempty := .map (PrimeSpectrum.comap f) inferInstance }

/-- Connectedness of prime spectra descends along injective homomorphisms of commutative
semirings. -/
theorem connectedSpace_primeSpectrum_of_injective [CommSemiring R] [CommSemiring S]
    [ConnectedSpace (PrimeSpectrum S)] (f : R →+* S) (hf : Function.Injective f) :
    ConnectedSpace (PrimeSpectrum R) :=
  f.connectedSpace_primeSpectrum_of_ker_le_nilradical fun x hx ↦ by
    rw [hf ((RingHom.mem_ker.mp hx).trans f.map_zero.symm)]
    exact zero_mem _

open PrimeSpectrum in
/-- A bijection on minimal primes gives a bijection on irreducible components, sending each
component to the closure of its image under the spectral map. -/
theorem bijOn_closure_image_comap_irreducibleComponents
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : Set.BijOn (Ideal.comap f) (minimalPrimes S) (minimalPrimes R)) :
    Set.BijOn (fun Z ↦ closure (comap f '' Z))
      (irreducibleComponents (PrimeSpectrum S)) (irreducibleComponents (PrimeSpectrum R)) := by
  rw [← zeroLocus_minimalPrimes, ← zeroLocus_minimalPrimes]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨P.comap f, h.mapsTo hP, ?_⟩
    exact (closure_image_comap_zeroLocus f P).symm
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ heq
    have : P.IsPrime := hP.isPrime
    have : Q.IsPrime := hQ.isPrime
    simp only [Function.comp_apply, closure_image_comap_zeroLocus, zeroLocus_eq_iff,
      Ideal.IsPrime.isRadical, Ideal.IsRadical.radical] at heq
    rw [h.injOn hP hQ heq]
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := h.surjOn hP
    refine ⟨zeroLocus Q, Set.mem_image_of_mem _ hQ, ?_⟩
    exact closure_image_comap_zeroLocus f Q

end RingHom

namespace PrimeSpectrum

open TopologicalSpace

section Quotient

variable {R : Type*} [CommRing R]

/-- The image of the spectrum of a quotient is the zero locus of the quotient ideal. -/
theorem range_comap_quotientMk_eq_zeroLocus (I : Ideal R) :
    Set.range (comap (Ideal.Quotient.mk I)) = zeroLocus (I : Set R) := by
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

/-- The spectrum of `R / I` is homeomorphic to the zero locus of `I` in `Spec R`. -/
noncomputable def quotientHomeomorphZeroLocus (I : Ideal R) :
    PrimeSpectrum (R ⧸ I) ≃ₜ (zeroLocus (I : Set R) : Set (PrimeSpectrum R)) :=
  (isEmbedding_comap_of_surjective
      (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).toHomeomorph.trans
    (Homeomorph.setCongr (range_comap_quotientMk_eq_zeroLocus I))

/-- After coercion to `PrimeSpectrum R`, the quotient-spectrum homeomorphism sends a point to its
contraction along the quotient map. -/
@[simp]
theorem quotientHomeomorphZeroLocus_apply_coe (I : Ideal R) (y : PrimeSpectrum (R ⧸ I)) :
    (quotientHomeomorphZeroLocus I y : PrimeSpectrum R) = comap (Ideal.Quotient.mk I) y := by
  -- `Homeomorph.setCongr` preserves the underlying point, changing only the proof that it
  -- belongs to the target set.
  simp only [quotientHomeomorphZeroLocus, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact Topology.IsEmbedding.toHomeomorph_apply_coe
    (isEmbedding_comap_of_surjective
      (R ⧸ I) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective) y

end Quotient

variable {R : Type*} [CommSemiring R]

/-- The union of the basic opens indexed by an arbitrary set is the complement of its
zero locus. This needs only a commutative semiring. -/
theorem iSup_basicOpen_eq_compl_zeroLocus (s : Set R) :
    (⨆ r : s, basicOpen r.val) =
      (⟨(zeroLocus s)ᶜ, (isClosed_zeroLocus s).isOpen_compl⟩ : Opens (PrimeSpectrum R)) := by
  rw [SetLike.ext'_iff, Opens.coe_iSup]
  simp only [basicOpen_eq_zeroLocus_compl, ← Set.compl_iInter, ← zeroLocus_iUnion,
    Set.iUnion_of_singleton_coe]
  rfl

/-- The closure of `C` in `Y = V(I)` is an irreducible component of `Y` if and only if
the vanishing ideal of its image in the ambient spectrum is minimal over `I`. -/
theorem vanishingIdeal_image_mem_minimalPrimes_iff
    {I : Ideal R} {Y : Set (PrimeSpectrum R)} (hY : zeroLocus (I : Set R) = Y) {C : Set Y} :
    vanishingIdeal (Subtype.val '' C) ∈ I.minimalPrimes ↔ closure C ∈ irreducibleComponents Y := by
  subst Y
  have he := (isClosed_zeroLocus (I : Set R)).isClosedEmbedding_subtypeVal
  rw [← vanishingIdeal_closure, he.closure_image_eq]
  have hprime {D : Set (zeroLocus (I : Set R))} (hD : IsIrreducible D) :
      (vanishingIdeal (Subtype.val '' D)).IsPrime ∧ I ≤ vanishingIdeal (Subtype.val '' D) :=
    ⟨isIrreducible_iff_vanishingIdeal_isPrime.mp (hD.image _ continuous_subtypeVal.continuousOn),
      (subset_zeroLocus_iff_le_vanishingIdeal _ _).mp (Subtype.coe_image_subset _ _)⟩
  constructor
  · intro h
    have hirr := isIrreducible_iff_vanishingIdeal_isPrime.mpr h.isPrime
    rw [isIrreducible_iff_irreducibleSpace,
      ← (he.isEmbedding.homeomorphImage _).irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace] at hirr
    refine ⟨hirr, fun D hD hCD ↦ ?_⟩
    rw [← Set.image_subset_image_iff he.injective, vanishingIdeal_anti_mono_iff
      (he.isClosedMap _ isClosed_closure)]
    exact h.2 (hprime hD) (vanishingIdeal_anti_mono (Set.image_mono hCD))
  · intro h
    refine ⟨hprime h.1, ?_⟩
    rintro P ⟨hP, hIP⟩ hle
    -- The closure of this point of V(I) contains the component, so they coincide.
    let p : zeroLocus (I : Set R) := ⟨⟨P, hP⟩, hIP⟩
    have hsub : closure C ⊆ closure {p} := by
      intro q hq
      rw [← specializes_iff_mem_closure, subtype_specializes_iff, ← le_iff_specializes]
      exact hle.trans (iInf₂_le q.val (Set.mem_image_of_mem _ hq))
    have hp := h.2 isIrreducible_singleton.closure hsub (subset_closure (Set.mem_singleton p))
    exact iInf₂_le p.val (Set.mem_image_of_mem _ hp)

/-- Every point of an open subset of the prime spectrum is a specialization of the generic point
of an irreducible component, that is, of a minimal prime, lying in the same open subset. -/
theorem exists_mem_minimalPrimes_le_of_isOpen {z : PrimeSpectrum R} {U : Set (PrimeSpectrum R)}
    (hU : IsOpen U) (hz : z ∈ U) :
    ∃ w : PrimeSpectrum R, w.asIdeal ∈ minimalPrimes R ∧ w ≤ z ∧ w ∈ U := by
  obtain ⟨P, hP, hPz⟩ := Ideal.exists_minimalPrimes_le (J := z.asIdeal) bot_le
  exact ⟨⟨P, hP.1.1⟩, hP, hPz, ((le_iff_specializes _ _).mp hPz).mem_open hU hz⟩

/-- A subset of the prime spectrum containing every minimal prime is dense: every nonempty open
set contains a minimal prime, namely a generization of any of its points. -/
theorem dense_of_forall_mem_minimalPrimes {s : Set (PrimeSpectrum R)}
    (hs : ∀ (p : Ideal R) (hp : p ∈ minimalPrimes R), ⟨p, hp.1.1⟩ ∈ s) : Dense s := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hx⟩ ↦ ?_
  obtain ⟨w, hw, -, hwU⟩ := exists_mem_minimalPrimes_le_of_isOpen hU hx
  exact ⟨w, hwU, hs _ hw⟩

/-- If there are finitely many minimal primes, a dense open contains each of them. -/
theorem mem_of_isOpen_of_dense_of_mem_minimalPrimes
    (hfin : (minimalPrimes R).Finite) {s : Set (PrimeSpectrum R)} (hs : IsOpen s)
    (hdense : Dense s) {p : PrimeSpectrum R} (hp : p.asIdeal ∈ minimalPrimes R) : p ∈ s := by
  obtain ⟨g, hgp, hg⟩ :=
    Ideal.exists_notMem_forall_le_of_mem_minimalPrimes (⊥ : Ideal R) hfin hp
  obtain ⟨q, hqs, hqg⟩ := hdense.exists_mem_open (basicOpen g).isOpen ⟨p, hgp⟩
  exact ((le_iff_specializes p q).mp (hg q.asIdeal q.isPrime bot_le hqg)).mem_open hs hqs

/-- If there are finitely many minimal primes, a dense open has nonempty preimage in every
nontrivial localization. -/
theorem preimage_comap_nonempty_of_isOpen_of_dense (hfin : (minimalPrimes R).Finite)
    {s : Set (PrimeSpectrum R)} (hs : IsOpen s) (hdense : Dense s)
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Nontrivial S] [Algebra R S]
    [IsLocalization M S] : (comap (algebraMap R S) ⁻¹' s).Nonempty := by
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (R := S) (I := ⊥) bot_ne_top
  have hp' : p.under R ∈ minimalPrimes R := by
    rw [← Set.mem_preimage, ← IsLocalization.minimalPrimes_map M S (⊥ : Ideal R)]
    simpa only [Ideal.map_bot] using hp
  exact ⟨⟨p, hp.isPrime⟩, mem_of_isOpen_of_dense_of_mem_minimalPrimes hfin hs hdense hp'⟩

/-- If there are finitely many minimal primes, the zero locus `V(s)` is nowhere dense exactly when
`s` lies in no minimal prime, that is, when `V(s)` contains no irreducible component of
`Spec R`. -/
theorem isNowhereDense_zeroLocus_iff (hfin : (minimalPrimes R).Finite) (s : Set R) :
    IsNowhereDense (zeroLocus s) ↔ ∀ p ∈ minimalPrimes R, ¬s ⊆ p := by
  rw [(isClosed_zeroLocus s).isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
  exact ⟨fun hd p hp hsp ↦ mem_of_isOpen_of_dense_of_mem_minimalPrimes hfin
      (isClosed_zeroLocus s).isOpen_compl hd (p := ⟨p, hp.1.1⟩) hp hsp,
    fun h ↦ dense_of_forall_mem_minimalPrimes fun p hp ↦ h p hp⟩

/-- The basic open set `D(a)` of a nonzerodivisor `a` is dense: it contains every minimal prime,
since minimal primes consist of zero divisors. -/
theorem dense_basicOpen_of_mem_nonZeroDivisors {a : R} (ha : a ∈ nonZeroDivisors R) :
    Dense (basicOpen a : Set (PrimeSpectrum R)) :=
  dense_of_forall_mem_minimalPrimes fun _ hp ↦
    Set.disjoint_right.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) ha

/-- An open map on spectra with reduced source preserves nonzerodivisors on rings. -/
theorem _root_.IsOpenMap.algebraMap_mem_nonZeroDivisors
    {A : Type*} [CommSemiring A] [IsReduced A] [Algebra R A]
    (h : IsOpenMap (comap (algebraMap R A))) {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  by_contra hn
  have hZ : (basicOpen z : Set (PrimeSpectrum A)).Nonempty :=
    (basicOpen z).ne_bot_iff_nonempty.mp fun he ↦ hn (((basicOpen_eq_bot_iff z).mp he).eq_zero)
  have hd := (dense_basicOpen_of_mem_nonZeroDivisors hr).preimage h
  obtain ⟨p, hpr, hpz⟩ := hd.exists_mem_open (basicOpen z).isOpen hZ
  simp only [Set.mem_preimage, SetLike.mem_coe, mem_basicOpen, comap_asIdeal,
    Ideal.mem_comap] at hpr hpz
  exact (p.isPrime.mul_mem_iff_mem_or_mem.mp
    (show z * algebraMap R A r ∈ p.asIdeal by
      simpa only [hz] using p.asIdeal.zero_mem)).elim hpz hpr

section ReducedQuotient

variable {A : Type*} [CommRing A] {a : A}

/-- **Nonzerodivisors and reduced quotients.** In a Noetherian ring `A` with `A / (a)` reduced,
`a` is a nonzerodivisor exactly when `D(a)` is dense in `Spec A`.

When `A` is an algebra over a discrete valuation ring and `a` is the image of a uniformizer, `V(a)`
is the special fibre and `D(a)` the generic fibre of `Spec A`: if the special fibre is reduced and
the generic fibre is dense, then `A` has no `a`-torsion. Both hypotheses are needed for this
implication. In `A = ℤ_p[x] / (p x)` the quotient by `p` is reduced, but `D(p)` lies in the proper
closed subset `V(x)`; in `A = ℤ_p[x] / (x², p x)` the set `D(p)` is dense, but the quotient by `p`
is not reduced. So is the Noetherian hypothesis: it makes the ideal of elements killed by a power
of `a` finitely generated. The converse, `PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors`,
holds in every commutative ring. -/
theorem mem_nonZeroDivisors_iff_dense_basicOpen [IsNoetherianRing A]
    [IsReduced (A ⧸ Ideal.span {a})] :
    a ∈ nonZeroDivisors A ↔ Dense (basicOpen a : Set (PrimeSpectrum A)) := by
  refine ⟨dense_basicOpen_of_mem_nonZeroDivisors, fun h ↦ ?_⟩
  -- `I` is the ideal of elements killed by a power of `a`.
  let I : Ideal A := Submodule.torsion' A A (Submonoid.powers a)
  have hI {x : A} : x ∈ I ↔ ∃ n : ℕ, a ^ n * x = 0 := by
    simp [I, Submodule.mem_torsion'_iff, Submonoid.mem_powers_iff]
  -- An element `x` of `I` lies in every prime of `D(a)`, hence in every prime of its closure,
  -- which is all of `Spec A`. So `x` is nilpotent; as `A / (a)` is reduced, `x ∈ (a)`.
  have hIa {x : A} (hx : x ∈ I) : x ∈ Ideal.span {a} := by
    obtain ⟨n, hn⟩ := hI.1 hx
    have hnil : IsNilpotent x := by
      rw [← mem_nilradical, ← vanishingIdeal_univ, ← h.closure_eq, vanishingIdeal_closure,
        mem_vanishingIdeal]
      exact fun q hq ↦ (q.isPrime.mem_or_mem (hn ▸ q.asIdeal.zero_mem)).resolve_left
        fun h ↦ hq (q.isPrime.mem_of_pow_mem n h)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsReduced.eq_zero _ (hnil.map (Ideal.Quotient.mk _))
  -- Hence `I = a • I`: if `a ^ n * (a * y) = 0` then `y ∈ I`.
  have hle : (I : Submodule A A) ≤ Ideal.span {a} • I := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (hIa hx)
    obtain ⟨n, hn⟩ := hI.1 hx
    rw [mul_comm]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a)
      (hI.2 ⟨n + 1, by rw [← hn]; ring⟩)
  -- By Nakayama, some `r ≡ 1 mod a` kills `I`, and so kills every `x` with `x * a = 0`.
  obtain ⟨r, hr, hrI⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
    (IsNoetherian.noetherian I) hle
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hr
  refine mem_nonZeroDivisors_iff_right.2 fun x hx ↦ ?_
  have hxr : r * x = 0 := hrI x (hI.2 ⟨1, by rw [pow_one, mul_comm, hx]⟩)
  calc x = r * x - c * (x * a) := by linear_combination x * hc
    _ = 0 := by rw [hxr, hx, mul_zero, sub_zero]

end ReducedQuotient

/-- An idempotent has empty basic open set exactly when it is zero: an idempotent lying in every
prime ideal is nilpotent, hence zero. -/
theorem basicOpen_eq_bot_iff_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) :
    basicOpen e = ⊥ ↔ e = 0 :=
  (basicOpen_eq_bot_iff e).trans ⟨he.eq_zero_of_isNilpotent, fun h ↦ h ▸ .zero⟩

/-- A basic open set `D(f)` is the whole spectrum if and only if `f` is a unit. -/
@[simp]
theorem basicOpen_eq_top_iff (f : R) : basicOpen f = ⊤ ↔ IsUnit f := by
  simpa only [ciSup_const, Set.range_const, Ideal.span_singleton_eq_top] using
    iSup_basicOpen_eq_top_iff (f := fun _ : Unit ↦ f)

/-- The map on prime spectra of a ring homomorphism `f` has its image in the basic open set `D(a)`
if and only if `f a` is a unit. -/
theorem range_comap_subset_basicOpen_iff {S : Type*} [CommSemiring S] (f : R →+* S) (a : R) :
    Set.range (comap f) ⊆ basicOpen a ↔ IsUnit (f a) := by
  rw [← basicOpen_eq_top_iff, ← comap_basicOpen, ← top_le_iff, Set.range_subset_iff]
  exact ⟨fun h x _ ↦ h x, fun h x ↦ h trivial⟩

/-- **Specialization into the locus over the Jacobson radical.** Let `f : X → Spec S` be a closed
map and `J` an ideal of `S` contained in the Jacobson radical. Every point of `X` specializes to a
point whose image lies in `V(J)`. -/
theorem _root_.IsClosedMap.exists_specializes_le_asIdeal {S : Type*} [CommRing S] {X : Type*}
    [TopologicalSpace X] {f : X → PrimeSpectrum S} (hf : IsClosedMap f) {J : Ideal S}
    (hJ : J ≤ Ring.jacobson S) (x : X) : ∃ y, x ⤳ y ∧ J ≤ (f y).asIdeal := by
  obtain ⟨m, hm, hxm⟩ := (f x).asIdeal.exists_le_maximal (f x).isPrime.ne_top
  obtain ⟨y, hxy, hy⟩ := hf.specializingMap
    ((le_iff_specializes _ (⟨m, hm.isPrime⟩ : PrimeSpectrum S)).mp hxm)
  refine ⟨y, hxy, ?_⟩
  rw [hy]
  exact hJ.trans (Ring.jacobson_le_of_isMaximal m)

/-- For an ideal `I` of a commutative ring `S` contained in the Jacobson radical of `S`, an open
subset of the prime spectrum of `S` contains the zero locus of `I` exactly when it is the whole
spectrum. -/
theorem zeroLocus_subset_iff_eq_top_of_le_jacobson {S : Type*} [CommRing S] {I : Ideal S}
    (hI : I ≤ Ring.jacobson S) {U : TopologicalSpace.Opens (PrimeSpectrum S)} :
    zeroLocus (I : Set S) ⊆ U ↔ U = ⊤ := by
  refine ⟨fun hU ↦ TopologicalSpace.Opens.coe_eq_univ.mp (Set.eq_univ_of_forall fun x ↦ ?_),
    fun hU ↦ ?_⟩
  · -- `x` specializes to a point `y` of `V(I)`
    obtain ⟨y, hxy, hy⟩ := IsClosedMap.id.exists_specializes_le_asIdeal hI x
    exact hxy.mem_open U.isOpen (hU ((mem_zeroLocus _ _).2 hy))
  · rw [hU, TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ _

/-- For any localization `S` away from `r`, `PrimeSpectrum S` is preconnected if and only if the
basic open set `D(r)` in `PrimeSpectrum R` is preconnected. -/
theorem preconnectedSpace_iff_isPreconnected_basicOpen (S : Type*) [CommSemiring S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] :
    PreconnectedSpace (PrimeSpectrum S) ↔ IsPreconnected (basicOpen r : Set (PrimeSpectrum R)) := by
  have hind := (localization_away_isOpenEmbedding S r).isInducing
  rw [preconnectedSpace_iff_univ, ← hind.isPreconnected_image, Set.image_univ,
    localization_away_comap_range S r]

/-- The set of all prime ideals of a commutative semiring `R` that do not contain a subset
`s : Set R` is the complement of `zeroLocus s`. -/
theorem eq_compl_zeroLocus_of_iff_exists_notMem (s : Set R) {z : Set (PrimeSpectrum R)}
    (hz : ∀ 𝔭 : PrimeSpectrum R, 𝔭 ∈ z ↔ ∃ b ∈ s, b ∉ 𝔭.asIdeal) :
    z = (zeroLocus s)ᶜ := by
  ext 𝔭
  rw [hz, Set.mem_compl_iff, mem_zeroLocus, Set.not_subset]
  simp only [SetLike.mem_coe]

/-- A reduced commutative ring whose prime spectrum is irreducible is a domain. Conversely the
prime spectrum of a domain is irreducible, by Mathlib's instance `PrimeSpectrum.irreducibleSpace`,
and a domain is reduced. -/
theorem isDomain_of_isReduced_of_irreducibleSpace (S : Type*) [CommRing S] [IsReduced S]
    [IrreducibleSpace (PrimeSpectrum S)] : IsDomain S := by
  -- The spectrum is irreducible exactly when the nilradical, here the zero ideal, is prime.
  have h : (nilradical S).IsPrime := irreducibleSpace_iff_isPrime_nilradical.mp ‹_›
  rw [nilradical_eq_zero, Ideal.zero_eq_bot] at h
  exact .of_bot_isPrime S

open IsLocalRing in
/-- A prime of `R` contains the maximal ideal exactly when it is the closed point of `Spec R`,
because the maximal ideal is maximal. -/
theorem maximalIdeal_le_asIdeal_iff [IsLocalRing R] (x : PrimeSpectrum R) :
    maximalIdeal R ≤ x.asIdeal ↔ x = closedPoint R := by
  rw [PrimeSpectrum.ext_iff, closedPoint]
  exact ⟨fun h ↦ ((maximalIdeal.isMaximal R).eq_of_le x.isPrime.ne_top h).symm,
    fun h ↦ h.symm.le⟩

section KrullDimLEZero

variable [Ring.KrullDimLE 0 R]

/-- In the spectrum of a commutative semiring of Krull dimension at most zero, basic open sets are
closed. -/
theorem isClopen_basicOpen_of_krullDimLE_zero (a : R) :
    IsClopen (basicOpen a : Set (PrimeSpectrum R)) := by
  have : T1Space (PrimeSpectrum R) :=
    ⟨fun p ↦ (isClosed_singleton_iff_isMaximal p).mpr inferInstance⟩
  refine ⟨?_, isOpen_basicOpen⟩
  -- the basic open set is the image of the spectrum of a localization
  rw [← localization_away_comap_range (Localization.Away a) a]
  exact isClosed_range_of_stableUnderSpecialization _ fun _ _ h hp ↦ h.eq ▸ hp

/-- The spectrum of a commutative semiring of Krull dimension at most zero is totally separated. -/
instance totallySeparatedSpace_of_krullDimLE_zero : TotallySeparatedSpace (PrimeSpectrum R) :=
  have : ZeroDimensionalSpace (PrimeSpectrum R) :=
    .of_isTopologicalBasis (by
      rintro _ ⟨a, rfl⟩
      exact isClopen_basicOpen_of_krullDimLE_zero a) isTopologicalBasis_basic_opens
  inferInstance

end KrullDimLEZero

end PrimeSpectrum
