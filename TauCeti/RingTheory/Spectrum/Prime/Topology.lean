/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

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

A subset of the prime spectrum containing every minimal prime is dense. This is how
generic properties, such as freeness of a module at the minimal primes of a reduced ring, are
turned into dense subsets of the spectrum. In particular the basic open set `D(a)` of a
nonzerodivisor `a` is dense, since minimal primes consist of zero divisors. A basic open set
`D(f)` is the whole spectrum exactly when `f` is a unit.

An idempotent has empty basic open set exactly when it is zero
(`PrimeSpectrum.basicOpen_eq_bot_iff_of_isIdempotentElem`), since an idempotent lying in every
prime ideal is nilpotent. This is the prime-spectrum counterpart of
`MaximalSpectrum.basicOpen_eq_bot_iff_of_isIdempotentElem`.

When there are finitely many minimal primes, every dense open contains them all and remains
nonempty after any nontrivial localization.

A bijection on minimal primes induces a bijection on irreducible components by taking closures
of images under the spectral map.

An open subset of the prime spectrum of a commutative ring containing the zero locus of an ideal
contained in the Jacobson radical is the whole spectrum: every prime ideal is contained in a
maximal ideal, which is a point of that zero locus, and an open set contains every point that
specializes to one of its points. For the maximal ideal of a local ring, whose zero locus is the
closed point, this is Mathlib's `IsLocalRing.closedPoint_mem_iff`.

The closed subset `V(s)` of `PrimeSpectrum R` is also bundled in `TopologicalSpace.Closeds` as
`PrimeSpectrum.zeroLocusClosed s`, whose open complement is `⨆ r ∈ s, basicOpen r`.

For a localization away from `r`, `PrimeSpectrum` is preconnected precisely when the basic open
set `D(r)` is preconnected.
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

/-- A subset of the prime spectrum containing every minimal prime is dense: every nonempty open
set contains a minimal prime, namely a generization of any of its points. -/
theorem dense_of_forall_mem_minimalPrimes {s : Set (PrimeSpectrum R)}
    (hs : ∀ (p : Ideal R) (hp : p ∈ minimalPrimes R), ⟨p, hp.1.1⟩ ∈ s) : Dense s := by
  refine dense_iff_inter_open.mpr fun U hU ⟨x, hx⟩ ↦ ?_
  obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  have hspec : (⟨q, hq.1.1⟩ : PrimeSpectrum R) ⤳ x := (le_iff_specializes _ _).mp hqx
  exact ⟨_, hspec.mem_open hU hx, hs q hq⟩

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

/-- The basic open set `D(a)` of a nonzerodivisor `a` is dense: it contains every minimal prime,
since minimal primes consist of zero divisors. -/
theorem dense_basicOpen_of_mem_nonZeroDivisors {a : R} (ha : a ∈ nonZeroDivisors R) :
    Dense (basicOpen a : Set (PrimeSpectrum R)) :=
  dense_of_forall_mem_minimalPrimes fun _ hp ↦
    Set.disjoint_right.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) ha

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

/-- For an ideal `I` of a commutative ring `S` contained in the Jacobson radical of `S`, an open
subset of the prime spectrum of `S` contains the zero locus of `I` exactly when it is the whole
spectrum. -/
theorem zeroLocus_subset_iff_eq_top_of_le_jacobson_bot {S : Type*} [CommRing S] {I : Ideal S}
    (hI : I ≤ Ideal.jacobson ⊥) {U : TopologicalSpace.Opens (PrimeSpectrum S)} :
    zeroLocus (I : Set S) ⊆ U ↔ U = ⊤ := by
  refine ⟨fun hU ↦ TopologicalSpace.Opens.coe_eq_univ.mp (Set.eq_univ_of_forall fun x ↦ ?_),
    fun hU ↦ ?_⟩
  · -- `x` specializes to a closed point: a maximal ideal `m` containing the prime ideal `x`
    obtain ⟨m, hm, hxm⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
    refine ((le_iff_specializes x ⟨m, hm.isPrime⟩).mp ((asIdeal_le_asIdeal _ _).mp hxm)).mem_open
      U.isOpen (hU ?_)
    -- a maximal ideal contains the Jacobson radical, so `m` is a point of `V(I)`
    rw [mem_zeroLocus, SetLike.coe_subset_coe]
    exact hI.trans (Ideal.jacobson_bot.trans_le (Ring.jacobson_le_of_isMaximal m))
  · rw [hU, TopologicalSpace.Opens.coe_top]
    exact Set.subset_univ _

/-- The closed subset `V(s)` of `PrimeSpectrum R` bundled as an element of
`TopologicalSpace.Closeds`. -/
def zeroLocusClosed (s : Set R) : TopologicalSpace.Closeds (PrimeSpectrum R) :=
  ⟨zeroLocus s, isClosed_zeroLocus s⟩

@[simp]
theorem coe_zeroLocusClosed (s : Set R) :
    (zeroLocusClosed s : Set (PrimeSpectrum R)) = zeroLocus s :=
  (rfl)

/-- A prime ideal lies in `zeroLocusClosed s` precisely when it contains `s`. -/
@[simp]
theorem mem_zeroLocusClosed {s : Set R} {p : PrimeSpectrum R} :
    p ∈ zeroLocusClosed s ↔ s ⊆ p.asIdeal :=
  (Iff.rfl)

/-- The bundled zero locus of `Ideal.span s` agrees with that of `s`. -/
@[simp]
theorem zeroLocusClosed_span (s : Set R) :
    zeroLocusClosed (Ideal.span s : Set R) = zeroLocusClosed s :=
  TopologicalSpace.Closeds.ext (zeroLocus_span s)

/-- The bundled zero locus of the empty set is the whole spectrum. -/
@[simp]
theorem zeroLocusClosed_empty : zeroLocusClosed (∅ : Set R) = ⊤ :=
  TopologicalSpace.Closeds.ext zeroLocus_empty

/-- The bundled zero locus of `{0}` is the whole spectrum. -/
@[simp]
theorem zeroLocusClosed_singleton_zero : zeroLocusClosed ({0} : Set R) = ⊤ :=
  TopologicalSpace.Closeds.ext zeroLocus_singleton_zero

/-- The bundled zero locus of `⊥ : Ideal R` is the whole spectrum. -/
theorem zeroLocusClosed_bot : zeroLocusClosed ((⊥ : Ideal R) : Set R) = ⊤ :=
  TopologicalSpace.Closeds.ext zeroLocus_bot

/-- The bundled zero locus of `Set.univ` is empty. -/
@[simp]
theorem zeroLocusClosed_univ : zeroLocusClosed (Set.univ : Set R) = ⊥ :=
  TopologicalSpace.Closeds.ext zeroLocus_univ

/-- The bundled zero locus of `⊤ : Ideal R` is empty. -/
theorem zeroLocusClosed_top : zeroLocusClosed ((⊤ : Ideal R) : Set R) = ⊥ :=
  TopologicalSpace.Closeds.ext (by simp)

/-- The bundled zero locus of a union is the intersection of the bundled zero loci. -/
@[simp]
theorem zeroLocusClosed_union (s s' : Set R) :
    zeroLocusClosed (s ∪ s') = zeroLocusClosed s ⊓ zeroLocusClosed s' :=
  TopologicalSpace.Closeds.ext (zeroLocus_union s s')

/-- The bundled zero locus of a supremum of ideals is the intersection of their bundled zero
loci. -/
@[simp]
theorem zeroLocusClosed_sup (I J : Ideal R) :
    zeroLocusClosed ((I ⊔ J : Ideal R) : Set R) = zeroLocusClosed I ⊓ zeroLocusClosed J :=
  TopologicalSpace.Closeds.ext (zeroLocus_sup I J)

/-- The open complement of `V(s)` in `PrimeSpectrum R` is the union of `D(r)` for `r ∈ s`. -/
theorem compl_zeroLocusClosed_eq_iSup_basicOpen (s : Set R) :
    (zeroLocusClosed s).compl = ⨆ r ∈ s, basicOpen r :=
  (iSup_basicOpen_eq_compl_zeroLocus s).symm.trans (iSup_subtype'' s fun r ↦ basicOpen r)

/-- For any localization `S` away from `r`, `PrimeSpectrum S` is preconnected if and only if the
basic open set `D(r)` in `PrimeSpectrum R` is preconnected. -/
theorem preconnectedSpace_iff_isPreconnected_basicOpen (S : Type*) [CommSemiring S]
    [Algebra R S] (r : R) [IsLocalization.Away r S] :
    PreconnectedSpace (PrimeSpectrum S) ↔ IsPreconnected (basicOpen r : Set (PrimeSpectrum R)) := by
  have hind := (localization_away_isOpenEmbedding S r).isInducing
  rw [preconnectedSpace_iff_univ, ← hind.isPreconnected_image, Set.image_univ,
    localization_away_comap_range S r]

end PrimeSpectrum
