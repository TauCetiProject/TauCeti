/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.Data.ZMod.Divisibility
import TauCeti.RingTheory.Norm.Congruence

/-!
# The absolute ideal norm under ring isomorphisms, prime factorizations, and congruences

Identifying two rings along an isomorphism identifies their ideals, and the absolute norm is
insensitive to that identification. In a Dedekind domain with finite quotients, the absolute
norm of a nonzero ideal stays nonzero when cast into characteristic zero. A proper ideal
contains no natural number prime to its absolute norm, and for any nonzero ideal of a Dedekind
domain its absolute norm factors as the product over all height-one primes of the residue
cardinality raised to the prime multiplicity. In a Dedekind domain that is infinite and finite
over `ℤ`, each prime factor of an ideal lies over a prime factor `p` of its absolute norm, with
multiplicity at most the exponent of `p` in the norm. Over `ℤ` itself, the absolute norm of the
ideal `(n)` is `|n|`.

The cardinality of the quotient of a submodule `p` by a submodule `N` of `p` is the index of the
image of `N` in `p`, as additive subgroups of the ambient module.
A submodule with finite quotient has nonzero index, and the index of the image of a submodule
under an injective linear map is its index times the index of the range; in particular a linear
equivalence preserves the index. Preimages under a surjective linear map keep the index, so a
linear equivalence matches the submodules of a given index. A left ideal contains its index, and
a ring isomorphism preserves the index of an ideal.

In a Dedekind domain that is free of finite rank over `ℤ`, congruent elements whose norms
have nonnegative product generate principal ideals with congruent absolute norms.

In a torsion-free module, the multiples of `a • s` have index `#(R ⧸ (a))` in the multiples of a
nonzero `s`, so the index `Submodule.cardQuot` is multiplicative along this chain.

## Main results

* `Submodule.cardQuot_eq_relIndex_map_subtype`: for a submodule `N` of a submodule `p`,
  `#(p ⧸ N)` is the index of the image of `N` in `p`.
* `Submodule.cardQuot_comap_subtype`: the restriction of `N` to `p` has index the index of `N`
  in `p`.
* `Submodule.cardQuot_ne_zero`: a submodule with finite quotient has nonzero index.
* `Submodule.finite_quotient_of_cardQuot_ne_zero`: conversely, a submodule with nonzero index has
  finite quotient.
* `Submodule.cardQuot_map_of_injective`: for an injective linear map `f`,
  `#(N ⧸ f P) = #(M ⧸ P) * #(N ⧸ range f)`.
* `Submodule.cardQuot_map_equiv`: a linear equivalence preserves the index of a submodule.
* `Submodule.cardQuot_span_singleton_map_equiv`: in particular it preserves the index of a cyclic
  submodule, `#(N ⧸ R ∙ e x) = #(M ⧸ R ∙ x)`.
* `Submodule.cardQuot_comap_of_surjective`: preimages under a surjective linear map keep the
  index.
* `Submodule.subtypeCardQuotEquiv`: a linear equivalence matches the submodules of a given index,
  by images (`Submodule.coe_subtypeCardQuotEquiv_apply`) and preimages
  (`Submodule.coe_subtypeCardQuotEquiv_symm_apply`).
* `Submodule.natCast_cardQuot_mem`: a left ideal of finite index contains its index.
* `Ideal.cardQuot_map_of_ringEquiv`: a ring isomorphism preserves the index of an ideal.
* `Ideal.absNorm_comap_of_ringEquiv`, `Ideal.absNorm_map_of_ringEquiv`: the absolute norm of an
  ideal is unchanged by transporting it along a ring isomorphism, in either direction.
* `Ideal.absNorm_map_of_ringEquiv_eq_natCard`: the absolute norm of an ideal transported from an
  arbitrary commutative ring is the cardinality of the original quotient.
* `Ideal.natCast_absNorm_ne_zero`, `IsDedekindDomain.HeightOneSpectrum.natCast_absNorm_ne_zero`:
  in a Dedekind domain with finite quotients, the absolute norm of a nonzero ideal, in particular
  of a height-one prime, stays nonzero when cast into characteristic zero.
* `Ideal.natCast_notMem_of_coprime_absNorm`: a natural number prime to the absolute norm of a
  proper ideal does not lie in it.
* `Ideal.finprod_pow_count_eq_absNorm`: for a nonzero ideal `J` of a Dedekind domain `R`, the
  absolute norm equals `∏ᶠ v, (#(R ⧸ v)) ^ count v J`.
* `Ideal.hasFiniteMulSupport_pow_count`: for a nonzero ideal `J`, every family `v ↦ f v ^ count v J`
  has finite multiplicative support.
* `Ideal.zmodAlgEquivQuot`: a quotient by an ideal of prime absolute norm `p` is canonically
  `ZMod p`-algebra isomorphic to `ZMod p`.
* `Ideal.exists_mem_primesOverFinset_of_mem_normalizedFactors`,
  `Nat.Prime.count_normalizedFactors_le_factorization`: in a Dedekind domain that is infinite and
  finite over `ℤ`, a prime factor of an ideal `I` lies over a prime factor `p` of the norm of `I`,
  with multiplicity at most the exponent of `p` in the norm.
* `Int.absNorm_span_singleton`, `Int.absNorm_le_natAbs_of_dvd_span_singleton`: the absolute norm
  of the ideal `(n)` of `ℤ` is `|n|`, and that of an ideal dividing `(n)`, for `n ≠ 0`, is at most
  `|n|`.
* `Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem`: congruent elements whose norms have
  nonnegative product generate ideals with absolute norms congruent modulo `m`.
* `Submodule.cardQuot_span_singleton_smul`: `#(M ⧸ R • (a • s)) = #(R ⧸ (a)) * #(M ⧸ R • s)` for
  `s ≠ 0` in a torsion-free module `M`.
-/

public section

namespace Submodule

/-- The cardinality of the quotient of `p` by a submodule `N` of `p` is the index of the image of
`N` in `p`, as additive subgroups of the ambient module. -/
theorem cardQuot_eq_relIndex_map_subtype {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : Submodule R M) (N : Submodule R p) :
    N.cardQuot = (N.map p.subtype).toAddSubgroup.relIndex p.toAddSubgroup := by
  have hp : (⊤ : AddSubgroup p).map (p.subtype : p →+ M) = p.toAddSubgroup := by
    rw [← AddMonoidHom.range_eq_map]
    ext x
    simp
  rw [cardQuot, ← AddSubgroup.relIndex_top_right, map_toAddSubgroup, ← hp,
    AddSubgroup.relIndex_map_map_of_injective _ _ p.injective_subtype]

/-- The cardinality of the quotient of `p` by the restriction of `N` to `p` is the index of `N`
in `p`, as additive subgroups of the ambient module. -/
theorem cardQuot_comap_subtype {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p N : Submodule R M) :
    (N.comap p.subtype).cardQuot = N.toAddSubgroup.relIndex p.toAddSubgroup := by
  rw [cardQuot_eq_relIndex_map_subtype, map_comap_subtype,
    ← AddSubgroup.inf_relIndex_right N.toAddSubgroup]
  congr 1
  ext x
  simp [and_comm]

/-- A submodule with finite quotient has nonzero index. -/
theorem cardQuot_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) [Finite (M ⧸ S)] : S.cardQuot ≠ 0 := by
  rw [cardQuot_apply]
  exact Nat.card_pos.ne'

/-- A submodule with nonzero index has finite quotient. -/
theorem finite_quotient_of_cardQuot_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S.cardQuot ≠ 0) : Finite (M ⧸ S) :=
  Nat.finite_of_card_ne_zero (by rwa [← cardQuot_apply])

/-- **The index of an injective image**: for an injective linear map `f : M → N`, the index of
`f P` in `N` is the index of `P` in `M` times the index of the range of `f`. Both sides are `0`
when an index is infinite. -/
theorem cardQuot_map_of_injective {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f)
    (P : Submodule R M) : (P.map f).cardQuot = P.cardQuot * (LinearMap.range f).cardQuot := by
  rw [cardQuot, cardQuot, cardQuot, map_toAddSubgroup, LinearMap.range_toAddSubgroup]
  exact AddSubgroup.index_map_of_injective _ hf

/-- **The index is invariant under linear equivalences**: the image of `P` under a linear
equivalence `e : M ≃ N` has the same index in `N` as `P` has in `M`. -/
@[simp]
theorem cardQuot_map_equiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (P : Submodule R M) :
    (P.map (e : M →ₗ[R] N)).cardQuot = P.cardQuot := by
  rw [cardQuot_map_of_injective e.injective, LinearEquiv.range, cardQuot_top, mul_one]

/-- A linear equivalence `e` preserves the index of the cyclic submodule generated by `x`:
`R ∙ e x` has the same index as `R ∙ x`. -/
@[simp]
theorem cardQuot_span_singleton_map_equiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (x : M) :
    (span R {e x}).cardQuot = (span R {x}).cardQuot := by
  rw [← cardQuot_map_equiv e, map_span, Set.image_singleton, LinearEquiv.coe_coe]

/-- Pulling a submodule back along a surjective linear map preserves its index. Adapted from
`cardQuot_comap_of_surjective` in `src/New/Spanning/RemainingTerms/Discriminants.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem cardQuot_comap_of_surjective {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (P : Submodule R N) : (P.comap f).cardQuot = P.cardQuot :=
  P.toAddSubgroup.index_comap_of_surjective (f := f.toAddMonoidHom) hf

/-- A linear equivalence `M ≃ N` matches the submodules of `M` of index `n` with those of `N`,
by taking images. -/
noncomputable def subtypeCardQuotEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ) :
    {P : Submodule R M // P.cardQuot = n} ≃ {P : Submodule R N // P.cardQuot = n} :=
  (orderIsoMapComap e).toEquiv.subtypeEquiv fun P ↦ by
    rw [RelIso.coe_fn_toEquiv, orderIsoMapComap_apply, cardQuot_map_equiv]

@[simp]
theorem coe_subtypeCardQuotEquiv_apply {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ)
    (P : {P : Submodule R M // P.cardQuot = n}) :
    (subtypeCardQuotEquiv e n P : Submodule R N) = P.val.map (e : M →ₗ[R] N) :=
  by
  simp [subtypeCardQuotEquiv]

@[simp]
theorem coe_subtypeCardQuotEquiv_symm_apply {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ)
    (P : {P : Submodule R N // P.cardQuot = n}) :
    ((subtypeCardQuotEquiv e n).symm P : Submodule R M) = P.val.comap (e : M →ₗ[R] N) :=
  by
  simp [subtypeCardQuotEquiv]

/-- A left ideal contains its index (which is `0` if the index is infinite). -/
theorem natCast_cardQuot_mem {R : Type*} [Ring R] (I : Submodule R R) : (I.cardQuot : R) ∈ I := by
  have h := I.toAddSubgroup.nsmul_index_mem 1
  rwa [nsmul_eq_mul, mul_one, ← cardQuot] at h

end Submodule

namespace Ideal

/-- A ring isomorphism preserves the index of an ideal. -/
@[simp]
theorem cardQuot_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : (I.map e).cardQuot = I.cardQuot := by
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I _ e rfl).toEquiv).symm

end Ideal

namespace Ideal

variable {R R' : Type*} [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R']

/-- The absolute norm is invariant under transporting an ideal backwards along an isomorphism of
Dedekind domains.  Use this to move a norm computation to whichever of two identified rings it is
easier to carry out in. -/
@[simp]
theorem absNorm_comap_of_ringEquiv (e : R ≃+* R') (I : Ideal R') :
    absNorm (Ideal.comap e I) = absNorm I := by
  obtain rfl | hI := eq_or_ne I ⊥
  · simp [Ideal.comap_bot_of_injective _ e.injective]
  have hI' : Ideal.comap e I ≠ ⊥ :=
    fun h ↦ hI (Ideal.eq_bot_of_comap_eq_bot' (f := e.toRingHom) e.surjective h)
  rw [absNorm_of_ne_bot hI', absNorm_of_ne_bot hI,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ e (Ideal.map_comap_eq_self_of_equiv e I).symm)

/-- The absolute norm is invariant under transporting an ideal forwards along an isomorphism of
Dedekind domains.  This is the form to use when the ideal is given on the source side. -/
@[simp]
theorem absNorm_map_of_ringEquiv (e : R ≃+* R') (I : Ideal R) :
    absNorm (I.map e) = absNorm I := by
  rw [← Ideal.comap_symm]
  exact absNorm_comap_of_ringEquiv e.symm I

/-- The absolute norm of an ideal transported along an isomorphism from an arbitrary commutative
ring `A` is the cardinality of the quotient of `A` by the original ideal. Use this to compute the
norm of an ideal in coordinates where the absolute norm itself is not available, for instance in a
concrete model of a ring of integers that is not known to be a Dedekind domain. -/
theorem absNorm_map_of_ringEquiv_eq_natCard {A : Type*} [CommRing A] [Infinite R']
    {F : Type*} [EquivLike F A R'] [RingEquivClass F A R'] (e : F) (I : Ideal A) :
    absNorm (I.map e) = Nat.card (A ⧸ I) := by
  rw [absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv I _ (RingEquivClass.toRingEquiv e) rfl).toEquiv.symm

/-- In a Dedekind domain with finite quotients, the absolute norm of a nonzero ideal stays
nonzero when cast into any `AddMonoidWithOne` of characteristic zero, such as `ℝ` or `ℂ`. -/
theorem natCast_absNorm_ne_zero [Ring.HasFiniteQuotients R] {α : Type*} [AddMonoidWithOne α]
    [CharZero α] {I : Ideal R} (hI : I ≠ ⊥) : (absNorm I : α) ≠ 0 :=
  Nat.cast_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hI)

/-- A natural number prime to the absolute norm of a proper ideal `I` does not lie in `I`, since
`I` contains its norm (`Ideal.absNorm_mem`). -/
theorem natCast_notMem_of_coprime_absNorm {I : Ideal R} (hI : I ≠ ⊤) {a : ℕ}
    (ha : a.Coprime (absNorm I)) : (a : R) ∉ I := fun h ↦ hI <| by
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr ha).map (Int.castRingHom R)
  rw [eq_top_iff_one, ← huv]
  simpa using I.add_mem (I.mul_mem_left u h) (I.mul_mem_left v (absNorm_mem I))

open _root_.IsDedekindDomain in
/-- **Prime-factorization formula for the absolute norm of a nonzero ideal.** -/
theorem finprod_pow_count_eq_absNorm {J : Ideal R} (hJ : J ≠ ⊥) :
    (∏ᶠ v : HeightOneSpectrum R,
        Nat.card (R ⧸ v.asIdeal) ^ (Associates.mk v.asIdeal).count (Associates.mk J).factors) =
      Ideal.absNorm J := by
  have hJ0 : J ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hfact := congrArg Ideal.absNorm.toMonoidHom
    (Ideal.finprod_heightOneSpectrum_factorization hJ0)
  rw [MonoidHom.map_finprod _ (Ideal.hasFiniteMulSupport hJ0)] at hfact
  refine Eq.trans ?_ hfact
  refine finprod_congr fun v ↦ ?_
  simp [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, Ideal.absNorm_of_ne_bot v.ne_bot,
    Submodule.cardQuot_apply]

open _root_.IsDedekindDomain in
/-- For a nonzero ideal `J` of a Dedekind domain, the family `v ↦ f v ^ count v J` in any monoid has
finite multiplicative support, since only finitely many `v` divide `J`. This is the support
condition for `finprod_pow_count_eq_absNorm` and its images under monoid homomorphisms. -/
theorem hasFiniteMulSupport_pow_count {M : Type*} [Monoid M] (f : HeightOneSpectrum R → M)
    {J : Ideal R} (hJ : J ≠ ⊥) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum R ↦
      f v ^ (Associates.mk v.asIdeal).count (Associates.mk J).factors :=
  (Filter.eventually_cofinite.mp (Associates.finite_factors (by rwa [Ideal.zero_eq_bot]))).subset
    fun v hv h ↦ hv (by simp only [Int.natCast_eq_zero.mp h, pow_zero])

/-- **Degree-one residue field identification.** A quotient `S ⧸ P` by an ideal `P` of prime
absolute norm `p` is canonically `ZMod p`-algebra isomorphic to `ZMod p`. -/
noncomputable def zmodAlgEquivQuot {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S]
    (P : Ideal S) {p : ℕ} (hp : p.Prime) (hNP : Ideal.absNorm P = p)
    [Algebra (ZMod p) (S ⧸ P)] :
    ZMod p ≃ₐ[ZMod p] S ⧸ P := by
  letI : Finite (S ⧸ P) := Nat.finite_of_card_ne_zero <| by
    rw [← Ideal.absNorm_eq_natCard, hNP]
    exact hp.ne_zero
  letI : Fintype (S ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (S ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, hNP]
  let eQ : ZMod p ≃+* S ⧸ P := ZMod.ringEquivOfPrime _ hp hcard
  have heQ : eQ.toRingHom = algebraMap (ZMod p) (S ⧸ P) := Subsingleton.elim _ _
  exact AlgEquiv.ofRingEquiv (f := eQ) fun r ↦ by
    simpa [Algebra.algebraMap_self] using DFunLike.congr_fun heQ r

/-- The degree-one residue field isomorphism `Ideal.zmodAlgEquivQuot` acts as
`algebraMap (ZMod p) (S ⧸ P)`. -/
@[simp]
theorem zmodAlgEquivQuot_apply {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S]
    (P : Ideal S) {p : ℕ} (hp : p.Prime) (hNP : Ideal.absNorm P = p)
    [Algebra (ZMod p) (S ⧸ P)] (t : ZMod p) :
    P.zmodAlgEquivQuot hp hNP t = algebraMap (ZMod p) (S ⧸ P) t := by
  simpa [Algebra.algebraMap_self] using (P.zmodAlgEquivQuot hp hNP).commutes t

end Ideal

namespace Ideal

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S] [Module.Finite ℤ S]

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `S` that is infinite and finite over `ℤ`, a prime factor `P` of an ideal
`I` lies over a prime factor `p` of the absolute norm of `I`. -/
theorem exists_mem_primesOverFinset_of_mem_normalizedFactors {I P : Ideal S}
    (hP : P ∈ normalizedFactors I) :
    ∃ p, ∃ _ : p ∈ (absNorm I).primeFactors, P ∈ primesOverFinset (span {(p : ℤ)}) S := by
  have := TauCeti.charZero_of_infinite_of_moduleFinite_int S
  have : Ring.HasFiniteQuotients S := .of_module_finite ℤ S
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [← Ideal.zero_eq_bot, normalizedFactors_zero] at hP
    exact Multiset.notMem_zero P hP
  obtain ⟨hPprime, hIP⟩ := (Ideal.mem_normalizedFactors_iff hI0).1 hP
  have hPmax : P.IsMaximal := hPprime.isMaximal (ne_zero_of_mem_normalizedFactors hP)
  -- The norm of `P` is a power of a rational prime `p ∈ P`, and it divides the norm of `I`.
  obtain ⟨p, k, hk, hpP, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hdvd : p ∣ absNorm I :=
    (Dvd.dvd.trans (dvd_pow_self p hk.ne') hnorm.symm.dvd).trans (absNorm_dvd_absNorm_of_le hIP)
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hdvd, mt absNorm_eq_zero_iff.1 hI0⟩,
    (mem_primesOverFinset_iff hp0 S).2 ⟨hPprime,
      (liesOver_span_iff hPprime.ne_top (Nat.prime_iff_prime_int.mp hp)).2 (by simpa using hpP)⟩⟩

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `S` that is infinite and finite over `ℤ`, a prime `P` over a rational
prime `p` occurs in an ideal `I` with multiplicity at most the exponent of `p` in the absolute norm
of `I`. For `I = ⊥` both sides are `0`. -/
theorem _root_.Nat.Prime.count_normalizedFactors_le_factorization [DecidableEq (Ideal S)]
    {I P : Ideal S} {p : ℕ} (hp : p.Prime) (hP : P ∈ primesOverFinset (span {(p : ℤ)}) S) :
    (normalizedFactors I).count P ≤ (absNorm I).factorization p := by
  have := TauCeti.charZero_of_infinite_of_moduleFinite_int S
  have : Ring.HasFiniteQuotients S := .of_module_finite ℤ S
  rcases eq_or_ne I ⊥ with rfl | hI0
  · rw [← Ideal.zero_eq_bot, normalizedFactors_zero, Multiset.count_zero]
    exact Nat.zero_le _
  have hn : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.1 hI0
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨hPprime, hPover⟩ := (mem_primesOverFinset_iff hp0 _).1 hP
  have hPmax : P.IsMaximal := hPprime.isMaximal (ne_bot_of_liesOver_of_ne_bot hp0 P)
  -- `I = P ^ c * Q` for the multiplicity `c` of `P`, so `p ^ (f c) ∣ absNorm I` for the inertia
  -- degree `f ≥ 1`.
  obtain ⟨Q, -, hQ⟩ := Ideal.eq_prime_pow_mul_coprime hI0 P
  have hnorm : absNorm P ^ (normalizedFactors I).count P ∣ absNorm I := by
    rw [← map_pow]
    refine map_dvd absNorm (Dvd.intro Q ?_)
    -- `hQ` is stated with the classical decidable equality of ideals.
    convert hQ.symm
  rw [← pow_inertiaDeg p P, ← pow_mul] at hnorm
  exact (Nat.le_mul_of_pos_left _ (inertiaDeg_pos P ℤ)).trans
    ((hp.pow_dvd_iff_le_factorization hn).1 hnorm)

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

/-- The absolute norm of a height-one prime of a Dedekind domain with finite quotients stays
nonzero when cast into any `AddMonoidWithOne` of characteristic zero. This is
`Ideal.natCast_absNorm_ne_zero` for `P.asIdeal`, stated for use with dot notation. -/
theorem natCast_absNorm_ne_zero {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {α : Type*} [AddMonoidWithOne α] [CharZero α]
    (P : HeightOneSpectrum R) : (Ideal.absNorm P.asIdeal : α) ≠ 0 :=
  Ideal.natCast_absNorm_ne_zero P.ne_bot

end IsDedekindDomain.HeightOneSpectrum

namespace Int

/-- The absolute norm of the ideal of `ℤ` generated by `n` is `|n|`. -/
theorem absNorm_span_singleton (n : ℤ) : Ideal.absNorm (Ideal.span {n}) = n.natAbs := by
  rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply]

/-- An ideal of `ℤ` dividing the ideal generated by a nonzero `n` has absolute norm at most
`|n|`. -/
theorem absNorm_le_natAbs_of_dvd_span_singleton {I : Ideal ℤ} {n : ℤ} (hn : n ≠ 0)
    (h : I ∣ Ideal.span {n}) : Ideal.absNorm I ≤ n.natAbs := by
  rw [← absNorm_span_singleton]
  exact Nat.le_of_dvd (by simpa [absNorm_span_singleton] using hn)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h))

end Int

section AbsNormCongruence

variable {S : Type*} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]

/-- Coprimality of an ideal to the ideal generated by a natural number implies coprimality of
its absolute norm to that number. -/
theorem Ideal.absNorm_coprime_of_isCoprime_span_natCast [IsDedekindDomain S]
    {I : Ideal S} {n : ℕ} (hcop : IsCoprime I (Ideal.span {(n : S)})) :
    (Ideal.absNorm I).Coprime n := by
  by_contra h
  obtain ⟨p, hp, hpI, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨P, hPmax, hPunder, hPI⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpI
  have hIle : I ≤ P := Ideal.dvd_iff_le.mp hPI
  have hnmem : (n : S) ∈ P := by
    have hnunder : (n : ℤ) ∈ P.under ℤ := by
      rw [hPunder, Ideal.mem_span_singleton]
      exact_mod_cast hpn
    have hnmap : algebraMap ℤ S (n : ℤ) ∈ P := by
      rw [← Ideal.mem_under]
      exact hnunder
    simpa using hnmap
  have hnle : Ideal.span {(n : S)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hnmem
  have htop : (⊤ : Ideal S) ≤ P := by
    rw [← hcop.sup_eq]
    exact sup_le hIle hnle
  exact hPmax.ne_top (top_unique htop)

/-- **Congruent elements with norms of nonnegative product generate ideals of congruent norms.**
If `a ≡ b` modulo the ideal `(m)` of a Dedekind domain `S` that is free of finite rank over `ℤ`,
and `N(a) N(b) ≥ 0`, then the absolute norms of `(a)` and `(b)` are congruent modulo `m`. -/
theorem Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem [IsDedekindDomain S]
    {m : ℕ}
    {a b : S} (hab : 0 ≤ Algebra.norm ℤ a * Algebra.norm ℤ b)
    (h : a - b ∈ Ideal.span {(m : S)}) :
    (Ideal.absNorm (Ideal.span {a}) : ZMod m) = Ideal.absNorm (Ideal.span {b}) := by
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
  exact ZMod.natCast_natAbs_eq_of_mul_nonneg hab (Algebra.intCast_norm_eq_of_sub_mem_span_natCast h)

end AbsNormCongruence

namespace Submodule

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.IsTorsionFree R M]

/-- **The index of the multiples of `a • s`** in a torsion-free module is the index of `(a)` in `R`
times the index of the multiples of `s`, for `s ≠ 0`: the multiples of `s` form a copy of `R` in
which those of `a • s` are the ideal `(a)`. Both sides are `0` when an index is infinite. -/
theorem cardQuot_span_singleton_smul (a : R) {s : M} (hs : s ≠ 0) :
    (span R {a • s}).cardQuot = (Ideal.span {a}).cardQuot * (span R {s}).cardQuot := by
  let f := LinearMap.toSpanSingleton R M s
  have hmap : span R {a • s} = Submodule.map f (Ideal.span {a}) := by
    rw [← Ideal.submodule_span_eq, map_span, Set.image_singleton, LinearMap.toSpanSingleton_apply]
  rw [hmap, cardQuot_map_of_injective (smul_left_injective R hs), LinearMap.range_toSpanSingleton]

end Submodule
