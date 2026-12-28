/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Ideal.Colon
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Associated primes and regular elements

Facts about the associated primes of a module `M` over a commutative ring `R`. The first is used
to bound the depth of `M` by the dimensions `dim (R ⧸ p)` of its associated primes `p`:

* `IsAssociatedPrime.exists_le_isAssociatedPrime_quotSMulTop`: if `R` is Noetherian, `M` is
  finite, and `x` is `M`-regular and lies in the Jacobson radical of the annihilator of `M`, then
  every associated prime of `M` lies in an associated prime of `M ⧸ x M`. This comes from
  Nakayama's lemma applied to the elements of `M` killed by `p`.

A separate fact describes the associated primes of a reduced ring:

* `IsAssociatedPrime.mem_minimalPrimes_of_isReduced`: every associated prime of a reduced ring is
  a minimal prime.

For an `R`-algebra `S`, two facts compare the associated primes of an `S`-module `M` over `S`
and over `R`, using `Submodule.comap_colon_singleton` from `TauCeti.RingTheory.Ideal.Colon`:

* `IsAssociatedPrime.comap`: the contraction of an associated prime over `S` is an associated
  prime over `R`.
* `IsAssociatedPrime.exists_isAssociatedPrime_comap_eq`: if `S` is Noetherian, every maximal ideal
  of `R` that is an associated prime over `R` is such a contraction.

Over a Noetherian ring, prime avoidance characterises the ideals containing a regular element:

* `Ideal.exists_mem_isSMulRegular_iff_of_finite_associatedPrimes`,
  `Ideal.exists_mem_isSMulRegular_iff`: an ideal `I` contains an `M`-regular element if and only if
  it lies in no associated prime of `M`, for `M` with finitely many associated primes, in
  particular for `M` finite (Stacks, Tag 00LL).
* `Submodule.exists_mem_isSMulRegular_iff_of_finite_associatedPrimes`: if `R` is an algebra over
  an infinite field `K`, a `K`-subspace `F` of `R` contains an `M`-regular element if and only if
  it lies in no associated prime of `M`, for `M` with finitely many associated primes, since `F` is
  not a finite union of proper subspaces.

For a finitely generated ideal over an arbitrary commutative ring, associatedness still admits
direct annihilator and linear-map characterizations without assuming the ring is Noetherian:

* `Ideal.FG.isAssociatedPrime_iff`: a finitely generated prime ideal is an associated prime of `M`
  if and only if it is the exact annihilator of some element of `M` (weakening
  `[IsNoetherianRing R]` in Mathlib's `isAssociatedPrime_iff`).
* `Ideal.FG.isAssociatedPrime_iff_exists_smul_eq_zero`: a finitely generated maximal ideal is an
  associated prime of `M` if and only if it annihilates a nonzero element of `M`.
* `Ideal.FG.isAssociatedPrime_iff_nontrivial_linearMap`: a finitely generated maximal ideal `m` is
  an associated prime of `M` if and only if `(R ⧸ m) →ₗ[R] M` is nontrivial.

Over a Noetherian ring of dimension at most one, a torsion quotient has an associated prime which
is maximal:

* `Submodule.exists_isMaximal_notMem_forall_smul_mem_of_isTorsion`: if `N ≠ ⊤` and `F ⧸ N` is
  torsion, some maximal ideal maps an element outside `N` into `N`.

## References

* H. Matsumura, *Commutative Ring Theory*, proof of Theorem 17.2.
-/

public section

open Pointwise

section CommSemiring

variable {R : Type*} [CommSemiring R] {p : Ideal R}

/-- Every associated prime of a reduced ring is a minimal prime: an associated prime is the
radical of the annihilator of some `x ≠ 0`, so it lies in a minimal prime that does not contain
`x`. -/
theorem IsAssociatedPrime.mem_minimalPrimes_of_isReduced [IsReduced R]
    (hp : IsAssociatedPrime p R) : p ∈ minimalPrimes R := by
  obtain ⟨hp, x, rfl⟩ := hp
  have hx0 : x ≠ 0 := fun h ↦ hp.ne_top (by simp [h])
  obtain ⟨q, hq, hxq⟩ : ∃ q ∈ minimalPrimes R, x ∉ q := by
    by_contra! h
    have hx : x ∈ nilradical R := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.2 h
    simp [nilradical_eq_zero, hx0] at hx
  have hle : (⊥ : Submodule R R).colon {x} ≤ q := fun r hr ↦ by
    refine (hq.1.1.mem_or_mem ?_).resolve_right hxq
    rw [← smul_eq_mul, (Submodule.mem_bot R).1 (Submodule.mem_colon_singleton.1 hr)]
    exact q.zero_mem
  have hle' := hq.1.1.radical_le_iff.2 hle
  rw [le_antisymm hle' (hq.2 ⟨hp, bot_le⟩ hle')]
  exact hq

end CommSemiring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {p : Ideal R}

namespace IsAssociatedPrime

/-- Let `M` be a finite module over a Noetherian ring and `x` an `M`-regular element of the
Jacobson radical of the annihilator of `M`. Every associated prime of `M` is contained in an
associated prime of `M ⧸ x M`. -/
theorem exists_le_isAssociatedPrime_quotSMulTop [IsNoetherianRing R] [Module.Finite R M] {x : R}
    (hp : IsAssociatedPrime p M) (reg : IsSMulRegular M x)
    (hx : x ∈ (Module.annihilator R M).jacobson) :
    ∃ q, IsAssociatedPrime q (QuotSMulTop x M) ∧ p ≤ q := by
  let N := Submodule.torsionBySet R M p
  -- Some element of `M` killed by `p` does not lie in `x M`: otherwise `N ≤ x N`, since `x` is
  -- `M`-regular, and Nakayama's lemma would force `N = 0`.
  obtain ⟨w, hwN, hw⟩ : ∃ w ∈ N, w ∉ x • (⊤ : Submodule R M) := by
    by_contra! h
    have hle : N ≤ Ideal.span {x} • N := by
      intro w hwN
      obtain ⟨w', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h w hwN)
      refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) ?_
      rw [Submodule.mem_torsionBySet_iff] at hwN ⊢
      exact fun a ↦ reg <| by simp only [smul_comm x (a : R) w', hwN a, smul_zero]
    have hN : N = ⊥ := by
      rw [Submodule.eq_smul_of_le_smul_of_le_jacobson (IsNoetherian.noetherian N) hle
        ((Ideal.span_singleton_le_iff_mem _).2 hx), eq_bot_iff, ← Submodule.annihilator_top,
        ← Submodule.annihilator_smul (⊤ : Submodule R M)]
      exact Submodule.smul_mono le_rfl le_top
    obtain ⟨z, rfl⟩ := (isAssociatedPrime_iff.1 hp).2
    have hz : z ≠ 0 := by
      rintro rfl
      exact hp.isPrime.ne_top (by simp)
    refine hz <| (Submodule.mem_bot R).1 <| hN ▸ (Submodule.mem_torsionBySet_iff _ _).2 ?_
    exact fun a ↦ Submodule.mem_colon_singleton.1 a.property
  have hw' : (Submodule.Quotient.mk w : QuotSMulTop x M) ≠ 0 :=
    (Submodule.Quotient.mk_eq_zero _).not.2 hw
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hw'
  refine ⟨q, hq, fun a ha ↦ hle <| Submodule.mem_colon_singleton.2 ?_⟩
  rw [← Submodule.Quotient.mk_smul, (Submodule.mem_torsionBySet_iff _ _).1 hwN ⟨a, ha⟩,
    Submodule.Quotient.mk_zero]
  exact Submodule.zero_mem _

end IsAssociatedPrime

/-- For a reduced Noetherian ring, the associated primes of the ring are its minimal primes. -/
theorem TauCeti.associatedPrimes_eq_minimalPrimes_of_isReduced (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsReduced R] : associatedPrimes R R = minimalPrimes R := by
  have hle := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R
  rw [Module.annihilator_eq_bot.2 inferInstance] at hle
  exact Set.Subset.antisymm (fun _ hp ↦ IsAssociatedPrime.mem_minimalPrimes_of_isReduced hp) hle

section RegularElements

variable [IsNoetherianRing R]

/-- **Prime avoidance for regular elements.** An ideal `I` of a Noetherian ring contains an
element that is regular on a module `M` with finitely many associated primes if and only if `I`
is contained in no associated prime of `M`. This generalises the finite-module case
(Stacks, Tag 00LL). -/
theorem Ideal.exists_mem_isSMulRegular_iff_of_finite_associatedPrimes
    (hfin : (associatedPrimes R M).Finite) (I : Ideal R) :
    (∃ a ∈ I, IsSMulRegular M a) ↔ ∀ p ∈ associatedPrimes R M, ¬ I ≤ p := by
  have hzd := biUnion_associatedPrimes_eq_compl_regular R M
  refine ⟨fun ⟨a, ha, reg⟩ p hp hle ↦ ?_, fun h ↦ ?_⟩
  · have hmem : a ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := Set.mem_biUnion hp (hle ha)
    rw [hzd] at hmem
    exact hmem reg
  · by_contra! hreg
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite hfin
      (f := id) 0 0 fun _ hp _ _ ↦ hp.isPrime).1 <| by
        simp_rw [id, hzd]
        exact hreg
    exact h p hp hle

variable [Module.Finite R M]

/-- **Prime avoidance for regular elements.** An ideal `I` of a Noetherian ring contains an
element that is regular on a finite module `M` if and only if `I` is contained in no associated
prime of `M`. -/
theorem Ideal.exists_mem_isSMulRegular_iff (I : Ideal R) :
    (∃ a ∈ I, IsSMulRegular M a) ↔ ∀ p ∈ associatedPrimes R M, ¬ I ≤ p :=
  I.exists_mem_isSMulRegular_iff_of_finite_associatedPrimes (associatedPrimes.finite R M)

omit [Module.Finite R M] in
/-- **Prime avoidance for regular elements of a subspace.** Let `R` be a Noetherian algebra over
an infinite field `K`, and `M` an `R`-module with finitely many associated primes. A `K`-subspace
`F` of `R` contains an `M`-regular element if and only if `F` lies in no associated prime of `M`.
-/
theorem Submodule.exists_mem_isSMulRegular_iff_of_finite_associatedPrimes {K : Type*} [Field K]
    [Infinite K] [Algebra K R] (hfin : (associatedPrimes R M).Finite) (F : Submodule K R) :
    (∃ a ∈ F, IsSMulRegular M a) ↔ ∀ p ∈ associatedPrimes R M, ¬ F ≤ p.restrictScalars K := by
  classical
  have hzd := biUnion_associatedPrimes_eq_compl_regular R M
  refine ⟨fun ⟨a, ha, reg⟩ p hp hle ↦ ?_, fun h ↦ ?_⟩
  · have hmem : a ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := Set.mem_biUnion hp (hle ha)
    rw [hzd] at hmem
    exact hmem reg
  · -- Otherwise `F` is the union of its finitely many proper subspaces `F ∩ p`.
    by_contra! hreg
    refine Subspace.biUnion_ne_univ_of_top_notMem (k := K) (E := F)
      (s := hfin.toFinset.image fun p ↦ (p.restrictScalars K).comap F.subtype) ?_ ?_
    · simp only [Finset.mem_image, Set.Finite.mem_toFinset, Submodule.comap_subtype_eq_top,
        not_exists, not_and]
      exact h
    · refine Set.eq_univ_of_forall fun a ↦ ?_
      have ha : (a : R) ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
        rw [hzd]
        exact hreg a a.property
      obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.1 ha
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_iUnion, SetLike.mem_coe,
        exists_prop, exists_exists_and_eq_and]
      exact ⟨p, hp, hap⟩

end RegularElements

section Algebra

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M]

namespace IsAssociatedPrime

/-- An associated prime of an `S`-module `M` contracts to an associated prime of `M` as an
`R`-module. -/
theorem comap {q : Ideal S} (hq : IsAssociatedPrime q M) :
    IsAssociatedPrime (q.comap (algebraMap R S)) M := by
  obtain ⟨hq, x, rfl⟩ := hq
  exact ⟨Ideal.comap_isPrime _ _, x, by
    rw [Ideal.comap_radical, Submodule.comap_colon_singleton, Submodule.restrictScalars_bot]⟩

/-- Let `S` be a Noetherian `R`-algebra. A maximal ideal of `R` that is an associated prime of an
`S`-module `M`, viewed as an `R`-module, is the contraction of an associated prime of `M` over
`S`. -/
theorem exists_isAssociatedPrime_comap_eq [IsNoetherianRing S] {p : Ideal R} [hmax : p.IsMaximal]
    (hp : IsAssociatedPrime p M) :
    ∃ q : Ideal S, IsAssociatedPrime q M ∧ q.comap (algebraMap R S) = p := by
  obtain ⟨-, x, hpx⟩ := hp
  have hx : x ≠ 0 := by
    rintro rfl
    exact hmax.ne_top (by simp [hpx])
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing S x hx
  have := hq.isPrime
  -- The contraction of `q` is a prime containing the annihilator of `x` in `R`, hence `p`.
  refine ⟨q, hq, (hmax.eq_of_le (Ideal.comap_isPrime q _).ne_top ?_).symm⟩
  have hcolon := Submodule.comap_colon_singleton (R := R) (⊥ : Submodule S M) x
  rw [Submodule.restrictScalars_bot] at hcolon
  rw [hpx, ← hcolon]
  exact (Ideal.comap_isPrime q _).radical_le_iff.2 (Ideal.comap_mono hle)

end IsAssociatedPrime

end Algebra

namespace Ideal.FG

section AddCommMonoid

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- A finitely generated prime ideal is an associated prime of `M` if and only if it is the exact
annihilator of some element of `M`. This weakens `[IsNoetherianRing R]` in Mathlib's
`isAssociatedPrime_iff` to `p.FG`. -/
theorem isAssociatedPrime_iff {p : Ideal R} (hp : p.FG) :
    IsAssociatedPrime p M ↔ p.IsPrime ∧ ∃ x : M, p = (⊥ : Submodule R M).colon {x} := by
  refine ⟨fun ⟨hp', x, hx⟩ ↦ ⟨hp', ?_⟩, fun ⟨hp', x, hx⟩ ↦ ⟨hp', x, by rw [← hx, hp'.radical]⟩⟩
  classical
  let Mₚ := LocalizedModule p.primeCompl M
  let f : M →ₗ[R] Mₚ := LocalizedModule.mkLinearMap p.primeCompl M
  -- `f x` is nonzero in `Mₚ` and killed by a power of `p`, so `p.primaryComponent Mₚ ≠ ⊥`.
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hx.le hp
  have hx0 : f x ≠ 0 := by
    rw [ne_eq, IsLocalizedModule.eq_zero_iff p.primeCompl f]
    rintro ⟨s, hs⟩
    exact s.property (hx ▸ Ideal.le_radical
      (Submodule.mem_colon_singleton.2 (by simpa [Submonoid.smul_def] using hs)))
  have hxmem : f x ∈ p.primaryComponent Mₚ := by
    rw [Ideal.primaryComponent_mem]
    refine ⟨n, (Submodule.mem_torsionBySet_iff _ _).2 fun r ↦ ?_⟩
    rw [← map_smul, (Submodule.mem_bot R).1 (Submodule.mem_colon_singleton.1 (hn r.property)),
      map_zero]
  have hne : Submodule.torsionBySet R Mₚ p ≠ ⊥ := by
    rw [ne_eq, ← Ideal.primaryComponent_eq_bot_iff_torsionBySet_eq_bot]
    exact fun h ↦ hx0 ((Submodule.mem_bot R).1 (h ▸ hxmem))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨⟨y, t⟩, hwt⟩ := IsLocalizedModule.surj p.primeCompl f w
  dsimp only at hwt
  -- Clear denominators on a finite generating set `G` of `p`.
  obtain ⟨G, hG⟩ := hp
  have hkill : ∀ g ∈ G, ∃ s : p.primeCompl, (s : R) • (g • y) = 0 := fun g hg ↦ by
    have hgw : g • w = 0 :=
      (Submodule.mem_torsionBySet_iff _ _).1 hw ⟨g, hG ▸ Ideal.subset_span hg⟩
    have hgy : f (g • y) = 0 := by
      rw [map_smul, ← hwt, Submonoid.smul_def, smul_comm, hgw, smul_zero]
    exact (IsLocalizedModule.eq_zero_iff p.primeCompl f).1 hgy
  choose s hs using hkill
  let u : p.primeCompl := ∏ g ∈ G.attach, s g.val g.property
  refine ⟨(u : R) • y, le_antisymm ?_ ?_⟩
  · refine hG.ge.trans (Ideal.span_le.2 fun g hg ↦ ?_)
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hsplit : u = s g hg * ∏ g' ∈ G.attach.erase ⟨g, hg⟩, s g'.val g'.property :=
      (Finset.mul_prod_erase G.attach (fun g' ↦ s g'.val g'.property)
        (Finset.mem_attach G ⟨g, hg⟩)).symm
    rw [hsplit, Submonoid.coe_mul, smul_comm, mul_smul, smul_comm (s g hg : R),
      hs g hg, smul_zero]
  · intro r hr
    by_contra hrp
    have hfy : f y = 0 := (IsLocalizedModule.eq_zero_iff p.primeCompl f).2 ⟨⟨r, hrp⟩ * u, by
      rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
      exact (Submodule.mem_bot R).1 (Submodule.mem_colon_singleton.1 hr)⟩
    have htw : (t : R) • w = 0 := by rw [← Submonoid.smul_def, hwt, hfy]
    exact hw0 <| ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units f t)).1 (by
      simpa [Module.algebraMap_end_apply] using htw)

/-- A finitely generated maximal ideal is an associated prime of `M` if and only if some nonzero
element of `M` is annihilated by it. -/
theorem isAssociatedPrime_iff_exists_smul_eq_zero {m : Ideal R} [m.IsMaximal] (hm : m.FG) :
    IsAssociatedPrime m M ↔ ∃ x : M, x ≠ 0 ∧ ∀ r ∈ m, r • x = 0 := by
  rw [hm.isAssociatedPrime_iff, and_iff_right (Ideal.IsMaximal.isPrime ‹_›)]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun hx0 ↦ Ideal.IsMaximal.ne_top ‹_› (by simp [hx, hx0]),
      fun r hr ↦ by simpa [Submodule.mem_colon_singleton] using hx.le hr⟩,
    fun ⟨x, hx0, hmx⟩ ↦ ⟨x, Ideal.IsMaximal.eq_of_le ‹_› (fun h ↦ hx0 <| by
      have h1 : (1 : R) ∈ (⊥ : Submodule R M).colon {x} := h ▸ Submodule.mem_top
      simpa [Submodule.mem_colon_singleton] using h1)
      fun r hr ↦ Submodule.mem_colon_singleton.2 (by simp [hmx r hr])⟩⟩

end AddCommMonoid

section AddCommGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A finitely generated maximal ideal `m` is an associated prime of `M` if and only if there is a
nonzero `R`-linear map `R ⧸ m →ₗ[R] M`. -/
theorem isAssociatedPrime_iff_nontrivial_linearMap {m : Ideal R} [m.IsMaximal] (hm : m.FG) :
    IsAssociatedPrime m M ↔ Nontrivial ((R ⧸ m) →ₗ[R] M) := by
  rw [(m.quotientLinearMapEquivTorsionBySet M).nontrivial_congr, nontrivial_iff_exists_ne 0,
    hm.isAssociatedPrime_iff_exists_smul_eq_zero]
  exact ⟨fun ⟨x, hx0, hmx⟩ ↦
      ⟨⟨x, (Submodule.mem_torsionBySet_iff _ _).2 fun r ↦ hmx r r.property⟩, by simpa using hx0⟩,
    fun ⟨⟨x, hx⟩, hx0⟩ ↦ ⟨x, by simpa using hx0, fun r hr ↦
      (Submodule.mem_torsionBySet_iff _ _).1 hx ⟨r, hr⟩⟩⟩

end AddCommGroup

end Ideal.FG

/-- Let `R` be a Noetherian ring of dimension at most one and `N` a proper submodule with torsion
quotient. Then a maximal ideal maps some element outside `N` into `N`. -/
theorem Submodule.exists_isMaximal_notMem_forall_smul_mem_of_isTorsion {R F : Type*} [CommRing R]
    [IsNoetherianRing R] [Ring.DimensionLEOne R] [AddCommGroup F] [Module R F]
    {N : Submodule R F} (hN : N ≠ ⊤) (htor : Module.IsTorsion R (F ⧸ N)) :
    ∃ p : Ideal R, p.IsMaximal ∧ ∃ e ∉ N, ∀ a ∈ p, a • e ∈ N := by
  have : Nontrivial (F ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
  have : Nontrivial R := Module.nontrivial R (F ⧸ N)
  obtain ⟨p, hpr, x, hx⟩ := (associatedPrimes.nonempty R (F ⧸ N)).imp
    fun p hp ↦ (isAssociatedPrime_iff (R := R)).1 hp
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hmem (a : R) : a ∈ p ↔ a • (Submodule.Quotient.mk e : F ⧸ N) = 0 := by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
  have hp0 : p ≠ ⊥ := fun h ↦ by
    obtain ⟨a, ha⟩ := @htor (Submodule.Quotient.mk e)
    exact nonZeroDivisors.ne_zero a.property <| (Submodule.mem_bot R).1 <| h ▸ (hmem a).2 ha
  refine ⟨p, hpr.isMaximal hp0, e, fun h ↦ hpr.ne_top ?_,
    fun a ha ↦ by
      rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
      exact (hmem a).1 ha⟩
  rw [p.eq_top_iff_one, hmem, one_smul, Submodule.Quotient.mk_eq_zero]
  exact h
