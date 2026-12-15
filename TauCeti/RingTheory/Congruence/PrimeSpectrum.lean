/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Congruence.Nat

/-! # The prime spectrum of a quotient by a congruence

Over a commutative semiring `R`, quotients are taken by congruences `c : RingCon R`, while the
points of the spectrum are prime ideals. An ideal `p` is *saturated* for `c`
(`RingCon.IsSaturated`) when it is a union of `c`-classes. This file identifies the spectrum of
the quotient semiring `c.Quotient` with the saturated primes of `R`.

* `PrimeSpectrum.range_comap_eq_isSaturated_of_surjective`: for a surjective homomorphism `f`, the
  range of `PrimeSpectrum.comap f` is the set of primes saturated for its kernel congruence.
* `PrimeSpectrum.range_comap_mk'`: the range of `PrimeSpectrum.comap c.mk'` is the set of primes
  saturated for `c`, and `RingCon.primeSpectrumQuotientHomeomorph` identifies `Spec c.Quotient`
  with this set, in its subspace topology.
* `PrimeSpectrum.range_comap_mk'_subset_zeroLocus`: the range lies in the zero locus of the zero
  class `c.zeroIdeal`.
* `Ideal.isSaturated_toRingCon_iff`: an ideal is saturated for the Bourne congruence of an ideal
  `I` exactly when it contains `I` and is subtractive with respect to `I`; in particular every
  subtractive prime containing `I` lies in the range
  (`PrimeSpectrum.mem_range_comap_mk'_toRingCon_of_isSubtractive`).

Over a ring, the range is the zero locus of the zero class, a closed set. Over a semiring it need
not be closed, nor even stable under specialization, nor equal to that zero locus:

* for a nontrivial semiring `K` without zero divisors in which a sum vanishes only when every
  summand does (for instance `ℕ`, `ℚ≥0` or the Boolean semifield), evaluation at `1` is a
  surjection `K[X] → K` whose kernel congruence has zero class `⊥`. The range of its `comap`
  contains the generic point `⊥` of `Spec K[X]` but not the prime `(X)`, to which `⊥`
  specializes (`Polynomial.not_isClosed_range_comap_evalRingHom_one`); for a semifield `K` the
  range is the single point `⊥` (`Polynomial.range_comap_evalRingHom_one`);
* the zero locus of the maximal ideal `ℕ \ {1}` of `ℕ` is the single point `ℕ \ {1}`, but its
  Bourne congruence relates all natural numbers, so the range is empty
  (`Nat.range_comap_mk'_toRingCon_maximalIdeal_eq_empty`).

## References

* J. Giansiracusa, N. Giansiracusa, *Equations of tropical varieties*, Duke Math. J. 165 (2016),
  Remark 3.3.2.
-/

public section

open PrimeSpectrum

namespace RingCon

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- An ideal `p` is saturated for a congruence `c` when it is a union of `c`-classes: elements
related by `c` lie in `p` together or not at all. -/
def IsSaturated (c : RingCon R) (p : Ideal R) : Prop :=
  ∀ ⦃a b : R⦄, c a b → (a ∈ p ↔ b ∈ p)

/-- An ideal is saturated for `c` exactly when `c`-related elements lie in it together. -/
-- Not `@[simp]`: keep `IsSaturated` folded rather than expanding it into a universal predicate.
theorem isSaturated_iff (c : RingCon R) (p : Ideal R) :
    c.IsSaturated p ↔ ∀ ⦃a b : R⦄, c a b → (a ∈ p ↔ b ∈ p) := Iff.rfl

/-- Every ideal is saturated for the trivial congruence. -/
@[simp] theorem isSaturated_bot (p : Ideal R) : (⊥ : RingCon R).IsSaturated p := by
  intro a b h
  rw [(RingCon.coe_bot (R := R) ▸ h : a = b)]

/-- Saturation is inherited by smaller congruences. -/
theorem IsSaturated.of_le {c d : RingCon R} {p : Ideal R} (hcd : c ≤ d) (hd : d.IsSaturated p) :
    c.IsSaturated p :=
  fun _ _ h ↦ hd (hcd h)

/-- An ideal saturated for `c` contains the zero class of `c`. -/
theorem IsSaturated.zeroIdeal_le {c : RingCon R} {p : Ideal R} (hp : c.IsSaturated p) :
    c.zeroIdeal ≤ p :=
  fun _ ha ↦ (hp (c.mem_zeroIdeal.mp ha)).mpr p.zero_mem

/-- The preimage of an ideal under a homomorphism is saturated for its kernel congruence. -/
theorem isSaturated_ker_comap (f : R →+* S) (q : Ideal S) :
    (RingCon.ker f).IsSaturated (q.comap f) := by
  intro a b h
  rw [Ideal.mem_comap, Ideal.mem_comap, (RingCon.ker_apply f).mp h]

/-- For a surjective homomorphism `f`, an ideal is saturated for the kernel congruence of `f`
exactly when it is the preimage of its image. -/
theorem isSaturated_ker_iff_comap_map_eq {f : R →+* S} (hf : Function.Surjective f)
    (p : Ideal R) : (RingCon.ker f).IsSaturated p ↔ (p.map f).comap f = p := by
  refine ⟨fun hp ↦ le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map, fun h ↦ h ▸ ?_⟩
  · obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp (Ideal.mem_comap.mp ha)
    exact (hp ((RingCon.ker_apply f).mpr hba)).mp hb
  · exact isSaturated_ker_comap f _

/-- An ideal is saturated for `c` exactly when it is the preimage of its image in the quotient. -/
theorem isSaturated_iff_comap_map_mk'_eq (c : RingCon R) (p : Ideal R) :
    c.IsSaturated p ↔ (p.map c.mk').comap c.mk' = p := by
  conv_lhs => rw [← c.ker_mk'_eq]
  exact isSaturated_ker_iff_comap_map_eq c.mk'_surjective p

/-- The image of a prime ideal saturated for the kernel congruence of a surjective homomorphism
is prime. -/
theorem IsSaturated.isPrime_map {f : R →+* S} (hf : Function.Surjective f) {p : Ideal R}
    [hp : p.IsPrime] (hs : (RingCon.ker f).IsSaturated p) : (p.map f).IsPrime := by
  have hcm := (isSaturated_ker_iff_comap_map_eq hf p).mp hs
  refine ⟨fun htop ↦ hp.ne_top ?_, fun {x y} hxy ↦ ?_⟩
  · rw [← hcm, htop, Ideal.comap_top]
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have hab : a * b ∈ p := hcm ▸ Ideal.mem_comap.mpr ((map_mul f a b).symm ▸ hxy)
    exact (hp.mem_or_mem hab).imp (Ideal.mem_map_of_mem f) (Ideal.mem_map_of_mem f)

end Semiring

end RingCon

section BourneIdeal

variable {R : Type*} [Semiring R]

/-- An ideal `p` is saturated for the Bourne congruence of `I` exactly when it contains `I` and is
subtractive with respect to `I`: if `a + i ∈ p` with `i ∈ I`, then `a ∈ p`. -/
theorem Ideal.isSaturated_toRingCon_iff (I : Ideal R) [I.IsTwoSided] (p : Ideal R) :
    I.toRingCon.IsSaturated p ↔ I ≤ p ∧ ∀ ⦃a i : R⦄, i ∈ I → a + i ∈ p → a ∈ p := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ (h (I.toRingCon_of_mem hi)).mpr p.zero_mem,
    fun a i hi hai ↦ (h (I.toRingCon_of_add_eq_add I.zero_mem hi (add_zero (a + i)))).mp hai⟩,
    fun ⟨hIp, hsub⟩ a b hab ↦ ?_⟩
  obtain ⟨i, hi, j, hj, h⟩ := I.toRingCon_iff.mp hab
  exact ⟨fun ha ↦ hsub hj (h ▸ p.add_mem ha (hIp hi)),
    fun hb ↦ hsub hi (h.symm ▸ p.add_mem hb (hIp hj))⟩

/-- A subtractive ideal containing `I` is saturated for the Bourne congruence of `I`. -/
theorem Submodule.IsSubtractive.isSaturated_toRingCon {I p : Ideal R} [I.IsTwoSided]
    (hp : p.IsSubtractive) (hIp : I ≤ p) : I.toRingCon.IsSaturated p :=
  (I.isSaturated_toRingCon_iff p).mpr
    ⟨hIp, fun _ _ hi hai ↦ (Submodule.isSubtractive_iff p).mp hp (hIp hi) hai⟩

end BourneIdeal

namespace PrimeSpectrum

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- For a surjective homomorphism `f : R →+* S`, the primes of `R` coming from `S` are exactly
those saturated for the kernel congruence of `f`. Over a ring this set is the zero locus of the
kernel ideal (`PrimeSpectrum.range_comap_of_surjective`), but over a semiring it need not be
closed (`Polynomial.not_isClosed_range_comap_evalRingHom_one`). -/
theorem range_comap_eq_isSaturated_of_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Set.range (comap f) = {p | (RingCon.ker f).IsSaturated p.asIdeal} := by
  refine Set.ext fun p ↦ ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨q, rfl⟩
    exact RingCon.isSaturated_ker_comap f q.asIdeal
  · have := RingCon.IsSaturated.isPrime_map hf hp
    exact ⟨⟨p.asIdeal.map f, this⟩, PrimeSpectrum.ext
      ((RingCon.isSaturated_ker_iff_comap_map_eq hf _).mp hp)⟩

/-- A prime of `R` comes from the quotient by `c` exactly when it is saturated for `c`. -/
theorem mem_range_comap_mk'_iff (c : RingCon R) (p : PrimeSpectrum R) :
    p ∈ Set.range (comap c.mk') ↔ c.IsSaturated p.asIdeal := by
  rw [range_comap_eq_isSaturated_of_surjective c.mk'_surjective, c.ker_mk'_eq, Set.mem_ofPred_eq]

/-- The spectrum of the quotient by a congruence `c` is identified with the set of primes
saturated for `c`. -/
theorem range_comap_mk' (c : RingCon R) :
    Set.range (comap c.mk') = {p | c.IsSaturated p.asIdeal} :=
  Set.ext (mem_range_comap_mk'_iff c)

/-- The primes coming from the quotient by `c` contain the zero class of `c`. Unlike over rings,
the inclusion can be strict (`Polynomial.range_comap_evalRingHom_one_ne_zeroLocus`). -/
theorem range_comap_mk'_subset_zeroLocus (c : RingCon R) :
    Set.range (comap c.mk') ⊆ zeroLocus c.zeroIdeal :=
  fun p hp ↦ ((mem_range_comap_mk'_iff c p).mp hp).zeroIdeal_le

end PrimeSpectrum

namespace RingCon

variable {R : Type*} [CommSemiring R]

/-- The spectrum of the quotient by a congruence `c` is homeomorphic, through
`PrimeSpectrum.comap c.mk'`, to the subspace of primes of `R` saturated for `c`. -/
noncomputable def primeSpectrumQuotientHomeomorph (c : RingCon R) :
    PrimeSpectrum c.Quotient ≃ₜ {p : PrimeSpectrum R // c.IsSaturated p.asIdeal} :=
  (PrimeSpectrum.isEmbedding_comap_of_surjective _ c.mk' c.mk'_surjective).toHomeomorph.trans
    (Homeomorph.setCongr (PrimeSpectrum.range_comap_mk' c))

/-- The homeomorphism `RingCon.primeSpectrumQuotientHomeomorph` sends a prime of the quotient to
its preimage in `R`. -/
@[simp] theorem coe_primeSpectrumQuotientHomeomorph_apply (c : RingCon R)
    (q : PrimeSpectrum c.Quotient) :
    (c.primeSpectrumQuotientHomeomorph q : PrimeSpectrum R) = PrimeSpectrum.comap c.mk' q :=
  (rfl)

/-- The inverse of `RingCon.primeSpectrumQuotientHomeomorph` sends a saturated prime to its image
in the quotient. -/
@[simp] theorem primeSpectrumQuotientHomeomorph_symm_apply_asIdeal (c : RingCon R)
    (p : {p : PrimeSpectrum R // c.IsSaturated p.asIdeal}) :
    (c.primeSpectrumQuotientHomeomorph.symm p).asIdeal = p.val.asIdeal.map c.mk' := by
  obtain ⟨q, hq⟩ := c.primeSpectrumQuotientHomeomorph.surjective p
  subst hq
  rw [Homeomorph.symm_apply_apply, coe_primeSpectrumQuotientHomeomorph_apply,
    PrimeSpectrum.comap_asIdeal, Ideal.map_comap_of_surjective _ c.mk'_surjective]

end RingCon

section BourneSpectrum

variable {R : Type*} [CommSemiring R]

/-- A prime comes from the quotient by the Bourne congruence of `I` exactly when it contains `I`
and is subtractive with respect to `I`. -/
theorem PrimeSpectrum.mem_range_comap_mk'_toRingCon_iff (I : Ideal R) (p : PrimeSpectrum R) :
    p ∈ Set.range (comap I.toRingCon.mk') ↔
      I ≤ p.asIdeal ∧ ∀ ⦃a i : R⦄, i ∈ I → a + i ∈ p.asIdeal → a ∈ p.asIdeal := by
  rw [mem_range_comap_mk'_iff, Ideal.isSaturated_toRingCon_iff]

/-- Every subtractive prime containing `I` comes from the quotient by the Bourne congruence
of `I`. -/
theorem PrimeSpectrum.mem_range_comap_mk'_toRingCon_of_isSubtractive {I : Ideal R}
    {p : PrimeSpectrum R} (hp : p.asIdeal.IsSubtractive) (hIp : I ≤ p.asIdeal) :
    p ∈ Set.range (comap I.toRingCon.mk') :=
  (mem_range_comap_mk'_iff _ p).mpr (hp.isSaturated_toRingCon hIp)

end BourneSpectrum

/-- The maximal ideal `ℕ \ {1}` of `ℕ` lies in its own zero locus, but no prime of `ℕ` comes from
the quotient by its Bourne congruence: that congruence relates all natural numbers
(`Nat.toRingCon_maximalIdeal`). So the range of `PrimeSpectrum.comap` of a quotient map can be
strictly smaller than the zero locus of a generating ideal. -/
theorem Nat.range_comap_mk'_toRingCon_maximalIdeal_eq_empty :
    Set.range (comap (IsLocalRing.maximalIdeal ℕ).toRingCon.mk') = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ p.isPrime.ne_top ?_
  obtain ⟨hIp, hsub⟩ := (mem_range_comap_mk'_toRingCon_iff _ p).mp hp
  exact (Ideal.eq_top_iff_one _).mpr <| hsub (i := 2)
    (Nat.mem_maximalIdeal_iff.mpr (by decide))
    (hIp (Nat.mem_maximalIdeal_iff.mpr (by decide)))

namespace Polynomial

variable {K : Type*}

/-- Over a semiring in which a sum vanishes only when every summand does, a polynomial vanishes
at `1` only if it is zero: its value at `1` is the sum of its coefficients. -/
@[simp] theorem eval_one_eq_zero_iff [Semiring K] [Subsingleton (AddUnits K)] {p : K[X]} :
    p.eval 1 = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ eval_zero⟩
  rw [eval_eq_sum, Polynomial.sum_def] at h
  simp only [one_pow, mul_one, Finset.sum_eq_zero_iff, mem_support_iff] at h
  ext n
  by_contra hn
  exact hn (h n hn)

/-- Over a semiring in which a sum vanishes only when every summand does, evaluation at `1` has
trivial kernel ideal, although for nontrivial `K` it is not injective, since it identifies `X`
with `1`. -/
@[simp] theorem ker_evalRingHom_one [CommSemiring K] [Subsingleton (AddUnits K)] :
    RingHom.ker (evalRingHom (1 : K)) = ⊥ :=
  eq_bot_iff.mpr fun _ hp ↦ (Submodule.mem_bot K).mpr
    (eval_one_eq_zero_iff.mp (RingHom.mem_ker.mp hp))

/-- No prime of `K[X]` containing `X` comes from evaluation at `1`, which sends `X` to `1`. -/
theorem notMem_range_comap_evalRingHom_one_of_X_mem [CommSemiring K] {p : PrimeSpectrum K[X]}
    (hX : X ∈ p.asIdeal) : p ∉ Set.range (comap (evalRingHom (1 : K))) := by
  rintro ⟨q, rfl⟩
  rw [comap_asIdeal, Ideal.mem_comap, coe_evalRingHom, eval_X] at hX
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hX)

section NoZeroDivisors

variable [CommSemiring K] [NoZeroDivisors K] [Nontrivial K] [Subsingleton (AddUnits K)]

/-- Over a nontrivial semiring without zero divisors in which a sum vanishes only when every
summand does, such as `ℕ`, `ℚ≥0` or the Boolean semifield, the generic point `⊥` of `Spec K[X]`
comes from evaluation at `1`: it is the preimage of the prime `⊥` of `K`. -/
theorem bot_mem_range_comap_evalRingHom_one :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K[X]) ∈ Set.range (comap (evalRingHom (1 : K))) :=
  ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext <| by
    rw [comap_asIdeal, ← RingHom.ker_eq_comap_bot, ker_evalRingHom_one]⟩

/-- The range of `PrimeSpectrum.comap` of evaluation at `1` is dense in `Spec K[X]`. -/
theorem dense_range_comap_evalRingHom_one :
    Dense (Set.range (comap (evalRingHom (1 : K)))) := by
  refine Dense.mono (Set.singleton_subset_iff.mpr bot_mem_range_comap_evalRingHom_one) ?_
  rw [dense_iff_closure_eq, PrimeSpectrum.closure_singleton, zeroLocus_bot]

/-- The generic point of `Spec K[X]`, which comes from evaluation at `1`, specializes to the
prime `(X)`, the preimage of `⊥` under evaluation at `0`, which does not. -/
private theorem exists_specializes_notMem_range_comap_evalRingHom_one :
    ∃ p ∈ Set.range (comap (evalRingHom (1 : K))),
      ∃ q ∉ Set.range (comap (evalRingHom (1 : K))), p ⤳ q := by
  refine ⟨_, bot_mem_range_comap_evalRingHom_one,
    comap (evalRingHom (0 : K)) ⟨⊥, Ideal.isPrime_bot⟩,
    notMem_range_comap_evalRingHom_one_of_X_mem ?_,
    (le_iff_specializes _ _).mp ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp bot_le)⟩
  rw [comap_asIdeal, Ideal.mem_comap, coe_evalRingHom, eval_X]
  exact Submodule.zero_mem _

/-- The range of `PrimeSpectrum.comap` of evaluation at `1` is not stable under specialization:
its generic point specializes to the prime `(X)`. -/
theorem not_stableUnderSpecialization_range_comap_evalRingHom_one :
    ¬ StableUnderSpecialization (Set.range (comap (evalRingHom (1 : K)))) := fun h ↦
  have ⟨_, hp, _, hq, hpq⟩ := exists_specializes_notMem_range_comap_evalRingHom_one (K := K)
  hq (h hpq hp)

/-- The range of `PrimeSpectrum.comap` of the surjection given by evaluation at `1` is not
closed, unlike for surjections of rings (`PrimeSpectrum.isClosedEmbedding_comap_of_surjective`).
-/
theorem not_isClosed_range_comap_evalRingHom_one :
    ¬ IsClosed (Set.range (comap (evalRingHom (1 : K)))) := fun h ↦
  not_stableUnderSpecialization_range_comap_evalRingHom_one h.stableUnderSpecialization

/-- The range of `PrimeSpectrum.comap` of evaluation at `1` is not the zero locus of the zero
class of its kernel congruence, which is all of `Spec K[X]`. -/
theorem range_comap_evalRingHom_one_ne_zeroLocus :
    Set.range (comap (evalRingHom (1 : K))) ≠
      zeroLocus (RingCon.ker (evalRingHom (1 : K))).zeroIdeal := by
  rw [RingCon.zeroIdeal_ker, ker_evalRingHom_one, Submodule.bot_coe, zeroLocus_singleton_zero]
  obtain ⟨_, _, q, hq, _⟩ := exists_specializes_notMem_range_comap_evalRingHom_one (K := K)
  exact fun h ↦ hq (h ▸ Set.mem_univ q)

end NoZeroDivisors

/-- For a semifield `K` in which a sum vanishes only when every summand does, such as `ℚ≥0`,
`ℝ≥0` or the Boolean semifield, the only prime of `K[X]` coming from evaluation at `1` is the
generic point `⊥`. -/
theorem range_comap_evalRingHom_one [Semifield K] [Subsingleton (AddUnits K)] :
    Set.range (comap (evalRingHom (1 : K))) = {⟨⊥, Ideal.isPrime_bot⟩} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨bot_mem_range_comap_evalRingHom_one, ?_⟩
  rintro _ ⟨q, rfl⟩
  refine PrimeSpectrum.ext ?_
  rw [comap_asIdeal, Ideal.eq_bot_of_prime q.asIdeal, ← RingHom.ker_eq_comap_bot,
    ker_evalRingHom_one]

end Polynomial
