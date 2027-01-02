/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.IntegralClosure
public import TauCeti.RingTheory.UniversallyJapanese
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.Ideal.IntegralClosure.MinimalPrimes
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.ReesAlgebra.IntegralClosure

/-!
# Linear bounds on the integral closures of the powers of an ideal

For an ideal `I` of a ring `R`, the integral closures of the powers of `I` are *linearly bounded*
by its powers if there is `k` with `(I ^ (n + k))‾ ≤ I ^ n` for every `n`. Rees showed that a
Noetherian local ring has reduced completion exactly when this holds for every ideal, and exactly
when it holds for one ideal whose radical is the maximal ideal. This file proves that a bound for
one such ideal makes the completion reduced, and that for reduced Noetherian rings a bound can be
tested modulo the minimal primes.

The first statement needs very little: for an arbitrary ideal `K` of a commutative ring, the
`K`-adic completion is reduced as soon as every `K ^ n` contains the integral closure of some
`K ^ m`. Indeed, if `x` is nilpotent in the completion and `r : R` approximates `x` well, then a
power `r ^ e` lies in `K ^ (m * e)`, so `r` is integral over `K ^ m` and hence lies in `K ^ n`.

Every ideal of a reduced Noetherian universally Japanese ring, such as a reduced algebra of finite
type over a field, has linearly bounded integral closures of powers, by the finiteness of the
integral closure of its Rees algebra. So all adic completions of such a ring are reduced.

## Main results

* `Ideal.isReduced_adicCompletion_of_forall_exists_integralClosure_pow_le`: reducedness of an adic
  completion from the integral closures of powers.
* `Ideal.isReduced_adicCompletion_maximalIdeal_of_forall_integralClosure_pow_add_le`: a Noetherian
  local ring has reduced completion if some ideal whose radical is the maximal ideal has linearly
  bounded integral closures of powers.
* `Ideal.exists_forall_integralClosure_bot_pow_add_le_iff`: the zero ideal has linearly bounded
  integral closures of powers if and only if the ring is reduced.
* `Ideal.exists_forall_integralClosure_pow_add_le_of_forall_minimalPrimes`: in a reduced Noetherian
  ring, `I` has linearly bounded integral closures of powers if its images modulo all minimal primes
  do.
* `Ideal.exists_forall_integralClosure_pow_add_le` and
  `Ideal.isReduced_adicCompletion_of_isUniversallyJapanese`: the bound for every ideal, and the
  reducedness of every adic completion, of a reduced Noetherian universally Japanese ring.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Lemma 9.1.1, Theorem 9.1.2 and
  Corollary 9.2.1. The theorem is due to D. Rees.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- There is a linear bound on the integral closures of the powers of the zero ideal if and only if
the ring is reduced. -/
theorem exists_forall_integralClosure_bot_pow_add_le_iff :
    (∃ k, ∀ n, ((⊥ : Ideal R) ^ (n + k)).integralClosure ≤ ⊥ ^ n) ↔ IsReduced R := by
  rw [← nilradical_eq_bot_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨1, fun n ↦ ?_⟩⟩
  · simpa [Ideal.bot_pow, ← le_bot_iff] using hk 1
  · simp [h]

/-- **Linear bounds are tested modulo the minimal primes.** Let `I` be an ideal of a reduced
Noetherian ring. If for every minimal prime `P` the image `I'` of `I` in `R ⧸ P` has a `k` with
`(I' ^ (n + k))‾ ≤ I' ^ n` for all `n`, then `I` has a `k` with `(I ^ (n + k))‾ ≤ I ^ n` for all `n`
(a step of Huneke–Swanson, Theorem 9.1.2). -/
theorem exists_forall_integralClosure_pow_add_le_of_forall_minimalPrimes [IsNoetherianRing R]
    [IsReduced R] {I : Ideal R}
    (h : ∀ P ∈ minimalPrimes R, ∃ k, ∀ n,
      ((I.map (Quotient.mk P)) ^ (n + k)).integralClosure ≤ (I.map (Quotient.mk P)) ^ n) :
    ∃ k, ∀ n, (I ^ (n + k)).integralClosure ≤ I ^ n := by
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  obtain ⟨c, hc, hcJ⟩ := exists_mem_nonZeroDivisors_forall_mul_mem_of_forall_mem_sup hfin
  choose! k hk using h
  obtain ⟨K, hK⟩ := (hfin.toFinset.image k).exists_le
  obtain ⟨l, hl⟩ := I.exists_inf_pow_add_le_pow_smul (span {c})
  refine ⟨l + K, fun n x hx ↦ ?_⟩
  -- `x` lies in `I ^ (n + l)` modulo every minimal prime
  have hcx : c * x ∈ I ^ (n + l) := hcJ _ _ fun P hP ↦ by
    have hle : n + l + k P ≤ n + (l + K) := by
      have := hK (k P) (Finset.mem_image_of_mem k (hfin.mem_toFinset.mpr hP))
      omega
    have := hk P hP (n + l) (integralClosure_mono (pow_le_pow_right hle)
      (by simpa only [Ideal.map_pow] using mem_integralClosure_iff_forall_minimalPrimes.mp hx P hP))
    rwa [← Ideal.map_pow, mem_quotient_iff_mem_sup] at this
  -- Artin–Rees puts `c * x` into `c * I ^ n`, and `c` cancels
  have := hl n ⟨mem_span_singleton'.mpr ⟨x, mul_comm _ _⟩, hcx⟩
  rw [smul_eq_mul, mul_comm, mem_span_singleton_mul] at this
  obtain ⟨y, hy, hyx⟩ := this
  rwa [← (mul_cancel_left_mem_nonZeroDivisors hc).mp hyx]

/-- **Integral closures of powers and nilpotents in completions.** Let `J` contain a power of `K`.
If every power of `K` contains the integral closure of some power of `J`, then the `K`-adic
completion of `R` is reduced. No finiteness is assumed, and the bound need not be linear. -/
theorem isReduced_adicCompletion_of_forall_exists_integralClosure_pow_le {J K : Ideal R}
    (hKJ : ∃ N, K ^ N ≤ J) (h : ∀ n, ∃ m, (J ^ m).integralClosure ≤ K ^ n) :
    IsReduced (AdicCompletion K R) := by
  obtain ⟨N, hN⟩ := hKJ
  refine ⟨fun x ⟨e, hx⟩ ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
  obtain ⟨m, hm⟩ := h n
  -- a representative `r` of `x` modulo a high power of `K` has `r ^ (e + 1) ∈ (J ^ m) ^ (e + 1)`
  set M := max n (N * (m * (e + 1)))
  obtain ⟨r, hr⟩ := Quotient.mk_surjective (AdicCompletion.evalₐ K M x)
  have hre : r ^ (e + 1) ∈ (J ^ m) ^ (e + 1) := by
    have h0 : r ^ (e + 1) ∈ K ^ M := by
      rw [← Quotient.eq_zero_iff_mem, map_pow, hr, ← map_pow, pow_succ, hx, zero_mul, map_zero]
    rw [← pow_mul]
    exact (pow_right_mono hN _) (pow_mul K _ _ ▸ pow_le_pow_right (le_max_right _ _) h0)
  have hrn : r ∈ K ^ n := hm (mem_integralClosure_of_pow_mem_pow e.succ_ne_zero hre)
  rw [AdicCompletion.evalₐ_eq_mk_of_le (le_max_left _ _) hr.symm, map_zero]
  exact Quotient.eq_zero_iff_mem.mpr hrn

/-- **Rees.** A Noetherian local ring has reduced completion if there are an ideal `J` whose radical
is the maximal ideal and a `k` with `(J ^ (n + k))‾ ≤ J ^ n` for all `n` (Huneke–Swanson,
Theorem 9.1.2, (3) ⇒ (1)). -/
theorem isReduced_adicCompletion_maximalIdeal_of_forall_integralClosure_pow_add_le
    [IsNoetherianRing R] [IsLocalRing R] {J : Ideal R}
    (hJ : J.radical = IsLocalRing.maximalIdeal R)
    (h : ∃ k, ∀ n, (J ^ (n + k)).integralClosure ≤ J ^ n) :
    IsReduced (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  obtain ⟨k, hk⟩ := h
  exact isReduced_adicCompletion_of_forall_exists_integralClosure_pow_le
    (exists_pow_le_of_le_radical_of_fg hJ.ge (IsNoetherian.noetherian _))
    fun n ↦ ⟨n + k, (hk n).trans (pow_right_mono (le_radical.trans hJ.le) n)⟩

section UniversallyJapanese

variable [IsNoetherianRing R] [IsReduced R] [TauCeti.Ring.IsUniversallyJapanese R]

/-- For every ideal `I` of a reduced Noetherian universally Japanese ring, for instance of a reduced
algebra of finite type over a field, there is `k` with `(I ^ (n + k))‾ ≤ I ^ n` for all `n`. -/
theorem exists_forall_integralClosure_pow_add_le (I : Ideal R) :
    ∃ k, ∀ n, (I ^ (n + k)).integralClosure ≤ I ^ n :=
  have := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType R (reesAlgebra I)
  ((tfae_finite_integralClosure_reesAlgebra I).out 1 2).mp (finite_integralClosure_reesAlgebra I)

/-- Every adic completion of a reduced Noetherian universally Japanese ring, for instance of a
reduced algebra of finite type over a field, is reduced. -/
theorem isReduced_adicCompletion_of_isUniversallyJapanese (K : Ideal R) :
    IsReduced (AdicCompletion K R) :=
  isReduced_adicCompletion_of_forall_exists_integralClosure_pow_le ⟨1, (pow_one K).le⟩ fun n ↦
    have ⟨k, hk⟩ := exists_forall_integralClosure_pow_add_le K
    ⟨n + k, hk n⟩

end UniversallyJapanese

end Ideal

end
