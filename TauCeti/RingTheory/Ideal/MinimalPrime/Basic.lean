/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Minimal primes, radicals and domains

The zero ideal is the unique minimal prime of an integral domain. Since the minimal primes over an
ideal `I` intersect in `I.radical` (`Ideal.sInf_minimalPrimes`), an element lies outside
`I.radical` if and only if it avoids some minimal prime over `I`. In particular, a reduced ring
embeds into the product of its quotients by its minimal primes. No finiteness of the set of
minimal primes is needed. Likewise an ideal lies in the nilradical exactly when it lies in every
minimal prime, and in a reduced ring such an ideal is zero.

A reduced `P`-algebra `B` is torsion-free as soon as no nonzerodivisor of `P` vanishes in `B ⧸ p`
for any minimal prime `p` of `B`: each quotient `B ⧸ p` is then a torsion-free domain, and `B`
embeds into their product.

In a domain, the minimal primes over the ideal of a product `p * q` of two primes are exactly `(p)`
and `(q)`: this is the ideal of a hypersurface with two components (one, if `p` and `q` are
associated).

## Main results

* `IsDomain.uniqueMinimalPrimes`: an integral domain has a unique minimal prime.
* `Ideal.injective_pi_quotient_mk_minimalPrimes`: a reduced ring embeds into the product of its
  quotients by its minimal primes.
* `Ideal.notMem_radical_iff_exists_mem_minimalPrimes_notMem`: an element lies outside `I.radical`
  if and only if some minimal prime over `I` does not contain it.
* `Ideal.le_nilradical_iff_forall_mem_minimalPrimes_le`: an ideal lies in the nilradical if and only
  if it lies in every minimal prime.
* `Ideal.eq_bot_of_forall_mem_minimalPrimes_le`: in a reduced ring, an ideal contained in every
  minimal prime is zero.
* `Ideal.comap_mem_minimalPrimes_of_ringEquiv`, `minimalPrimes.equivOfRingEquiv`: a ring
  isomorphism `A ≃+* B` identifies the minimal primes of `A` with those of `B`.
* `Ideal.map_quotientMk_mem_minimalPrimes`: a minimal prime over `I` maps to a minimal prime of the
  quotient by `I`.
* `Ideal.exists_mem_minimalPrimes_liesOver`: an ideal lying over a prime `p` has a minimal prime
  lying over `p`.
* `Ideal.minimalPrimes_span_singleton_mul`: in a domain, the minimal primes over the ideal of a
  product `p * q` of two primes are `(p)` and `(q)`.
* `TauCeti.isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero`: a reduced algebra in whose
  components no nonzerodivisor of `P` vanishes is torsion-free over `P`.
* `TauCeti.isTorsionFree_quotient_span_singleton_mul`: the quotient of a domain by a product of two
  primes, neither dividing the image of a nonzerodivisor of `P`, is torsion-free over `P`.
-/

public section

/-- The zero ideal is the unique minimal prime of an integral domain. -/
instance IsDomain.uniqueMinimalPrimes (R : Type*) [CommSemiring R] [IsDomain R] :
    Unique (minimalPrimes R) where
  default := ⟨⊥, by simp [IsDomain.minimalPrimes_eq_singleton_bot]⟩
  uniq p := Subtype.ext <| by simpa [IsDomain.minimalPrimes_eq_singleton_bot] using p.property

namespace Ideal

/-- A reduced ring embeds into the product of its quotients by its minimal primes: the
intersection of the minimal primes is the nilradical, which is `0`. -/
theorem injective_pi_quotient_mk_minimalPrimes (A : Type*) [CommRing A] [IsReduced A] :
    Function.Injective (RingHom.pi fun p : minimalPrimes A ↦ Ideal.Quotient.mk p.val) := by
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_Pi_Quotient_mk, iInf_subtype, ← sInf_eq_iInf,
    minimalPrimes, Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced]

/-- An element lies outside the radical of an ideal `I` if and only if some minimal prime over `I`
does not contain it. -/
theorem notMem_radical_iff_exists_mem_minimalPrimes_notMem {A : Type*} [CommSemiring A]
    (I : Ideal A) {a : A} : a ∉ I.radical ↔ ∃ p ∈ I.minimalPrimes, a ∉ p := by
  simp only [← I.sInf_minimalPrimes, Ideal.mem_sInf, not_forall, exists_prop]

/-- An ideal lies in the nilradical if and only if it lies in every minimal prime, since the
minimal primes intersect in the nilradical. -/
theorem le_nilradical_iff_forall_mem_minimalPrimes_le {A : Type*} [CommSemiring A] {J : Ideal A} :
    J ≤ nilradical A ↔ ∀ p ∈ minimalPrimes A, J ≤ p := by
  rw [nilradical, Ideal.zero_eq_bot, ← Ideal.sInf_minimalPrimes, le_sInf_iff, minimalPrimes]

/-- In a reduced ring, an ideal contained in every minimal prime is zero. -/
theorem eq_bot_of_forall_mem_minimalPrimes_le {A : Type*} [CommSemiring A] [IsReduced A]
    {J : Ideal A} (h : ∀ p ∈ minimalPrimes A, J ≤ p) : J = ⊥ :=
  le_bot_iff.1 <| (le_nilradical_iff_forall_mem_minimalPrimes_le.2 h).trans
    (nilradical_eq_zero A).le

/-- The pullback of a minimal prime along a ring isomorphism is a minimal prime. -/
theorem comap_mem_minimalPrimes_of_ringEquiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A ≃+* B) {p : Ideal B} (hp : p ∈ minimalPrimes B) : p.comap f ∈ minimalPrimes A := by
  have := hp.1.1
  refine ⟨⟨inferInstance, bot_le⟩, fun q ⟨_, _⟩ hq x hx => ?_⟩
  -- `q` pushes forward to a prime below `p`, which by minimality is `p` itself
  have hle : q.comap f.symm ≤ p := fun y hy => by
    simpa only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply] using
      hq (Ideal.mem_comap.mp hy)
  simpa only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.symm_apply_apply] using
    hp.2 ⟨Ideal.comap_isPrime q _, bot_le⟩ hle (Ideal.mem_comap.mp hx)

/-- The image in `S ⧸ I` of a minimal prime over `I` is a minimal prime of `S ⧸ I`. -/
theorem map_quotientMk_mem_minimalPrimes {S : Type*} [CommRing S] {I P : Ideal S}
    (hP : P ∈ I.minimalPrimes) : P.map (Quotient.mk I) ∈ minimalPrimes (S ⧸ I) := by
  have h : P.map (Quotient.mk I) ∈ (I.map (Quotient.mk I)).minimalPrimes := by
    rw [minimalPrimes_map_of_surjective Quotient.mk_surjective, mk_ker, sup_idem]
    exact Set.mem_image_of_mem _ hP
  rwa [map_quotient_self] at h

/-- An ideal `P` lying over a prime `p` has a minimal prime lying over `p`. -/
theorem exists_mem_minimalPrimes_liesOver {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.LiesOver p] :
    ∃ Q ∈ P.minimalPrimes, Q.LiesOver p := by
  -- `p` is the only minimal prime over `P ∩ R = p`, so it is the contraction of one over `P`.
  have hp : p ∈ (P.under R).minimalPrimes := by
    rw [← over_def P p, minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton p
  obtain ⟨Q, hQ, hQp⟩ := exists_minimalPrimes_comap_eq (algebraMap R S) p hp
  exact ⟨Q, hQ, ⟨hQp.symm⟩⟩

/-- In a domain, the minimal primes over the ideal of a product `p * q` of two prime elements are
exactly the ideals of `p` and of `q`. If `p` and `q` are associated, these two ideals coincide. -/
theorem minimalPrimes_span_singleton_mul {A : Type*} [CommSemiring A] [IsDomain A] {p q : A}
    (hp : Prime p) (hq : Prime q) :
    (span {p * q}).minimalPrimes = {span {p}, span {q}} := by
  have hprime {r : A} (hr : Prime r) : (span {r}).IsPrime :=
    (span_singleton_prime hr.ne_zero).2 hr
  -- A prime ideal containing `p * q` contains `p` or `q`.
  have hle {P : Ideal A} (hP : P.IsPrime) (h : span {p * q} ≤ P) :
      span {p} ≤ P ∨ span {q} ≤ P := by
    simpa only [span_singleton_le_iff_mem] using hP.mem_or_mem (span_singleton_le_iff_mem _ |>.1 h)
  -- Each of `(p)` and `(q)` is a minimal prime over `(p * q)`.
  have hmin {r s : A} (hr : Prime r) (hs : Prime s)
      (hrspq : r * s = p * q) : span {r} ∈ (span {p * q}).minimalPrimes := by
    refine ⟨⟨hprime hr, span_singleton_le_span_singleton.2 (hrspq ▸ dvd_mul_right r s)⟩,
      fun P ⟨hP, hPpq⟩ hPr ↦ ?_⟩
    have hrsP : r * s ∈ P := by
      rw [hrspq]
      exact span_singleton_le_iff_mem _ |>.1 hPpq
    rcases hP.mem_or_mem hrsP with h | h
    · exact span_singleton_le_iff_mem _ |>.2 h
    · -- `P ≤ (r)` forces `r ∣ s`, so `r` and `s` are associated and `r ∈ P` as well.
      exact span_singleton_le_iff_mem _ |>.2 <|
        P.mem_of_dvd (hr.associated_of_dvd hs (mem_span_singleton.1 (hPr h))).dvd' h
  ext P
  constructor
  · intro hP
    rcases hle hP.1.1 hP.1.2 with h | h
    · exact .inl (le_antisymm (hP.2 ⟨hprime hp, span_singleton_le_span_singleton.2
        (dvd_mul_right p q)⟩ h) h)
    · exact .inr (le_antisymm (hP.2 ⟨hprime hq, span_singleton_le_span_singleton.2
        (dvd_mul_left q p)⟩ h) h)
  · rintro (rfl | rfl)
    · exact hmin hp hq rfl
    · exact hmin hq hp (mul_comm q p)

end Ideal

namespace minimalPrimes

variable {A B : Type*} [CommSemiring A] [CommSemiring B]

/-- A ring isomorphism `f : A ≃+* B` identifies the minimal primes of `A` with those of `B`, by
pulling back along `f.symm`. -/
@[expose] def equivOfRingEquiv (f : A ≃+* B) : minimalPrimes A ≃ minimalPrimes B where
  toFun p := ⟨p.val.comap f.symm, Ideal.comap_mem_minimalPrimes_of_ringEquiv f.symm p.property⟩
  invFun p := ⟨p.val.comap f, Ideal.comap_mem_minimalPrimes_of_ringEquiv f p.property⟩
  left_inv p := Subtype.ext <| Ideal.ext fun x => by
    simp only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  right_inv p := Subtype.ext <| Ideal.ext fun x => by
    simp only [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]

@[simp]
theorem coe_equivOfRingEquiv (f : A ≃+* B) (p : minimalPrimes A) :
    (equivOfRingEquiv f p).val = p.val.comap f.symm :=
  (rfl)

@[simp]
theorem coe_equivOfRingEquiv_symm (f : A ≃+* B) (p : minimalPrimes B) :
    ((equivOfRingEquiv f).symm p).val = p.val.comap f :=
  (rfl)

end minimalPrimes

namespace TauCeti

/-- A reduced `P`-algebra `B` is torsion-free as soon as no nonzerodivisor of `P` vanishes in
`B ⧸ p` for any minimal prime `p` of `B`: each such quotient is then a torsion-free domain, and `B`
embeds into their product. -/
theorem isTorsionFree_of_algebraMap_quotient_minimalPrimes_ne_zero {P B : Type*} [CommRing P]
    [CommRing B] [Algebra P B] [IsReduced B]
    (h : ∀ p ∈ minimalPrimes B, ∀ a ∈ nonZeroDivisors P, algebraMap P (B ⧸ p) a ≠ 0) :
    Module.IsTorsionFree P B := by
  have (p : minimalPrimes B) : Module.IsTorsionFree P (B ⧸ p.val) := by
    have := p.property.1.1
    refine ⟨fun a ha ↦ ?_⟩
    rw [← isSMulRegular_algebraMap_iff (B ⧸ p.val)]
    exact .of_ne_zero (h p.val p.property a (isRegular_iff_mem_nonZeroDivisors.mp ha))
  exact (Ideal.injective_pi_quotient_mk_minimalPrimes B).moduleIsTorsionFree _
    fun a b ↦ map_smul (AlgHom.pi fun p : minimalPrimes B ↦ Ideal.Quotient.mkₐ P p.val) a b

/-- Let `p` and `q` be prime elements of a domain `B` that is a `P`-algebra. If neither divides the
image of a nonzerodivisor of `P`, then `B ⧸ (p * q)` is torsion-free over `P`. -/
theorem isTorsionFree_quotient_span_singleton_mul {P B : Type*} [CommRing P] [CommRing B]
    [IsDomain B] [Algebra P B] {p q : B} (hp : Prime p) (hq : Prime q)
    (hpP : ∀ a ∈ nonZeroDivisors P, ¬p ∣ algebraMap P B a)
    (hqP : ∀ a ∈ nonZeroDivisors P, ¬q ∣ algebraMap P B a) :
    Module.IsTorsionFree P (B ⧸ Ideal.span {p * q}) := by
  refine ⟨fun a ha ↦ ?_⟩
  have ha' := isRegular_iff_mem_nonZeroDivisors.mp ha
  -- Multiplication by the image of `a` is injective modulo `p * q`.
  have key (y : B) (hy : p * q ∣ algebraMap P B a * y) : p * q ∣ y := by
    obtain ⟨z, rfl⟩ := (hp.dvd_or_dvd ((dvd_mul_right p q).trans hy)).resolve_left (hpP a ha')
    rw [mul_left_comm] at hy
    exact mul_dvd_mul_left p <| (hq.dvd_or_dvd
      ((mul_dvd_mul_iff_left hp.ne_zero).1 hy)).resolve_left (hqP a ha')
  intro x y hxy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine key _ ?_
  simpa [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq,
    Ideal.mem_span_singleton, mul_sub] using hxy

end TauCeti
