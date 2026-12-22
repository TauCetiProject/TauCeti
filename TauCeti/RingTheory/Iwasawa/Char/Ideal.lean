/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.Iwasawa.Char.Divisor

import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.NumberTheory.Padics.PowerSeries.Ideal
import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# The characteristic ideal of a torsion module

Let `M` be a finitely generated torsion module over a noetherian ring `A`. Its *characteristic
ideal* is the finite product

  `char_A(M) = ∏_𝔭 𝔭 ^ length_{A_𝔭}(M_𝔭)`

over the primes `𝔭` of height one, with the exponents read off the characteristic divisor
`div_A(M)`. Over a noetherian unique factorization domain, such as the Iwasawa algebra
`Λ = O⟦T⟧`, every height-one prime is principal, so `char_A(M)` is a principal ideal, and the
characteristic ideal of a cyclic module `A ⧸ (f)` is `(f)`. It is the invariant of torsion
Iwasawa modules that the main conjectures compare with `p`-adic `L`-functions.

Because it is read off `div_A(M)`, the characteristic ideal sees only the localizations of `M` at
height-one primes: it is multiplicative in short exact sequences, invariant under
pseudo-isomorphism, and equal to `A` exactly for pseudo-null modules. It is in general different
from the initial Fitting ideal: for `Λ = ℤ_p⟦T⟧` the finite module `Λ ⧸ (p, T)` has characteristic
ideal `Λ` and Fitting ideal `(p, T)`.

## Main definitions

* `TauCeti.Iwasawa.charIdeal A M`: the characteristic ideal of `M`, the product of the
  height-one primes raised to their multiplicities in `div_A(M)`.

## Main results

* `TauCeti.Iwasawa.charIdeal_eq_mul_of_exact`: `char_A` is multiplicative in short exact
  sequences.
* `TauCeti.Iwasawa.IsPseudoIsomorphism.charIdeal_eq`: `char_A` is invariant under
  pseudo-isomorphism, and in particular under linear equivalence (`LinearEquiv.charIdeal_eq`).
* `TauCeti.Iwasawa.charIdeal_eq_top_iff`: `char_A(M) = A` iff `M` is pseudo-null.
* `TauCeti.Iwasawa.charIdeal_le_iff_mem_support`: `char_A(M) ≤ 𝔭` for a prime `𝔭` of height one
  iff `𝔭` is in the support of `M`.
* `TauCeti.Iwasawa.charIdeal_quotient_of_height_eq_one`: `char_A(A ⧸ 𝔭) = 𝔭` for a prime `𝔭` of
  height one.
* `TauCeti.Iwasawa.charIdeal_isPrincipal`: over a unique factorization domain the characteristic
  ideal is principal.
* `TauCeti.Iwasawa.exists_prime_charIdeal_eq_span_prod`: over a unique factorization domain,
  `char_A(M) = (∏_𝔭 q_𝔭 ^ n_𝔭)` for prime generators `q_𝔭` of the primes in the support of
  `div_A(M)`.
* `TauCeti.Iwasawa.charIdeal_quotient_span_singleton`: over a noetherian unique factorization
  domain, `char_A(A ⧸ (f)) = (f)` for `f ≠ 0`.
* `LinearEquiv.charIdeal_eq_comap`: along a ring isomorphism `σ : A → B`, a `σ`-semilinear
  equivalence `N ≃ M` gives `char_A(N) = σ⁻¹(char_B(M))`.

The first examples at the end of the file are over `Λ = ℤ_p⟦T⟧`, which is factorial: the
characteristic ideal of `Λ ⧸ (T² - p)` is `(T² - p)`, and the finite module `Λ ⧸ (p, T)` has
characteristic ideal `Λ` but initial Fitting ideal `(p, T)`. The last one fixes the direction of
the transport along a ring automorphism: over `ℚ[X]`, with `σ : X ↦ X + 1`, the module
`ℚ[X] ⧸ (X)` is carried onto `ℚ[X] ⧸ (X + 1)`, and `(X) = σ⁻¹ (X + 1)`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Definition 13.3
  and Lemma 13.6.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (5.1.8) and (5.3.9).
-/

public section

namespace TauCeti.Iwasawa

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The *characteristic ideal* `char_A(M) = ∏_𝔭 𝔭 ^ length_{A_𝔭}(M_𝔭)` of a module `M` over a
commutative ring `A`, the product running over the primes `𝔭` of height one, with exponents the
multiplicities of the characteristic divisor `div_A(M)`. It is meant for finitely generated
torsion modules over a noetherian ring, where the product is finite, and it is principal over a
unique factorization domain (`charIdeal_isPrincipal`). -/
noncomputable def charIdeal : Ideal A :=
  (charDivisor A M).prod fun 𝔭 n ↦ 𝔭.asIdeal ^ n

variable {A M}

/-- The characteristic ideal is the product of the primes in the support of the characteristic
divisor, raised to their multiplicities. -/
theorem charIdeal_def : charIdeal A M = (charDivisor A M).prod fun 𝔭 n ↦ 𝔭.asIdeal ^ n := (rfl)

/-- The characteristic ideal `∏_𝔭 𝔭 ^ n_𝔭` lies in each of its factors `𝔭 ^ n_𝔭`. -/
theorem charIdeal_le_pow_charDivisor (𝔭 : PrimeSpectrum A) :
    charIdeal A M ≤ 𝔭.asIdeal ^ charDivisor A M 𝔭 := by
  classical
  by_cases h : 𝔭 ∈ (charDivisor A M).support
  · rw [charIdeal_def, Finsupp.prod, ← Finset.prod_erase_mul _ _ h]
    exact Ideal.mul_le_right
  · simp [Finsupp.notMem_support_iff.mp h]

/-- The characteristic ideal is the unit ideal exactly when the characteristic divisor vanishes:
each prime in the support of the divisor contributes a proper factor. -/
theorem charIdeal_eq_top_iff_charDivisor_eq_zero : charIdeal A M = ⊤ ↔ charDivisor A M = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [charIdeal_def, h]⟩
  by_contra hne
  obtain ⟨𝔭, h𝔭⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hle : charIdeal A M ≤ 𝔭.asIdeal := by
    rw [charIdeal_def, Finsupp.prod, ← Finset.prod_erase_mul _ _ h𝔭]
    exact Ideal.mul_le_right.trans (Ideal.pow_le_self (Finsupp.mem_support_iff.mp h𝔭))
  exact 𝔭.isPrime.ne_top (top_le_iff.mp (h ▸ hle))

/-- The characteristic ideal of a pseudo-null module is the unit ideal. -/
@[simp]
theorem IsPseudoNull.charIdeal_eq_top (h : IsPseudoNull A M) : charIdeal A M = ⊤ :=
  charIdeal_eq_top_iff_charDivisor_eq_zero.mpr h.charDivisor_eq_zero

/-- The characteristic ideal of the zero module is the unit ideal. -/
@[simp]
theorem charIdeal_of_subsingleton [Subsingleton M] : charIdeal A M = ⊤ :=
  IsPseudoNull.of_subsingleton.charIdeal_eq_top

/-- A finitely generated torsion module over a noetherian ring has characteristic ideal `A` iff it
is pseudo-null. -/
theorem charIdeal_eq_top_iff [IsNoetherianRing A] [Module.Finite A M] (hM : Module.IsTorsion A M) :
    charIdeal A M = ⊤ ↔ IsPseudoNull A M := by
  rw [charIdeal_eq_top_iff_charDivisor_eq_zero, charDivisor_eq_zero_iff hM]

/-- The characteristic ideal of a finitely generated torsion module `M` over a noetherian ring lies
in a prime `𝔭` of height one exactly when `𝔭` is in the support of `M`. -/
theorem charIdeal_le_iff_mem_support [IsNoetherianRing A] [Module.Finite A M]
    (hM : Module.IsTorsion A M) {𝔭 : PrimeSpectrum A} (h : 𝔭.asIdeal.height = 1) :
    charIdeal A M ≤ 𝔭.asIdeal ↔ 𝔭 ∈ Module.support A M := by
  classical
  refine ⟨fun hle ↦ ?_, fun hmem ↦ ?_⟩
  · -- Some factor `𝔮 ^ n` of the product lies in `𝔭`, so `𝔮 ≤ 𝔭` for a prime `𝔮` of the support.
    rw [charIdeal_def, Finsupp.prod, 𝔭.isPrime.prod_le] at hle
    obtain ⟨𝔮, h𝔮, hle⟩ := hle
    exact Module.mem_support_mono (Ideal.IsPrime.le_of_pow_le hle)
      ((mem_support_charDivisor hM).mp h𝔮).1
  · exact (charIdeal_le_pow_charDivisor 𝔭).trans (Ideal.pow_le_self
      (Finsupp.mem_support_iff.mp ((mem_support_charDivisor hM).mpr ⟨hmem, h⟩)))

variable {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- The characteristic ideal is invariant under pseudo-isomorphism. -/
theorem IsPseudoIsomorphism.charIdeal_eq {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) :
    charIdeal A M = charIdeal A N := by
  rw [charIdeal_def, charIdeal_def, hf.charDivisor_eq]

/-- **Multiplicativity of the characteristic ideal.** In a short exact sequence
`0 → M → N → P → 0` of finitely generated torsion modules over a noetherian ring,
`char_A(N) = char_A(M) * char_A(P)`. -/
theorem charIdeal_eq_mul_of_exact [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    charIdeal A N = charIdeal A M * charIdeal A P := by
  rw [charIdeal_def, charIdeal_def, charIdeal_def, charDivisor_eq_add_of_exact hN hfg hf hg,
    Finsupp.prod_add_index' (by simp) fun _ _ _ ↦ pow_add _ _ _]

end TauCeti.Iwasawa

/-- The characteristic ideal is invariant under linear equivalence. -/
theorem LinearEquiv.charIdeal_eq {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    TauCeti.Iwasawa.charIdeal A M = TauCeti.Iwasawa.charIdeal A N :=
  (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective e.bijective).charIdeal_eq

/-- **Transport of the characteristic ideal along a ring isomorphism.** Let `σ : A → B` be a ring
isomorphism and `e : N ≃ M` a `σ`-semilinear equivalence from an `A`-module to a `B`-module. Then
`char_A(N) = σ⁻¹(char_B(M))`. For `σ` the identity this is `LinearEquiv.charIdeal_eq`; for an
automorphism `σ` of `A` it compares a module with its twist by `σ`, such as an Iwasawa module read
through two different topological generators. -/
theorem LinearEquiv.charIdeal_eq_comap {A B N M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module B M] {σ : A →+* B} {σ' : B →+* A}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : N ≃ₛₗ[σ] M) :
    TauCeti.Iwasawa.charIdeal A N = (TauCeti.Iwasawa.charIdeal B M).comap σ := by
  let σe := RingHomInvPair.toRingEquiv σ σ'
  let E := (PrimeSpectrum.comapEquiv σe).symm.toEquiv
  have hE (𝔮 : PrimeSpectrum B) : E 𝔮 = PrimeSpectrum.comap σ 𝔮 := by
    ext x
    simp [E, σe, PrimeSpectrum.comapEquiv_apply]
  have hdiv : TauCeti.Iwasawa.charDivisor A N =
      (TauCeti.Iwasawa.charDivisor B M).equivMapDomain E := by
    ext 𝔭
    obtain ⟨𝔮, rfl⟩ := E.surjective 𝔭
    rw [Finsupp.equivMapDomain_apply, E.symm_apply_apply, hE, e.charDivisor_apply_comap]
  have hcomap (I : Ideal B) : I.comap σ = I.map σ' := Ideal.comap_symm σe.symm
  rw [TauCeti.Iwasawa.charIdeal_def, TauCeti.Iwasawa.charIdeal_def, hdiv,
    Finsupp.prod_equivMapDomain, hcomap, ← Ideal.mapHom_apply, map_finsuppProd]
  simp [hE, hcomap, Ideal.map_pow]

namespace TauCeti.Iwasawa

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- Over a unique factorization domain every prime of height one is principal, so the
characteristic ideal is principal. -/
instance charIdeal_isPrincipal [IsDomain A] [UniqueFactorizationMonoid A] :
    (charIdeal A M).IsPrincipal := by
  rw [charIdeal_def, Finsupp.prod, ← Ideal.mem_isPrincipalSubmonoid_iff]
  refine prod_mem fun 𝔭 h𝔭 ↦ pow_mem ?_ _
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
    (height_eq_one_of_mem_support_charDivisor h𝔭)

/-- For a prime `𝔭` of height one in a commutative ring, the characteristic ideal of `A ⧸ 𝔭` is
`𝔭`. -/
@[simp]
theorem charIdeal_quotient_of_height_eq_one {𝔭 : Ideal A} [𝔭.IsPrime] (h : 𝔭.height = 1) :
    charIdeal A (A ⧸ 𝔭) = 𝔭 := by
  rw [charIdeal_def, charDivisor_quotient_of_height_eq_one h, Finsupp.prod_single_index (by simp),
    pow_one]

/-- **The characteristic ideal of a cyclic torsion module.** Over a noetherian unique
factorization domain, the characteristic ideal of `A ⧸ (f)` is `(f)` for every `f ≠ 0`. -/
@[simp]
theorem charIdeal_quotient_span_singleton [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] {f : A} (hf : f ≠ 0) :
    charIdeal A (A ⧸ Ideal.span {f}) = Ideal.span {f} := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ u hu =>
    rw [Ideal.span_singleton_eq_top.mpr hu]
    exact charIdeal_of_subsingleton
  | h₃ a p ha hp ih =>
    -- The divisor of `A ⧸ (p a)` is that of `A ⧸ (p)` plus that of `A ⧸ (a)`, and `(p)` is a
    -- prime of height one.
    have hp₀ : p ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
    have := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    rw [charIdeal_def, charDivisor_quotient_span_singleton_mul hp₀
        (mem_nonZeroDivisors_of_ne_zero ha),
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ ↦ pow_add _, ← charIdeal_def,
      ← charIdeal_def, ih ha, charIdeal_quotient_of_height_eq_one
        (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hp₀ hp.not_isUnit),
      Ideal.span_singleton_mul_span_singleton]

/-- **Prime generators of the characteristic ideal.** Over a unique factorization domain every
prime `𝔭` in the support of the characteristic divisor has height one, so it is generated by a
prime element `q 𝔭`, and then `char_A(M) = (∏_𝔭 q 𝔭 ^ n_𝔭)`. -/
theorem exists_prime_charIdeal_eq_span_prod [IsDomain A] [UniqueFactorizationMonoid A] :
    ∃ q : PrimeSpectrum A → A,
      (∀ 𝔭 ∈ (charDivisor A M).support, Prime (q 𝔭) ∧ 𝔭.asIdeal = Ideal.span {q 𝔭}) ∧
        charIdeal A M = Ideal.span {(charDivisor A M).prod fun 𝔭 n ↦ q 𝔭 ^ n} := by
  classical
  have hgen (𝔭 : PrimeSpectrum A) (h𝔭 : 𝔭 ∈ (charDivisor A M).support) :
      ∃ q : A, Prime q ∧ 𝔭.asIdeal = Ideal.span {q} := by
    have h := height_eq_one_of_mem_support_charDivisor h𝔭
    obtain ⟨q, hq𝔭, hq⟩ := 𝔭.isPrime.exists_mem_prime_of_ne_bot (Ideal.ne_bot_of_height_eq_one h)
    exact ⟨q, hq, Ideal.eq_span_singleton_of_height_eq_one h hq𝔭 hq⟩
  choose! q hq using hgen
  refine ⟨q, hq, ?_⟩
  rw [charIdeal_def, Finsupp.prod, Finsupp.prod, ← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [← Ideal.span_singleton_pow, ← (hq 𝔭 h𝔭).2]

/-- **Multiplicities from a generator of the characteristic ideal.** Over a unique factorization
domain, let `f` generate the characteristic ideal of `M`, and let `π` be a prime element
generating the prime `𝔭`. Then the multiplicity of `π` in `f` is the multiplicity of `𝔭` in the
characteristic divisor of `M`. -/
theorem emultiplicity_eq_charDivisor_apply [IsDomain A] [UniqueFactorizationMonoid A] {f : A}
    (hf : charIdeal A M = Ideal.span {f}) {π : A} (hπ : Prime π) {𝔭 : PrimeSpectrum A}
    (h𝔭 : 𝔭.asIdeal = Ideal.span {π}) : emultiplicity π f = charDivisor A M 𝔭 := by
  classical
  -- Each prime `𝔮` of the support is generated by a prime element `q 𝔮`.
  obtain ⟨q, hq, hchar⟩ := exists_prime_charIdeal_eq_span_prod (A := A) (M := M)
  have hprod : Associated f ((charDivisor A M).prod fun 𝔮 n ↦ q 𝔮 ^ n) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hf, hchar]
  -- `π` divides the generator `q 𝔮` exactly when `𝔮 = 𝔭`, and then exactly once.
  have hterm (𝔮 : PrimeSpectrum A) (h𝔮 : 𝔮 ∈ (charDivisor A M).support) :
      emultiplicity π (q 𝔮) = if 𝔮 = 𝔭 then 1 else 0 := by
    split_ifs with h
    · subst h
      have hπq : Associated π (q 𝔮) := by
        rw [← Ideal.span_singleton_eq_span_singleton, ← h𝔭, (hq 𝔮 h𝔮).2]
      rw [← emultiplicity_eq_of_associated_right hπq]
      simpa using emultiplicity_pow_self_of_prime hπ 1
    · refine emultiplicity_eq_zero.mpr fun hdvd ↦ h (PrimeSpectrum.ext ?_)
      rw [(hq 𝔮 h𝔮).2, h𝔭, Ideal.span_singleton_eq_span_singleton]
      exact (hπ.irreducible.associated_of_dvd (hq 𝔮 h𝔮).1.irreducible hdvd).symm
  rw [emultiplicity_eq_of_associated_right hprod, Finsupp.prod, Finset.emultiplicity_prod hπ,
    Finset.sum_congr rfl fun 𝔮 h𝔮 ↦ by rw [emultiplicity_pow hπ, hterm 𝔮 h𝔮]]
  simp only [mul_ite, mul_one, mul_zero]
  exact_mod_cast Finsupp.sum_ite_self_eq' (charDivisor A M) 𝔭

open _root_.PowerSeries in
-- Over the factorial ring `Λ = ℤ_p⟦T⟧`, the characteristic ideal of `Λ ⧸ (T² - p)` is `(T² - p)`.
example (p : ℕ) [Fact p.Prime] :
    charIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X ^ 2 - C (p : ℤ_[p])}) =
      Ideal.span {X ^ 2 - C (p : ℤ_[p])} := by
  refine charIdeal_quotient_span_singleton fun h ↦ ?_
  simpa [-map_natCast, coeff_C] using congrArg (coeff 2) h

open _root_.PowerSeries in
-- The finite module `Λ ⧸ (p, T) = 𝔽_p` is pseudo-null, so its characteristic ideal is `Λ`, while
-- its initial Fitting ideal is `(p, T)`: the two invariants differ.
example (p : ℕ) [Fact p.Prime] :
    charIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) = ⊤ ∧
      fittingIdeal ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p]), X}) 0 =
        Ideal.span {C (p : ℤ_[p]), X} :=
  ⟨IsPseudoNull.charIdeal_eq_top ((isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
    PadicInt.one_lt_height_of_C_p_mem_of_X_mem (h𝔮 (Ideal.subset_span (by simp)))
      (h𝔮 (Ideal.subset_span (by simp)))), fittingIdeal_quotient_zero _⟩

open _root_.Polynomial in
-- Over `ℚ[X]`, the automorphism `σ : X ↦ X + 1` carries `ℚ[X] ⧸ (X)` semilinearly onto
-- `ℚ[X] ⧸ (X + 1)`, and the characteristic ideal is transported backwards: `(X) = σ⁻¹ (X + 1)`,
-- whereas `σ⁻¹ (X) = (X - 1)`.
example : (Ideal.span {X + C 1}).comap (taylorEquiv (1 : ℚ) : ℚ[X] →+* ℚ[X]) = Ideal.span {X} := by
  let σ : ℚ[X] ≃+* ℚ[X] := (taylorEquiv (1 : ℚ)).toRingEquiv
  let _ := RingHomInvPair.of_ringEquiv σ
  let _ := RingHomInvPair.symm (σ : ℚ[X] →+* ℚ[X]) σ.symm
  let e := Submodule.Quotient.equiv (Ideal.span {X}) (Ideal.span {X + C 1})
    σ.toSemilinearEquiv (by
      rw [Ideal.span, Submodule.map_span, Set.image_singleton]
      -- `σ.toSemilinearEquiv` is `σ` as a function, and `σ X = X + C 1` is `taylor_X`.
      exact congrArg (fun x ↦ Ideal.span {x}) (taylor_X (1 : ℚ)))
  have h := e.charIdeal_eq_comap
  rw [charIdeal_quotient_span_singleton X_ne_zero,
    charIdeal_quotient_span_singleton (X_add_C_ne_zero 1)] at h
  exact h.symm

end TauCeti.Iwasawa

end
