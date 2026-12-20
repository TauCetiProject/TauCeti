/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Support
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.RingTheory.LocalRing.Length

/-!
# Lengths of `M ⧸ bM` over a ring of dimension at most one

Let `B` be a Noetherian ring of Krull dimension at most one and `b ∈ B` an element lying in no
minimal prime of `B`. For a finite `B`-module `M`, the quotient `M ⧸ bM` and the torsion `M[b]`
have finite length, and

`ℓ(M ⧸ bM) = ℓ(M[b]) + ∑_p ℓ_{B_p}(M_p) · ord_{B/p}(b)`,

the sum running over the minimal primes `p` of `B`, with `ord_{B/p}(b) = ℓ((B/p) ⧸ (b))`
Mathlib's `Ring.ord`. When `b` is regular on `M` the torsion term vanishes; for `M = B` this
writes the order of vanishing `ord_B(b)` of a non-zero-divisor as the sum of the orders of `b`
on the components `Spec(B/p)`, weighted by the lengths `ℓ(B_p)` of `B` at their generic points.

Combined with the multiplicativity of lengths along a flat local homomorphism `φ : A → B`
(`IsLocalRing.length_quotient_map_comp`), this gives
`ord_A(a) · ℓ(B ⧸ m_A B) = ∑_p ℓ(B_p) · ord_{B/p}(φ a)`. Read on the local rings of a flat
morphism `f : X → Y` at a codimension-one point of `f⁻¹(V)`, it is the local form of
`f^*[div r] = ∑ᵢ mᵢ [div rᵢ]`, which makes flat pullback of cycles preserve rational equivalence.

The proof runs by induction over a prime filtration of `M`
(`IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`). Both sides are additive in short
exact sequences: the right-hand sum because localization is exact, and `ℓ(M ⧸ bM) - ℓ(M[b])`
by the snake lemma for multiplication by `b`
(`TauCeti.length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq_of_exact`). For
`M = B ⧸ p` with `p` minimal, `b` is regular on the domain `B ⧸ p` and only the term at `p`
survives; for `p` not minimal, `p` is maximal, `B ⧸ p` has finite length and both sides vanish.

## Main results

* `TauCeti.length_quotSMulTop_eq_length_torsionBy_add_finsum`: the formula above.
* `TauCeti.length_quotSMulTop_eq_finsum_of_isSMulRegular`: the formula for `b` regular on `M`.
* `TauCeti.Ring.ord_eq_finsum_length_mul_ord`: `ord_B(b) = ∑_p ℓ(B_p) · ord_{B/p}(b)` for a
  non-zero-divisor `b`.
* `TauCeti.Ring.ord_mul_length_quotient_map_maximalIdeal_eq_finsum`: the flat-extension form
  `ord_A(a) · ℓ(B ⧸ m_A B) = ∑_p ℓ(B_p) · ord_{B/p}(φ a)`.

## References

* W. Fulton, *Intersection Theory*, Appendix A, §§A.2–A.4 (Herbrand quotients, order functions
  and flat extensions), used in §1.7 for flat pullback of rational equivalence.
-/

public section

open Submodule

open scoped Pointwise

namespace TauCeti

section CommRing

variable {B : Type*} [CommRing B] {b : B}

variable (b) in
/-- The sum over the minimal primes `p` of `B` of `ℓ(M_p) · ord_{B/p}(b)`. -/
private noncomputable def minSum (M : Type*) [AddCommGroup M] [Module B M] : ℕ∞ :=
  ∑ᶠ p ∈ {p : PrimeSpectrum B | p.asIdeal ∈ minimalPrimes B},
    Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) *
      Ring.ord (B ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b)

private lemma minSum_congr {M N : Type*} [AddCommGroup M] [Module B M] [AddCommGroup N]
    [Module B N] (e : M ≃ₗ[B] N) : minSum b M = minSum b N := by
  refine finsum_mem_congr rfl fun p _ ↦ ?_
  congr 1
  exact (LinearEquiv.ofBijective (LocalizedModule.map p.asIdeal.primeCompl e.toLinearMap)
    ⟨LocalizedModule.map_injective _ _ e.injective,
      LocalizedModule.map_surjective _ _ e.surjective⟩).length_eq

private lemma minSum_of_subsingleton (M : Type*) [AddCommGroup M] [Module B M] [Subsingleton M] :
    minSum b M = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun p _ ↦ by simp [Module.length_eq_zero]

/-- The localization of `B ⧸ p` at a prime `q` not containing `p` vanishes. -/
private lemma length_localizedModule_quotient_eq_zero {p q : PrimeSpectrum B}
    (h : ¬ p.asIdeal ≤ q.asIdeal) :
    Module.length (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl (B ⧸ p.asIdeal)) = 0 := by
  have : Subsingleton (LocalizedModule q.asIdeal.primeCompl (B ⧸ p.asIdeal)) := by
    refine Module.notMem_support_iff.mp ?_
    rwa [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
  exact Module.length_eq_zero

private lemma minSum_quotient_of_notMem (p : PrimeSpectrum B)
    (hp : p.asIdeal ∉ minimalPrimes B) : minSum b (B ⧸ p.asIdeal) = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun q hq ↦ by
    rw [length_localizedModule_quotient_eq_zero fun h ↦
      hp (Minimal.eq_of_le (P := fun I : Ideal B ↦ I.IsPrime ∧ ⊥ ≤ I) hq
        ⟨p.isPrime, bot_le⟩ h ▸ hq), zero_mul]

private lemma minSum_quotient_of_mem (p : PrimeSpectrum B)
    (hp : p.asIdeal ∈ minimalPrimes B) :
    minSum b (B ⧸ p.asIdeal) = Ring.ord (B ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) := by
  have h1 : Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (B ⧸ p.asIdeal)) = 1 := by
    simp
  classical
  -- Only the term at `p` survives: `p` lies in no other minimal prime.
  have hpS : p ∈ {q : PrimeSpectrum B | q.asIdeal ∈ minimalPrimes B} := hp
  rw [minSum, finsum_mem_def, finsum_eq_single _ p fun q hq ↦ ?_, Set.indicator_of_mem hpS, h1,
    one_mul]
  by_cases hqS : q ∈ {q : PrimeSpectrum B | q.asIdeal ∈ minimalPrimes B}
  · rw [Set.indicator_of_mem hqS, length_localizedModule_quotient_eq_zero fun h ↦
        hq (PrimeSpectrum.ext (Minimal.eq_of_le (P := fun I : Ideal B ↦ I.IsPrime ∧ ⊥ ≤ I)
          hqS ⟨p.isPrime, bot_le⟩ h)).symm, zero_mul]
  · exact Set.indicator_of_notMem hqS _

/-- For an ideal `p` of `B`, the cokernel `(B ⧸ p) ⧸ b (B ⧸ p)` of `b` on `B ⧸ p` has, over `B`,
the length `ord_{B ⧸ p}(b)` of `(B ⧸ p) ⧸ (b)` over `B ⧸ p`. -/
theorem length_quotSMulTop_quotient_eq_ord (p : Ideal B) :
    Module.length B (QuotSMulTop b (B ⧸ p)) = Ring.ord (B ⧸ p) (Ideal.Quotient.mk p b) := by
  have h : (b • ⊤ : Submodule B (B ⧸ p)) =
      (Ideal.span {Ideal.Quotient.mk p b}).restrictScalars B := by
    ext x
    simp [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton', Algebra.smul_def,
      mul_comm]
  rw [Ring.ord, ← Module.length_eq_of_surjective (S := B) Ideal.Quotient.mk_surjective,
    ← (Submodule.Quotient.restrictScalarsEquiv B _).length_eq]
  exact (Submodule.quotEquivOfEq _ _ h).length_eq

end CommRing

section Noetherian

variable {B : Type*} [CommRing B] [IsNoetherianRing B] {b : B}

private lemma finite_setOf_mem_minimalPrimes :
    {p : PrimeSpectrum B | p.asIdeal ∈ minimalPrimes B}.Finite :=
  (minimalPrimes.finite_of_isNoetherianRing B).preimage
    fun _ _ _ _ h ↦ PrimeSpectrum.ext h

private lemma minSum_eq_add {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module B M₁] [AddCommGroup M₂]
    [Module B M₂] [AddCommGroup M₃] [Module B M₃] {f : M₁ →ₗ[B] M₂} {g : M₂ →ₗ[B] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    minSum b M₂ = minSum b M₁ + minSum b M₃ := by
  rw [minSum, minSum, minSum, ← finsum_mem_add_distrib finite_setOf_mem_minimalPrimes]
  refine finsum_mem_congr rfl fun p _ ↦ ?_
  rw [← add_mul, Module.length_eq_add_of_exact (LocalizedModule.map p.asIdeal.primeCompl f)
    (LocalizedModule.map p.asIdeal.primeCompl g) (LocalizedModule.map_injective _ f hf)
    (LocalizedModule.map_surjective _ g hg) (LocalizedModule.map_exact _ f g hfg)]

variable [Ring.KrullDimLE 1 B]

omit [IsNoetherianRing B] in
/-- The identity `ℓ(M ⧸ bM) = ℓ(M[b]) + ∑_p ℓ(M_p) · ord_{B/p}(b)` for `M = B ⧸ p`. -/
private lemma length_quotSMulTop_quotient_eq (hb : ∀ p ∈ minimalPrimes B, b ∉ p)
    (p : PrimeSpectrum B) :
    Module.length B (QuotSMulTop b (B ⧸ p.asIdeal)) =
      Module.length B (torsionBy B (B ⧸ p.asIdeal) b) + minSum b (B ⧸ p.asIdeal) := by
  by_cases hp : p.asIdeal ∈ minimalPrimes B
  · -- `B ⧸ p` is a domain in which `b` is nonzero, so `b` has no kernel on it.
    have hT : torsionBy B (B ⧸ p.asIdeal) b = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
      rw [mem_torsionBy_iff, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hx
      refine (mul_eq_zero.mp hx).resolve_left fun h ↦ hb _ hp ?_
      rwa [Ideal.Quotient.eq_zero_iff_mem] at h
    rw [hT, Module.length_bot, zero_add, length_quotSMulTop_quotient_eq_ord,
      minSum_quotient_of_mem p hp]
  · -- A prime of `B` which is not minimal is maximal, so `B ⧸ p` has finite length.
    have := ((Ring.krullDimLE_one_iff.mp inferInstance) p.asIdeal p.isPrime).resolve_left hp
    rw [minSum_quotient_of_notMem p hp, add_zero]
    refine length_quotSMulTop_eq_length_torsionBy b ?_
    rw [Ideal.length_quotient_eq_one]
    exact ENat.one_ne_top

/-- If `b` lies in no minimal prime of a Noetherian ring `B` of dimension at most one, the
`b`-torsion `M[b]` of a finite `B`-module has finite length. -/
theorem isFiniteLength_torsionBy (hb : ∀ p ∈ minimalPrimes B, b ∉ p) (M : Type*)
    [AddCommGroup M] [Module B M] [Module.Finite B M] : IsFiniteLength B (torsionBy B M b) :=
  isFiniteLength_of_mem_annihilator
    (Module.mem_annihilator.mpr fun x ↦ Subtype.ext ((mem_torsionBy_iff _ _).mp x.property)) hb

/-- If `b` lies in no minimal prime of a Noetherian ring `B` of dimension at most one, the
quotient `M ⧸ bM` of a finite `B`-module has finite length. -/
theorem isFiniteLength_quotSMulTop (hb : ∀ p ∈ minimalPrimes B, b ∉ p) (M : Type*)
    [AddCommGroup M] [Module B M] [Module.Finite B M] : IsFiniteLength B (QuotSMulTop b M) :=
  isFiniteLength_of_mem_annihilator (QuotSMulTop.mem_annihilator M b) hb

private lemma length_quotSMulTop_eq_aux (hb : ∀ p ∈ minimalPrimes B, b ∉ p) (M : Type*)
    [AddCommGroup M] [Module B M] [Module.Finite B M] :
    Module.length B (QuotSMulTop b M) = Module.length B (torsionBy B M b) + minSum b M := by
  induction ‹Module.Finite B M› using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime B
    with
  | subsingleton N => simp [Module.length_eq_zero, minSum_of_subsingleton]
  | quotient N p e =>
    rw [(QuotSMulTop.congr b e).length_eq, length_torsionBy_congr b e, minSum_congr e]
    exact length_quotSMulTop_quotient_eq hb p
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    have hsix :=
      length_torsionBy_add_length_torsionBy_add_length_quotSMulTop_eq_of_exact b hf hfg hg
    rw [h₁, h₃] at hsix
    rw [minSum_eq_add hf hfg hg]
    -- Cancel the finite lengths of `N₁[b]` and `N₃[b]` from the six-term identity.
    have ht : Module.length B (torsionBy B N₁ b) + Module.length B (torsionBy B N₃ b) ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨Module.length_ne_top_iff.mpr (isFiniteLength_torsionBy hb N₁),
        Module.length_ne_top_iff.mpr (isFiniteLength_torsionBy hb N₃)⟩
    refine (ENat.addLECancellable_of_ne_top ht).inj_right.mp (hsix.trans ?_)
    ring

/-- **Lengths of `M ⧸ bM` over a ring of dimension at most one.** Let `B` be a Noetherian ring of
dimension at most one, `M` a finite `B`-module and `b ∈ B` an element lying in no minimal prime
of `B`. Then
`ℓ(M ⧸ bM) = ℓ(M[b]) + ∑_p ℓ_{B_p}(M_p) · ord_{B/p}(b)`,
the sum running over the minimal primes `p` of `B`. Both `M ⧸ bM` and `M[b]` have finite length
(`TauCeti.isFiniteLength_quotSMulTop`, `TauCeti.isFiniteLength_torsionBy`). -/
theorem length_quotSMulTop_eq_length_torsionBy_add_finsum (hb : ∀ p ∈ minimalPrimes B, b ∉ p)
    (M : Type*) [AddCommGroup M] [Module B M] [Module.Finite B M] :
    Module.length B (QuotSMulTop b M) = Module.length B (torsionBy B M b) +
      ∑ᶠ p ∈ {p : PrimeSpectrum B | p.asIdeal ∈ minimalPrimes B},
        Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) *
          Ring.ord (B ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) := by
  rw [length_quotSMulTop_eq_aux hb M, minSum]

/-- **Lengths of `M ⧸ bM` over a ring of dimension at most one**, for `b` regular on `M`: over a
Noetherian ring `B` of dimension at most one, if `b` lies in no minimal prime of `B` and is regular
on the finite `B`-module `M`, then `ℓ(M ⧸ bM) = ∑_p ℓ_{B_p}(M_p) · ord_{B/p}(b)` over the minimal
primes `p` of `B`. -/
theorem length_quotSMulTop_eq_finsum_of_isSMulRegular (hb : ∀ p ∈ minimalPrimes B, b ∉ p)
    (M : Type*) [AddCommGroup M] [Module B M] [Module.Finite B M] (hbM : IsSMulRegular M b) :
    Module.length B (QuotSMulTop b M) =
      ∑ᶠ p ∈ {p : PrimeSpectrum B | p.asIdeal ∈ minimalPrimes B},
        Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) *
          Ring.ord (B ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) := by
  have hT : torsionBy B M b = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦
    hbM.right_eq_zero_of_smul ((mem_torsionBy_iff _ _).mp hx)
  rw [length_quotSMulTop_eq_length_torsionBy_add_finsum hb M, hT, Module.length_bot, zero_add]

namespace Ring

/-- **The order of vanishing over a ring of dimension at most one** as a sum over the minimal
primes: in a Noetherian ring `B` of dimension at most one, the order `ord_B(b) = ℓ(B ⧸ bB)` of a
non-zero-divisor `b` is `∑_p ℓ(B_p) · ord_{B/p}(b)` over the minimal primes `p` of `B`. -/
theorem ord_eq_finsum_length_mul_ord (hb : b ∈ nonZeroDivisors B) :
    Ring.ord B b = ∑ᶠ p ∈ {p : PrimeSpectrum B | p.asIdeal ∈ minimalPrimes B},
      Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl B) *
        Ring.ord (B ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal b) := by
  have h : (b • ⊤ : Submodule B B) = Ideal.span {b} := by
    simp [← Submodule.ideal_span_singleton_smul]
  rw [Ring.ord, ← length_quotSMulTop_eq_finsum_of_isSMulRegular
    (fun p hp hbp ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hbp hp hb) B
    (IsSMulRegular.of_right_eq_zero_of_smul fun x hx ↦
      (mem_nonZeroDivisors_iff_left.mp hb) x (by rwa [smul_eq_mul] at hx))]
  exact (Submodule.quotEquivOfEq _ _ h).length_eq.symm

/-- **Flat pullback of an order of vanishing.** Let `φ : A →+* B` be a flat local homomorphism of
local rings, with `B` Noetherian of dimension at most one, and `a` a non-zero-divisor of `A`. Then
`ord_A(a) · ℓ(B ⧸ m_A B) = ∑_p ℓ(B_p) · ord_{B/p}(φ a)` over the minimal primes `p` of `B`.
This is the local identity behind `f^*[div r] = ∑ᵢ mᵢ [div rᵢ]` for a flat morphism `f`, where
the `mᵢ` are the lengths of the local rings of `f⁻¹(V)` at the generic points of its components.
The factor `ℓ(B ⧸ m_A B)` splits off by `IsLocalRing.length_quotient_map_comp`. -/
theorem ord_mul_length_quotient_map_maximalIdeal_eq_finsum {A : Type*} [CommRing A]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : φ.Flat) {a : A}
    (ha : a ∈ nonZeroDivisors A) :
    Ring.ord A a * Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map φ) =
      ∑ᶠ p ∈ {p : PrimeSpectrum B | p.asIdeal ∈ minimalPrimes B},
        Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl B) *
          Ring.ord (B ⧸ p.asIdeal) (Ideal.Quotient.mk p.asIdeal (φ a)) := by
  have h := IsLocalRing.length_quotient_map_comp (RingHom.id A) φ hφ (Ideal.span {a})
  rw [RingHom.comp_id, Ideal.map_id, Ideal.map_span, Set.image_singleton] at h
  rw [Ring.ord, ← h, ← Ring.ord, ord_eq_finsum_length_mul_ord]
  -- `φ a` is a non-zero-divisor of `B`, since `B` is flat over `A`.
  algebraize [φ]
  have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ this.right_eq_zero_of_smul ?_
  rwa [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

end Ring

end Noetherian

end TauCeti
