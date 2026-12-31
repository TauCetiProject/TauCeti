/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Order.KrullDimension

/-!
# Krull dimension of a principal quotient

In any commutative ring, quotienting by an element outside every minimal prime lowers the Krull
dimension by at least one: `dim (R ⧸ (x)) + 1 ≤ dim R`. This is the ring form of Mathlib's
`Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes`, and it drives inductions on the
Krull dimension, such as Bass's bound on the stable range of a noetherian ring.

For a Noetherian ring, quotienting by an element in the Jacobson radical that lies outside every
minimal prime gives `dim (R ⧸ (x)) + 1 = dim R`. This is the ring form of Mathlib's
`Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_jacobson`. Applied to a
two-dimensional Noetherian ring, it says that dividing out such an element leaves a ring of
dimension one; in a local ring this applies to every non-zero-divisor of `𝔪`, which leaves a curve,
and in a local domain, where the only minimal prime is `0`, to every nonzero element of `𝔪`.
Conversely, in a local ring an element with `dim (R ⧸ (x)) + 1 = dim R` lies in `𝔪`.

Over a Noetherian ring, each element of the Jacobson radical of the annihilator of a finite
module lowers the dimension of its support by at most one, so `dim M ≤ dim M ⧸ (r₁, …, rₙ) M + n`
for such `r₁, …, rₙ` (`Module.supportDim_le_supportDim_quotient_add_length_of_mem_jacobson`), in
particular for `r₁, …, rₙ ∈ 𝔪` over a local ring
(`Module.supportDim_le_supportDim_quotient_add_length`). This is the inequality
that the regular case `Module.supportDim_add_length_eq_supportDim_of_isRegular` turns into an
equality. An element of the Jacobson radical of the annihilator that lowers the dimension at all
therefore lowers it by exactly one (`Module.supportDim_quotSMulTop_succ_eq_supportDim_of_lt`).

The support of `M ⧸ r s M` is the union of the supports of `M ⧸ r M` and `M ⧸ s M`, so its
dimension is the larger of their dimensions (`Module.supportDim_quotSMulTop_mul`).

Over any commutative ring, an `M`-regular element lies outside every minimal prime of the
annihilator of `M` and so lowers the dimension of the support by at least one; by induction, the
length of an `M`-regular sequence on a finite module `M` is at most the dimension of its support
(`RingTheory.Sequence.IsRegular.length_le_supportDim`). Localizing at a prime `p` containing a
weakly `R`-regular sequence turns it into an `R_p`-regular sequence, so `p` has height at least its
length (`RingTheory.Sequence.IsWeaklyRegular.length_le_height`).
-/

public section

namespace TauCeti

open Ideal Pointwise _root_.IsLocalRing

/-- The quotient ring `R ⧸ (x)` has the Krull dimension of the support of the `R`-module
`R ⧸ xR`. -/
theorem ringKrullDim_quotient_span_singleton_eq_supportDim {R : Type*} [CommRing R] (x : R) :
    ringKrullDim (R ⧸ span {x}) = Module.supportDim R (QuotSMulTop x R) := by
  have h : span {x} = x • (⊤ : Ideal R) := by simp [← Submodule.ideal_span_singleton_smul]
  rw [ringKrullDim_eq_of_ringEquiv (quotientEquivAlgOfEq R h).toRingEquiv,
    ← Module.supportDim_quotient_eq_ringKrullDim]

/-- In a commutative ring, quotienting by an element `x` outside every minimal prime lowers the
Krull dimension by at least one: `dim R ⧸ (x) + 1 ≤ dim R`. -/
theorem ringKrullDim_quotient_span_singleton_succ_le_of_notMem_minimalPrimes {R : Type*}
    [CommRing R] {x : R} (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ span {x}) + 1 ≤ ringKrullDim R := by
  rw [ringKrullDim_quotient_span_singleton_eq_supportDim, ← Module.supportDim_self_eq_ringKrullDim]
  exact Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes
    (by rwa [Module.annihilator_eq_bot.mpr inferInstance])

/-- In a Noetherian ring, for `x` in the Jacobson radical outside every minimal prime,
`dim R ⧸ (x) + 1 = dim R`. -/
@[stacks 0B52 "the equality case"]
theorem
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
    {R : Type*} [CommRing R] [IsNoetherianRing R] {x : R}
    (hmin : ∀ p ∈ minimalPrimes R, x ∉ p) (hx : x ∈ Ring.jacobson R) :
    ringKrullDim (R ⧸ span {x}) + 1 = ringKrullDim R := by
  rw [ringKrullDim_quotient_span_singleton_eq_supportDim, ← Module.supportDim_self_eq_ringKrullDim]
  exact Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_jacobson
    (by rwa [Module.annihilator_eq_bot.mpr inferInstance])
    ((Module.annihilator R R).ringJacobson_le_jacobson hx)

/-- **A general hyperplane section of a two-dimensional ring has dimension one.**
In a Noetherian ring `R` of Krull dimension two, the quotient by an element `f` of the Jacobson
radical outside every minimal prime has dimension one:
`ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson`
drops the dimension by one along such an `f`. In a Noetherian local ring `(R, 𝔪)` this applies to
every non-zero-divisor `f ∈ 𝔪`, an element of a minimal prime being a zero divisor, and the
quotient is then a curve. A nonzero element of a local domain is a non-zero-divisor, so in a local
domain a nonzero `f ∈ 𝔪` does so; in particular a parameter `f ∈ 𝔪 \ 𝔪²` of a regular local ring,
which is nonzero, does so, and for a regular local ring this is the local form of the fact that a
Cartier divisor on a regular surface is cut out by a single equation. -/
theorem ringKrullDim_quotient_span_singleton_eq_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    (hd : ringKrullDim R = 2) {f : R} (hf : f ∈ Ring.jacobson R)
    (hmin : ∀ p ∈ minimalPrimes R, f ∉ p) : ringKrullDim (R ⧸ span {f}) = 1 :=
  -- `f` lowers the dimension by one, from two
  ENat.WithBot.add_one_cancel.mp <|
  (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
    hmin hf).trans (hd.trans one_add_one_eq_two.symm)

/-- In a local ring, an element `x` with `dim R ⧸ (x) + 1 = dim R` lies in the maximal ideal:
otherwise `R ⧸ (x)` is the zero ring, of dimension `⊥`. -/
theorem mem_maximalIdeal_of_ringKrullDim_quotient_span_singleton_add_one_eq {R : Type*}
    [CommRing R] [IsLocalRing R] {x : R} (hx : ringKrullDim (R ⧸ span {x}) + 1 = ringKrullDim R) :
    x ∈ maximalIdeal R := by
  by_contra hxm
  have : Subsingleton (R ⧸ span {x}) :=
    Ideal.Quotient.subsingleton_iff.mpr (span_singleton_eq_top.mpr (by simpa using hxm))
  rw [ringKrullDim_eq_bot_of_subsingleton, WithBot.bot_add] at hx
  exact not_subsingleton R (ringKrullDim_eq_bot_iff_subsingleton.mp hx.symm)

end TauCeti

namespace Module

open Ideal Pointwise _root_.IsLocalRing

/-- Over a Noetherian ring, dividing a finite module `M` by elements `r₁, …, rₙ` of the Jacobson
radical of its annihilator lowers the dimension of its support by at most `n`:
`dim M ≤ dim M ⧸ (r₁, …, rₙ) M + n`. -/
@[stacks 0B52 "the second inequality, iterated"]
theorem supportDim_le_supportDim_quotient_add_length_of_mem_jacobson {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hrs : ∀ r ∈ rs, r ∈ (annihilator R M).jacobson) :
    supportDim R M ≤ supportDim R (M ⧸ ofList rs • (⊤ : Submodule R M)) + rs.length := by
  induction rs generalizing M with
  | nil =>
    rw [ofList_nil, Submodule.bot_smul]
    simpa using (supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)).ge
  | cons x rs ih =>
    rw [supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs),
      List.length_cons, Nat.cast_add_one, ← add_assoc]
    refine (supportDim_le_supportDim_quotSMulTop_succ_of_mem_jacobson
      (hrs x List.mem_cons_self)).trans ?_
    gcongr
    -- The annihilator only grows on passing to the quotient `M ⧸ x M`.
    have hann : annihilator R M ≤ annihilator R (QuotSMulTop x M) :=
      LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)
    exact ih fun r hr ↦ jacobson_mono hann (hrs r (List.mem_cons_of_mem x hr))

/-- Over a Noetherian local ring, dividing a finite module by `r₁, …, rₙ ∈ 𝔪` lowers the dimension
of its support by at most `n`: `dim M ≤ dim M ⧸ (r₁, …, rₙ) M + n`. -/
@[stacks 0B52 "the second inequality, iterated"]
theorem supportDim_le_supportDim_quotient_add_length {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hrs : ∀ r ∈ rs, r ∈ maximalIdeal R) :
    supportDim R M ≤ supportDim R (M ⧸ ofList rs • (⊤ : Submodule R M)) + rs.length :=
  supportDim_le_supportDim_quotient_add_length_of_mem_jacobson rs
    fun r hr ↦ maximalIdeal_le_jacobson _ (hrs r hr)

/-- Over a Noetherian ring, an element `x` of the Jacobson radical of the annihilator of a finite
module `M` that lowers the dimension of its support lowers it by exactly one:
`dim M ⧸ x M + 1 = dim M`. -/
theorem supportDim_quotSMulTop_succ_eq_supportDim_of_lt {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : x ∈ (annihilator R M).jacobson)
    (hlt : supportDim R (QuotSMulTop x M) < supportDim R M) :
    supportDim R (QuotSMulTop x M) + 1 = supportDim R M := by
  refine le_antisymm ?_ (supportDim_le_supportDim_quotSMulTop_succ_of_mem_jacobson hx)
  -- a strict drop is a drop by at least one: `dim M` lies in `ℕ∞`, being above `dim M ⧸ x M`, and
  -- `dim M ⧸ x M` is either `⊥` or an element `a` of `ℕ∞` with `a + 1 ≤ dim M`
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_gt hlt)
  rw [← hb] at hlt ⊢
  generalize supportDim R (QuotSMulTop x M) = a at hlt ⊢
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a => exact_mod_cast Order.add_one_le_of_lt (WithBot.coe_lt_coe.1 hlt)

/-- The support of `M ⧸ r s M` is the union of the supports of `M ⧸ r M` and `M ⧸ s M`, so its
dimension is the larger of their dimensions. -/
theorem supportDim_quotSMulTop_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (r s : R) :
    supportDim R (QuotSMulTop (r * s) M) =
      max (supportDim R (QuotSMulTop r M)) (supportDim R (QuotSMulTop s M)) := by
  have hup (x : R) : IsUpperSet (support R (QuotSMulTop x M)) :=
    fun _ _ hpq hp ↦ mem_support_mono hpq hp
  have hsupp : support R (QuotSMulTop (r * s) M) =
      support R (QuotSMulTop r M) ∪ support R (QuotSMulTop s M) := by
    simp only [support_quotSMulTop, PrimeSpectrum.zeroLocus_singleton_mul,
      Set.inter_union_distrib_left]
  rw [supportDim, hsupp]
  exact Order.krullDim_union_of_isUpperSet (hup r) (hup s)

end Module

namespace RingTheory.Sequence

/-- Over any commutative ring, the length of an `M`-regular sequence on a finite module `M` is at
most the dimension of the support of `M`. -/
theorem IsRegular.length_le_supportDim {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {rs : List R} (reg : IsRegular M rs) :
    (rs.length : WithBot ℕ∞) ≤ Module.supportDim R M := by
  induction rs generalizing M with
  | nil =>
    have := reg.nontrivial
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 (Module.supportDim_ne_bot_of_nontrivial R M)
    rw [← he]
    simp
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isRegular_cons_iff M r rs).1 reg
    have h2 := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (M := M)
      (fun _ ↦ hr.notMem_of_mem_minimalPrimes)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (by gcongr; exact ih hrs : (rs.length : WithBot ℕ∞) + 1 ≤ _ + 1).trans h2

/-- In a commutative ring, a prime `p` containing a weakly `R`-regular sequence `r₁, …, rₖ` has
height at least `k`: the images of the `rᵢ` form an `R_p`-regular sequence, whose length is at most
`dim R_p = ht p`. -/
theorem IsWeaklyRegular.length_le_height {R : Type*} [CommRing R] {rs : List R}
    (hrs : IsWeaklyRegular R rs) (p : Ideal R) [p.IsPrime] (hp : Ideal.ofList rs ≤ p) :
    (rs.length : ℕ∞) ≤ p.height := by
  let Rp := Localization.AtPrime p
  have hreg : IsRegular Rp (rs.map (algebraMap R Rp)) :=
    hrs.isRegular_of_isLocalization_of_mem Rp p fun r hr ↦ hp (Ideal.subset_span hr)
  have h := hreg.length_le_supportDim
  rw [List.length_map, Module.supportDim_self_eq_ringKrullDim,
    IsLocalization.AtPrime.ringKrullDim_eq_height p Rp] at h
  exact_mod_cast h

end RingTheory.Sequence
