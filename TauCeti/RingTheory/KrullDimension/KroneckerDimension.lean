/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.KroneckerDimension
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Quotient
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.AlgebraicIndependent.Quotient
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.Jacobson.Int
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Localization

/-!
# Krull dimension of finitely generated domains over `ℤ`

Let `A` be a finitely generated `ℤ`-algebra that is a domain, with fraction field `K`. Then the
Krull dimension of `A` is the Kronecker dimension of `K`: its transcendence degree over the prime
field, plus one in characteristic zero. For instance `ℤ` and `𝔽_p[t]` have dimension one, and
`ℤ[t]` has dimension two. In particular, the Kronecker dimension of a finitely generated field is
the Krull dimension of every finitely generated subring with fraction field `K`.

In positive characteristic `p`, the ring `A` is a finitely generated algebra over the field
`ZMod p`, and this is the dimension theory of finitely generated algebras over a field.

In characteristic zero, write `t` for the transcendence degree of `K` over `ℚ`. Every maximal
ideal `m` of `A` has finite residue field, so it contains a prime number `p`.
* The localization `A[1/n : n ≠ 0]` is a finitely generated `ℚ`-algebra with fraction field `K`,
  hence of dimension `t`. A maximal chain of primes in it contracts to a chain in `A` whose top
  is not maximal, since it contains no prime number; so `dim A ≥ t + 1`.
* By Krull's principal ideal theorem `ht m ≤ dim (A ⧸ (p)) + 1`. The ring `A ⧸ (p)` is a
  finitely generated `ZMod p`-algebra, so its dimension is at most its transcendence degree over
  `ZMod p`, and reduction modulo `p` does not increase transcendence degree
  (`Algebra.trdeg_quotient_span_natCast_le`); so `ht m ≤ t + 1`.

## Main results

* `TauCeti.exists_prime_natCast_mem_of_isMaximal`: every maximal ideal of a finitely generated
  `ℤ`-algebra contains a prime number.
* `TauCeti.ringKrullDim_le_toENat_trdeg_int_add_one`: a finitely generated domain over `ℤ` of
  characteristic zero has dimension at most `trdeg ℤ A + 1`.
* `TauCeti.ringKrullDim_eq_toNat_kroneckerDimension`: a finitely generated `ℤ`-algebra with
  fraction field `K` has Krull dimension the Kronecker dimension of `K`.

## References

* M. Aschenbrenner, A. Khélif, E. Naziazeno and T. Scanlon, *The logical complexity of finitely
  generated commutative rings*, Int. Math. Res. Not. IMRN (2020), no. 1, 112–166, §3.1,
  [arXiv:1610.04768](https://arxiv.org/abs/1610.04768).
* H. Matsumura, *Commutative Ring Theory*, Cambridge Stud. Adv. Math. **8**, Theorem 15.5 and
  Theorem 15.6 (the dimension formula over a Noetherian base).
-/

public section

open Algebra Cardinal

universe u v

namespace TauCeti

/-- Every maximal ideal of a finitely generated `ℤ`-algebra contains a prime number. -/
theorem exists_prime_natCast_mem_of_isMaximal {A : Type*} [CommRing A] [FiniteType ℤ A]
    (m : Ideal A) [m.IsMaximal] : ∃ p : ℕ, p.Prime ∧ (p : A) ∈ m := by
  -- The residue field is finite, so its characteristic is a prime number.
  have := m.finite_quotient_of_isMaximal_of_finiteType_int
  have hp := CharP.char_ne_zero_of_finite (A ⧸ m) (ringChar (A ⧸ m))
  exact ⟨ringChar (A ⧸ m), (CharP.char_is_prime_or_zero (A ⧸ m) _).resolve_right hp,
    Ideal.natCast_mem_of_charP_quotient _ m⟩

variable (A : Type u) (K : Type v) [CommRing A] [FiniteType ℤ A] [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- The positive-characteristic case of `ringKrullDim_eq_toNat_kroneckerDimension`. -/
private theorem ringKrullDim_eq_toNat_kroneckerDimension_of_ringChar_ne_zero
    (h : ringChar K ≠ 0) : ringKrullDim A = (kroneckerDimension K).toNat := by
  -- `A` is a finitely generated algebra over the field `ZMod p`.
  set p := ringChar K
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right h⟩
  have : CharP K p := ringChar.charP K
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : CharP A p := (algebraMap A K).charP (IsFractionRing.injective A K) p
  let : Algebra (ZMod p) A := ZMod.algebra A p
  have : IsScalarTower (ZMod p) A K := .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : FiniteType (ZMod p) A := .of_restrictScalars_finiteType ℤ (ZMod p) A
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing (ZMod p) A K,
    kroneckerDimension_eq_trdeg_zmod p K]

omit [FiniteType ℤ A] [IsFractionRing A K] in
/-- In characteristic zero, every element of the `ℚ`-subalgebra of `K` generated by the image of
`A` becomes an element of `A` after multiplication by a nonzero integer. -/
private theorem exists_intCast_mul_mem_range [CharZero K] {s : Set A} {z : K}
    (hz : z ∈ adjoin ℚ (algebraMap A K '' s)) :
    ∃ a : A, ∃ n : ℤ, n ≠ 0 ∧ z * n = algebraMap A K a := by
  induction hz using adjoin_induction with
  | mem x hx =>
    obtain ⟨a, -, rfl⟩ := hx
    exact ⟨a, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    refine ⟨q.num, q.den, by exact_mod_cast q.den_ne_zero, ?_⟩
    rw [map_intCast, eq_ratCast, Int.cast_natCast]
    exact_mod_cast congrArg (Rat.cast : ℚ → K) (Rat.mul_den_eq_num q)
  | add x y _ _ hx hy =>
    obtain ⟨a, n, hn, hxa⟩ := hx
    obtain ⟨b, m, hm, hyb⟩ := hy
    refine ⟨a * m + b * n, n * m, mul_ne_zero hn hm, ?_⟩
    simp only [map_add, map_mul, map_intCast, Int.cast_mul, ← hxa, ← hyb]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, n, hn, hxa⟩ := hx
    obtain ⟨b, m, hm, hyb⟩ := hy
    refine ⟨a * b, n * m, mul_ne_zero hn hm, ?_⟩
    simp only [map_mul, Int.cast_mul, ← hxa, ← hyb]
    ring

/-- In characteristic zero, the transcendence degree of `K` over `ℚ` is finite, and the Krull
dimension of `A` is at least one more. -/
private theorem trdeg_rat_lt_aleph0_and_toNat_add_one_le [CharZero K] :
    trdeg ℚ K < ℵ₀ ∧ ((trdeg ℚ K).toNat + 1 : WithBot ℕ∞) ≤ ringKrullDim A := by
  -- The localization of `A` at the nonzero integers is realized as the `ℚ`-subalgebra `S` of `K`
  -- generated by `A`. It has dimension `trdeg ℚ K`, and since no maximal ideal of `A` survives
  -- in `S`, `dim S + 1 ≤ dim A`.
  classical
  obtain ⟨s, hs⟩ := FiniteType.out (R := ℤ) (A := A)
  set S : Subalgebra ℚ K := adjoin ℚ (algebraMap A K '' s)
  have hmem (a : A) : algebraMap A K a ∈ S := by
    have ha : a ∈ adjoin ℤ (s : Set A) := hs ▸ mem_top
    induction ha using adjoin_induction with
    | mem x hx => exact subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap n => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y _ _ hx hy => simpa using mul_mem hx hy
  let : Algebra A S := ((algebraMap A K).codRestrict S hmem).toAlgebra
  have hcoe (a : A) : ((algebraMap A S a : S) : K) = algebraMap A K a := rfl
  have : IsScalarTower A S K := .of_algebraMap_eq fun a ↦ (hcoe a).symm
  have : IsDomain A := (IsFractionRing.injective A K).isDomain (algebraMap A K)
  set M := algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have hM {n : ℤ} (hn : n ≠ 0) : (n : A) ∈ M := by
    simpa using mem_algebraMapSubmonoid_of_mem (S := A)
      (⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩ : nonZeroDivisors ℤ)
  -- `S` is the localization of `A` at the nonzero integers.
  have : IsLocalization M S := by
    refine (isLocalization_iff M S).2 ⟨?_, fun z ↦ ?_, fun {a b} hab ↦ ⟨1, ?_⟩⟩
    · rintro ⟨_, n, hn, rfl⟩
      have hn : (n : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hn
      simpa using hn.isUnit.map (algebraMap ℚ S)
    · obtain ⟨a, n, hn, hza⟩ := exists_intCast_mul_mem_range A K z.property
      exact ⟨(a, ⟨n, hM hn⟩), Subtype.ext (by simpa [hcoe] using hza)⟩
    · rw [IsFractionRing.injective A K (congrArg Subtype.val hab)]
  have : IsFractionRing S K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M S K
  have : FiniteType ℚ S :=
    ⟨(Subalgebra.fg_top S).2 ⟨s.image (algebraMap A K), by rw [Finset.coe_image]⟩⟩
  have : EssFiniteType S K := .of_isLocalization K (nonZeroDivisors S)
  have : EssFiniteType ℚ K := .comp ℚ S K
  refine ⟨trdeg_lt_aleph0 ℚ K, ?_⟩
  -- Every maximal ideal of `A` contains a prime number, which is invertible in `S`.
  have hmax (P : Ideal A) (hP : P.IsMaximal) (_ : ⊥ ≤ P) : ¬Disjoint (M : Set A) P := by
    obtain ⟨p, hp, hpP⟩ := exists_prime_natCast_mem_of_isMaximal P
    exact Set.not_disjoint_iff.2 ⟨p, by exact_mod_cast hM (n := p) (by exact_mod_cast hp.ne_zero),
      hpP⟩
  have h := ringKrullDim_quotient_map_algebraMap_add_one_le (S := S) M ⊥ hmax
  rw [Ideal.map_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S),
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A),
    ringKrullDim_eq_toNat_trdeg_of_isFractionRing ℚ S K] at h
  exact_mod_cast h

omit [Field K] [Algebra A K] [IsFractionRing A K] in
/-- A finitely generated domain `A` over `ℤ` of characteristic zero has Krull dimension at most
one more than its transcendence degree over `ℤ`. -/
theorem ringKrullDim_le_toENat_trdeg_int_add_one [IsDomain A] [CharZero A] :
    ringKrullDim A ≤ (trdeg ℤ A).toENat + 1 := by
  have : IsNoetherianRing A := FiniteType.isNoetherianRing ℤ A
  -- A prime number `p` in a maximal ideal `m` gives `ht m ≤ dim (A ⧸ (p)) + 1` by Krull's
  -- principal ideal theorem. The finitely generated `ZMod p`-algebra `A ⧸ (p)` has dimension at
  -- most its transcendence degree, which is at most `trdeg ℤ A`.
  refine (ringKrullDim_le_iff_isMaximal_height_le _).2 fun m hm ↦ ?_
  obtain ⟨p, hp, hpm⟩ := exists_prime_natCast_mem_of_isMaximal m
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (A ⧸ Ideal.span {(p : A)}) p :=
    CharP.quotient A p fun hu ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hpm hu)
  let := ZMod.algebra (A ⧸ Ideal.span {(p : A)}) p
  have hpA : (p : A) ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp.ne_zero)
  refine (Ideal.height_le_ringKrullDim_quotient_add_one hpm).trans ?_
  gcongr
  refine (ringKrullDim_le_toENat_trdeg (ZMod p) _).trans ?_
  exact_mod_cast toENat.monotone' (trdeg_quotient_span_natCast_le hp.one_lt hpA)

/-- **The Krull dimension of a finitely generated domain over `ℤ` is its Kronecker dimension.**
If `A` is a finitely generated `ℤ`-algebra with fraction field `K`, then the Krull dimension of
`A` is the Kronecker dimension of `K`: the transcendence degree of `K` over its prime field, plus
one in characteristic zero. This Kronecker dimension is finite, so `Cardinal.toNat` loses
nothing. -/
theorem ringKrullDim_eq_toNat_kroneckerDimension :
    ringKrullDim A = (kroneckerDimension K).toNat := by
  by_cases h : ringChar K = 0
  swap
  · exact ringKrullDim_eq_toNat_kroneckerDimension_of_ringChar_ne_zero A K h
  have : CharZero K := (CharP.charP_zero_iff_charZero K).1 (h ▸ ringChar.charP K)
  have : CharZero A := (algebraMap A K).charZero
  have : IsDomain A := (IsFractionRing.injective A K).isDomain (algebraMap A K)
  obtain ⟨hfin, hlow⟩ := trdeg_rat_lt_aleph0_and_toNat_add_one_le A K
  obtain ⟨t, ht⟩ := lt_aleph0.1 hfin
  -- `trdeg ℤ A = trdeg ℤ K = trdeg ℚ K = t`, as `K` is algebraic over `A` and `ℚ` over `ℤ`.
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (IsFractionRing.injective A K)
  have : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hAK := lift_trdeg_add_eq ℤ A K
  rw [trdeg_eq_zero (R := A) (A := K), lift_zero, add_zero,
    ← trdeg_eq_of_isAlgebraic_base (R := ℤ) (S := ℚ) (A := K), ht,
    lift_natCast, lift_eq_nat_iff] at hAK
  rw [kroneckerDimension_eq_trdeg_rat_add_one, ht, ← Nat.cast_one, ← Nat.cast_add,
    toNat_natCast]
  refine le_antisymm ?_ (by simpa [ht] using hlow)
  simpa [hAK] using ringKrullDim_le_toENat_trdeg_int_add_one A

end TauCeti
