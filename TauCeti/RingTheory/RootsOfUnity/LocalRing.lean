/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Roots of unity in a local ring and its residue field

Reduction modulo the maximal ideal maps the roots of unity of a local ring to those of its
residue field. This map is injective when the order is invertible in the ring and bijective when
the local ring also has enough roots of unity of that order.

## Main results

* `TauCeti.rootsOfUnityResidue`: the reduction homomorphism on roots of unity.
* `TauCeti.rootsOfUnity_inf_principalUnitGroup`: the principal units among the
  `m`-th roots of unity are exactly the roots of order dividing the `p`-part of `m` in residue
  characteristic `p`.
* `TauCeti.rootsOfUnityResidue_injective`: reduction is injective on roots of unity of invertible
  order.
* `TauCeti.rootsOfUnityResidue_bijective_of_hasEnoughRootsOfUnity`: reduction is bijective given
  enough roots of unity of invertible order.
* `TauCeti.eq_of_residue_eq_of_pow_eq_one`, `IsPrimitiveRoot.map_residue`,
  `IsPrimitiveRoot.le_natCard_residueField`: the same statement for elements of the ring, its
  consequence that reduction preserves primitive roots of unity of invertible order, and the
  resulting cardinality lower bound `n ≤ Nat.card (ResidueField R)`.
* `TauCeti.exists_pow_eq_of_isRoot_cyclotomic`: when `n` is invertible, a root `ζ` of the
  cyclotomic polynomial `Φ_n` generates all `n`-th roots of unity of the local ring, since its
  residue is a primitive `n`-th root of unity.
* `TauCeti.aeval_minpoly_eq_zero_of_aeval_residue_eq_zero`: a root of unity of invertible order
  whose residue is a root of the minimal polynomial of an integral root of unity is itself a root
  of that minimal polynomial.

## Provenance

`IsPrimitiveRoot.le_natCard_residueField` is adapted from
`New.Selmer.le_card_residueField_of_isPrimitiveRoot` in
`grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl p` coefficient rings to
arbitrary local rings with finite residue field.
-/

public section

noncomputable section

open IsLocalRing Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Reduction modulo the maximal ideal, as a homomorphism between the groups of `n`-th roots of
unity of a local ring and of its residue field. -/
def rootsOfUnityResidue (n : ℕ) :
    rootsOfUnity n R →* rootsOfUnity n (ResidueField R) :=
  restrictRootsOfUnity (residue R) n

/-- The value of the reduction homomorphism on roots of unity. -/
@[simp]
theorem coe_rootsOfUnityResidue (n : ℕ) (ζ : rootsOfUnity n R) :
    ((rootsOfUnityResidue n ζ : (ResidueField R)ˣ) : ResidueField R) =
      residue R ((ζ : Rˣ) : R) := by
  rw [rootsOfUnityResidue, restrictRootsOfUnity_coe_apply]

/-- Among the `m`-th roots of unity in a local ring of residue characteristic `p`, precisely
the roots of order dividing the `p`-part of `m` are principal units. In residue characteristic
zero, the only such root is `1`. -/
theorem rootsOfUnity_inf_principalUnitGroup (R : Type*) [CommRing R] [IsLocalRing R]
    (p : ℕ) [CharP (ResidueField R) p] {m : ℕ} (hm : m ≠ 0) :
    rootsOfUnity m R ⊓ (maximalIdeal R).principalUnitGroup = rootsOfUnity (ordProj[p] m) R := by
  apply le_antisymm
  · -- The prime-to-p part of m acts injectively on principal units.
    rintro u ⟨hu, hmem⟩
    have hunit : IsUnit (ordCompl[p] m : R) := by
      rw [isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField R) p]
      rcases CharP.char_is_prime_or_zero (ResidueField R) p with hp | rfl
      · exact Nat.not_dvd_ordCompl hp hm
      · exact fun hd ↦ (Nat.ordCompl_pos 0 hm).ne' (zero_dvd_iff.mp hd)
    let v : (maximalIdeal R).principalUnitGroup := ⟨u, hmem⟩
    have hv : v ^ ordProj[p] m = 1 := by
      apply Ideal.pow_injective_principalUnitGroup (ringJacobson_eq_maximalIdeal R).ge hunit
      dsimp only
      rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, one_pow]
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      exact (mem_rootsOfUnity _ u).mp hu
    rw [mem_rootsOfUnity]
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, v] using congrArg Subtype.val hv
  · refine le_inf (rootsOfUnity_le_of_dvd (Nat.ordProj_dvd m p)) ?_
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      intro u hu
      rw [Ideal.mem_principalUnitGroup, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact residue_eq_of_pow_eq p (k := m.factorization p)
        (((mem_rootsOfUnity' _ u).1 hu).trans (one_pow _).symm)
    · rw [Nat.ordProj_of_not_prime m p hp, rootsOfUnity_one]
      exact bot_le

/-- **Distinct roots of unity of invertible order have distinct reductions.** -/
theorem rootsOfUnityResidue_injective {n : ℕ} (hn : IsUnit (n : R)) :
    Function.Injective (rootsOfUnityResidue (R := R) n) := by
  refine (injective_iff_map_eq_one _).mpr fun ζ hζ ↦ ?_
  have hval : residue R ((ζ : Rˣ) : R) = 1 := by
    have h := congrArg
      (fun x : rootsOfUnity n (ResidueField R) ↦ ((x : (ResidueField R)ˣ) : ResidueField R)) hζ
    simpa using h
  have hpow : ((ζ : Rˣ) : R) ^ n = 1 := (mem_rootsOfUnity' n _).mp ζ.property
  let s := ∑ i ∈ Finset.range n, ((ζ : Rˣ) : R) ^ i
  have hs : IsUnit s := by
    rw [← residue_ne_zero_iff_isUnit]
    have hres : residue R s = residue R (n : R) := by
      simp [s, map_pow, hval]
    rw [hres, residue_ne_zero_iff_isUnit]
    exact hn
  have hgeom : s * (((ζ : Rˣ) : R) - 1) = 0 := by
    simpa [s, hpow] using geom_sum_mul ((ζ : Rˣ) : R) n
  ext
  exact sub_eq_zero.mp (hs.mul_right_eq_zero.mp hgeom)

/-- Two `n`-th roots of unity with the same residue are equal, when `n` is invertible. -/
theorem eq_of_residue_eq_of_pow_eq_one {n : ℕ} (hn : IsUnit (n : R)) {x y : R} (hx : x ^ n = 1)
    (hy : y ^ n = 1) (h : residue R x = residue R y) : x = y := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have h' : rootsOfUnity.mkOfPowEq x hx = rootsOfUnity.mkOfPowEq y hy :=
    rootsOfUnityResidue_injective hn (Subtype.ext (Units.ext (by simpa using h)))
  simpa using congrArg (fun u : rootsOfUnity n R ↦ ((u : Rˣ) : R)) h'

/-- **A root of `Φ_n` generates the `n`-th roots of unity of a local ring.** If `n` is invertible
in the local ring `R` and `ζ` is a root of the cyclotomic polynomial `Φ_n`, then every `n`-th root
of unity of `R` is a power `ζ ^ i` with `i < n`. -/
theorem exists_pow_eq_of_isRoot_cyclotomic {n : ℕ} (hn : IsUnit (n : R)) {ζ t : R}
    (hζ : (cyclotomic n R).IsRoot ζ) (ht : t ^ n = 1) : ∃ i < n, ζ ^ i = t := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have : NeZero (n : ResidueField R) :=
    ⟨by simpa only [map_natCast] using (residue_ne_zero_iff_isUnit _).2 hn⟩
  have hζn : ζ ^ n = 1 := ((isRoot_cyclotomic_iff_isUnit_pow_sub_one hn).mp hζ).1
  -- The residue of `ζ` is a primitive `n`-th root of unity, so it generates that of `t`.
  obtain ⟨i, hi, he⟩ :=
    (isPrimitiveRoot_map_of_isRoot_cyclotomic hζ (residue R)).eq_pow_of_pow_eq_one
      (ξ := residue R t) (by rw [← map_pow, ht, map_one])
  refine ⟨i, hi, eq_of_residue_eq_of_pow_eq_one hn ?_ ht (by rw [map_pow, he])⟩
  rw [← pow_mul, mul_comm, pow_mul, hζn, one_pow]

/-- Let `A` be an integrally closed domain, let `ζ` be an `n`-th root of unity of a domain `S`
over `A` such that `ζ` is integral over `A`, and let `R` be a local domain over `A` in which `n` is
invertible. An `n`-th root of unity `ξ` of `R` whose residue is a root of the minimal polynomial of
`ζ` over `A` is itself a root of that minimal polynomial. -/
theorem aeval_minpoly_eq_zero_of_aeval_residue_eq_zero {A S : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing S] [IsDomain S] [Algebra A S] [Module.IsTorsionFree A S]
    [IsDomain R] [Algebra A R] {n : ℕ} (hn : IsUnit (n : R)) {ζ : S} (hζA : IsIntegral A ζ)
    (hζ : ζ ^ n = 1) {ξ : R} (hξ : ξ ^ n = 1) (hres : aeval (residue R ξ) (minpoly A ζ) = 0) :
    aeval ξ (minpoly A ζ) = 0 := by
  obtain ⟨h, hgh⟩ : minpoly A ζ ∣ X ^ n - 1 :=
    minpoly.isIntegrallyClosed_dvd hζA (by simp [hζ])
  have hhξ : aeval ξ h ≠ 0 := by
    intro H
    have hhξ₀ : aeval (residue R ξ) h = 0 := by
      rw [← ResidueField.algebraMap_eq, aeval_algebraMap_apply, H, map_zero]
    -- `X ^ n - 1 = g h` is separable over the residue field, so `g` and `h` are coprime there.
    have hn' : (n : ResidueField R) ≠ 0 := by
      simpa only [map_natCast] using (residue_ne_zero_iff_isUnit _).2 hn
    have hsep : ((minpoly A ζ).map (algebraMap A (ResidueField R)) *
        h.map (algebraMap A (ResidueField R))).Separable := by
      rw [← Polynomial.map_mul, ← hgh, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one]
      exact X_pow_sub_one_separable_iff.2 hn'
    rcases aeval_ne_zero_of_isCoprime hsep.isCoprime (residue R ξ) with hg | hh
    · exact hg (by rw [aeval_map_algebraMap, hres])
    · exact hh (by rw [aeval_map_algebraMap, hhξ₀])
  refine (mul_eq_zero.1 ?_).resolve_right hhξ
  rw [← map_mul, ← hgh, map_sub, map_pow, aeval_X, map_one, hξ, sub_self]

end TauCeti

namespace IsPrimitiveRoot

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **Reduction preserves primitive roots of unity of invertible order.** -/
theorem map_residue {n : ℕ} (hn : IsUnit (n : R)) {ζ : R} (hζ : IsPrimitiveRoot ζ n) :
    IsPrimitiveRoot (residue R ζ) n := by
  refine ⟨by rw [← map_pow, hζ.pow_eq_one, map_one], fun l hl ↦ hζ.dvd_of_pow_eq_one l ?_⟩
  refine TauCeti.eq_of_residue_eq_of_pow_eq_one hn
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (one_pow n) ?_
  rw [map_pow, hl, map_one]

/-- **Residue field lower bound from a primitive root of unity of invertible order.** If a local
ring `R` with finite residue field contains a primitive `n`-th root of unity and `n` is a unit
in `R`, then `n ≤ Nat.card (ResidueField R)`. -/
theorem le_natCard_residueField [Finite (ResidueField R)] {n : ℕ} {ζ : R}
    (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : R)) : n ≤ Nat.card (ResidueField R) :=
  (hζ.map_residue hn).eq_orderOf.le.trans orderOf_le_card

end IsPrimitiveRoot

namespace TauCeti

/-- If `n` is invertible in the local ring `R` and `R` has enough `n`-th roots of unity
(a primitive `n`-th root and a cyclic group of `n`-th roots), reduction is bijective on
the `n`-th roots of unity. -/
theorem rootsOfUnityResidue_bijective_of_hasEnoughRootsOfUnity
    {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} [HasEnoughRootsOfUnity R n]
    (hn : IsUnit (n : R)) : Function.Bijective (rootsOfUnityResidue (R := R) n) := by
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot R n
  apply (rootsOfUnityResidue_injective hn).bijective_of_nat_card_le
  rw [(hζ.map_residue hn).card_rootsOfUnity, HasEnoughRootsOfUnity.natCard_rootsOfUnity R n]

end TauCeti
