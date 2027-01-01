/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.RootsOfUnity.LocalRing
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Finite characters with values in principal units

Let `R` be a local ring of residue characteristic `p`. A character of a finite group `G`
with values in `1 + 𝔪` has order dividing the `p`-part of the order of `G`. When `G` is cyclic
and `2 ≤ n < p`, there are `n` distinct such characters with trivial product exactly when
`p ∣ Nat.card G` and `R` contains a primitive `p`-th root of unity. This also applies to
coefficient rings with nilpotents.

For `G` the multiplicative group of a residue field, these tuples give the diagonal
characters used for Ihara avoidance in F. Calegari and D. Geraghty,
*Modularity lifting beyond the Taylor–Wiles method*, §9.1 and §9.5. The product condition
allows passage to the projective group. The principal-unit condition makes the
residual character trivial.
-/

public section

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {p n : ℕ} {G : Type*} [Group G]

/-- A principal-unit character of a finite group has order dividing the `p`-part of the
group order, where `p` is the residue characteristic. In residue characteristic zero, this
bound is `1`. -/
theorem MonoidHom.orderOf_dvd_ordProj_natCard_of_principalUnitGroup [Finite G]
    (χ : G →* (maximalIdeal R).principalUnitGroup) (p : ℕ)
    [CharP (ResidueField R) p] : orderOf χ ∣ ordProj[p] (Nat.card G) := by
  rw [orderOf_dvd_iff_pow_eq_one]
  refine MonoidHom.ext fun g ↦ Subtype.ext ?_
  rw [pow_apply, Subgroup.coe_pow, one_apply, Subgroup.coe_one,
    ← mem_rootsOfUnity,
    ← TauCeti.rootsOfUnity_inf_principalUnitGroup R p Nat.card_pos.ne']
  refine Subgroup.mem_inf.mpr ⟨?_, (χ g).property⟩
  rw [mem_rootsOfUnity, ← Subgroup.coe_pow, ← map_pow, pow_card_eq_one', map_one,
    Subgroup.coe_one]

/-- A principal-unit character is trivial if the residue characteristic does not divide
the group order. -/
theorem MonoidHom.eq_one_of_not_dvd_natCard_of_principalUnitGroup
    (χ : G →* (maximalIdeal R).principalUnitGroup)
    [CharP (ResidueField R) p] (h : ¬p ∣ Nat.card G) : χ = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (fun he ↦ h (he ▸ dvd_zero _))
  have hd := χ.orderOf_dvd_ordProj_natCard_of_principalUnitGroup p
  rw [orderOf_dvd_iff_pow_eq_one, Nat.factorization_eq_zero_of_not_dvd h, pow_zero, pow_one] at hd
  exact hd

/-- If `G` is cyclic of order divisible by `p`, a primitive `p`-th root of unity supplies
distinct principal-unit characters of trivial product for every rank less than `p`. -/
theorem IsPrimitiveRoot.exists_injective_principalUnitGroup_characters
    {ζ : R} [CharP (ResidueField R) p] (hζ : IsPrimitiveRoot ζ p)
    [IsCyclic G] (hd : p ∣ Nat.card G) (hn : n < p) :
    ∃ χ : Fin n → G →* (maximalIdeal R).principalUnitGroup,
      Function.Injective χ ∧ ∏ i, χ i = 1 := by
  have hp := CharP.char_prime_of_ne_zero (ResidueField R) (Nat.zero_lt_of_lt hn).ne'
  have : Fact p.Prime := ⟨hp⟩
  let u := (hζ.isUnit hp.ne_zero).unit
  have hu : u ∈ (maximalIdeal R).principalUnitGroup := by
    rw [Ideal.mem_principalUnitGroup, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    apply residue_eq_of_pow_eq p (k := 1)
    simp only [u, pow_one, one_pow, IsUnit.unit_spec, hζ.pow_eq_one]
  let v : (maximalIdeal R).principalUnitGroup := ⟨u, hu⟩
  have hv : orderOf v = p := by
    rw [← Subgroup.orderOf_coe, ← orderOf_units]
    exact IsPrimitiveRoot.iff_orderOf.mp hζ
  obtain ⟨ψ, g, hg⟩ := IsCyclic.exists_monoidHom_apply_eq_of_orderOf_dvd_natCard
    (G := G) (y := v) (hv ▸ hd)
  -- Use exponents n*i - ∑ j. This clears the denominator in the mean of the exponents.
  refine ⟨fun i ↦ (ψ ^ i.val) ^ n * (∏ j : Fin n, ψ ^ j.val)⁻¹, ?_, ?_⟩
  · intro i j hij
    have hcop : (orderOf v).Coprime n := by
      rw [hv, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_of_lt i.isLt) hn
    have he := DFunLike.congr_fun (mul_right_cancel hij) g
    simp only [pow_apply, hg, pow_right_comm _ _ n] at he
    apply Fin.ext
    refine pow_injOn_Iio_orderOf (x := v ^ n) ?_ ?_ he <;>
      rw [Set.mem_Iio, hcop.orderOf_pow, hv] <;> omega
  · dsimp only
    rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← mul_pow]
    exact (congrArg (· ^ n) (mul_inv_cancel (∏ i : Fin n, ψ ^ i.val))).trans (one_pow n)

/-- The precise obstruction to a tuple of distinct characters with trivial product.
For a finite cyclic group and `2 ≤ n < p`, one needs both a nontrivial `p`-quotient and a
primitive `p`-th root in the coefficients. -/
theorem TauCeti.exists_injective_principalUnitGroup_characters_iff
    (R G : Type*) [CommRing R] [IsLocalRing R] [Group G] [Finite G] [IsCyclic G]
    (p : ℕ) [CharP (ResidueField R) p] (hn : 2 ≤ n) (hnp : n < p) :
    (∃ χ : Fin n → G →* (maximalIdeal R).principalUnitGroup,
      Function.Injective χ ∧ ∏ i, χ i = 1) ↔
      p ∣ Nat.card G ∧ ∃ ζ : R, IsPrimitiveRoot ζ p := by
  refine ⟨?_, fun ⟨hd, ζ, hζ⟩ ↦ hζ.exists_injective_principalUnitGroup_characters hd hnp⟩
  rintro ⟨χ, hinj, -⟩
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i, hi⟩ := hinj.exists_ne 1
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hi
  let u := χ i g
  have hfin := (orderOf_map_dvd (χ i) g).trans (orderOf_dvd_natCard g)
  have hd : p ∣ orderOf u := by
    by_contra h
    have he := (Subgroup.zpowers u).subtype.eq_one_of_not_dvd_natCard_of_principalUnitGroup
      (p := p) (by rwa [Nat.card_zpowers])
    exact hg (DFunLike.congr_fun he ⟨u, Subgroup.mem_zpowers u⟩)
  let v := u ^ (orderOf u / p)
  refine ⟨hd.trans hfin, ((v : Rˣ) : R), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_units, Subgroup.orderOf_coe]
  exact orderOf_pow_orderOf_div (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hfin) hd
