/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.CharP.LocalRing
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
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

/-- Among the `m`-th roots of unity in a local ring of residue characteristic `p`, precisely
the roots of order dividing the `p`-part of `m` are principal units. -/
theorem IsLocalRing.rootsOfUnity_inf_principalUnitGroup (R : Type*) [CommRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] {m : ℕ} (hm : m ≠ 0) :
    rootsOfUnity m R ⊓ (maximalIdeal R).principalUnitGroup = rootsOfUnity (ordProj[p] m) R := by
  apply le_antisymm
  · -- The prime-to-p part of m acts injectively on principal units.
    rintro u ⟨hu, hmem⟩
    have hunit : IsUnit (ordCompl[p] m : R) := by
      rw [isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField R) p]
      exact Nat.not_dvd_ordCompl Fact.out hm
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
    intro u hu
    rw [Ideal.mem_principalUnitGroup, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact residue_eq_of_pow_eq p (k := m.factorization p)
      (((mem_rootsOfUnity' _ u).1 hu).trans (one_pow _).symm)

variable {R : Type*} [CommRing R] [IsLocalRing R] {p n : ℕ} {G : Type*} [Group G]

/-- A principal-unit character of a finite group has order dividing the `p`-part of the
group order, where `p` is the residue characteristic. -/
theorem MonoidHom.orderOf_dvd_ordProj_natCard_of_principalUnitGroup [Finite G]
    (χ : G →* (maximalIdeal R).principalUnitGroup) (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField R) p] : orderOf χ ∣ ordProj[p] (Nat.card G) := by
  rw [orderOf_dvd_iff_pow_eq_one]
  refine MonoidHom.ext fun g ↦ Subtype.ext ?_
  rw [pow_apply, Subgroup.coe_pow, one_apply, Subgroup.coe_one,
    ← mem_rootsOfUnity, ← rootsOfUnity_inf_principalUnitGroup R p Nat.card_pos.ne']
  refine Subgroup.mem_inf.mpr ⟨?_, (χ g).property⟩
  rw [mem_rootsOfUnity, ← Subgroup.coe_pow, ← map_pow, pow_card_eq_one', map_one,
    Subgroup.coe_one]

/-- In particular a principal-unit character of a group of order prime to the residue
characteristic is trivial. -/
theorem MonoidHom.eq_one_of_not_dvd_natCard_of_principalUnitGroup
    (χ : G →* (maximalIdeal R).principalUnitGroup) [Fact p.Prime]
    [CharP (ResidueField R) p] (h : ¬p ∣ Nat.card G) : χ = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (fun he ↦ h (he ▸ dvd_zero _))
  have hd := χ.orderOf_dvd_ordProj_natCard_of_principalUnitGroup p
  rw [orderOf_dvd_iff_pow_eq_one, Nat.factorization_eq_zero_of_not_dvd h, pow_zero, pow_one] at hd
  exact hd

/-- If `G` is cyclic of order divisible by `p`, a primitive `p`-th root of unity supplies
distinct principal-unit characters of trivial product for every rank less than `p`. -/
theorem IsPrimitiveRoot.exists_injective_principalUnitGroup_characters
    {ζ : R} [Fact p.Prime] [CharP (ResidueField R) p] (hζ : IsPrimitiveRoot ζ p)
    [IsCyclic G] (hd : p ∣ Nat.card G) (hn : n < p) :
    ∃ χ : Fin n → G →* (maximalIdeal R).principalUnitGroup,
      Function.Injective χ ∧ ∏ i, χ i = 1 := by
  have hp : p.Prime := Fact.out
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
theorem IsLocalRing.exists_injective_principalUnitGroup_characters_iff
    (R G : Type*) [CommRing R] [IsLocalRing R] [Group G] [Finite G] [IsCyclic G]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] (hn : 2 ≤ n) (hnp : n < p) :
    (∃ χ : Fin n → G →* (maximalIdeal R).principalUnitGroup,
      Function.Injective χ ∧ ∏ i, χ i = 1) ↔
      p ∣ Nat.card G ∧ ∃ ζ : R, IsPrimitiveRoot ζ p := by
  refine ⟨?_, fun ⟨hd, ζ, hζ⟩ ↦ hζ.exists_injective_principalUnitGroup_characters hd hnp⟩
  rintro ⟨χ, hinj, -⟩
  obtain ⟨i, hi⟩ : ∃ i, χ i ≠ 1 := by
    by_contra! h
    have := hinj ((h ⟨0, by omega⟩).trans (h ⟨1, by omega⟩).symm)
    simp at this
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hi
  let u := χ i g
  have hfin := (orderOf_map_dvd (χ i) g).trans (orderOf_dvd_natCard g)
  have hd : p ∣ orderOf u := by
    by_contra h
    have hunit : IsUnit (orderOf u : R) := by
      rwa [isUnit_natCast_iff_not_dvd, ringChar.eq (ResidueField R) p]
    apply hg
    apply Ideal.pow_injective_principalUnitGroup (ringJacobson_eq_maximalIdeal R).ge hunit
    exact (pow_orderOf_eq_one u).trans (one_pow _).symm
  let v := u ^ (orderOf u / p)
  refine ⟨hd.trans hfin, ((v : Rˣ) : R), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_units, Subgroup.orderOf_coe]
  exact orderOf_pow_orderOf_div (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hfin) hd
