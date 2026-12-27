/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Reduction
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.Character.Spherical
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Brauer's theorem on heights

Let `O` be a Henselian local ring with residue field `k` of characteristic `p`, for instance a
complete discrete valuation ring, contained in a field `K` of characteristic zero, for instance its
field of fractions or an extension of it. Let `G` be a finite group and `B` a block of `O[G]`, with
idempotent `b` and defect group `D`, that is a defect group of the reduction of `b` in `k[G]`. Write
`|G|_p = p ^ a` and `|D| = p ^ d`, and `ν` for the `p`-adic valuation. **Brauer's theorem on
heights** says that `p ^ (a - d)` divides the degree `χ(1)` of every ordinary character
`χ ∈ Irr(B)`, and that, when `K` splits `G`, some `χ ∈ Irr(B)` has `ν(χ(1)) = a - d`. So the
*height* `ν(χ(1)) - (a - d)` of a character of `B` is a natural number, and over a splitting field
`B` has a character of height zero.

Both halves come from the block idempotent `b`, without decomposition numbers.

* The idempotent `b` is a relative trace `Tr_D^G(a)` with `a ∈ O[G]`. On a representation affording
  `χ ∈ Irr(B)` it acts as the identity, so `χ(1)` is `|G : D|` times the trace of `a`, which is
  integral over `O`. This half does not need `K` to split `G`.
* Let `Q` be a subgroup of `G` and `x` an element normalizing it. When `K` splits `G`,
  `|G : Q| ∑_{u ∈ Q} b_{xu} = ∑_{χ ∈ Irr(B)} χ(1) α_χ`, where `α_χ` is the average of `χ` over the
  coset `x⁻¹Q`, an algebraic integer. If `Q` is a `p`-group and `Br_Q` does not kill the reduction
  of `b`, there is an `x` centralizing `Q` with `b_x` a unit of `O`. Since `b` vanishes at the
  `p`-singular elements, `x` is `p`-regular, so that `xu` is `p`-singular for `1 ≠ u ∈ Q` and the
  sum on the left is `b_x`. Hence the largest power of `p` dividing all the `χ(1)` divides
  `|G : Q|`. For `Q = D` this is the second half.

The splitting hypothesis is needed in the second half. The block `(2 - r - r²)/3` of `ℤ₂[C₃]`, for
`C₃ = ⟨r⟩`, has defect group `1`, so `a - d = 0`, but its only character over `ℚ₂` has degree `2`.

## Main results

* `TauCeti.IsBlockIdempotent.ordProj_index_dvd_finrank` and
  `TauCeti.IsBlockIdempotent.ordProj_index_dvd_of_mem_blockCharacters`: the `p`-part of `|G : D|`
  divides the degree of every representation over `K` on which `b` acts as the identity, and of
  every character of the block.
* `TauCeti.exists_mem_blockCharacters_factorization_le`: when `K` splits `G`, if `Q` is a
  `p`-subgroup and `Br_Q` does not kill the reduction of a central idempotent `b`, some character
  `χ` of `b` has `ν(χ(1)) ≤ ν(|G : Q|)`.
* `TauCeti.IsBlockIdempotent.exists_mem_blockCharacters_factorization_eq`: when `K` splits `G`, some
  character `χ` of the block has `ν(χ(1)) = ν(|G : D|)`.
* `TauCeti.IsBlockIdempotent.brauer_height`: Brauer's theorem on heights, when `K` contains a
  primitive root of unity of order the exponent of `G`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Theorem 3.4, p. 18.
* G. Navarro, *Characters and Blocks of Finite Groups*, London Mathematical Society Lecture Note
  Series 250, Cambridge University Press, 1998, Chapter 3.
-/

public section

open CategoryTheory IsLocalRing MonoidAlgebra

namespace TauCeti

variable {O K G : Type*} [CommRing O] [IsLocalRing O] [Field K] [CharZero K] [Algebra O K]
  [FaithfulSMul O K] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p]
  {b : Subalgebra.center O O[G]}

/-! ### The degrees of a block are divisible by the `p`-part of the index of a defect group -/

namespace IsBlockIdempotent

variable [HenselianRing O (maximalIdeal O)] {D : Subgroup G}

/-- **Brauer's theorem on heights, divisibility.** Let `D` be a defect group of a block of `O[G]`
with idempotent `b`. The `p`-part of `|G : D|` divides the degree of every representation of `G`
over `K` on which `b` acts as the identity. The field `K` need not split `G`. -/
theorem ordProj_index_dvd_finrank (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup (ResidueField O) p (centerMapRingHom G (residue O) b : (ResidueField O)[G])
      D) {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1) :
    ordProj[p] D.index ∣ Module.finrank K V := by
  let _ := Fintype.ofFinite G
  have hpr : p.Prime := Fact.out
  have hp : ¬IsUnit (p : O) :=
    (mem_maximalIdeal _).1 ((charP_residueField_iff hpr).1 inferInstance)
  have hi : D.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨a, ha⟩ := hb.exists_finrank_eq_index_mul_trace (maximalIdeal O) residue_surjective
    ker_residue hD hρ
  refine ordProj_dvd_of_isIntegral_natCast_div (A := O) (L := K) hpr hp ?_
  -- the quotient is the trace of `a ∈ O[G]`, which is integral over `O`
  have h := ρ.trace_mul_asAlgebraHom_eq_sum (mapRingHom G (algebraMap O K) a) 1
  simp only [map_one, one_mul, coeff_mapRingHom, smul_eq_mul] at h
  rw [ha, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hi), h]
  exact IsIntegral.sum _ fun g _ ↦ isIntegral_algebraMap.mul
    (ρ.isIntegral_char Nat.card_pos.ne' (pow_card_eq_one' (x := g))).tower_top

/-- **Brauer's theorem on heights, divisibility**, for characters: the `p`-part of the index of a
defect group divides the degree of every ordinary character of the block. The field `K` need not
split `G`. -/
theorem ordProj_index_dvd_of_mem_blockCharacters (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup (ResidueField O) p (centerMapRingHom G (residue O) b : (ResidueField O)[G])
      D) {χ : G → K} (hχ : χ ∈ blockCharacters K (b : O[G])) {n : ℕ} (hn : χ 1 = n) :
    ordProj[p] D.index ∣ n := by
  obtain ⟨m, ρ, -, rfl, hρ⟩ := mem_blockCharacters_iff.1 hχ
  obtain rfl : Module.finrank K (Fin m → K) = n :=
    Nat.cast_injective (R := K) (ρ.char_one.symm.trans hn)
  exact hb.ordProj_index_dvd_finrank hD hρ

end IsBlockIdempotent

/-! ### A character whose degree has a small `p`-part -/

omit [IsLocalRing O] [FaithfulSMul O K] in
/-- **Coset sums of the coefficients of a central idempotent.** Over a field that splits `G`,
`|G : H|` times the sum of the coefficients of `b` over the coset `xH` is the sum over the
characters `χ` of `b` of `χ(1)` times the average of `χ` over the inverses of the elements of
`xH`. -/
private theorem index_mul_sum_coeff_eq_finsum
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) (hb : IsIdempotentElem b)
    (H : Subgroup G) [Fintype H] (x : G) :
    H.index * algebraMap O K (∑ u : H, (b : O[G]).coeff (x * u)) =
      ∑ᶠ χ ∈ blockCharacters K (b : O[G]),
        χ 1 * ((Fintype.card H : K)⁻¹ * ∑ u : H, χ (x * u)⁻¹) := by
  have hi : (H.index : K) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  simp only [map_sum, algebraMap_coeff_eq_finsum_blockCharacters hK hb,
    finsum_mem_eq_finite_toFinset_sum _ (finite_blockCharacters (b := (b : O[G]))),
    ← H.card_mul_index, Nat.card_eq_fintype_card, ← Finset.mul_sum]
  rw [Finset.sum_comm, Nat.cast_mul, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hi,
    one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]

omit [CharP (ResidueField O) p] in
/-- If `Br_Q` does not kill the reduction of a central idempotent `b`, for a `p`-subgroup `Q`, there
is an element `x` centralizing `Q` at which the coefficient of `b` is a unit, and this coefficient
is the sum of those of `b` over the coset `xQ`: `x` is `p`-regular, the other elements of `xQ` are
not, and `b` vanishes at them. -/
private theorem exists_mem_centralizer_isUnit_coeff [IsDomain O] (hp : ¬IsUnit (p : O))
    (hb : IsIdempotentElem b) {Q : Subgroup G} [Fintype Q] (hQ : IsPGroup p Q)
    (hbQ : brauerProjection Q (centerMapRingHom G (residue O) b : (ResidueField O)[G]) ≠ 0) :
    ∃ x ∈ Subgroup.centralizer (Q : Set G), IsUnit ((b : O[G]).coeff x) ∧
      ∑ u : Q, (b : O[G]).coeff (x * u) = (b : O[G]).coeff x := by
  have hvan {g : G} (hg : p ∣ orderOf g) : (b : O[G]).coeff g = 0 :=
    hb.coeff_eq_zero_of_dvd_orderOf hp hg
  rw [Ne, brauerProjection_eq_zero_iff] at hbQ
  push Not at hbQ
  obtain ⟨x, hx, hbx⟩ := hbQ
  rw [coe_centerMapRingHom, coeff_mapRingHom, residue_ne_zero_iff_isUnit] at hbx
  refine ⟨x, hx, hbx, ?_⟩
  rw [Fintype.sum_eq_single 1 fun u hu ↦ hvan ?_, OneMemClass.coe_one, mul_one]
  -- `p` divides the order of `u`, which divides the product of the orders of `x` and `x u`
  have hcomm : Commute x u := (Subgroup.mem_centralizer_iff.1 hx u u.property).symm
  have hu' : p ∣ orderOf (u : G) := Subgroup.orderOf_coe u ▸ hQ.dvd_orderOf hu
  exact ((Fact.out : p.Prime).dvd_mul.1 ((hu'.trans hcomm.orderOf_dvd_lcm_mul).trans
    (Nat.lcm_dvd_mul _ _))).resolve_left fun h ↦ hbx.ne_zero (hvan h)

/-- **A character whose degree has a small `p`-part.** Let `K` split `G`, let `b` be a central
idempotent of `O[G]` and `Q` a `p`-subgroup of `G` such that `Br_Q` does not kill the reduction of
`b`. Then some character `χ` of `b` has `ν(χ(1)) ≤ ν(|G : Q|)`, for `ν` the `p`-adic valuation. -/
theorem exists_mem_blockCharacters_factorization_le
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) (hb : IsIdempotentElem b)
    {Q : Subgroup G} (hQ : IsPGroup p Q)
    (hbQ : brauerProjection Q (centerMapRingHom G (residue O) b : (ResidueField O)[G]) ≠ 0) :
    ∃ χ ∈ blockCharacters K (b : O[G]), ∃ n : ℕ, χ 1 = n ∧
      n.factorization p ≤ Q.index.factorization p := by
  let _ := Fintype.ofFinite Q
  have : IsDomain O := (FaithfulSMul.algebraMap_injective O K).isDomain
  have hpr : p.Prime := Fact.out
  have hp : ¬IsUnit (p : O) :=
    (mem_maximalIdeal _).1 ((charP_residueField_iff hpr).1 inferInstance)
  obtain ⟨x, hx, ⟨v, hv⟩, hsum⟩ := exists_mem_centralizer_isUnit_coeff hp hb hQ hbQ
  -- otherwise every degree is divisible by `q = p ^ (ν(|G : Q|) + 1)`, and the formula for the
  -- coset sums shows that `|G : Q| b_x / q` is integral over `O`
  by_contra! h
  set q : ℕ := p ^ (Q.index.factorization p + 1)
  have hq : (q : K) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hpr.ne_zero)
  have hint : IsIntegral O (Q.index * algebraMap O K ((b : O[G]).coeff x) / q) := by
    rw [← hsum, index_mul_sum_coeff_eq_finsum hK hb]
    refine finsum_mem_induction (fun y : K ↦ IsIntegral O (y / q))
      (by simpa using isIntegral_zero) (fun y z hy hz ↦ by simpa only [add_div] using hy.add hz)
      fun χ hχ ↦ ?_
    obtain ⟨n, ρ, hρ, rfl, -⟩ := mem_blockCharacters_iff.1 hχ
    have := hρ.nontrivial
    obtain ⟨c, hc⟩ : q ∣ Module.finrank K (Fin n → K) :=
      (hpr.pow_dvd_iff_le_factorization Module.finrank_pos.ne').2 (h _ hχ _ ρ.char_one)
    rw [← ρ.sphericalFunction_inv, ρ.char_one, hc, Nat.cast_mul, mul_assoc,
      mul_div_cancel_left₀ _ hq]
    exact (isIntegral_natCast ..).mul (ρ.isIntegral_sphericalFunction_of_mem_normalizer Q
      (inv_mem (Subgroup.centralizer_le_normalizer _ hx)) (isOfFinOrder_of_finite _)).tower_top
  -- `b_x` is a unit of `O`, so `|G : Q| / q` is integral over `O` too, and `q` divides `|G : Q|`
  have hdvd : ordProj[p] q ∣ Q.index := by
    refine ordProj_dvd_of_isIntegral_natCast_div (A := O) (L := K) hpr hp ?_
    have hvK : algebraMap O K v * algebraMap O K ↑v⁻¹ = 1 := by rw [← map_mul, v.mul_inv, map_one]
    have h' := hint.mul (isIntegral_algebraMap (x := (↑v⁻¹ : O)))
    rwa [← hv, div_mul_eq_mul_div, mul_assoc, hvK, mul_one] at h'
  rw [hpr.factorization_pow, Finsupp.single_eq_same,
    hpr.pow_dvd_iff_le_factorization Subgroup.FiniteIndex.index_ne_zero] at hdvd
  omega

/-! ### Brauer's theorem on heights -/

namespace IsBlockIdempotent

variable [HenselianRing O (maximalIdeal O)] {D : Subgroup G}

/-- **Brauer's theorem on heights, existence of a character of height zero.** Let `K` split `G`, and
let `D` be a defect group of a block of `O[G]`. Some ordinary character `χ` of the block has
`ν(χ(1)) = ν(|G : D|)`, for `ν` the `p`-adic valuation. -/
theorem exists_mem_blockCharacters_factorization_eq
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup (ResidueField O) p (centerMapRingHom G (residue O) b : (ResidueField O)[G])
      D) :
    ∃ χ ∈ blockCharacters K (b : O[G]), ∃ n : ℕ, χ 1 = n ∧
      n.factorization p = D.index.factorization p := by
  obtain ⟨χ, hχ, n, hn, hle⟩ := exists_mem_blockCharacters_factorization_le hK hb.isIdempotentElem
    hD.isPGroup hD.brauerProjection_ne_zero
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact apply_one_ne_zero_of_mem_irreducibleCharacters
      (blockCharacters_subset_irreducibleCharacters K _ hχ) (by simpa using hn)
  exact ⟨χ, hχ, n, hn, hle.antisymm <| ((Fact.out : p.Prime).pow_dvd_iff_le_factorization hn0).1 <|
    hb.ordProj_index_dvd_of_mem_blockCharacters hD hχ hn⟩

/-- **Brauer's theorem on heights** (Martínez, Theorem 3.4, p. 18). Let `O` be a Henselian local
ring with residue field of characteristic `p`, for instance a complete discrete valuation ring,
contained in a field `K` of characteristic zero that contains a primitive root of unity of order the
exponent of `G`. Let `D` be a defect group of a block of `O[G]`, `|G|_p = p ^ a` and `|D| = p ^ d`.
Then `p ^ (a - d)` divides the degree of every ordinary character of the block, and is the exact
power of `p` dividing the degree of one of them. -/
theorem brauer_height {ζ : K} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup (ResidueField O) p (centerMapRingHom G (residue O) b : (ResidueField O)[G])
      D) :
    (∀ χ ∈ blockCharacters K (b : O[G]), ∃ n : ℕ, χ 1 = n ∧
      p ^ (padicValNat p (Nat.card G) - padicValNat p (Nat.card D)) ∣ n) ∧
    ∃ χ ∈ blockCharacters K (b : O[G]), ∃ n : ℕ, χ 1 = n ∧
      padicValNat p n = padicValNat p (Nat.card G) - padicValNat p (Nat.card D) := by
  have hpr : p.Prime := Fact.out
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hi : D.index.factorization p = padicValNat p (Nat.card G) - padicValNat p (Nat.card D) := by
    have hbk := (bijOn_centerMapRingHom_isBlockIdempotent (maximalIdeal O) residue_surjective
      ker_residue).mapsTo hb
    rw [hbk.factorization_index_eq_sub_blockDefect hD, ← Nat.factorization_eq_padicValNat _ hpr,
      ← Nat.factorization_eq_padicValNat _ hpr, hbk.card_eq_pow_blockDefect hD,
      Nat.factorization_pow_self hpr]
  refine ⟨fun χ hχ ↦ ?_, ?_⟩
  · obtain ⟨m, ρ, -, rfl, -⟩ := mem_blockCharacters_iff.1 hχ
    exact ⟨_, ρ.char_one, hi ▸ hb.ordProj_index_dvd_of_mem_blockCharacters hD hχ ρ.char_one⟩
  · obtain ⟨χ, hχ, n, hn, h⟩ := hb.exists_mem_blockCharacters_factorization_eq
      (fun V _ ↦ finrank_end_eq_one_of_isPrimitiveRoot hζ dvd_rfl V) hD
    exact ⟨χ, hχ, n, hn, by rw [← Nat.factorization_eq_padicValNat _ hpr, h, hi]⟩

end IsBlockIdempotent

end TauCeti
