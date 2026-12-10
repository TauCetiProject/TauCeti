/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.RingTheory.Valuation.Ramification.Idx
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Algebraic.LinearIndependent
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.Orthogonality
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The fundamental inequality for one extension of a valuation

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`, with valuation
rings `𝒪_K ⊆ 𝒪_L`, residue fields `κ_K ⊆ κ_L` and value groups `Γ_K ⊆ Γ_L`. This file proves that
for `L / K` finite, the ramification index `e = [Γ_L : Γ_K]` (`Valuation.ramificationIdx`) and the
residue degree `f = [κ_L : κ_K]` satisfy `e · f ≤ [L : K]`; in particular `κ_L / κ_K` is finite.
For `L / K` algebraic, `Γ_L / Γ_K` is a torsion group and `κ_L / κ_K` is algebraic.

All of this comes from one independence statement. If the values of `x_i ∈ L` lie in pairwise
distinct cosets of `Γ_K` and the residues of `y_j ∈ 𝒪_L` are linearly independent over `κ_K`, then
the products `x_i y_j` are *valuation independent* over `K`: the valuation of `∑ c_{ij} x_i y_j`
is the largest valuation of the terms `c_{ij} x_i`. In particular they are linearly independent
over `K`, so there are at most `[L : K]` of them, which gives the bound.

## Main results

* `Valuation.HasExtension.map_sum_smul_eq_sup_of_linearIndependent_residue`: units of `𝒪_L` with
  residues linearly independent over `κ_K` are valuation independent over `K`.
* `Valuation.map_sum_mul_eq_sup_of_quotient_valueGroup`: if the values of the `x_i` lie in
  distinct cosets of `Γ_K` and each `z_i` has a value in `Γ_K`, then the valuation of `∑ x_i z_i`
  is the largest valuation of its terms.
* `Valuation.HasExtension.map_sum_smul_mul_eq_sup`: products of elements with values in distinct
  cosets of `Γ_K` with such units are valuation independent over `K`, and
  `Valuation.HasExtension.linearIndependent_mul_of_quotient_valueGroup` the resulting linear
  independence.
* `Valuation.HasExtension.finrank_residueField_le_finrank` and the instance
  `Valuation.HasExtension.finiteDimensional_residueField`: `[κ_L : κ_K] ≤ [L : K]`.
* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank`: the fundamental
  inequality `e · f ≤ [L : K]`.
* `Valuation.isMulTorsion_quotient_valueGroup` and the instance
  `Valuation.HasExtension.isAlgebraic_residueField`: for `L / K` algebraic, `Γ_L / Γ_K` is torsion
  and `κ_L / κ_K` is algebraic.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter VI, §8, no. 1.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §3.2.
-/

public section

open IsLocalRing Module MonoidWithZeroHom

namespace Valuation

section QuotientValueGroup

variable {K L Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

section Ring

variable [Ring L] [Algebra K L] (w : Valuation L Γ)

/-- **Sums over distinct cosets.** Let the values `w (x i) = g i` lie in pairwise distinct cosets
of the value group of `K`. If each `z i` has the value of an element of `K`, then the valuation of
`∑ x_i z_i` is the largest valuation of its terms. -/
theorem map_sum_mul_eq_sup_of_quotient_valueGroup {ι : Type*} {x : ι → L}
    {g : ι → w.valueGroup} (hg : ∀ i, w (x i) = ((g i : Γˣ) : Γ))
    (hinj : Function.Injective fun i ↦
      QuotientGroup.mk
        (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) (g i))
    (s : Finset ι) {z : ι → L} (hz : ∀ i ∈ s, ∃ a : K, w (z i) = w (algebraMap K L a)) :
    w (∑ i ∈ s, x i * z i) = s.sup fun i ↦ w (x i * z i) := by
  refine w.map_sum_eq_sup_of_ne s _ fun i hi j hj hij hi0 hj0 ↦ ?_
  obtain ⟨a, ha⟩ := hz i hi
  obtain ⟨b, hb⟩ := hz j hj
  have hval (i : ι) (a : K) (ha : w (z i) = w (algebraMap K L a)) :
      w (x i * z i) = w (a • x i) := by
    rw [map_mul, ha, Algebra.smul_def, map_mul, mul_comm]
  rw [hval i a ha] at hi0 ⊢
  rw [hval j b hb] at hj0 ⊢
  refine w.map_smul_ne_of_quotient_valueGroup hg hinj hij (fun h ↦ hi0 ?_) fun h ↦ hj0 ?_ <;>
    simp [h]

/-- **Values of algebraic elements are torsion modulo the base value group.** If `x ∈ L` is
algebraic over `K` with `w x = g`, then the class of `g` in `Γ_w / Γ_{w|_K}` has finite order. -/
theorem isOfFinOrder_mk_valueGroup_of_isAlgebraic {x : L} (hx : IsAlgebraic K x)
    {g : w.valueGroup} (hg : w x = ((g : Γˣ) : Γ)) :
    IsOfFinOrder (QuotientGroup.mk
      (s := ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) g) := by
  by_contra h
  rw [← injective_pow_iff_not_isOfFinOrder] at h
  -- The powers `x ^ i`, `i ≤ d`, have values in distinct cosets, so they are independent.
  obtain ⟨d, hd⟩ := hx.exists_card_le_of_linearIndependent_pow
  have hli : LinearIndependent K fun i : Fin (d + 1) ↦ x ^ (i : ℕ) :=
    w.linearIndependent_of_quotient_valueGroup (g := fun i : Fin (d + 1) ↦ g ^ (i : ℕ))
      (fun i ↦ by simp [hg]) fun i j hij ↦ Fin.ext (h (by simpa using hij))
  simpa using hd (fun i : Fin (d + 1) ↦ (i : ℕ)) hli

end Ring

variable [DivisionRing L] [Algebra K L] (w : Valuation L Γ)

/-- **In an algebraic extension the value-group quotient is torsion**: `Γ_w / Γ_{w|_K}` is a
torsion group. -/
theorem isMulTorsion_quotient_valueGroup [Algebra.IsAlgebraic K L] :
    IsMulTorsion
      (w.valueGroup ⧸ ((w.comap (algebraMap K L)).valueGroup).subgroupOf w.valueGroup) := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨x, hx⟩ : ∃ x : L, w x = ((g : Γˣ) : Γ) := by
    simpa only [coe_toMonoidWithZeroHom] using mem_valueGroup_iff.mp g.property
  exact w.isOfFinOrder_mk_valueGroup_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x) hx

end QuotientValueGroup

namespace HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

/-- A combination of elements of `𝒪_L` with residues linearly independent over `κ_K`, with
coefficients in `𝒪_K` one of which is a unit, is a unit of `𝒪_L`. -/
theorem isUnit_sum_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) {s : Finset ι}
    {d : ι → K₀} {k : ι} (hk : k ∈ s) (hdk : IsUnit (d k)) :
    IsUnit (∑ i ∈ s, algebraMap K₀ L₀ (d i) * y i) := by
  rw [← residue_ne_zero_iff_isUnit] at hdk ⊢
  intro h
  rw [map_sum] at h
  simp_rw [map_mul, ← algebraMap_residue_eq_residue_algebraMap, ← Algebra.smul_def] at h
  exact hdk (linearIndependent_iff'.mp hy s _ h k hk)

/-- **Units with independent residues are valuation independent.** If the residues of `y i ∈ 𝒪_L`
are linearly independent over `κ_K`, then the valuation of `∑ cᵢ yᵢ` is the largest valuation of
a coefficient `cᵢ ∈ K`. -/
theorem map_sum_smul_eq_sup_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) (s : Finset ι)
    (c : ι → K) :
    vL (∑ i ∈ s, c i • (y i : L)) = s.sup fun i ↦ vL (algebraMap K L (c i)) := by
  classical
  by_cases h : ∃ i ∈ s, c i ≠ 0
  swap
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, zero_smul], map_zero, eq_comm,
      ← nonpos_iff_eq_zero]
    exact Finset.sup_le fun i hi ↦ by simp [h i hi]
  -- Divide by a coefficient `c k` of largest valuation.
  obtain ⟨k, hks, hck, hdiv⟩ := vK.valuationSubring.exists_ne_zero_and_div_mem h
  have hle (i : ι) (hi : i ∈ s) : vL (algebraMap K L (c i)) ≤ vL (algebraMap K L (c k)) := by
    have := hdiv i hi
    rw [mem_valuationSubring_iff, map_div₀, div_le_one₀ (vK.pos_iff.mpr hck)] at this
    rwa [val_map_le_iff (vR := vK)]
  have hsup : (s.sup fun i ↦ vL (algebraMap K L (c i))) = vL (algebraMap K L (c k)) :=
    le_antisymm (Finset.sup_le hle) (Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hks)
  let d : s → K₀ := fun i ↦ ⟨c i / c k, hdiv i i.property⟩
  have hunit : IsUnit (∑ i : s, algebraMap K₀ L₀ (d i) * y i) :=
    isUnit_sum_of_linearIndependent_residue vK vL (hy.comp _ Subtype.val_injective)
      (Finset.mem_univ ⟨k, hks⟩) (by
        convert isUnit_one
        exact Subtype.ext (div_self hck))
  have hval := (valuationSubring.integers vL).isUnit_iff_valuation_eq_one.mp hunit
  have hsum : ∑ i ∈ s, c i • (y i : L) =
      algebraMap K L (c k) * algebraMap L₀ L (∑ i : s, algebraMap K₀ L₀ (d i) * y i) := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, ValuationSubring.algebraMap_apply, MulMemClass.coe_mul,
      coe_algebraMap_valuationSubring_eq, ← mul_assoc, ← map_mul]
    exact congrArg (algebraMap K L · * _) (mul_div_cancel₀ _ hck).symm
  rw [hsum, map_mul, hval, mul_one, hsup]

/-- **Units with independent residues are linearly independent.** If the residues of `y i ∈ 𝒪_L`
are linearly independent over `κ_K`, then the `y i` are linearly independent over `K`. -/
theorem linearIndependent_of_linearIndependent_residue {ι : Type*} {y : ι → L₀}
    (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    LinearIndependent K fun i ↦ (y i : L) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := map_sum_smul_eq_sup_of_linearIndependent_residue vK vL hy s c
  rw [hc, map_zero] at h
  have := Finset.le_sup (f := fun i ↦ vL (algebraMap K L (c i))) hi
  rwa [← h, nonpos_iff_eq_zero, Valuation.zero_iff, map_eq_zero] at this

/-- **Standard families are valuation independent.** Let the values `vL (x i) = g i` lie in
pairwise distinct cosets of the value group of `K`, and let the residues of `y j ∈ 𝒪_L` be linearly
independent over `κ_K`. Then the valuation of `∑ c_{ij} x_i y_j` is the largest valuation of the
terms `c_{ij} x_i`. -/
theorem map_sum_smul_mul_eq_sup {ι κ : Type*} {x : ι → L} {g : ι → vL.valueGroup}
    (hg : ∀ i, vL (x i) = ((g i : Γ₁ˣ) : Γ₁))
    (hinj : Function.Injective fun i ↦
      QuotientGroup.mk
        (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g i))
    {y : κ → L₀} (hy : LinearIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j))
    (t : Finset (ι × κ)) (c : ι × κ → K) :
    vL (∑ p ∈ t, c p • (x p.1 * y p.2)) = t.sup fun p ↦ vL (c p • x p.1) := by
  classical
  have hy1 (j : κ) : vL (y j : L) ≤ 1 := (y j).property
  refine le_antisymm (vL.map_sum_le fun p hp ↦ ?_) (Finset.sup_le fun p hp ↦ ?_)
  · rw [← smul_mul_assoc, map_mul]
    exact (mul_le_of_le_one_right' (hy1 _)).trans
      (Finset.le_sup (f := fun p ↦ vL (c p • x p.1)) hp)
  -- Group the sum by the first index: `∑ c_{ij} x_i y_j = ∑_i x_i z_i`.
  set S₁ := t.image Prod.fst
  set S₂ := t.image Prod.snd
  set C : ι × κ → K := fun p ↦ if p ∈ t then c p else 0
  set z : ι → L := fun i ↦ ∑ j ∈ S₂, C (i, j) • (y j : L)
  have hsum : ∑ p ∈ t, c p • (x p.1 * y p.2) = ∑ i ∈ S₁, x i * z i := by
    calc ∑ p ∈ t, c p • (x p.1 * y p.2) = ∑ p ∈ t, C p • (x p.1 * y p.2) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [C, hp]
      _ = ∑ p ∈ S₁ ×ˢ S₂, C p • (x p.1 * y p.2) :=
          Finset.sum_subset (fun p hp ↦ Finset.mem_product.mpr
            ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩) fun p _ hp ↦ by
              simp [C, hp]
      _ = ∑ i ∈ S₁, x i * z i := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_smul_comm _ _ _ |>.symm
  -- The valuation of `z i` is the largest valuation of its coefficients, a value of `K`.
  have hz (i : ι) : vL (z i) = S₂.sup fun j ↦ vL (algebraMap K L (C (i, j))) :=
    map_sum_smul_eq_sup_of_linearIndependent_residue vK vL hy S₂ _
  have hsup : vL (∑ i ∈ S₁, x i * z i) = S₁.sup fun i ↦ vL (x i * z i) := by
    refine vL.map_sum_mul_eq_sup_of_quotient_valueGroup hg hinj S₁ fun i _ ↦ ?_
    rcases S₂.eq_empty_or_nonempty with hS | hS
    · exact ⟨0, by simp [z, hS]⟩
    obtain ⟨j, -, hj⟩ := S₂.exists_mem_eq_sup hS fun j ↦ vL (algebraMap K L (C (i, j)))
    exact ⟨C (i, j), (hz i).trans hj⟩
  -- Each term `c_{ij} x_i` is bounded by the term `x_i z_i`.
  have hp1 : p.1 ∈ S₁ := Finset.mem_image_of_mem _ hp
  have hp2 : p.2 ∈ S₂ := Finset.mem_image_of_mem _ hp
  rw [hsum, hsup]
  refine le_trans ?_ (Finset.le_sup (f := fun i ↦ vL (x i * z i)) hp1)
  rw [map_mul, hz, Algebra.smul_def, map_mul, mul_comm]
  gcongr
  convert Finset.le_sup (f := fun j ↦ vL (algebraMap K L (C (p.1, j)))) hp2
  simp [C, hp]

/-- **Standard families are linearly independent.** If the values `vL (x i) = g i` lie in
pairwise distinct cosets of the value group of `K` and the residues of `y j ∈ 𝒪_L` are linearly
independent over `κ_K`, then the products `x i * y j` are linearly independent over `K`. -/
theorem linearIndependent_mul_of_quotient_valueGroup {ι κ : Type*} {x : ι → L}
    {g : ι → vL.valueGroup} (hg : ∀ i, vL (x i) = ((g i : Γ₁ˣ) : Γ₁))
    (hinj : Function.Injective fun i ↦
      QuotientGroup.mk
        (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g i))
    {y : κ → L₀} (hy : LinearIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j)) :
    LinearIndependent K fun p : ι × κ ↦ x p.1 * y p.2 := by
  rw [linearIndependent_iff']
  intro t c hc p hp
  have h := map_sum_smul_mul_eq_sup vK vL hg hinj hy t c
  rw [hc, map_zero] at h
  have := Finset.le_sup (f := fun p ↦ vL (c p • x p.1)) hp
  rwa [← h, nonpos_iff_eq_zero, Algebra.smul_def, map_mul, hg, mul_eq_zero,
    or_iff_left (Units.ne_zero _), Valuation.zero_iff, map_eq_zero] at this

section Finite

variable [FiniteDimensional K L]

/-- The residue extension of a finite extension has rank at most the degree. -/
theorem rank_residueField_le_finrank :
    Module.rank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L := by
  refine rank_le fun s hs ↦ ?_
  choose y hy using fun a : s ↦ residue_surjective (a : ResidueField L₀)
  have hli : LinearIndependent K fun a : s ↦ (y a : L) :=
    linearIndependent_of_linearIndependent_residue vK vL (by simpa [hy] using hs)
  simpa using hli.fintype_card_le_finrank

/-- The residue extension of a finite extension of valued fields is finite. -/
instance finiteDimensional_residueField :
    FiniteDimensional (ResidueField K₀) (ResidueField L₀) :=
  Module.finite_of_rank_le_nat (rank_residueField_le_finrank vK vL)

/-- **The residue degree is at most the degree**: `[κ_L : κ_K] ≤ [L : K]`. -/
theorem finrank_residueField_le_finrank :
    finrank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L :=
  finrank_le_of_rank_le (rank_residueField_le_finrank vK vL)

/-- **The fundamental inequality** for one extension of a valuation: the ramification index
`e = [Γ_L : Γ_K]` and the residue degree `f = [κ_L : κ_K]` satisfy `e · f ≤ [L : K]`. -/
theorem ramificationIdx_mul_finrank_residueField_le_finrank :
    vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L := by
  classical
  -- One element of `L` in each coset of the value group of `K` ...
  obtain ⟨x, hxli, hx⟩ := vL.exists_linearIndependent_quotient_valueGroup (K := K)
  choose g hg hgq using hx
  have := hxli.finite
  let _ := Fintype.ofFinite
    (vL.valueGroup ⧸ ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup)
  -- ... and lifts to `𝒪_L` of a basis of `κ_L` over `κ_K` ...
  let b := finBasis (ResidueField K₀) (ResidueField L₀)
  choose y hy using fun j ↦ residue_surjective (b j)
  -- ... give `e · f` linearly independent products.
  have hli := linearIndependent_mul_of_quotient_valueGroup vK vL hg
    (fun q₁ q₂ h ↦ by simpa only [hgq] using h) (y := y)
    (by simpa only [hy] using b.linearIndependent)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  rwa [ramificationIdx_def, Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end Finite

/-- **Residues of algebraic elements are algebraic.** If `y ∈ 𝒪_L` is algebraic over `K`, its
residue is algebraic over `κ_K`. -/
theorem isAlgebraic_residue {y : L₀} (hy : IsAlgebraic K (y : L)) :
    IsAlgebraic (ResidueField K₀) (residue L₀ y) := by
  by_contra h
  -- The powers of the residue are independent, hence so are the powers `y ^ i`, `i ≤ d`.
  obtain ⟨d, hd⟩ := hy.exists_card_le_of_linearIndependent_pow
  have hli : LinearIndependent K fun i : Fin (d + 1) ↦ ((y ^ (i : ℕ) : L₀) : L) :=
    linearIndependent_of_linearIndependent_residue vK vL (by
      simpa only [map_pow, Function.comp_def] using
        (Transcendental.linearIndependent_pow h).comp _ Fin.val_injective)
  simpa using hd (fun i : Fin (d + 1) ↦ (i : ℕ)) (by simpa using hli)

/-- The residue extension of an algebraic extension of valued fields is algebraic. -/
instance isAlgebraic_residueField [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (ResidueField K₀) (ResidueField L₀) where
  isAlgebraic a := by
    obtain ⟨y, rfl⟩ := residue_surjective a
    exact isAlgebraic_residue vK vL (Algebra.IsAlgebraic.isAlgebraic _)

end HasExtension

end Valuation
