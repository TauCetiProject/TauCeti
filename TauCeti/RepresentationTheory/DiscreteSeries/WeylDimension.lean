/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.NormSq

/-!
# Weyl's dimension formula as the inverse `K`-type norm of the compact form

For the sign vector `ε = 1` with all signs `+1`, the maximal compact subgroup `K_ε` of `U(ε)` is
the unitary group `U(n)`. This file identifies the square norm
`TauCeti.Fock.kTypeNormSq 1 w = ‖m_w‖²_K` of the product of principal minors of a weight `w`
with the inverse of the Weyl dimension of the dominant representative of `w`, by transporting
`TauCeti.integral_norm_principalMinorProd_sq` along the isomorphism `U(n) ≅ K_1`.

For a parameter `l : Fin n → ℤ` (injective, every entry of the parity of `n - 1`), write
`λ = l / 2` and `ρ` for the half sum of the positive roots for the order of `l`. With all signs
`+1` every root is compact, so the lowest `K`-type `TauCeti.lowestKType 1 l` is `λ - ρ`. Read in
the decreasing order of `l` it is dominant, since consecutive entries of `l` differ by at least
`2`, and the factors `λ_i - λ_j + j - i` of the Weyl dimension formula become `λ_i - λ_j`.
Hence

`‖m_{λ - ρ}‖⁻²_{U(n)} = dim(λ) = ∏_{l_b < l_a} (λ_a - λ_b) / ∏_{i < n} i!`.

## Main results

* `TauCeti.Fock.kTypeNormSq_one`: `‖m_w‖²_{K_1} = (weylDimension (dominantWeightOf w))⁻¹`.
* `TauCeti.weylDimension_dominantWeightOf_lowestKType_one`: the Weyl dimension of the lowest
  `K`-type for all signs `+1` is `∏_{l_b < l_a} (l_a - l_b) / 2` divided by `sf (n - 1)`.
* `TauCeti.DiscreteSeries.HasGap.inv_kTypeNormSq_one_lowestKType`: Weyl's dimension formula
  `‖m_{λ - ρ}‖⁻²_{U(n)} = dim(λ)` for a parameter `l` of any gap.

## References

* H. Weyl, *The classical groups*, Princeton University Press (1939), ch. VII.
* W. Fulton and J. Harris, *Representation theory*, Grad. Texts in Math. **129**, Springer
  (1991), Lectures 24–25.

## Provenance

These statements follow `New.weyl_dimension_formula`
(`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, proved here from `TauCeti.integral_norm_principalMinorProd_sq` and
`TauCeti.weylDimension_eq_prod_prod_div`.
-/

public section

open Finset Matrix MeasureTheory

namespace TauCeti

variable {n : ℕ}

section LowestKType

variable {l : Fin n → ℤ}

/-- For `l` strictly decreasing after the permutation `σ`, the indices with `l`-value below
`l (σ i)` are the images under `σ` of the indices after `i`. -/
private theorem filter_lt_eq_map_Ioi {σ : Equiv.Perm (Fin n)} (hσ : StrictAnti (l ∘ σ))
    (i : Fin n) : ({b | l b < l (σ i)} : Finset (Fin n)) = (Ioi i).map σ.toEmbedding := by
  ext b
  obtain ⟨j, rfl⟩ := σ.surjective b
  simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_apply_apply, mem_Ioi]
  exact hσ.lt_iff_gt

/-- For `l` strictly decreasing after the permutation `σ`, the indices with `l`-value above
`l (σ i)` are the images under `σ` of the indices before `i`. -/
private theorem filter_gt_eq_map_Iio {σ : Equiv.Perm (Fin n)} (hσ : StrictAnti (l ∘ σ))
    (i : Fin n) : ({b | l (σ i) < l b} : Finset (Fin n)) = (Iio i).map σ.toEmbedding := by
  ext b
  obtain ⟨j, rfl⟩ := σ.surjective b
  simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_apply_apply, mem_Iio]
  exact hσ.lt_iff_gt

/-- For all signs `+1`, twice the lowest `K`-type of an injective `l` with the parity of `n - 1`,
read in the decreasing order `σ` of `l`, is `l (σ i) - (n - 1) + 2 i`: the sum `2ρ` of all
positive roots is `n - 1 - 2 i` at the `i`-th largest entry, and every root is compact. -/
private theorem two_mul_lowestKType_one_apply {σ : Equiv.Perm (Fin n)} (hσ : StrictAnti (l ∘ σ))
    (hl : Function.Injective l) (hpar : ∀ a, Even (l a + n - 1)) (i : Fin n) :
    2 * lowestKType (1 : Fin n → ℤˣ) l (σ i) = l (σ i) - (n - 1) + 2 * i := by
  have hρ : twoRhoOn l (fun _ _ ↦ True) (σ i) = ((n : ℤ) - 1 - i) - i := by
    simp only [twoRhoOn_def, true_and, filter_lt_eq_map_Ioi hσ, filter_gt_eq_map_Iio hσ,
      card_map, Fin.card_Ioi, Fin.card_Iio]
    have := i.isLt
    omega
  have hc : twoRhoOn l (fun a b ↦ (1 : Fin n → ℤˣ) a = (1 : Fin n → ℤˣ) b) (σ i) =
      twoRhoOn l (fun _ _ ↦ True) (σ i) := by
    simp [twoRhoOn_def]
  have h := two_mul_lowestKType (1 : Fin n → ℤˣ) hl (σ i) (by simpa using hpar (σ i))
  rw [hc, hρ] at h
  rw [h]
  ring

/-- For all signs `+1` and `l` injective with the parity of `n - 1`, the lowest `K`-type read in
the decreasing order of `l` is dominant: consecutive entries of `l` differ by at least `2`. -/
private theorem antitone_lowestKType_one_comp {σ : Equiv.Perm (Fin n)} (hσ : StrictAnti (l ∘ σ))
    (hl : Function.Injective l) (hpar : ∀ a, Even (l a + n - 1)) :
    Antitone (lowestKType (1 : Fin n → ℤˣ) l ∘ σ) := by
  rcases n with _ | m
  · exact fun i ↦ i.elim0
  refine Fin.antitone_iff_succ_le.2 fun i ↦ ?_
  have h₁ := two_mul_lowestKType_one_apply hσ hl hpar i.succ
  have h₂ := two_mul_lowestKType_one_apply hσ hl hpar i.castSucc
  have hlt : l (σ i.succ) < l (σ i.castSucc) := hσ i.castSucc_lt_succ
  obtain ⟨a, ha⟩ := hpar (σ i.succ)
  obtain ⟨b, hb⟩ := hpar (σ i.castSucc)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h₁ h₂
  simp only [Function.comp_apply]
  omega

/-- **The Weyl dimension of the lowest `K`-type for the compact form.** For all signs `+1` and
`l : Fin n → ℤ` injective with every entry of the parity of `n - 1`, write `λ = l / 2`. The
lowest `K`-type is `λ - ρ` up to order, and its Weyl dimension is
`dim(λ) = ∏_{l b < l a} (λ_a - λ_b) / ∏_{i < n} i!`, where the denominator is the
superfactorial `sf (n - 1)`. -/
theorem weylDimension_dominantWeightOf_lowestKType_one (hl : Function.Injective l)
    (hpar : ∀ a, Even (l a + n - 1)) :
    (weylDimension (dominantWeightOf (lowestKType (1 : Fin n → ℤˣ) l)) : ℚ) =
      (∏ a, ∏ b with l b < l a, ((l a : ℚ) - l b) / 2) / ((n - 1).superFactorial : ℚ) := by
  set σ := dominantSort l
  have hσ : StrictAnti (l ∘ σ) :=
    (antitone_comp_dominantSort l).strictAnti_of_injective (hl.comp σ.injective)
  have hd : (dominantWeightOf (lowestKType (1 : Fin n → ℤˣ) l) : Fin n → ℤ) =
      lowestKType (1 : Fin n → ℤˣ) l ∘ σ :=
    coe_dominantWeightOf_eq_of_antitone (antitone_lowestKType_one_comp hσ hl hpar)
  have hfactor (i j : Fin n) :
      ((lowestKType (1 : Fin n → ℤˣ) l (σ i) : ℚ) - lowestKType (1 : Fin n → ℤˣ) l (σ j) +
        ((j : ℚ) - i)) = ((l (σ i) : ℚ) - l (σ j)) / 2 := by
    have h₁ : (2 * lowestKType (1 : Fin n → ℤˣ) l (σ i) : ℚ) = l (σ i) - (n - 1) + 2 * i := by
      exact_mod_cast two_mul_lowestKType_one_apply hσ hl hpar i
    have h₂ : (2 * lowestKType (1 : Fin n → ℤˣ) l (σ j) : ℚ) = l (σ j) - (n - 1) + 2 * j := by
      exact_mod_cast two_mul_lowestKType_one_apply hσ hl hpar j
    linear_combination (h₁ - h₂) / 2
  have hnum : (∏ a, ∏ b with l b < l a, ((l a : ℚ) - l b) / 2) =
      ∏ i, ∏ j ∈ Ioi i, ((l (σ i) : ℚ) - l (σ j)) / 2 := by
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [filter_lt_eq_map_Ioi hσ, prod_map]
    rfl
  rw [weylDimension_eq_prod_prod_div, hd, hnum, ← prod_Ioi_sub_eq_superFactorial ℚ n,
    ← prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, hfactor]

end LowestKType

namespace Fock

/-- For the sign vector with all signs `+1`, the maximal compact subgroup `K_ε` is the unitary
group `U(n)`: the inclusion `U(n) → GL_n(ℂ)` corestricted to `K_ε`. -/
private noncomputable def unitaryGroupToMaxCompactOne :
    Matrix.unitaryGroup (Fin n) ℂ →* maxCompact (1 : Fin n → ℤˣ) :=
  Unitary.toUnits.codRestrict _ fun u ↦ by
    have hone : signMatrix (1 : Fin n → ℤˣ) = 1 := by
      simp [signMatrix_eq_diagonal]
    have hu : Unitary.toUnits u ∈ unitarySubgroup (GL (Fin n) ℂ) := by
      rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Unitary.val_toUnits_apply]
      exact u.property
    refine (mem_maxCompact_iff _).2 ⟨?_, hu⟩
    rw [unitaryGroup, hone, Matrix.unitaryGroupOf_one]
    exact hu

private theorem continuous_unitaryGroupToMaxCompactOne :
    Continuous (unitaryGroupToMaxCompactOne (n := n)) :=
  Unitary.continuous_toUnits.subtype_mk _

private theorem bijective_unitaryGroupToMaxCompactOne :
    Function.Bijective (unitaryGroupToMaxCompactOne (n := n)) := by
  refine ⟨fun u v h ↦ Unitary.toUnits_injective (congrArg Subtype.val h), fun k ↦ ?_⟩
  have hk : ((k : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff _).1 k.property).2
  exact ⟨⟨_, hk⟩, Subtype.ext (Units.ext rfl)⟩

/-- **The `K`-type norm for the compact form is the inverse Weyl dimension.** For the sign vector
with all signs `+1`, `K_ε = U(n)`, and the square norm `‖m_w‖²_K` of the product of principal
minors of a weight `w` is the inverse of the Weyl dimension of the dominant representative
of `w`. -/
theorem kTypeNormSq_one (w : Fin n → ℤ) :
    kTypeNormSq (1 : Fin n → ℤˣ) w = (weylDimension (dominantWeightOf w) : ℝ)⁻¹ := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin n) ℂ) := ⟨rfl⟩
  rw [kTypeNormSq_def, ← integral_norm_principalMinorProd_sq w,
    ← integral_haarProb_comp_of_bijective unitaryGroupToMaxCompactOne
      continuous_unitaryGroupToMaxCompactOne bijective_unitaryGroupToMaxCompactOne]
  rfl

end Fock

/-- **Weyl's dimension formula for the compact form, as an inverse `K`-type norm.** For all signs
`+1` and a parameter `l` (of any gap), the inverse square norm `‖m_{λ - ρ}‖⁻²` on `K_ε = U(n)` of
the product of principal minors of the lowest `K`-type is the Weyl dimension
`dim(λ) = ∏_{l b < l a} (λ_a - λ_b) / ∏_{i < n} i!` of `λ = l / 2`, the denominator being the
superfactorial `sf (n - 1)`. -/
theorem DiscreteSeries.HasGap.inv_kTypeNormSq_one_lowestKType {gap : ℕ} {l : Fin n → ℤ}
    (hg : DiscreteSeries.HasGap gap (1 : Fin n → ℤˣ) l) :
    (Fock.kTypeNormSq (1 : Fin n → ℤˣ) (lowestKType (1 : Fin n → ℤˣ) l))⁻¹ =
      (∏ a, ∏ b with l b < l a, ((l a : ℝ) - l b) / 2) / ((n - 1).superFactorial : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ)
    (weylDimension_dominantWeightOf_lowestKType_one hg.injective
      (by simpa using hg.parity))
  push_cast at h
  rw [Fock.kTypeNormSq_one, inv_inv, h]

end TauCeti
