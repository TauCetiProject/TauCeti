/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.SetTheory.Cardinal.Partition.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Partition relations for pairs and the size of a cardinal

Two colourings of pairs show that partition relations with large homogeneous sets force a cardinal
to be large.

* Split `κ` into fewer than `κ` pieces, each of fewer than `κ` points, and colour a pair by whether
  its points lie in the same piece. A homogeneous set lies in one piece or meets each piece at most
  once. So an infinite cardinal with `κ → (κ)²_2` is regular.
* Colour a pair of functions `μ → 2` by a point at which they differ. Three functions cannot differ
  pairwise at the same point. So `2 ^ μ → (3)²_μ` fails, and `κ → (3)²_μ` implies `2 ^ μ < κ`.

## Main results

* `Cardinal.PartitionRel.isRegular`: an infinite cardinal `κ` with `κ → (κ)²_2` is regular.
* `Cardinal.PartitionRel.two_power_lt`: `κ → (3)²_μ` implies `2 ^ μ < κ`.

## References

* A. Kanamori, *The Higher Infinite*, §7.
* T. Jech, *Set Theory*, Chapter 9.
-/

public section

universe u

open Cardinal Set TauCeti

namespace Cardinal

variable {κ μ : Cardinal.{u}}

/-- An infinite cardinal `κ` with `κ → (κ)²_2` is regular. -/
theorem PartitionRel.isRegular (h : PartitionRel κ κ 2 2) (hκ : ℵ₀ ≤ κ) : κ.IsRegular := by
  refine ⟨hκ, ?_⟩
  by_contra! hcof
  rw [← Ordinal.cof_toType] at hcof
  -- Map each point to a point above it in a cofinal set of fewer than `κ` points.
  obtain ⟨S, hS, hSκ⟩ := Order.exists_cof_eq κ.ord.ToType
  choose p hpS hp using hS
  classical
  obtain ⟨H, hH, hc⟩ := partitionRel_def.1 h κ.ord.ToType (ULift Bool) (by simp) (by simp)
    fun s ↦ ⟨decide (p (s 0) = p (s 1))⟩
  replace hc := (isHomogeneousOn_two_iff (f := fun x y ↦ ULift.up (decide (p x = p y)))).1 hc
  by_cases hex : ∃ x ∈ H, ∃ y ∈ H, x < y ∧ p x = p y
  · -- All of `H` lies below a single point of the cofinal set.
    obtain ⟨x, hx, y, hy, hxy, hpxy⟩ := hex
    have hsame : ∀ x' ∈ H, ∀ y' ∈ H, x' < y' → p x' = p y' := fun x' hx' y' hy' hlt ↦ by
      simpa [hpxy] using hc x hx y hy hxy x' hx' y' hy' hlt
    have hsub : H ⊆ Iic (p x) := fun z hz ↦ by
      rcases lt_trichotomy x z with hlt | rfl | hlt
      · exact (hp z).trans_eq (hsame x hx z hz hlt).symm
      · exact hp x
      · exact (hp z).trans_eq (hsame z hz x hx hlt)
    refine (hH.trans (mk_le_mk_of_subset hsub)).not_gt ?_
    simpa using mk_Iic_lt (p x) (by simp) (by simpa using hκ)
  · -- Distinct points of `H` lie below distinct points of the cofinal set.
    push Not at hex
    have hinj : InjOn p H := fun x hx y hy hxy ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hex x hx y hy hlt hxy
      · exact hex y hy x hx hlt hxy.symm
    have hle : #H ≤ #S := by
      rw [← mk_image_eq_of_injOn p H hinj]
      exact mk_le_mk_of_subset (image_subset_iff.2 fun x _ ↦ hpS x)
    exact (hH.trans hle).not_gt (hSκ.trans_lt hcof)

/-- If `κ → (3)²_μ` then `2 ^ μ < κ`; in other words `2 ^ μ → (3)²_μ` fails. -/
theorem PartitionRel.two_power_lt (h : PartitionRel κ 3 2 μ) : 2 ^ μ < κ := by
  by_contra! hle
  obtain ⟨M, rfl⟩ : ∃ M : Type u, #M = μ := ⟨μ.out, mk_out μ⟩
  obtain ⟨J, rfl⟩ : ∃ J : Type u, #J = κ := ⟨κ.out, mk_out κ⟩
  obtain ⟨F⟩ : Nonempty (J ↪ Set M) := (Cardinal.le_def _ _).1 (by simpa using hle)
  obtain ⟨_, _⟩ := exists_wellFoundedLT J
  -- Colour a pair by an element that belongs to exactly one of the corresponding subsets of `M`.
  have hex (s : Fin 2 ↪o J) : ∃ i, ¬ (i ∈ F (s 0) ↔ i ∈ F (s 1)) := by
    by_contra! hall
    exact (s.strictMono Fin.zero_lt_one).ne (F.injective (Set.ext hall))
  choose c hc using hex
  obtain ⟨H, hH, hhom⟩ := partitionRel_def.1 h J M rfl le_rfl c
  obtain ⟨s, hs⟩ := exists_orderEmbedding_fin_of_le_mk (n := 3) (by simpa using hH)
  -- The three pairs from an increasing triple in `H` get the same colour, which is impossible.
  have heq (i j : Fin 3) := isHomogeneousOn_def.1 hhom ((Fin.succAboveOrderEmb i).trans s)
    ((Fin.succAboveOrderEmb j).trans s) (fun _ ↦ hs _) fun _ ↦ hs _
  have h₀ := hc ((Fin.succAboveOrderEmb 0).trans s)
  have h₁ := hc ((Fin.succAboveOrderEmb 1).trans s)
  have h₂ := hc ((Fin.succAboveOrderEmb 2).trans s)
  rw [heq 0 2] at h₀
  rw [heq 1 2] at h₁
  have e₁ : Fin.succAbove (1 : Fin 3) 1 = 2 := by decide
  have e₂ : Fin.succAbove (2 : Fin 3) 0 = 0 := by decide
  have e₃ : Fin.succAbove (2 : Fin 3) 1 = 1 := by decide
  simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply, e₁, e₂, e₃,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove_ne_zero_zero,
    ne_eq, one_ne_zero, not_false_eq_true] at h₀ h₁ h₂
  tauto

end Cardinal
