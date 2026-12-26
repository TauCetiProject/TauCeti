/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Cyclic
public import TauCeti.Algebra.Order.BigOperators.ProperFace
public import TauCeti.LinearAlgebra.Dimension.LinearMap
public import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Order.BigOperators.ProductLoss

/-!
# Multiplicities of principal cyclic quotients

For an element `δ` acting on a finite-dimensional space `V`, the dimension of
`Hom(A / Aδ, V)` is controlled by how many independent left multiples of the
action of `δ` occur in the endomorphism algebra. These multiples form the range
of precomposition, `LinearMap.lcomp`.

When the dimension of `V` is a product of shifted weights, a lower bound for
this range on the orthant `α ≤ k` gives a proper-face bound for multiplicities
on *all* weights. On the infinite strips outside that orthant the product of
the truncated differences vanishes, so no rank hypothesis is needed there.

This is the dimension argument of Weibo Fu, *Sharp bounds for multiplicities
of Bianchi modular forms*, arXiv:2201.11190v2, Theorem 3.2, with the
small-coordinate strips included.

`TauCeti.finrank_linearMap_le_sum_finrank_linearMap_quotSpanSingleton` bounds the dimension of maps
out of a module by the sum of the principal cyclic Hom dimensions for a generating family.
`Module.IsTorsion'.exists_isProperFaceBound_finrank_linearMap` transfers proper-face bounds
for principal cyclic quotients by elements of a submonoid `S` to every finitely generated
`S`-torsion module. Its coefficients are independent of the weight, as in the torsion case
of Fu, §6, p. 23.
-/

public section

namespace TauCeti

open Finset LinearMap Module

section

open _root_.Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- If the generators `x i` of `M` satisfy `δ i • x i = 0`, the dimension of `M →ₗ[A] V`
over `K` is at most the sum of the dimensions of `(A ⧸ span A {δ i}) →ₗ[A] V`. -/
theorem finrank_linearMap_le_sum_finrank_linearMap_quotSpanSingleton
    (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module A V] [Module K V]
    [SMulCommClass A K V] [Module.Finite K V] {ι : Type*} [Fintype ι] {x : ι → M}
    (hx : span A (Set.range x) = ⊤) (δ : ι → A) (hδ : ∀ i, δ i • x i = 0) :
    finrank K (M →ₗ[A] V) ≤ ∑ i, finrank K ((A ⧸ span A {δ i}) →ₗ[A] V) := by
  let P (i) := ker (DistribSMul.toLinearMap K V (δ i))
  let ev : (M →ₗ[A] V) →ₗ[K] ∀ i, P i := LinearMap.pi fun i ↦
    (applyₗ' K (x i)).codRestrict (P i) fun f ↦ by
      simp [P, ← map_smul, hδ]
  have hinj : Function.Injective ev := fun f g hfg ↦
    LinearMap.ext_on_range hx fun i ↦ congrArg Subtype.val (congrFun hfg i)
  simp_rw [(quotSpanSingletonLinearMapEquivKer K V _).finrank_eq]
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (finrank_pi_fintype K)

end

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] (K : Type*) [Field K]

/-- A lower bound on the dimension of the space of left multiples of the action of
`δ` gives a multiplicity bound with one term for each omitted coordinate. -/
theorem finrank_linearMap_quotSpanSingleton_le (V : Type*) [AddCommGroup V] [Module K V]
    [Module A V] [SMulCommClass A K V] (δ : A) (k α : ι → ℕ)
    (hdim : finrank K V = ∏ i, (k i + 1))
    (hrank : α ≤ k → (∏ i, (k i + 1 - α i)) ^ 2 ≤
      finrank K (range (lcomp K V (DistribSMul.toLinearMap K V δ)))) :
    finrank K ((A ⧸ Submodule.span A {δ}) →ₗ[A] V) ≤
      2 * ∑ i, α i * ∏ j ∈ univ.erase i, (k j + 1) := by
  have hpos : 0 < finrank K V := hdim.symm ▸ prod_pos fun i _ ↦ Nat.succ_pos _
  have : FiniteDimensional K V := .of_finrank_pos hpos
  let f := DistribSMul.toLinearMap K V δ
  have h : (∏ i, (k i + 1 - α i)) ^ 2 ≤ finrank K (range f) * finrank K V := by
    by_cases hα : α ≤ k
    · exact (hrank hα).trans_eq (f.finrank_range_lcomp V)
    · obtain ⟨i, hi⟩ := not_forall.mp (mt Pi.le_def.mpr hα)
      rw [prod_eq_zero (mem_univ i) (by omega)]
      simp
  -- Multiply rank-nullity by `finrank K V` and compare with the product-loss bound.
  have hrn := f.finrank_range_add_finrank_ker
  have hloss := univ.prod_sq_le_prod_tsub_sq_add (fun i ↦ k i + 1) α
  rw [← hdim] at hloss
  rw [(Submodule.quotSpanSingletonLinearMapEquivKer K V δ).finrank_eq]
  nlinarith

/-- Rank estimates for every weight `k ≥ α` control the entire family of
cyclic multiplicities by the proper-face coefficients `2 α i` at the facets
omitting `i`. The bound can be taken over any linearly ordered commutative ring. -/
theorem isProperFaceBound_finrank_linearMap_quotSpanSingleton
    (R : Type*) [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (V : (ι → ℕ) → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module K (V k)]
    [∀ k, Module A (V k)] [∀ k, SMulCommClass A K (V k)]
    (δ : A) (α : ι → ℕ) (hdim : ∀ k, finrank K (V k) = ∏ i, (k i + 1))
    (hrank : ∀ k, α ≤ k → (∏ i, (k i + 1 - α i)) ^ 2 ≤
      finrank K (range (lcomp K (V k) (DistribSMul.toLinearMap K (V k) δ)))) :
    IsProperFaceBound (∑ i, Pi.single (univ.erase i) (2 * (α i : R)))
      (fun k ↦ (finrank K ((A ⧸ Submodule.span A {δ}) →ₗ[A] V k) : R)) := by
  rw [isProperFaceBound_iff]
  intro k
  rw [abs_of_nonneg (Nat.cast_nonneg _), properFaceSum_sum]
  refine (Nat.mono_cast
    (finrank_linearMap_quotSpanSingleton_le K (V k) δ k α (hdim k) (hrank k))).trans_eq ?_
  push_cast [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [properFaceSum_single, ite_eq_right (erase_ne_self.mpr (mem_univ i))]
  simp [mul_assoc]

end TauCeti

open TauCeti Module

/-- If the multiplicities of all principal cyclic quotients by elements of `S` have
proper-face bounds, so do those of any fixed finitely generated `S`-torsion module. The
coefficients can be taken nonnegative even if the original bounds have signed coefficients. -/
theorem Module.IsTorsion'.exists_isProperFaceBound_finrank_linearMap
    {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    {S : Submonoid A} (h : Module.IsTorsion' M S) (K : Type*) [DivisionRing K]
    (R : Type*) [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : (ι → ℕ) → Type*) [∀ k, AddCommGroup (V k)]
    [∀ k, Module K (V k)] [∀ k, Module A (V k)] [∀ k, SMulCommClass A K (V k)]
    [∀ k, Module.Finite K (V k)]
    (hb : ∀ a : S, ∃ c : Finset ι → R, IsProperFaceBound c
      (fun k ↦ (finrank K ((A ⧸ Submodule.span A {(a : A)}) →ₗ[A] V k) : R))) :
    ∃ c : Finset ι → R, (∀ s, 0 ≤ c s) ∧
      IsProperFaceBound c (fun k ↦ (finrank K (M →ₗ[A] V k) : R)) := by
  obtain ⟨n, x, δ, _, _, hx, hδ, _⟩ := h.exists_cyclic_filtration
  choose c hc using fun i ↦ hb (δ i)
  let d := ∑ i, c i
  refine ⟨fun s ↦ |d s|, fun s ↦ abs_nonneg _, ?_⟩
  apply IsProperFaceBound.mono (c := d) _ (fun s _ ↦ le_abs_self _)
  rw [isProperFaceBound_iff]
  intro k
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hle := finrank_linearMap_le_sum_finrank_linearMap_quotSpanSingleton K (V k) hx
    (fun i ↦ (δ i : A)) hδ
  refine (Nat.mono_cast hle).trans ?_
  rw [Nat.cast_sum]
  have hs := (IsProperFaceBound.sum (t := Finset.univ) (fun i _ ↦ hc i)).abs_le k
  rw [Finset.sum_apply] at hs
  exact (le_abs_self _).trans hs
