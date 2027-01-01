/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Grading
public import TauCeti.Algebra.Ring.NegOnePow

/-!
# Homotopies between supported products

Let `n, n' : S₁ → S₂ → S₀ → R` be two supported product kernels on the same generators, with
products `⋆` and `⋆'` of completed combinations (`TauCeti.NovikovModule.kernelProduct`), and let
`δ₁`, `δ₂`, `δ₀` be supported kernels on the generators of the two inputs and the output. Grade the
first input by `d₁ : S₁ → ℤ`. A third product kernel `k`, with operation `h`, is a homotopy between
the two products if

`a ⋆' b - a ⋆ b = δ₀ h(a, b) + h(δ₁ a, b) + (-1)^i h(a, δ₂ b)`

for every completed combination `a` of degree `i` and every completed combination `b`. This file
shows that this equation between completed sums is equivalent to the identity

`n'(p₁, p₂, p₀) - n(p₁, p₂, p₀) = ∑ k(p₁, p₂, p) δ₀(p, p₀) + ∑ δ₁(p₁, p) k(p, p₂, p₀)
  + (-1)^(d₁ p₁) ∑ δ₂(p₂, p) k(p₁, p, p₀)`

between kernels (`TauCeti.NovikovModule.forall_kernelProduct_sub_kernelProduct_eq_add_iff`).

In Floer theory `⋆` and `⋆'` are the pair-of-pants products for two choices of data with the same
ends, `k` counts the isolated solutions along a path between the two choices, and the identity
between kernels is the count of the boundary points of the one-dimensional space of solutions along
the path. For products with different inputs and outputs, compared through continuation maps, the
implication from kernels to completed combinations is
`TauCeti.NovikovModule.kernelMap_kernelProduct_sub_kernelProduct_kernelMap_of_mem_gradeBy`.

## Main results

* `TauCeti.NovikovModule.kernelProduct_sub_kernelProduct_eq_add`: the homotopy equation on completed
  combinations, from the identity between kernels.
* `TauCeti.NovikovModule.forall_kernelProduct_sub_kernelProduct_eq_add_iff`: the two are equivalent.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the invariance of the operations under homotopies of the data.
-/

public section

noncomputable section

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ S₀ : Type*} [CommRing R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}
  {C C' D C₁ C₂ C₀ : ℝ} {n n' k : S₁ → S₂ → S₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
  (hn' : ∀ p₁ p₂ p₀, n' p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C')
  (hfin' : ∀ p₁ p₂, n' p₁ p₂ ∈ NovikovModule R F₀)
  (hk : ∀ p₁ p₂ p₀, k p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + D)
  (hkfin : ∀ p₁ p₂, k p₁ p₂ ∈ NovikovModule R F₀)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  {δ₀ : S₀ → S₀ → R} (hδ₀ : ∀ p q, δ₀ p q ≠ 0 → F₀ q ≤ F₀ p + C₀)
  (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)
  {d₁ : S₁ → ℤ}

/-- **The homotopy equation between two products.** Suppose that the product kernels `n`, `n'` and
`k` and the kernels `δ₁`, `δ₂`, `δ₀` satisfy the identity
`n' - n = k ∘ δ₀ + δ₁ ∘ k + (-1)^(d₁) (δ₂ ∘ k)` between composite kernels. Then for a completed
combination `a` of degree `i` and any completed combination `b`, the products `⋆` and `⋆'` of `n`
and `n'` and the operation `h` of `k` satisfy
`a ⋆' b - a ⋆ b = δ₀ h(a, b) + h(δ₁ a, b) + (-1)^i h(a, δ₂ b)`. -/
theorem kernelProduct_sub_kernelProduct_eq_add
    (hL : ∀ p₁ p₂ p₀, n' p₁ p₂ p₀ - n p₁ p₂ p₀ = kernelComp (k p₁) δ₀ p₂ p₀ +
      (kernelComp δ₁ (fun p ↦ k p p₂) p₁ p₀ +
        negOnePowCast R (d₁ p₁) * kernelComp δ₂ (k p₁) p₂ p₀))
    {i : ℤ} {a : NovikovModule R F₁} (ha : a ∈ gradeBy R F₁ d₁ i) (b : NovikovModule R F₂) :
    kernelProduct hn' hfin' a b - kernelProduct hn hfin a b =
      kernelMap hδ₀ hδ₀fin (kernelProduct hk hkfin a b) +
        (kernelProduct hk hkfin (kernelMap hδ₁ hδ₁fin a) b +
          negOnePowCast R i • kernelProduct hk hkfin a (kernelMap hδ₂ hδ₂fin b)) := by
  -- The potential bound of `k`, regrouped with one input generator fixed.
  have hk₁ (p₂ : S₂) (p : S₁) (p₀ : S₀) (hp : k p p₂ p₀ ≠ 0) : F₀ p₀ ≤ F₁ p + (F₂ p₂ + D) := by
    linarith [hk p p₂ p₀ hp]
  have hk₂ (p₁ : S₁) (p : S₂) (p₀ : S₀) (hp : k p₁ p p₀ ≠ 0) : F₀ p₀ ≤ F₂ p + (F₁ p₁ + D) := by
    linarith [hk p₁ p p₀ hp]
  -- The three composite kernels are supported, so each term is a product of a composite kernel.
  have h₀ (p₁ : S₁) (p₂ : S₂) (p₀ : S₀) (h : kernelComp (k p₁) δ₀ p₂ p₀ ≠ 0) :
      F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + (D + C₀) := by
    linarith [potential_le_of_kernelComp_ne_zero (hk p₁ p₂) (hδ₀ · p₀) h]
  have h₁ (p₃ : S₁) (p₂ : S₂) (p₀ : S₀) (h : kernelComp δ₁ (fun p ↦ k p p₂) p₃ p₀ ≠ 0) :
      F₀ p₀ ≤ F₁ p₃ + F₂ p₂ + (C₁ + D) := by
    linarith [potential_le_of_kernelComp_ne_zero (hδ₁ p₃) (fun p hp ↦ hk₁ p₂ p p₀ hp) h]
  have h₂ (p₁ : S₁) (p₃ : S₂) (p₀ : S₀) (h : kernelComp δ₂ (k p₁) p₃ p₀ ≠ 0) :
      F₀ p₀ ≤ F₁ p₁ + F₂ p₃ + (C₂ + D) := by
    linarith [potential_le_of_kernelComp_ne_zero (hδ₂ p₃) (fun p hp ↦ hk₂ p₁ p p₀ hp) h]
  rw [kernelMap_kernelProduct hk hkfin hδ₀ hδ₀fin h₀
      fun p₁ p₂ ↦ kernelComp_mem hδ₀ hδ₀fin (hkfin p₁ p₂),
    kernelProduct_kernelMap_left hk hkfin hδ₁ hδ₁fin h₁
      fun p₃ p₂ ↦ kernelComp_mem (hk₁ p₂) (hkfin · p₂) (hδ₁fin p₃),
    kernelProduct_kernelMap_right hk hkfin hδ₂ hδ₂fin h₂
      fun p₁ p₃ ↦ kernelComp_mem (hk₂ p₁) (hkfin p₁) (hδ₂fin p₃)]
  ext p₀
  -- Compare the sums over pairs of generators term by term.
  have hs : (Function.support fun q : S₁ × S₂ ↦ negOnePowCast R i •
      (a.val q.1 * b.val q.2 * kernelComp δ₂ (k q.1) q.2 p₀)).Finite :=
    (finite_support_mul_kernel h₂ a b p₀).subset fun _ hq ↦ right_ne_zero_of_smul hq
  have hs' := ((finite_support_mul_kernel h₁ a b p₀).union hs).subset (Function.support_add _ _)
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, kernelProduct_apply_val]
  rw [← finsum_sub_distrib (finite_support_mul_kernel hn' a b p₀)
      (finite_support_mul_kernel hn a b p₀),
    smul_finsum' _ (finite_support_mul_kernel h₂ a b p₀),
    ← finsum_add_distrib (finite_support_mul_kernel h₁ a b p₀) hs,
    ← finsum_add_distrib (finite_support_mul_kernel h₀ a b p₀) hs']
  refine finsum_congr fun q ↦ ?_
  by_cases hq : a.val q.1 = 0
  · simp [hq]
  · rw [← mul_sub, hL, mem_gradeBy_iff.1 ha q.1 hq, smul_eq_mul]
    ring

/-- **The homotopy equation between two products is an identity between kernels.** The equation
`a ⋆' b - a ⋆ b = δ₀ h(a, b) + h(δ₁ a, b) + (-1)^i h(a, δ₂ b)` holds for all completed combinations
`a` of any degree `i` and all completed combinations `b` exactly when the kernels satisfy the
identity of `TauCeti.NovikovModule.kernelProduct_sub_kernelProduct_eq_add`: the coefficients of the
equation at a pair of generators are the two sides of the identity. -/
theorem forall_kernelProduct_sub_kernelProduct_eq_add_iff :
    (∀ (i : ℤ), ∀ a ∈ gradeBy R F₁ d₁ i, ∀ b : NovikovModule R F₂,
      kernelProduct hn' hfin' a b - kernelProduct hn hfin a b =
        kernelMap hδ₀ hδ₀fin (kernelProduct hk hkfin a b) +
          (kernelProduct hk hkfin (kernelMap hδ₁ hδ₁fin a) b +
            negOnePowCast R i • kernelProduct hk hkfin a (kernelMap hδ₂ hδ₂fin b))) ↔
      ∀ p₁ p₂ p₀, n' p₁ p₂ p₀ - n p₁ p₂ p₀ = kernelComp (k p₁) δ₀ p₂ p₀ +
        (kernelComp δ₁ (fun p ↦ k p p₂) p₁ p₀ +
          negOnePowCast R (d₁ p₁) * kernelComp δ₂ (k p₁) p₂ p₀) := by
  classical
  refine ⟨fun h p₁ p₂ p₀ ↦ ?_, fun hL _ _ ha b ↦
    kernelProduct_sub_kernelProduct_eq_add hn hfin hn' hfin' hk hkfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₀
      hδ₀fin hL ha b⟩
  have := congrFun (congrArg Subtype.val (h (d₁ p₁) (ofFinsupp F₁ (Finsupp.single p₁ 1))
    (by rw [ofFinsupp_single]; exact single_mem_gradeBy d₁ p₁ 1)
    (ofFinsupp F₂ (Finsupp.single p₂ 1)))) p₀
  -- Evaluate the maps at generators first, and then the remaining map at the operation of `k`.
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, kernelProduct_ofFinsupp_single_val,
    kernelProduct_ofFinsupp_single_right_val, kernelProduct_ofFinsupp_single_left_val,
    kernelMap_ofFinsupp_single_val] at this
  simpa only [kernelMap_apply_val, kernelProduct_ofFinsupp_single_val, kernelComp_apply] using this

end NovikovModule

end TauCeti
