/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.NegOnePow
public import TauCeti.RingTheory.NovikovModule.Tensor.Basic

/-!
# Homotopies between operations with three inputs

An operation with three inputs on completed combinations is a kernel map
(`TauCeti.NovikovModule.kernelMap`) out of a completed triple tensor product `(a ⊗ b) ⊗ c`. Let `m`
and `m'` be two supported kernels from `(S₁ × S₂) × S₃` to `S₀`, with operations `M` and `M'`, and
let `δ₁`, `δ₂`, `δ₃` and `δ₀` be supported kernels on the generators of the three inputs and of the
output. Grade the first two inputs by `d₁` and `d₂`. A third kernel `k`, with operation `K`, is a
homotopy between the two operations if

`M (a ⊗ b ⊗ c) - M' (a ⊗ b ⊗ c) = δ₀ (K (a ⊗ b ⊗ c)) + K (δ₁ a ⊗ b ⊗ c)
  + (-1)^i K (a ⊗ δ₂ b ⊗ c) + (-1)^(i + j) K (a ⊗ b ⊗ δ₃ c)`

for all completed combinations `a` of degree `i`, `b` of degree `j` and `c`. This file shows that
this equation between completed sums is equivalent to the identity

`m(p₁, p₂, p₃; p₀) - m'(p₁, p₂, p₃; p₀) = ∑ k(p₁, p₂, p₃; p) δ₀(p, p₀)
  + ∑ δ₁(p₁, p) k(p, p₂, p₃; p₀) + (-1)^(d₁ p₁) ∑ δ₂(p₂, p) k(p₁, p, p₃; p₀)
  + (-1)^(d₁ p₁ + d₂ p₂) ∑ δ₃(p₃, p) k(p₁, p₂, p; p₀)`

between kernels.

In Floer theory `m` and `m'` count the isolated solutions on two members of a one-parameter family
of four-punctured spheres, `k` counts the isolated pairs of a parameter and a solution, and the
identity between kernels is the count of the boundary points of the one-dimensional space of pairs.
For the two bracketings of a product, which are operations of this kind, the implication from
kernels to completed combinations is
`TauCeti.NovikovModule.kernelProduct_kernelProduct_sub_kernelProduct_kernelProduct_of_mem_gradeBy`.

## Main results

* `TauCeti.NovikovModule.kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add`: the homotopy
  equation on completed combinations, from the identity between kernels.
* `TauCeti.NovikovModule.forall_kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add_iff`: the
  two are equivalent.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ S₃ S₀ : Type*} [CommRing R]
  {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₃ : S₃ → ℝ} {F₀ : S₀ → ℝ}
  {C C' D C₁ C₂ C₃ C₀ : ℝ} {m m' k : (S₁ × S₂) × S₃ → S₀ → R}
  (hm : ∀ (q : (S₁ × S₂) × S₃) p₀, m q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 + C)
  (hmfin : ∀ q, m q ∈ NovikovModule R F₀)
  (hm' : ∀ (q : (S₁ × S₂) × S₃) p₀, m' q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 + C')
  (hmfin' : ∀ q, m' q ∈ NovikovModule R F₀)
  (hk : ∀ (q : (S₁ × S₂) × S₃) p₀, k q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 + D)
  (hkfin : ∀ q, k q ∈ NovikovModule R F₀)
  {δ₁ : S₁ → S₁ → R} (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁)
  (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  {δ₂ : S₂ → S₂ → R} (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂)
  (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  {δ₃ : S₃ → S₃ → R} (hδ₃ : ∀ p q, δ₃ p q ≠ 0 → F₃ q ≤ F₃ p + C₃)
  (hδ₃fin : ∀ p, δ₃ p ∈ NovikovModule R F₃)
  {δ₀ : S₀ → S₀ → R} (hδ₀ : ∀ p q, δ₀ p q ≠ 0 → F₀ q ≤ F₀ p + C₀)
  (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)
  {d₁ : S₁ → ℤ} {d₂ : S₂ → ℤ}

section TripleDifferential

variable [DecidableEq S₁] [DecidableEq S₂] [DecidableEq S₃]

variable (d₁ d₂ δ₁ δ₂ δ₃) in
/-- The kernel of the differential `(δ₁ ⊗ 1 + (-1)^(d₁) ⊗ δ₂) ⊗ 1 + (-1)^(d₁ + d₂) ⊗ δ₃` of the
triple tensor product. -/
private abbrev tripleDifferential : (S₁ × S₂) × S₃ → (S₁ × S₂) × S₃ → R :=
  tensorDifferential (fun q : S₁ × S₂ ↦ d₁ q.1 + d₂ q.2) (tensorDifferential d₁ δ₁ δ₂) δ₃

include hδ₁ hδ₂ hδ₃ in
private theorem potential_le_of_tripleDifferential_ne_zero (p q : (S₁ × S₂) × S₃)
    (h : tripleDifferential δ₁ δ₂ δ₃ d₁ d₂ p q ≠ 0) :
    F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 ≤ F₁ p.1.1 + F₂ p.1.2 + F₃ p.2 + max (max C₁ C₂) C₃ :=
  potential_le_of_tensorDifferential_ne_zero (F₁ := fun q : S₁ × S₂ ↦ F₁ q.1 + F₂ q.2)
    (fun _ _ h ↦ potential_le_of_tensorDifferential_ne_zero hδ₁ hδ₂ h) hδ₃ h

include hδ₁fin hδ₂fin hδ₃fin in
private theorem tripleDifferential_mem (p : (S₁ × S₂) × S₃) :
    tripleDifferential δ₁ δ₂ δ₃ d₁ d₂ p ∈
      NovikovModule R fun q : (S₁ × S₂) × S₃ ↦ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 :=
  tensorDifferential_mem (F₁ := fun q : S₁ × S₂ ↦ F₁ q.1 + F₂ q.2)
    (tensorDifferential_mem hδ₁fin hδ₂fin) hδ₃fin p

include hk hδ₁fin hδ₂fin hδ₃fin in
/-- The composite of the differential of the triple tensor product with a supported kernel. -/
private theorem kernelComp_tripleDifferential (p₁ : S₁) (p₂ : S₂) (p₃ : S₃) (p₀ : S₀) :
    kernelComp (tripleDifferential δ₁ δ₂ δ₃ d₁ d₂) k ((p₁, p₂), p₃) p₀ =
      kernelComp δ₁ (fun p ↦ k ((p, p₂), p₃)) p₁ p₀ +
        negOnePowCast R (d₁ p₁) * kernelComp δ₂ (fun p ↦ k ((p₁, p), p₃)) p₂ p₀ +
        negOnePowCast R (d₁ p₁ + d₂ p₂) * kernelComp δ₃ (fun p ↦ k ((p₁, p₂), p)) p₃ p₀ := by
  rw [kernelComp_tensorDifferential k (p₁, p₂) p₃ p₀
      (finite_support_mul (T := F₀ p₀ - F₃ p₃ - D) (fun p hp ↦ by linarith [hk _ _ hp])
        ⟨_, tensorDifferential_mem (d₁ := d₁) hδ₁fin hδ₂fin (p₁, p₂)⟩)
      (finite_support_mul (T := F₀ p₀ - F₁ p₁ - F₂ p₂ - D)
        (fun p hp ↦ by linarith [hk _ _ hp]) ⟨_, hδ₃fin p₃⟩),
    kernelComp_tensorDifferential (fun q ↦ k (q, p₃)) p₁ p₂ p₀
      (finite_support_mul (T := F₀ p₀ - F₂ p₂ - F₃ p₃ - D)
        (fun p hp ↦ by linarith [hk _ _ hp]) ⟨_, hδ₁fin p₁⟩)
      (finite_support_mul (T := F₀ p₀ - F₁ p₁ - F₃ p₃ - D)
        (fun p hp ↦ by linarith [hk _ _ hp]) ⟨_, hδ₂fin p₂⟩)]
  simp only [negOnePowCast_eq_intCast]

/-- The differential of the triple tensor product on `(a ⊗ b) ⊗ c`, followed by a kernel map. -/
private theorem kernelMap_kernelMap_tripleDifferential {C : ℝ}
    (hD : ∀ p q, tripleDifferential δ₁ δ₂ δ₃ d₁ d₂ p q ≠ 0 →
      F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 ≤ F₁ p.1.1 + F₂ p.1.2 + F₃ p.2 + C)
    (hDfin : ∀ p, tripleDifferential δ₁ δ₂ δ₃ d₁ d₂ p ∈
      NovikovModule R fun q : (S₁ × S₂) × S₃ ↦ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2)
    {i j : ℤ} {a : NovikovModule R F₁} (ha : a ∈ gradeBy R F₁ d₁ i)
    {b : NovikovModule R F₂} (hb : b ∈ gradeBy R F₂ d₂ j) (c : NovikovModule R F₃) :
    kernelMap hk hkfin (kernelMap hD hDfin (tensor (tensor a b) c)) =
      kernelMap hk hkfin (tensor (tensor (kernelMap hδ₁ hδ₁fin a) b) c) +
        negOnePowCast R i • kernelMap hk hkfin (tensor (tensor a (kernelMap hδ₂ hδ₂fin b)) c) +
        negOnePowCast R (i + j) •
          kernelMap hk hkfin (tensor (tensor a b) (kernelMap hδ₃ hδ₃fin c)) := by
  have hD₁₂ (p q : S₁ × S₂) (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :=
    potential_le_of_tensorDifferential_ne_zero hδ₁ hδ₂ h
  have hD₁₂fin := tensorDifferential_mem (d₁ := d₁) hδ₁fin hδ₂fin
  rw [kernelMap_tensorDifferential_tensor hD₁₂ hD₁₂fin hδ₃ hδ₃fin hD hDfin
      (tensor_mem_gradeBy ha hb),
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₁₂ hD₁₂fin ha]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, negOnePowCast_eq_intCast]

end TripleDifferential

/-- **The homotopy equation between two operations with three inputs.** Suppose that the kernels
`m`, `m'` and `k` out of the triple product of the generators and the kernels `δ₁`, `δ₂`, `δ₃`, `δ₀`
satisfy the identity
`m - m' = k ∘ δ₀ + δ₁ ∘ k + (-1)^(d₁) (δ₂ ∘ k) + (-1)^(d₁ + d₂) (δ₃ ∘ k)` between composite kernels.
Then for completed combinations `a` of degree `i`, `b` of degree `j` and any `c`, the operations
`M`, `M'` and `K` of `m`, `m'` and `k` satisfy
`M (a ⊗ b ⊗ c) - M' (a ⊗ b ⊗ c) = δ₀ (K (a ⊗ b ⊗ c)) + K (δ₁ a ⊗ b ⊗ c) + (-1)^i K (a ⊗ δ₂ b ⊗ c) +
(-1)^(i + j) K (a ⊗ b ⊗ δ₃ c)`. -/
theorem kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add
    (h : ∀ p₁ p₂ p₃ p₀, m ((p₁, p₂), p₃) p₀ - m' ((p₁, p₂), p₃) p₀ =
      kernelComp k δ₀ ((p₁, p₂), p₃) p₀ +
        (kernelComp δ₁ (fun p ↦ k ((p, p₂), p₃)) p₁ p₀ +
          negOnePowCast R (d₁ p₁) * kernelComp δ₂ (fun p ↦ k ((p₁, p), p₃)) p₂ p₀ +
          negOnePowCast R (d₁ p₁ + d₂ p₂) * kernelComp δ₃ (fun p ↦ k ((p₁, p₂), p)) p₃ p₀))
    {i j : ℤ} {a : NovikovModule R F₁} (ha : a ∈ gradeBy R F₁ d₁ i)
    {b : NovikovModule R F₂} (hb : b ∈ gradeBy R F₂ d₂ j) (c : NovikovModule R F₃) :
    kernelMap hm hmfin (tensor (tensor a b) c) - kernelMap hm' hmfin' (tensor (tensor a b) c) =
      kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin (tensor (tensor a b) c)) +
        (kernelMap hk hkfin (tensor (tensor (kernelMap hδ₁ hδ₁fin a) b) c) +
          negOnePowCast R i • kernelMap hk hkfin (tensor (tensor a (kernelMap hδ₂ hδ₂fin b)) c) +
          negOnePowCast R (i + j) •
            kernelMap hk hkfin (tensor (tensor a b) (kernelMap hδ₃ hδ₃fin c))) := by
  classical
  have hD := potential_le_of_tripleDifferential_ne_zero (d₁ := d₁) (d₂ := d₂) hδ₁ hδ₂ hδ₃
  have hDfin := tripleDifferential_mem (d₁ := d₁) (d₂ := d₂) hδ₁fin hδ₂fin hδ₃fin
  rw [← kernelMap_kernelMap_tripleDifferential hk hkfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₃ hδ₃fin hD hDfin
    ha hb c]
  refine kernelMap_sub_kernelMap hm hmfin hm' hmfin' hk hkfin hD hDfin hδ₀ hδ₀fin
    (fun ⟨⟨p₁, p₂⟩, p₃⟩ p₀ ↦ ?_) _
  rw [h, kernelComp_tripleDifferential hk hδ₁fin hδ₂fin hδ₃fin]

/-- **The homotopy equation between two operations with three inputs is an identity between
kernels.** The equation of
`TauCeti.NovikovModule.kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add` holds for all
homogeneous completed combinations `a` and `b` and all completed combinations `c` exactly when the
kernels satisfy the identity assumed there: the coefficients of the equation at three generators are
the two sides of the identity. -/
theorem forall_kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add_iff :
    (∀ (i j : ℤ), ∀ a ∈ gradeBy R F₁ d₁ i, ∀ b ∈ gradeBy R F₂ d₂ j, ∀ c : NovikovModule R F₃,
      kernelMap hm hmfin (tensor (tensor a b) c) - kernelMap hm' hmfin' (tensor (tensor a b) c) =
        kernelMap hδ₀ hδ₀fin (kernelMap hk hkfin (tensor (tensor a b) c)) +
          (kernelMap hk hkfin (tensor (tensor (kernelMap hδ₁ hδ₁fin a) b) c) +
            negOnePowCast R i • kernelMap hk hkfin (tensor (tensor a (kernelMap hδ₂ hδ₂fin b)) c) +
            negOnePowCast R (i + j) •
              kernelMap hk hkfin (tensor (tensor a b) (kernelMap hδ₃ hδ₃fin c)))) ↔
      ∀ p₁ p₂ p₃ p₀, m ((p₁, p₂), p₃) p₀ - m' ((p₁, p₂), p₃) p₀ =
        kernelComp k δ₀ ((p₁, p₂), p₃) p₀ +
          (kernelComp δ₁ (fun p ↦ k ((p, p₂), p₃)) p₁ p₀ +
            negOnePowCast R (d₁ p₁) * kernelComp δ₂ (fun p ↦ k ((p₁, p), p₃)) p₂ p₀ +
            negOnePowCast R (d₁ p₁ + d₂ p₂) *
              kernelComp δ₃ (fun p ↦ k ((p₁, p₂), p)) p₃ p₀) := by
  classical
  refine ⟨fun h p₁ p₂ p₃ p₀ ↦ ?_, fun h _ _ _ ha _ hb c ↦
    kernelMap_tensor_tensor_sub_kernelMap_tensor_tensor_eq_add hm hmfin hm' hmfin' hk hkfin hδ₁
      hδ₁fin hδ₂ hδ₂fin hδ₃ hδ₃fin hδ₀ hδ₀fin h ha hb c⟩
  have hD := potential_le_of_tripleDifferential_ne_zero (d₁ := d₁) (d₂ := d₂) hδ₁ hδ₂ hδ₃
  have hDfin := tripleDifferential_mem (d₁ := d₁) (d₂ := d₂) hδ₁fin hδ₂fin hδ₃fin
  have h₁ := h (d₁ p₁) (d₂ p₂) (single p₁ 1) (single_mem_gradeBy d₁ p₁ 1) (single p₂ 1)
    (single_mem_gradeBy d₂ p₂ 1) (single p₃ 1)
  rw [← kernelMap_kernelMap_tripleDifferential hk hkfin hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₃ hδ₃fin hD hDfin
    (single_mem_gradeBy d₁ p₁ 1) (single_mem_gradeBy d₂ p₂ 1), tensor_single, tensor_single] at h₁
  have h₂ := congrFun (congrArg Subtype.val h₁) p₀
  -- Evaluate the two composites as sums over the intermediate generators.
  simp only [Submodule.coe_sub, Submodule.coe_add, Pi.sub_apply, Pi.add_apply, mul_one,
    kernelMap_apply_val hδ₀, kernelMap_apply_val hk hkfin (kernelMap hD hDfin _),
    kernelMap_single_apply_val, one_mul] at h₂
  rw [h₂, ← kernelComp_tripleDifferential hk hδ₁fin hδ₂fin hδ₃fin, kernelComp_apply,
    kernelComp_apply]

end NovikovModule

end TauCeti
