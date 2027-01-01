/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Grading
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.LinearCombination

/-!
# Completed tensor products of Novikov modules

Let `F₁ : S₁ → ℝ` and `F₂ : S₂ → ℝ` be potentials. The *completed tensor product* of the
completed combinations `NovikovModule R F₁` and `NovikovModule R F₂` is the module of completed
combinations of pairs of generators, `NovikovModule R (fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)`, for
the sum of the two potentials. The tensor product of `a` and `b` is the combination
`(p₁, p₂) ↦ a(p₁) b(p₂)` (`NovikovModule.tensor`). It is finite above every threshold of the
summed potential because the potentials are bounded above on the supports of `a` and `b`.

This is not the algebraic tensor product: an element of the completed tensor product is in
general an infinite sum of tensor products. Its universal property concerns supported kernels.
A product kernel `n : S₁ → S₂ → S₀ → R` with potential bound
`F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C` is the same datum as a one-input kernel on pairs of generators with
potential bound `C`. The bilinear product of `n` is the kernel map of that kernel precomposed with
the tensor product (`NovikovModule.kernelProduct_eq_kernelMap_tensor`), and a kernel map out of
the completed tensor product is determined by its values on tensor products
(`NovikovModule.kernelMap_tensor_ext`). Kernel maps act on both factors by the tensor product of
kernels, `m₁(p₁, q₁) m₂(p₂, q₂)` (`NovikovModule.kernelMap_kernelTensor_tensor`).

For differentials `δ₁`, `δ₂` given by kernels and a degree function `d₁` on the generators of the
first factor, the tensor differential has the Koszul kernel
`δ₁ ⊗ 1 + (-1)^(d₁) ⊗ δ₂` (`NovikovModule.tensorDifferential`). On homogeneous combinations it
obeys the Leibniz rule `D (a ⊗ b) = δ₁ a ⊗ b + (-1)^i a ⊗ δ₂ b`
(`NovikovModule.kernelMap_tensorDifferential_tensor`), and if `δ₁` raises degree by one and both
differentials square to zero then so does `D`
(`NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero`). The sign is
needed for this: the unsigned differential `δ₁ ⊗ 1 + 1 ⊗ δ₂`, which is the tensor differential of
the zero degree function, applied twice to `a ⊗ b` gives
`δ₁ δ₁ a ⊗ b + 2 (δ₁ a ⊗ δ₂ b) + a ⊗ δ₂ δ₂ b`
(`kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor`, in the namespace
`TauCeti.NovikovModule`), which is `2 (δ₁ a ⊗ δ₂ b) ≠ 0` when `δ₁ δ₁ a = 0`, `δ₂ δ₂ b = 0`,
`δ₁ a ≠ 0`, `δ₂ b ≠ 0` and the ground ring has no zero divisors and `2 ≠ 0`
(`kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero`).

Since a bilinear product is a kernel map out of the completed tensor product, a chain-level
identity such as the Leibniz rule `δ₀ (a ⋆ b) = δ₁ a ⋆ b + (-1)^i a ⋆ δ₂ b` of a pair-of-pants
product, or a chain homotopy `f ∘ g - h = δ₀ ∘ K + K ∘ D` for a degree `-1` map `K` out of the
tensor product, is an identity between kernel maps on that module, and so follows from the
corresponding identity between kernels (`NovikovModule.kernelMap_kernelMap`). The universal
property of the completed tensor product for continuous maps with potential shifts, and its
continuity, are in `TauCeti.RingTheory.NovikovModule.Tensor.Topology`.

## Main definitions

* `TauCeti.NovikovModule.tensor`: the completed tensor product of two completed combinations.
* `TauCeti.NovikovModule.kernelTensor`: the tensor product of two kernels.
* `TauCeti.NovikovModule.tensorDifferential`: the Koszul kernel of the tensor differential.

## Main results

* `TauCeti.NovikovModule.kernelProduct_eq_kernelMap_tensor`,
  `TauCeti.NovikovModule.kernelMap_tensor_ext`: kernel products are the kernel maps out of the
  completed tensor product, composed with the tensor product.
* `TauCeti.NovikovModule.kernelMap_tensor_single_ext`: a kernel map out of the completed tensor
  product is determined by its values on tensor products of point masses.
* `TauCeti.NovikovModule.kernelMap_kernelTensor_tensor`: kernel maps act factorwise on tensor
  products.
* `TauCeti.NovikovModule.kernelComp_tensorDifferential`: composing the tensor differential with a
  kernel out of the tensor product gives the Koszul sum of the two composites.
* `TauCeti.NovikovModule.tensor_mem_gradeBy`,
  `TauCeti.NovikovModule.degree_eq_of_tensorDifferential_ne_zero`: the tensor product adds degrees,
  and the tensor differential raises the total degree by one.
* `TauCeti.NovikovModule.kernelMap_tensorDifferential_eq_add`: the map of the tensor differential
  is the sum of the maps of its two Koszul summands.
* `TauCeti.NovikovModule.kernelMap_tensorDifferential_tensor`: the Leibniz rule for the tensor
  differential.
* `TauCeti.NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor`,
  `TauCeti.NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero`: on
  tensor products the cross terms of the twice-applied tensor differential cancel, so it squares
  to zero.
* `kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor` and
  `kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero`, in the
  namespace `TauCeti.NovikovModule`: without the Koszul sign the cross terms add up, and the tensor
  differential does not square to zero.
* `TauCeti.NovikovModule.kernelComp_tensorDifferential_tensorDifferential` and
  `TauCeti.NovikovModule.kernelMap_tensorDifferential_tensorDifferential_tensor`: the differential
  of a triple tensor product as a sum of three terms with their Koszul signs, for kernels and on
  tensor products.
* `TauCeti.NovikovModule.kernelMap_kernelMap_tensorDifferential_tensorDifferential_tensor`: the
  value of a kernel map on the differential of a triple tensor product, as the same signed sum.
* `TauCeti.NovikovModule.tensor_eq_zero_iff`: over a ring without zero divisors, a tensor product
  vanishes exactly when one of its factors does.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the pair-of-pants product as a chain map out of the tensor product.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
-/

public section

noncomputable section

open Function

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ T₁ T₂ S₀ : Type*}

section Semiring

variable [Semiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}

/-- The coefficientwise product of two completed combinations is a completed combination of
pairs of generators, for the sum of the two potentials. -/
theorem mul_mem_prod (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    (fun q : S₁ × S₂ => a.val q.1 * b.val q.2) ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2 :=
  mem_iff_finite_ge.2 fun T => (finite_setOf_le_add a b T).subset fun _ hq =>
    ⟨left_ne_zero_of_mul hq.1, right_ne_zero_of_mul hq.1, hq.2⟩

section KernelTensor

variable {G₁ : T₁ → ℝ} {G₂ : T₂ → ℝ} {C₁ C₂ : ℝ} {m₁ : S₁ → T₁ → R} {m₂ : S₂ → T₂ → R}

/-- The tensor product of a kernel `m₁` from `S₁` to `T₁` and a kernel `m₂` from `S₂` to `T₂`:
the coefficient from `(p₁, p₂)` to `(q₁, q₂)` is `m₁(p₁, q₁) m₂(p₂, q₂)`. -/
def kernelTensor (m₁ : S₁ → T₁ → R) (m₂ : S₂ → T₂ → R) (p : S₁ × S₂) (q : T₁ × T₂) : R :=
  m₁ p.1 q.1 * m₂ p.2 q.2

/-- A coefficient of a tensor product of kernels is the product of the coefficients. -/
@[simp]
theorem kernelTensor_apply (m₁ : S₁ → T₁ → R) (m₂ : S₂ → T₂ → R) (p : S₁ × S₂) (q : T₁ × T₂) :
    kernelTensor m₁ m₂ p q = m₁ p.1 q.1 * m₂ p.2 q.2 :=
  (rfl)

/-- **Potential bound of a tensor product of kernels.** The constants of the two potential bounds
add. -/
theorem potential_le_of_kernelTensor_ne_zero
    (hm₁ : ∀ p₁ q₁, m₁ p₁ q₁ ≠ 0 → G₁ q₁ ≤ F₁ p₁ + C₁)
    (hm₂ : ∀ p₂ q₂, m₂ p₂ q₂ ≠ 0 → G₂ q₂ ≤ F₂ p₂ + C₂) {p : S₁ × S₂} {q : T₁ × T₂}
    (h : kernelTensor m₁ m₂ p q ≠ 0) : G₁ q.1 + G₂ q.2 ≤ F₁ p.1 + F₂ p.2 + (C₁ + C₂) := by
  have h₁ := hm₁ _ _ (left_ne_zero_of_mul h)
  have h₂ := hm₂ _ _ (right_ne_zero_of_mul h)
  linarith

/-- **Completed outputs of a tensor product of kernels.** The output at `(p₁, p₂)` is the tensor
product of the outputs at `p₁` and at `p₂`. -/
theorem kernelTensor_mem (hmfin₁ : ∀ p₁, m₁ p₁ ∈ NovikovModule R G₁)
    (hmfin₂ : ∀ p₂, m₂ p₂ ∈ NovikovModule R G₂) (p : S₁ × S₂) :
    kernelTensor m₁ m₂ p ∈ NovikovModule R fun q : T₁ × T₂ => G₁ q.1 + G₂ q.2 :=
  mul_mem_prod ⟨m₁ p.1, hmfin₁ p.1⟩ ⟨m₂ p.2, hmfin₂ p.2⟩

end KernelTensor

end Semiring

section CommSemiring

variable [CommSemiring R] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ}

/-- The completed tensor product of completed combinations: the coefficient of a pair of
generators `(p₁, p₂)` in the tensor product of `a` and `b` is `a(p₁) b(p₂)`. -/
def tensor : NovikovModule R F₁ →ₗ[R] NovikovModule R F₂ →ₗ[R]
    NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2 :=
  LinearMap.mk₂ R (fun a b => ⟨_, mul_mem_prod a b⟩)
    (fun a a' b => Subtype.ext <| funext fun q => add_mul (a.val q.1) (a'.val q.1) (b.val q.2))
    (fun c a b => Subtype.ext <| funext fun q => mul_assoc c (a.val q.1) (b.val q.2))
    (fun a b b' => Subtype.ext <| funext fun q => mul_add (a.val q.1) (b.val q.2) (b'.val q.2))
    (fun c a b => Subtype.ext <| funext fun q => mul_left_comm (a.val q.1) c (b.val q.2))

/-- The coefficient of a pair of generators in a tensor product is the product of the
coefficients. -/
@[simp]
theorem tensor_apply_val (a : NovikovModule R F₁) (b : NovikovModule R F₂) (q : S₁ × S₂) :
    (tensor a b).val q = a.val q.1 * b.val q.2 :=
  (rfl)

/-- The tensor product of two point masses is the point mass at the pair of generators, with the
product coefficient. -/
@[simp]
theorem tensor_single [DecidableEq S₁] [DecidableEq S₂] (p₁ : S₁) (p₂ : S₂) (r₁ r₂ : R) :
    tensor (single p₁ r₁ : NovikovModule R F₁) (single p₂ r₂ : NovikovModule R F₂) =
      single (p₁, p₂) (r₁ * r₂) := by
  ext ⟨q₁, q₂⟩
  by_cases h₁ : q₁ = p₁ <;> by_cases h₂ : q₂ = p₂ <;> simp [h₁, h₂]

/-- Homogeneous tensor factors give a homogeneous tensor product, for the sum of the two degree
functions. -/
theorem tensor_mem_gradeBy {D : Type*} [Add D] {d₁ : S₁ → D} {d₂ : S₂ → D} {i j : D}
    {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (ha : a ∈ gradeBy R F₁ d₁ i) (hb : b ∈ gradeBy R F₂ d₂ j) :
    tensor a b ∈ gradeBy R _ (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) (i + j) := by
  rw [mem_gradeBy_iff] at ha hb ⊢
  intro q hq
  rw [tensor_apply_val] at hq
  rw [ha q.1 (left_ne_zero_of_mul hq), hb q.2 (right_ne_zero_of_mul hq)]

/-- Over a ring without zero divisors, a tensor product vanishes exactly when one of its factors
does. -/
@[simp]
theorem tensor_eq_zero_iff [NoZeroDivisors R] {a : NovikovModule R F₁} {b : NovikovModule R F₂} :
    tensor a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  by_contra! hab
  obtain ⟨p₁, hp₁⟩ := ne_zero_iff.1 hab.1
  obtain ⟨p₂, hp₂⟩ := ne_zero_iff.1 hab.2
  have := congrArg (fun x : NovikovModule R _ => x.val (p₁, p₂)) h
  simp only [tensor_apply_val] at this
  exact mul_ne_zero hp₁ hp₂ this

section Universal

variable {C C' : ℝ}

/-- **Kernel products factor through the completed tensor product.** The product of a supported
product kernel `n` is the kernel map of the same kernel, read as a one-input kernel on pairs of
generators, applied to the tensor product. The two potential bounds may have different
constants. -/
theorem kernelProduct_eq_kernelMap_tensor {n : S₁ → S₂ → S₀ → R}
    (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
    (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
    (hm : ∀ (q : S₁ × S₂) p₀, n q.1 q.2 p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C')
    (hmfin : ∀ q : S₁ × S₂, n q.1 q.2 ∈ NovikovModule R F₀)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelProduct hn hfin a b = kernelMap hm hmfin (tensor a b) := by
  ext p₀
  rw [kernelProduct_apply_val, kernelMap_apply_val]
  simp only [tensor_apply_val]

/-- **Kernel maps out of the completed tensor product are determined on tensor products of point
masses.** Two kernel maps out of the completed tensor product that agree on the tensor products
`single p₁ 1 ⊗ single p₂ 1` coincide. -/
theorem kernelMap_tensor_single_ext [DecidableEq S₁] [DecidableEq S₂] {m m' : S₁ × S₂ → S₀ → R}
    (hm : ∀ (q : S₁ × S₂) p₀, m q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C)
    (hmfin : ∀ q, m q ∈ NovikovModule R F₀)
    (hm' : ∀ (q : S₁ × S₂) p₀, m' q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C')
    (hmfin' : ∀ q, m' q ∈ NovikovModule R F₀)
    (h : ∀ p₁ p₂, kernelMap hm hmfin (tensor (single p₁ 1) (single p₂ 1)) =
      kernelMap hm' hmfin' (tensor (single p₁ 1) (single p₂ 1))) :
    kernelMap hm hmfin = kernelMap hm' hmfin' := by
  refine (kernelMap_inj hm hmfin hm' hmfin').2
    (funext fun q => funext fun p₀ => ?_)
  have hq := congrArg (fun x => x.val p₀) (h q.1 q.2)
  simpa only [tensor_single, kernelMap_single_apply_val, one_mul] using hq

/-- **Kernel maps out of the completed tensor product are determined on tensor products.** Two
kernel maps out of the completed tensor product that agree on all tensor products of completed
combinations coincide. -/
theorem kernelMap_tensor_ext {m m' : S₁ × S₂ → S₀ → R}
    (hm : ∀ (q : S₁ × S₂) p₀, m q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C)
    (hmfin : ∀ q, m q ∈ NovikovModule R F₀)
    (hm' : ∀ (q : S₁ × S₂) p₀, m' q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1 + F₂ q.2 + C')
    (hmfin' : ∀ q, m' q ∈ NovikovModule R F₀)
    (h : ∀ a b, kernelMap hm hmfin (tensor a b) = kernelMap hm' hmfin' (tensor a b)) :
    kernelMap hm hmfin = kernelMap hm' hmfin' := by
  classical
  exact kernelMap_tensor_single_ext hm hmfin hm' hmfin' fun _ _ => h _ _

end Universal

section KernelTensor

variable {G₁ : T₁ → ℝ} {G₂ : T₂ → ℝ} {C₁ C₂ : ℝ} {m₁ : S₁ → T₁ → R} {m₂ : S₂ → T₂ → R}

/-- **Kernel maps act factorwise on tensor products.** The map of the tensor product of two
kernels sends the tensor product of `a` and `b` to the tensor product of their images. The
potential bound of the tensor product kernel may have any constant. -/
theorem kernelMap_kernelTensor_tensor
    (hm₁ : ∀ p₁ q₁, m₁ p₁ q₁ ≠ 0 → G₁ q₁ ≤ F₁ p₁ + C₁) (hmfin₁ : ∀ p₁, m₁ p₁ ∈ NovikovModule R G₁)
    (hm₂ : ∀ p₂ q₂, m₂ p₂ q₂ ≠ 0 → G₂ q₂ ≤ F₂ p₂ + C₂) (hmfin₂ : ∀ p₂, m₂ p₂ ∈ NovikovModule R G₂)
    {C : ℝ} (hm : ∀ p q, kernelTensor m₁ m₂ p q ≠ 0 → G₁ q.1 + G₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
    (hmfin : ∀ p, kernelTensor m₁ m₂ p ∈ NovikovModule R fun q : T₁ × T₂ => G₁ q.1 + G₂ q.2)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelMap hm hmfin (tensor a b) = tensor (kernelMap hm₁ hmfin₁ a) (kernelMap hm₂ hmfin₂ b) := by
  ext ⟨q₁, q₂⟩
  rw [kernelMap_apply_val, finsum_curry _ (finite_support_mul_kernelMap hm (tensor a b) _),
    tensor_apply_val, kernelMap_apply_val, kernelMap_apply_val,
    finsum_mul' _ _ (finite_support_mul_kernelMap hm₁ a q₁)]
  refine finsum_congr fun p₁ => ?_
  rw [mul_finsum' _ _ (finite_support_mul_kernelMap hm₂ b q₂)]
  refine finsum_congr fun p₂ => ?_
  simp only [tensor_apply_val, kernelTensor_apply]
  ring

end KernelTensor

end CommSemiring

section Differential

variable [CommRing R] [DecidableEq S₁] [DecidableEq S₂] {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ}

/-- The kernel of the tensor differential for differentials with kernels `δ₁` and `δ₂` and the
degree function `d₁` on the generators of the first factor: the Koszul kernel
`δ₁ ⊗ 1 + (-1)^(d₁) ⊗ δ₂`, whose second term is `(-1)^(d₁ p₁) δ₂(p₂, q₂)` from `(p₁, p₂)` to
`(p₁, q₂)`. -/
def tensorDifferential (d₁ : S₁ → ℤ) (δ₁ : S₁ → S₁ → R) (δ₂ : S₂ → S₂ → R) :
    S₁ × S₂ → S₁ × S₂ → R :=
  kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then 1 else 0) +
    kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0) δ₂

/-- The tensor differential kernel is the sum of its two Koszul summands. -/
theorem tensorDifferential_eq_add (d₁ : S₁ → ℤ) (δ₁ : S₁ → S₁ → R) (δ₂ : S₂ → S₂ → R) :
    tensorDifferential d₁ δ₁ δ₂ =
      kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then 1 else 0) +
        kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0) δ₂ :=
  (rfl)

/-- A coefficient of the tensor differential kernel. -/
theorem tensorDifferential_apply (d₁ : S₁ → ℤ) (δ₁ : S₁ → S₁ → R) (δ₂ : S₂ → S₂ → R)
    (p q : S₁ × S₂) :
    tensorDifferential d₁ δ₁ δ₂ p q =
      δ₁ p.1 q.1 * (if p.2 = q.2 then 1 else 0) +
        (if p.1 = q.1 then ((d₁ p.1).negOnePow : R) else 0) * δ₂ p.2 q.2 :=
  (rfl)

variable {d₁ : S₁ → ℤ} {δ₁ : S₁ → S₁ → R} {δ₂ : S₂ → S₂ → R} {C₁ C₂ : ℝ}

/-- **The tensor differential has degree one.** If `δ₁` and `δ₂` raise the degrees `d₁` and `d₂`
by one, then the tensor differential raises the total degree `d₁ + d₂` by one. -/
theorem degree_eq_of_tensorDifferential_ne_zero {d₂ : S₂ → ℤ}
    (hd₁ : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1) (hd₂ : ∀ p q, δ₂ p q ≠ 0 → d₂ q = d₂ p + 1)
    {p q : S₁ × S₂} (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :
    d₁ q.1 + d₂ q.2 = d₁ p.1 + d₂ p.2 + 1 := by
  rw [tensorDifferential_apply] at h
  by_cases h₁ : δ₁ p.1 q.1 * (if p.2 = q.2 then (1 : R) else 0) = 0
  · rw [h₁, zero_add] at h
    have h₂ : p.1 = q.1 := by
      by_contra hpq
      simp [hpq] at h
    rw [← h₂, hd₂ _ _ (right_ne_zero_of_mul h)]
    ring
  · have h₂ : p.2 = q.2 := by
      by_contra hpq
      simp [hpq] at h₁
    rw [← h₂, hd₁ _ _ (left_ne_zero_of_mul h₁)]
    ring

/-- **Composing with the tensor differential.** If only finitely many intermediate generators
contribute to each sum on the right, then the composite of the tensor differential with a kernel
`m` out of `S₁ × S₂` is the Koszul sum
`∑ δ₁(p₁, q₁) m((q₁, p₂), p₀) + (-1)^(d₁ p₁) ∑ δ₂(p₂, q₂) m((p₁, q₂), p₀)`. -/
theorem kernelComp_tensorDifferential (m : S₁ × S₂ → S₀ → R) (p₁ : S₁) (p₂ : S₂) (p₀ : S₀)
    (h₁ : (support fun q₁ => δ₁ p₁ q₁ * m (q₁, p₂) p₀).Finite)
    (h₂ : (support fun q₂ => δ₂ p₂ q₂ * m (p₁, q₂) p₀).Finite) :
    kernelComp (tensorDifferential d₁ δ₁ δ₂) m (p₁, p₂) p₀ =
      kernelComp δ₁ (fun q₁ => m (q₁, p₂)) p₁ p₀ +
        ((d₁ p₁).negOnePow : R) * kernelComp δ₂ (fun q₂ => m (p₁, q₂)) p₂ p₀ := by
  -- Each Koszul summand is supported on a slice through `(p₁, p₂)`.
  set f₁ : S₁ × S₂ → R := fun q => δ₁ p₁ q.1 * (if p₂ = q.2 then 1 else 0) * m q p₀
  set f₂ : S₁ × S₂ → R := fun q =>
    (if p₁ = q.1 then ((d₁ p₁).negOnePow : R) else 0) * δ₂ p₂ q.2 * m q p₀
  have hf₁ : (support f₁).Finite := (h₁.image fun q₁ => (q₁, p₂)).subset fun q hq => by
    obtain ⟨q₁, q₂⟩ := q
    by_cases e : p₂ = q₂
    · subst e
      exact ⟨q₁, by simpa [f₁] using hq, rfl⟩
    · simp [f₁, e] at hq
  have hf₂ : (support f₂).Finite := (h₂.image fun q₂ => (p₁, q₂)).subset fun q hq => by
    obtain ⟨q₁, q₂⟩ := q
    by_cases e : p₁ = q₁
    · subst e
      refine ⟨q₂, ?_, rfl⟩
      simpa [f₂, mul_assoc] using hq
    · simp [f₂, e] at hq
  have e₁ : ∑ᶠ q, f₁ q = kernelComp δ₁ (fun q₁ => m (q₁, p₂)) p₁ p₀ := by
    rw [finsum_curry f₁ hf₁, kernelComp_apply]
    refine finsum_congr fun q₁ => ?_
    rw [finsum_eq_single _ p₂ fun q₂ hq₂ => by simp [f₁, Ne.symm hq₂]]
    simp [f₁]
  have e₂ : ∑ᶠ q, f₂ q =
      ((d₁ p₁).negOnePow : R) * kernelComp δ₂ (fun q₂ => m (p₁, q₂)) p₂ p₀ := by
    rw [finsum_curry f₂ hf₂, finsum_eq_single _ p₁ fun q₁ hq₁ => by simp [f₂, Ne.symm hq₁],
      kernelComp_apply, mul_finsum' _ _ h₂]
    refine finsum_congr fun q₂ => ?_
    simp [f₂, mul_assoc]
  rw [kernelComp_apply, ← e₁, ← e₂, ← finsum_add_distrib hf₁ hf₂]
  refine finsum_congr fun q => ?_
  simp only [tensorDifferential_apply, f₁, f₂]
  ring

omit [DecidableEq S₁] in
/-- The potential bound of the identity kernel on the second factor. -/
private theorem potential_le_of_diagonal_one_ne_zero (p q : S₂)
    (h : (if p = q then (1 : R) else 0) ≠ 0) : F₂ q ≤ F₂ p + 0 :=
  potential_le_of_diagonal_ne_zero (s := fun _ => (1 : R)) h

omit [DecidableEq S₂] in
/-- The potential bound of the sign kernel `(-1)^(d₁)` on the first factor. -/
private theorem potential_le_of_diagonal_sign_ne_zero (p q : S₁)
    (h : (if p = q then ((d₁ p).negOnePow : R) else 0) ≠ 0) : F₁ q ≤ F₁ p + 0 :=
  potential_le_of_diagonal_ne_zero (s := fun p => ((d₁ p).negOnePow : R)) h

variable (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁) (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂) (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)

omit [DecidableEq S₁] in
include hδ₁ in
/-- The potential bound of the summand `δ₁ ⊗ 1` of the tensor differential. -/
private theorem potential_le_of_kernelTensor_one_ne_zero {p q : S₁ × S₂}
    (h : kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p q ≠ 0) :
    F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + (C₁ + 0) :=
  potential_le_of_kernelTensor_ne_zero hδ₁ potential_le_of_diagonal_one_ne_zero h

omit [DecidableEq S₂] in
include hδ₂ in
/-- The potential bound of the summand `(-1)^(d₁) ⊗ δ₂` of the tensor differential. -/
private theorem potential_le_of_kernelTensor_sign_ne_zero {p q : S₁ × S₂}
    (h : kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0) δ₂ p q ≠ 0) :
    F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + (0 + C₂) :=
  potential_le_of_kernelTensor_ne_zero potential_le_of_diagonal_sign_ne_zero hδ₂ h

include hδ₁ hδ₂ in
/-- **Potential bound of the tensor differential.** Its constant is the larger of the constants
of the two differentials. -/
theorem potential_le_of_tensorDifferential_ne_zero {p q : S₁ × S₂}
    (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :
    F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + max C₁ C₂ := by
  rw [tensorDifferential_eq_add, Pi.add_apply, Pi.add_apply] at h
  by_cases h₁ : kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p q = 0
  · rw [h₁, zero_add] at h
    linarith [potential_le_of_kernelTensor_sign_ne_zero (F₁ := F₁) hδ₂ h, le_max_right C₁ C₂]
  · linarith [potential_le_of_kernelTensor_one_ne_zero (F₂ := F₂) hδ₁ h₁, le_max_left C₁ C₂]

include hδ₁fin hδ₂fin in
/-- **Completed outputs of the tensor differential.** -/
theorem tensorDifferential_mem (p : S₁ × S₂) :
    tensorDifferential d₁ δ₁ δ₂ p ∈ NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2 := by
  rw [tensorDifferential_eq_add]
  exact add_mem (kernelTensor_mem hδ₁fin (diagonal_mem _) p)
    (kernelTensor_mem (diagonal_mem _) hδ₂fin p)

variable {C : ℝ}
  (hD : ∀ p q, tensorDifferential d₁ δ₁ δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
  (hDfin : ∀ p, tensorDifferential d₁ δ₁ δ₂ p ∈ NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)

/-- **The map of the tensor differential splits.** It is the sum of the maps of its two Koszul
summands `δ₁ ⊗ 1` and `(-1)^(d₁) ⊗ δ₂`, for any potential bounds of the summands. -/
theorem kernelMap_tensorDifferential_eq_add {C' C'' : ℝ}
    (h₁ : ∀ p q, kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p q ≠ 0 →
      F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C')
    (h₁fin : ∀ p, kernelTensor δ₁ (fun p₂ q₂ => if p₂ = q₂ then (1 : R) else 0) p ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    (h₂ : ∀ p q, kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0)
      δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C'')
    (h₂fin : ∀ p, kernelTensor (fun p₁ q₁ => if p₁ = q₁ then ((d₁ p₁).negOnePow : R) else 0)
      δ₂ p ∈ NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) :
    kernelMap hD hDfin = kernelMap h₁ h₁fin + kernelMap h₂ h₂fin := by
  rw [← kernelMap_add h₁ h₁fin h₂ h₂fin (tensorDifferential_eq_add d₁ δ₁ δ₂ ▸ hD)
    (tensorDifferential_eq_add d₁ δ₁ δ₂ ▸ hDfin), kernelMap_inj]
  exact tensorDifferential_eq_add d₁ δ₁ δ₂

include hδ₁ hδ₂ in
/-- **The Leibniz rule for the tensor differential.** On the tensor product of a combination `a`
of degree `i` with any `b`, the tensor differential is `δ₁ a ⊗ b + (-1)^i a ⊗ δ₂ b`. -/
theorem kernelMap_tensorDifferential_tensor {i : ℤ} {a : NovikovModule R F₁}
    (ha : a ∈ gradeBy R F₁ d₁ i) (b : NovikovModule R F₂) :
    kernelMap hD hDfin (tensor a b) =
      tensor (kernelMap hδ₁ hδ₁fin a) b +
        (i.negOnePow : R) • tensor a (kernelMap hδ₂ hδ₂fin b) := by
  rw [kernelMap_tensorDifferential_eq_add hD hDfin
      (fun _ _ => potential_le_of_kernelTensor_one_ne_zero hδ₁)
      (kernelTensor_mem hδ₁fin (diagonal_mem _))
      (fun _ _ => potential_le_of_kernelTensor_sign_ne_zero hδ₂)
      (kernelTensor_mem (diagonal_mem _) hδ₂fin), LinearMap.add_apply,
    kernelMap_kernelTensor_tensor hδ₁ hδ₁fin potential_le_of_diagonal_one_ne_zero (diagonal_mem _),
    kernelMap_kernelTensor_tensor potential_le_of_diagonal_sign_ne_zero (diagonal_mem _) hδ₂ hδ₂fin,
    kernelMap_eq_id, kernelMap_diagonal_eq_smul_of_mem_gradeBy (s := fun n : ℤ => (n.negOnePow : R))
      _ _ ha, LinearMap.map_smul₂, LinearMap.id_apply]

include hδ₁ hδ₂ in
/-- **The tensor differential applied twice to a tensor product.** If `δ₁` raises the degree
`d₁` by one, then on the tensor product of a homogeneous `a` with any `b`, applying the tensor
differential twice gives `δ₁ δ₁ a ⊗ b + a ⊗ δ₂ δ₂ b`: the two cross terms `δ₁ a ⊗ δ₂ b` cancel. -/
theorem kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor
    (hd : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1) {i : ℤ} {a : NovikovModule R F₁}
    (ha : a ∈ gradeBy R F₁ d₁ i) (b : NovikovModule R F₂) :
    kernelMap hD hDfin (kernelMap hD hDfin (tensor a b)) =
      tensor (kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a)) b +
        tensor a (kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b)) := by
  rw [kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin ha, map_add, map_smul,
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin
      (kernelMap_mem_gradeBy hδ₁ hδ₁fin hd ha),
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD hDfin ha]
  -- The cross terms cancel because `(-1)^(i+1) = -(-1)^i`, and `(-1)^i (-1)^i = 1`.
  have hsq : ((i.negOnePow : ℤ) : R) * (i.negOnePow : R) = 1 := by
    norm_cast
    simp
  rw [Int.negOnePow_succ]
  push_cast
  linear_combination (norm := module) hsq • tensor a (kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b))

include hδ₁ hδ₂ in
/-- **The tensor differential squares to zero.** If `δ₁` raises the degree `d₁` by one and both
differentials square to zero, then so does the tensor differential. -/
theorem kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero
    (hd : ∀ p q, δ₁ p q ≠ 0 → d₁ q = d₁ p + 1)
    (hδ₁δ₁ : ∀ a, kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a) = 0)
    (hδ₂δ₂ : ∀ b, kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b) = 0)
    (x : NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) :
    kernelMap hD hDfin (kernelMap hD hDfin x) = 0 := by
  -- The composite is the kernel map of the composite kernel, which vanishes on tensor products
  -- of point masses, as these are homogeneous.
  have hE (p r : S₁ × S₂) (h : kernelComp (tensorDifferential d₁ δ₁ δ₂)
      (tensorDifferential d₁ δ₁ δ₂) p r ≠ 0) :
      F₁ r.1 + F₂ r.2 ≤ F₁ p.1 + F₂ p.2 + (C + C) := by
    linarith [potential_le_of_kernelComp_ne_zero (F₀ := fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
      (F₂ := fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2) (hD p) (hD · r) h]
  have hEfin (p : S₁ × S₂) := kernelComp_mem hD hDfin (hDfin p)
  suffices hz : kernelMap hE hEfin = 0 by
    rw [kernelMap_kernelMap hD hDfin hD hDfin hE hEfin, hz, LinearMap.zero_apply]
  rw [← kernelMap_zero (C := 0) (fun _ _ h => absurd rfl h) fun _ => zero_mem _]
  refine kernelMap_tensor_single_ext _ _ _ _ fun p₁ p₂ => ?_
  rw [kernelMap_zero, LinearMap.zero_apply, ← kernelMap_kernelMap hD hDfin hD hDfin hE hEfin,
    kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD
      hDfin hd (single_mem_gradeBy d₁ p₁ 1), hδ₁δ₁, hδ₂δ₂, map_zero, LinearMap.zero_apply,
    map_zero, add_zero]

/-! ### The tensor differential without the Koszul sign -/

/-- **The unsigned tensor differential applied twice to a tensor product.** For the zero degree
function the tensor differential is `δ₁ ⊗ 1 + 1 ⊗ δ₂`, with the sign `+` whatever the degrees of
the generators. Applied twice to `a ⊗ b` it gives `δ₁ δ₁ a ⊗ b + 2 (δ₁ a ⊗ δ₂ b) + a ⊗ δ₂ δ₂ b`:
the two cross terms `δ₁ a ⊗ δ₂ b` add up instead of cancelling as in
`NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_tensor`. -/
theorem kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor
    (hD₀ : ∀ p q, tensorDifferential 0 δ₁ δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
    (hD₀fin : ∀ p, tensorDifferential 0 δ₁ δ₂ p ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    (a : NovikovModule R F₁) (b : NovikovModule R F₂) :
    kernelMap hD₀ hD₀fin (kernelMap hD₀ hD₀fin (tensor a b)) =
      tensor (kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a)) b +
        (2 : R) • tensor (kernelMap hδ₁ hδ₁fin a) (kernelMap hδ₂ hδ₂fin b) +
        tensor a (kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b)) := by
  -- For the zero degree function every combination is homogeneous of degree `0`.
  have h₀ (x : NovikovModule R F₁) : x ∈ gradeBy R F₁ (0 : S₁ → ℤ) 0 :=
    mem_gradeBy_iff.2 fun _ _ => rfl
  rw [kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₀ hD₀fin (h₀ a), map_add,
    map_smul, kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₀ hD₀fin (h₀ _),
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₀ hD₀fin (h₀ a)]
  simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul, two_smul]
  abel

/-- **The unsigned tensor differential does not square to zero.** Work over a ring without zero
divisors in which `2 ≠ 0`. If `δ₁ δ₁ a = 0`, `δ₂ δ₂ b = 0`, `δ₁ a ≠ 0` and `δ₂ b ≠ 0`, then the
tensor differential `δ₁ ⊗ 1 + 1 ⊗ δ₂` of the zero degree function, applied twice to `a ⊗ b`, gives
`2 (δ₁ a ⊗ δ₂ b) ≠ 0`. With the Koszul sign the tensor differential squares to zero
(`NovikovModule.kernelMap_tensorDifferential_kernelMap_tensorDifferential_eq_zero`). -/
theorem kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor_ne_zero
    [NoZeroDivisors R] (h₂ : (2 : R) ≠ 0)
    (hD₀ : ∀ p q, tensorDifferential 0 δ₁ δ₂ p q ≠ 0 → F₁ q.1 + F₂ q.2 ≤ F₁ p.1 + F₂ p.2 + C)
    (hD₀fin : ∀ p, tensorDifferential 0 δ₁ δ₂ p ∈
      NovikovModule R fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    {a : NovikovModule R F₁} {b : NovikovModule R F₂}
    (hδ₁δ₁ : kernelMap hδ₁ hδ₁fin (kernelMap hδ₁ hδ₁fin a) = 0)
    (hδ₂δ₂ : kernelMap hδ₂ hδ₂fin (kernelMap hδ₂ hδ₂fin b) = 0) (ha : kernelMap hδ₁ hδ₁fin a ≠ 0)
    (hb : kernelMap hδ₂ hδ₂fin b ≠ 0) :
    kernelMap hD₀ hD₀fin (kernelMap hD₀ hD₀fin (tensor a b)) ≠ 0 := by
  rw [kernelMap_tensorDifferential_zero_kernelMap_tensorDifferential_zero_tensor hδ₁ hδ₁fin hδ₂
      hδ₂fin hD₀ hD₀fin, hδ₁δ₁, hδ₂δ₂, map_zero, LinearMap.zero_apply, map_zero, zero_add,
    add_zero, ← map_smul]
  simp [h₂, ha, hb]

end Differential

/-! ### The differential of a triple tensor product -/

section TripleDifferential

variable {S₃ : Type*} [CommRing R] [DecidableEq S₁] [DecidableEq S₂] [DecidableEq S₃]
  {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₃ : S₃ → ℝ} {F₀ : S₀ → ℝ} {d₁ : S₁ → ℤ} {d₂ : S₂ → ℤ}
  {δ₁ : S₁ → S₁ → R} {δ₂ : S₂ → S₂ → R} {δ₃ : S₃ → S₃ → R} {C₁ C₂ C₃ C D : ℝ}
  (hδ₁ : ∀ p q, δ₁ p q ≠ 0 → F₁ q ≤ F₁ p + C₁) (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hδ₂ : ∀ p q, δ₂ p q ≠ 0 → F₂ q ≤ F₂ p + C₂) (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  (hδ₃ : ∀ p q, δ₃ p q ≠ 0 → F₃ q ≤ F₃ p + C₃) (hδ₃fin : ∀ p, δ₃ p ∈ NovikovModule R F₃)

include hδ₁ hδ₂ hδ₃ in
/-- **Potential bound of the differential of a triple tensor product.** The constant of
`(δ₁ ⊗ 1 + (-1)^(d₁) ⊗ δ₂) ⊗ 1 + (-1)^(d₁ + d₂) ⊗ δ₃` is the largest of the constants of the three
differentials. -/
theorem potential_le_of_tensorDifferential_tensorDifferential_ne_zero {p q : (S₁ × S₂) × S₃}
    (h : tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) (tensorDifferential d₁ δ₁ δ₂) δ₃
      p q ≠ 0) :
    F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 ≤ F₁ p.1.1 + F₂ p.1.2 + F₃ p.2 + max (max C₁ C₂) C₃ :=
  potential_le_of_tensorDifferential_ne_zero (F₁ := fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    (fun _ _ => potential_le_of_tensorDifferential_ne_zero hδ₁ hδ₂) hδ₃ h

include hδ₁fin hδ₂fin hδ₃fin in
/-- **Completed outputs of the differential of a triple tensor product.** -/
theorem tensorDifferential_tensorDifferential_mem (p : (S₁ × S₂) × S₃) :
    tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2) (tensorDifferential d₁ δ₁ δ₂) δ₃ p ∈
      NovikovModule R fun q : (S₁ × S₂) × S₃ => F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 :=
  tensorDifferential_mem (F₁ := fun q : S₁ × S₂ => F₁ q.1 + F₂ q.2)
    (tensorDifferential_mem hδ₁fin hδ₂fin) hδ₃fin p

include hδ₁fin hδ₂fin hδ₃fin in
/-- **Composing with the differential of a triple tensor product.** The composite of
`(δ₁ ⊗ 1 + (-1)^(d₁) ⊗ δ₂) ⊗ 1 + (-1)^(d₁ + d₂) ⊗ δ₃` with a kernel `k` out of the triple tensor
product which satisfies a potential bound is the Koszul sum
`∑ δ₁(p₁, p) k(p, p₂, p₃; p₀) + (-1)^(d₁ p₁) ∑ δ₂(p₂, p) k(p₁, p, p₃; p₀)
  + (-1)^(d₁ p₁ + d₂ p₂) ∑ δ₃(p₃, p) k(p₁, p₂, p; p₀)`. -/
theorem kernelComp_tensorDifferential_tensorDifferential {k : (S₁ × S₂) × S₃ → S₀ → R}
    (hk : ∀ (q : (S₁ × S₂) × S₃) p₀, k q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 + D)
    (p₁ : S₁) (p₂ : S₂) (p₃ : S₃) (p₀ : S₀) :
    kernelComp (tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2)
        (tensorDifferential d₁ δ₁ δ₂) δ₃) k ((p₁, p₂), p₃) p₀ =
      kernelComp δ₁ (fun p => k ((p, p₂), p₃)) p₁ p₀ +
        ((d₁ p₁).negOnePow : R) * kernelComp δ₂ (fun p => k ((p₁, p), p₃)) p₂ p₀ +
        ((d₁ p₁ + d₂ p₂).negOnePow : R) * kernelComp δ₃ (fun p => k ((p₁, p₂), p)) p₃ p₀ := by
  rw [kernelComp_tensorDifferential k (p₁, p₂) p₃ p₀
      (finite_support_mul (T := F₀ p₀ - F₃ p₃ - D) (fun p hp => by linarith [hk _ _ hp])
        ⟨_, tensorDifferential_mem (d₁ := d₁) hδ₁fin hδ₂fin (p₁, p₂)⟩)
      (finite_support_mul (T := F₀ p₀ - F₁ p₁ - F₂ p₂ - D)
        (fun p hp => by linarith [hk _ _ hp]) ⟨_, hδ₃fin p₃⟩),
    kernelComp_tensorDifferential (fun q => k (q, p₃)) p₁ p₂ p₀
      (finite_support_mul (T := F₀ p₀ - F₂ p₂ - F₃ p₃ - D)
        (fun p hp => by linarith [hk _ _ hp]) ⟨_, hδ₁fin p₁⟩)
      (finite_support_mul (T := F₀ p₀ - F₁ p₁ - F₃ p₃ - D)
        (fun p hp => by linarith [hk _ _ hp]) ⟨_, hδ₂fin p₂⟩)]

include hδ₁ hδ₂ in
/-- **The Leibniz rule for the differential of a triple tensor product.** On `(a ⊗ b) ⊗ c`, for `a`
of degree `i`, `b` of degree `j` and any `c`, the differential
`(δ₁ ⊗ 1 + (-1)^(d₁) ⊗ δ₂) ⊗ 1 + (-1)^(d₁ + d₂) ⊗ δ₃` is
`(δ₁ a ⊗ b) ⊗ c + (-1)^i (a ⊗ δ₂ b) ⊗ c + (-1)^(i + j) (a ⊗ b) ⊗ δ₃ c`. -/
theorem kernelMap_tensorDifferential_tensorDifferential_tensor
    (hD : ∀ p q, tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2)
      (tensorDifferential d₁ δ₁ δ₂) δ₃ p q ≠ 0 →
        F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 ≤ F₁ p.1.1 + F₂ p.1.2 + F₃ p.2 + C)
    (hDfin : ∀ p, tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2)
      (tensorDifferential d₁ δ₁ δ₂) δ₃ p ∈
        NovikovModule R fun q : (S₁ × S₂) × S₃ => F₁ q.1.1 + F₂ q.1.2 + F₃ q.2)
    {i j : ℤ} {a : NovikovModule R F₁} (ha : a ∈ gradeBy R F₁ d₁ i)
    {b : NovikovModule R F₂} (hb : b ∈ gradeBy R F₂ d₂ j) (c : NovikovModule R F₃) :
    kernelMap hD hDfin (tensor (tensor a b) c) =
      tensor (tensor (kernelMap hδ₁ hδ₁fin a) b) c +
        (i.negOnePow : R) • tensor (tensor a (kernelMap hδ₂ hδ₂fin b)) c +
        ((i + j).negOnePow : R) • tensor (tensor a b) (kernelMap hδ₃ hδ₃fin c) := by
  have hD₁₂ (p q : S₁ × S₂) (h : tensorDifferential d₁ δ₁ δ₂ p q ≠ 0) :=
    potential_le_of_tensorDifferential_ne_zero hδ₁ hδ₂ h
  have hD₁₂fin := tensorDifferential_mem (d₁ := d₁) hδ₁fin hδ₂fin
  rw [kernelMap_tensorDifferential_tensor hD₁₂ hD₁₂fin hδ₃ hδ₃fin hD hDfin
      (tensor_mem_gradeBy ha hb),
    kernelMap_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hD₁₂ hD₁₂fin ha]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

include hδ₁ hδ₂ in
/-- **A kernel map on the differential of a triple tensor product.** For a kernel map `K` out of the
triple tensor product, `a` of degree `i`, `b` of degree `j` and any `c`, the value of `K` on the
differential of `(a ⊗ b) ⊗ c` is
`K ((δ₁ a ⊗ b) ⊗ c) + (-1)^i K ((a ⊗ δ₂ b) ⊗ c) + (-1)^(i + j) K ((a ⊗ b) ⊗ δ₃ c)`. -/
theorem kernelMap_kernelMap_tensorDifferential_tensorDifferential_tensor
    {k : (S₁ × S₂) × S₃ → S₀ → R}
    (hk : ∀ (q : (S₁ × S₂) × S₃) p₀, k q p₀ ≠ 0 → F₀ p₀ ≤ F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 + D)
    (hkfin : ∀ q, k q ∈ NovikovModule R F₀)
    (hD : ∀ p q, tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2)
      (tensorDifferential d₁ δ₁ δ₂) δ₃ p q ≠ 0 →
        F₁ q.1.1 + F₂ q.1.2 + F₃ q.2 ≤ F₁ p.1.1 + F₂ p.1.2 + F₃ p.2 + C)
    (hDfin : ∀ p, tensorDifferential (fun q : S₁ × S₂ => d₁ q.1 + d₂ q.2)
      (tensorDifferential d₁ δ₁ δ₂) δ₃ p ∈
        NovikovModule R fun q : (S₁ × S₂) × S₃ => F₁ q.1.1 + F₂ q.1.2 + F₃ q.2)
    {i j : ℤ} {a : NovikovModule R F₁} (ha : a ∈ gradeBy R F₁ d₁ i)
    {b : NovikovModule R F₂} (hb : b ∈ gradeBy R F₂ d₂ j) (c : NovikovModule R F₃) :
    kernelMap hk hkfin (kernelMap hD hDfin (tensor (tensor a b) c)) =
      kernelMap hk hkfin (tensor (tensor (kernelMap hδ₁ hδ₁fin a) b) c) +
        (i.negOnePow : R) • kernelMap hk hkfin (tensor (tensor a (kernelMap hδ₂ hδ₂fin b)) c) +
        ((i + j).negOnePow : R) •
          kernelMap hk hkfin (tensor (tensor a b) (kernelMap hδ₃ hδ₃fin c)) := by
  rw [kernelMap_tensorDifferential_tensorDifferential_tensor hδ₁ hδ₁fin hδ₂ hδ₂fin hδ₃ hδ₃fin hD
    hDfin ha hb c]
  simp only [map_add, map_smul]

end TripleDifferential

end NovikovModule

end TauCeti
