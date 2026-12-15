/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution
import Mathlib.Tactic.Group

/-!
# Finite Gelfand pairs

Let `G` be a finite group, `K` a subgroup of `G` and `A` a commutative semiring. The pair
`(G, K)` is a **Gelfand pair over `A`** (`Subgroup.IsGelfandPair K A`) if counting convolution
`(f * g)(x) = ∑ y, f (x * y⁻¹) * g y` is commutative on the left and right `K`-invariant functions
`G → A`. Since `G` is finite, these are exactly the Hecke functions of `K`
(`Subgroup.isHeckeFunction_iff_of_finite`).

On bi-invariant functions counting convolution is `|K|` times the product of
`Subgroup.HeckeFunctionAlgebra K A`, so the definition is tied to that algebra as follows.

* `Subgroup.isGelfandPair_of_isMulCommutative`: a commutative Hecke algebra gives a Gelfand pair,
  with no condition on the coefficients.
* `Subgroup.isGelfandPair_iff_isMulCommutative`: if `|K|` is left regular in `A` (for instance a
  nonzero element of a field) the converse holds.
* `Subgroup.isGelfandPair_of_natCast_card_eq_zero`: if `|K|` vanishes in `A`, counting
  convolution of bi-invariant functions is zero, so every such pair is a Gelfand pair over `A`.

The main criterion is **Gelfand's trick** (`Subgroup.isGelfandPair_of_inv_mem_doubleCoset`): if
inversion preserves every double coset `K g K`, then `(G, K)` is a Gelfand pair over every
commutative semiring. The twisted form `Subgroup.isGelfandPair_of_map_inv_mem_doubleCoset` allows an
automorphism `τ` with `τ g⁻¹ ∈ K g K`.

When `|G|` is nonzero in a semifield, the predicate is unchanged if counting convolution is
replaced by normalized convolution `|G|⁻¹ ∑ y, f (x * y⁻¹) * g y`
(`Subgroup.isGelfandPair_iff_normalizedConvolution_comm`).

The two extreme subgroups illustrate the definition: `(G, G)` is always a Gelfand pair
(`Subgroup.isGelfandPair_top`), while over a nontrivial semiring `(G, 1)` is a Gelfand pair exactly
when `G` is commutative (`Subgroup.isGelfandPair_bot_iff`), in which case every subgroup gives one
(`Subgroup.isGelfandPair_of_isMulCommutative_group`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University
  Press, 1995, Chapter VII, §1, (1.1)–(1.3).
-/

public section

open TauCeti

namespace Subgroup

variable {G : Type*} [Group G] [Fintype G]

section CommSemiring

variable (K : Subgroup G) (A : Type*) [CommSemiring A]

/-- The pair `(G, K)` is a **Gelfand pair over `A`** if counting convolution
`(f * g)(x) = ∑ y, f (x * y⁻¹) * g y` is commutative on the left and right `K`-invariant functions
`G → A`. -/
def IsGelfandPair : Prop :=
  ∀ f g : G → A, K.IsHeckeFunction f → K.IsHeckeFunction g →
    countingConvolution f g = countingConvolution g f

variable {K A}

/-- Unfold the definition of a Gelfand pair. -/
theorem isGelfandPair_iff :
    K.IsGelfandPair A ↔ ∀ f g : G → A, K.IsHeckeFunction f → K.IsHeckeFunction g →
      countingConvolution f g = countingConvolution g f :=
  Iff.rfl

/-- In a Gelfand pair, counting convolution of two bi-invariant functions is commutative. -/
theorem IsGelfandPair.countingConvolution_comm (h : K.IsGelfandPair A) {f g : G → A}
    (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    countingConvolution f g = countingConvolution g f :=
  h f g hf hg

/-- A Gelfand pair is characterized by commutativity of counting convolution on left and right
`K`-invariant functions, without the finite-support condition of a Hecke function. -/
theorem isGelfandPair_iff_forall_invariant :
    K.IsGelfandPair A ↔ ∀ f g : G → A,
      (∀ x : G, ∀ k ∈ K, f (k * x) = f x ∧ f (x * k) = f x) →
      (∀ x : G, ∀ k ∈ K, g (k * x) = g x ∧ g (x * k) = g x) →
        countingConvolution f g = countingConvolution g f := by
  simp only [isGelfandPair_iff, isHeckeFunction_iff_of_finite]

/-! ### Comparison with the Hecke function algebra -/

/-- If the algebra of Hecke functions is commutative, then `(G, K)` is a Gelfand pair over `A`.
No condition on the coefficients is needed. -/
theorem isGelfandPair_of_isMulCommutative [IsMulCommutative (K.HeckeFunctionAlgebra A)] :
    K.IsGelfandPair A := fun f g hf hg ↦ by
  rw [hf.countingConvolution_eq_natCast_card_smul_heckeConv hg,
    hg.countingConvolution_eq_natCast_card_smul_heckeConv hf]
  -- `heckeConv f g` is the coercion of the product of `f` and `g` in the Hecke algebra.
  have hmul := congrArg DFunLike.coe
    (mul_comm' (⟨f, hf⟩ : K.HeckeFunctionAlgebra A) ⟨g, hg⟩)
  simp only [HeckeFunctionAlgebra.coe_mul, HeckeFunctionAlgebra.coe_mk] at hmul
  rw [hmul]

/-- If the order of `K` is left regular in `A`, for instance a nonzero element of a field, then
`(G, K)` is a Gelfand pair over `A` exactly when the algebra of Hecke functions is commutative. -/
theorem isGelfandPair_iff_isMulCommutative (hK : IsLeftRegular (Nat.card K : A)) :
    K.IsGelfandPair A ↔ IsMulCommutative (K.HeckeFunctionAlgebra A) := by
  refine ⟨fun h ↦ ⟨⟨fun f g ↦ HeckeFunctionAlgebra.ext fun x ↦ hK ?_⟩⟩,
    fun _ ↦ isGelfandPair_of_isMulCommutative⟩
  have hfg := congrFun (h.countingConvolution_comm f.isHeckeFunction g.isHeckeFunction) x
  rw [f.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv g.isHeckeFunction,
    g.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv f.isHeckeFunction] at hfg
  simpa only [Pi.smul_apply, smul_eq_mul, HeckeFunctionAlgebra.coe_mul] using hfg

/-- If the order of `K` vanishes in `A`, then counting convolution of bi-invariant functions is
zero, so `(G, K)` is a Gelfand pair over `A`. -/
theorem isGelfandPair_of_natCast_card_eq_zero (hK : (Nat.card K : A) = 0) :
    K.IsGelfandPair A := fun _ _ hf hg ↦ by
  rw [hf.countingConvolution_eq_natCast_card_smul_heckeConv hg,
    hg.countingConvolution_eq_natCast_card_smul_heckeConv hf, hK, zero_smul, zero_smul]

/-! ### Gelfand's trick -/

/-- **Gelfand's trick**, twisted by an automorphism: if an automorphism `τ` of `G` sends every
`g⁻¹` into the double coset `K g K`, then `(G, K)` is a Gelfand pair over every commutative
semiring. -/
theorem isGelfandPair_of_map_inv_mem_doubleCoset (τ : G ≃* G)
    (hτ : ∀ g : G, ∃ a ∈ K, ∃ b ∈ K, τ g⁻¹ = a * g * b) : K.IsGelfandPair A :=
  have : IsMulCommutative (K.HeckeFunctionAlgebra A) :=
    ⟨⟨HeckeFunctionAlgebra.commute_of_inv_mem_doubleCoset τ hτ⟩⟩
  isGelfandPair_of_isMulCommutative

/-- **Gelfand's trick**: if inversion preserves every double coset `K g K`, then `(G, K)` is a
Gelfand pair over every commutative semiring. -/
theorem isGelfandPair_of_inv_mem_doubleCoset
    (h : ∀ g : G, g⁻¹ ∈ DoubleCoset.doubleCoset g (K : Set G) K) : K.IsGelfandPair A :=
  isGelfandPair_of_map_inv_mem_doubleCoset (MulEquiv.refl G) fun g ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 (h g)
    exact ⟨a, ha, b, hb, hab⟩

/-! ### Examples -/

variable (A) in
/-- The pair `(G, G)` is a Gelfand pair over every commutative semiring. -/
theorem isGelfandPair_top : (⊤ : Subgroup G).IsGelfandPair A :=
  isGelfandPair_of_inv_mem_doubleCoset fun g ↦
    DoubleCoset.mem_doubleCoset.2 ⟨g⁻¹, mem_top _, g⁻¹, mem_top _, by group⟩

variable (K A) in
/-- In a commutative group, every subgroup gives a Gelfand pair over every commutative
semiring. -/
theorem isGelfandPair_of_isMulCommutative_group [IsMulCommutative G] : K.IsGelfandPair A :=
  fun f g _ _ ↦ TauCeti.countingConvolution_comm f g

/-- Over a nontrivial commutative semiring, `(G, 1)` is a Gelfand pair exactly when `G` is
commutative: for the trivial subgroup, the bi-invariant functions are all functions and counting
convolution is the multiplication of the group algebra. -/
theorem isGelfandPair_bot_iff [Nontrivial A] :
    (⊥ : Subgroup G).IsGelfandPair A ↔ IsMulCommutative G := by
  classical
  refine ⟨fun h ↦ isMulCommutative_iff.2 fun a b ↦ ?_,
    fun _ ↦ isGelfandPair_of_isMulCommutative_group _ _⟩
  have hbot (c : G) : (⊥ : Subgroup G).IsHeckeFunction (Pi.single c (1 : A)) :=
    isHeckeFunction_iff_of_finite.2 fun _ _ hk ↦ by simp [mem_bot.1 hk]
  -- Evaluate both convolutions of the point masses at `a` and `b` at the point `a * b`.
  have hab := congrFun (h.countingConvolution_comm (hbot a) (hbot b)) (a * b)
  simp only [countingConvolution_single_right, mul_inv_cancel_right, Pi.single_eq_same,
    Pi.single_apply, mul_one] at hab
  split_ifs at hab with hba
  · exact mul_inv_eq_iff_eq_mul.1 hba
  · exact absurd hab one_ne_zero

end CommSemiring

/-! ### Normalized convolution -/

section Semifield

variable {K : Subgroup G} {A : Type*} [Semifield A]

/-- If the order of `G` is nonzero in a semifield `A`, then `(G, K)` is a Gelfand pair over `A`
exactly when normalized convolution is commutative on the bi-invariant functions. -/
theorem isGelfandPair_iff_normalizedConvolution_comm (hG : (Fintype.card G : A) ≠ 0) :
    K.IsGelfandPair A ↔ ∀ f g : G → A, K.IsHeckeFunction f → K.IsHeckeFunction g →
      normalizedConvolution f g = normalizedConvolution g f := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution]
  refine ⟨fun h f g hf hg ↦ by rw [h.countingConvolution_comm hf hg], fun h f g hf hg ↦ ?_⟩
  rw [← smul_inv_smul₀ hG (countingConvolution f g), h f g hf hg, smul_inv_smul₀ hG]

end Semifield

end Subgroup
