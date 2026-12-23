/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution

/-!
# Finite Gelfand pairs

For a subgroup `K` of a finite group `G`, a function `f : G → k` is `K`-bi-invariant
(`Subgroup.BiInvariant`) if `f (a * x * b) = f x` for all `a b ∈ K`. Counting convolution
`(f ⋆ g) x = ∑ y, f (x * y⁻¹) * g y` preserves bi-invariance in every characteristic, and
`(G, K)` is a **Gelfand pair** over `k` if counting convolution is commutative on the
bi-invariant functions. When the order of `G` is nonzero in `k`, this is the same as
commutativity of the normalized convolution `|G|⁻¹ • (f ⋆ g)`.

**Gelfand's trick**: if inversion maps every double coset `K x K` to itself, then `(G, K)` is a
Gelfand pair over every commutative semiring. More generally it suffices that some automorphism
`τ` of `G` maps every `x⁻¹` into `K x K`; this is `Subgroup.IsHeckeFunction.heckeConv_comm`,
transported along the comparison of counting convolution with Hecke convolution.

For the trivial subgroup every function is bi-invariant, and `(G, ⊥)` is a Gelfand pair over a
nontrivial commutative semiring exactly when `G` is commutative. For `K = G` the bi-invariant
functions are the constants, and `(G, G)` is a Gelfand pair over every commutative semiring.

## Main definitions

* `Subgroup.IsGelfandPair`: commutativity of counting convolution on the bi-invariant functions.

## Main results

* `Subgroup.biInvariant_iff_isHeckeFunction`: on a finite group, bi-invariant functions are the
  Hecke functions.
* `Subgroup.convolution_biinvariant`: counting convolution preserves bi-invariance.
* `Subgroup.gelfand_iff_normalized`: the counting and the normalized Gelfand conditions agree when
  the group order is nonzero in `k`.
* `Subgroup.isGelfandPair_of_isMulCommutative`, `Subgroup.isGelfandPair_iff_isMulCommutative`:
  comparison with commutativity of `Subgroup.HeckeFunctionAlgebra`, the converse needing the
  order of `K` to be left regular in `k`; `Subgroup.isGelfandPair_of_natCast_card_eq_zero`: if
  the order of `K` vanishes in `k`, every pair is a Gelfand pair over `k`.
* `Subgroup.isGelfandPair_of_mulEquiv`, `Subgroup.gelfand_trick`: Gelfand's trick, with an
  automorphism and with inversion.
* `Subgroup.isGelfandPair_bot_iff`, `Subgroup.isGelfandPair_top`: the trivial and the full
  subgroup; `Subgroup.isGelfandPair_of_isMulCommutative_group`: every subgroup of a commutative
  group.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.1, (1.1)–(1.3).
-/

public section

open TauCeti

namespace Subgroup

variable {k G : Type*} [Group G] {K : Subgroup G} {f g : G → k}

/-- A Hecke function is bi-invariant. -/
theorem IsHeckeFunction.biInvariant [CommSemiring k] (hf : K.IsHeckeFunction f) :
    K.BiInvariant f := biInvariant_iff.2 fun a b x => by
  rw [hf.mul_right _ b.property, hf.mul_left _ a.property]

/-- On a finite group, a bi-invariant function is a Hecke function. -/
theorem BiInvariant.isHeckeFunction [CommSemiring k] [Finite G] (hf : K.BiInvariant f) :
    K.IsHeckeFunction f :=
  isHeckeFunction_iff.2 ⟨Set.toFinite _, fun x _ ha => ⟨hf.mul_left x ha, hf.mul_right x ha⟩⟩

/-- On a finite group, the bi-invariant functions are the Hecke functions. -/
theorem biInvariant_iff_isHeckeFunction [CommSemiring k] [Finite G] :
    K.BiInvariant f ↔ K.IsHeckeFunction f :=
  ⟨BiInvariant.isHeckeFunction, IsHeckeFunction.biInvariant⟩

section Fintype

variable [Fintype G]

variable (k) in
/-- `(G, K)` is a **Gelfand pair** over `k` if counting convolution is commutative on the
`K`-bi-invariant functions `G → k`. -/
def IsGelfandPair [AddCommMonoid k] [Mul k] (K : Subgroup G) : Prop :=
  ∀ f g : G → k, K.BiInvariant f → K.BiInvariant g →
    countingConvolution f g = countingConvolution g f

variable (k) in
/-- The defining property of `Subgroup.IsGelfandPair`. -/
theorem isGelfandPair_iff [AddCommMonoid k] [Mul k] :
    K.IsGelfandPair k ↔ ∀ f g : G → k, K.BiInvariant f → K.BiInvariant g →
      countingConvolution f g = countingConvolution g f :=
  Iff.rfl

/-- In a Gelfand pair, counting convolution of two bi-invariant functions is commutative. -/
theorem IsGelfandPair.countingConvolution_comm [AddCommMonoid k] [Mul k] (h : K.IsGelfandPair k)
    (hf : K.BiInvariant f) (hg : K.BiInvariant g) :
    countingConvolution f g = countingConvolution g f :=
  h f g hf hg

/-- Counting convolution preserves bi-invariance, in every characteristic. -/
theorem convolution_biinvariant [AddCommMonoid k] [Mul k] (K : Subgroup G) (f g : G → k)
    (hf : K.BiInvariant f) (hg : K.BiInvariant g) :
    K.BiInvariant (countingConvolution f g) := biInvariant_iff.2 fun a b x => by
  rw [countingConvolution_apply, countingConvolution_apply]
  refine Fintype.sum_equiv (Equiv.mulRight (b : G)⁻¹) _ _ fun y => ?_
  rw [Equiv.coe_mulRight, mul_inv_rev, inv_inv, hg.mul_right y (inv_mem b.property), mul_assoc,
    mul_assoc, hf.mul_left _ a.property]

/-- Normalized convolution preserves bi-invariance. -/
theorem BiInvariant.normalizedConvolution [DivisionSemiring k] (hf : K.BiInvariant f)
    (hg : K.BiInvariant g) : K.BiInvariant (normalizedConvolution f g) :=
  biInvariant_iff.2 fun a b x => by
    rw [normalizedConvolution_apply, normalizedConvolution_apply,
      biInvariant_iff.1 (convolution_biinvariant K f g hf hg) a b x]

/-- If the order of `G` is nonzero in `k`, the counting and the normalized convolution give the
same Gelfand condition. -/
theorem gelfand_iff_normalized [DivisionSemiring k] (K : Subgroup G)
    (hcard : (Fintype.card G : k) ≠ 0) :
    K.IsGelfandPair k ↔ ∀ f g : G → k, K.BiInvariant f → K.BiInvariant g →
      normalizedConvolution f g = normalizedConvolution g f := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    (isUnit_iff_ne_zero.2 (inv_ne_zero hcard)).smul_left_cancel, isGelfandPair_iff]

/-- If the algebra of Hecke functions is commutative, then `(G, K)` is a Gelfand pair over `k`.
No condition on the coefficients is needed. -/
theorem isGelfandPair_of_isMulCommutative [CommSemiring k]
    [IsMulCommutative (K.HeckeFunctionAlgebra k)] : K.IsGelfandPair k := fun f g hf hg ↦ by
  rw [hf.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv hg.isHeckeFunction,
    hg.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv hf.isHeckeFunction]
  -- `heckeConv f g` is the coercion of the product of `f` and `g` in the Hecke algebra.
  have hmul := congrArg DFunLike.coe (mul_comm'
    (⟨f, hf.isHeckeFunction⟩ : K.HeckeFunctionAlgebra k) ⟨g, hg.isHeckeFunction⟩)
  simp only [HeckeFunctionAlgebra.coe_mul, HeckeFunctionAlgebra.coe_mk] at hmul
  rw [hmul]

/-- If the order of `K` is left regular in `k`, for instance a nonzero element of a field, then
`(G, K)` is a Gelfand pair over `k` exactly when the algebra of Hecke functions is commutative. -/
theorem isGelfandPair_iff_isMulCommutative [CommSemiring k]
    (hK : IsLeftRegular (Nat.card K : k)) :
    K.IsGelfandPair k ↔ IsMulCommutative (K.HeckeFunctionAlgebra k) := by
  rw [isGelfandPair_iff, ← K.countingConvolution_comm_iff_isMulCommutative hK]
  simp only [biInvariant_iff_isHeckeFunction]

/-- If the order of `K` vanishes in `k`, then counting convolution of bi-invariant functions is
zero, so `(G, K)` is a Gelfand pair over `k`. -/
theorem isGelfandPair_of_natCast_card_eq_zero [CommSemiring k] (hK : (Nat.card K : k) = 0) :
    K.IsGelfandPair k := fun _ _ hf hg ↦ by
  rw [hf.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv hg.isHeckeFunction,
    hg.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv hf.isHeckeFunction, hK,
    zero_smul, zero_smul]

/-- **Gelfand's trick, with an automorphism.** If an automorphism `τ` of `G` maps every `x⁻¹`
into the double coset `K x K`, then `(G, K)` is a Gelfand pair over every commutative
semiring. -/
theorem isGelfandPair_of_mulEquiv [CommSemiring k] (τ : G ≃* G)
    (hτ : ∀ x : G, ∃ a ∈ K, ∃ b ∈ K, τ x⁻¹ = a * x * b) : K.IsGelfandPair k := by
  intro f g hf hg
  rw [hf.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv hg.isHeckeFunction,
    hg.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv hf.isHeckeFunction,
    hf.isHeckeFunction.heckeConv_comm hg.isHeckeFunction τ hτ]

/-- **Gelfand's trick.** If inversion maps every double coset `K x K` to itself, then `(G, K)` is
a Gelfand pair over every commutative semiring. -/
theorem gelfand_trick [CommSemiring k] (K : Subgroup G)
    (h : ∀ x : G, ∃ a b : K, x⁻¹ = a * x * b) : K.IsGelfandPair k :=
  isGelfandPair_of_mulEquiv (MulEquiv.refl G) fun x => by
    obtain ⟨a, b, hab⟩ := h x
    exact ⟨a, a.property, b, b.property, hab⟩

/-- The full subgroup gives a Gelfand pair: the bi-invariant functions are the constants. -/
@[simp] theorem isGelfandPair_top [AddCommMonoid k] [CommMagma k] :
    (⊤ : Subgroup G).IsGelfandPair k := by
  intro f g hf hg
  rw [biInvariant_top_iff] at hf hg
  funext x
  rw [countingConvolution_apply, countingConvolution_apply]
  exact Finset.sum_congr rfl fun y _ => by rw [hf (x * y⁻¹), hg y, hg (x * y⁻¹), hf y, mul_comm]

/-- In a commutative group, every subgroup gives a Gelfand pair over every commutative
coefficient semiring. -/
theorem isGelfandPair_of_isMulCommutative_group [IsMulCommutative G] [AddCommMonoid k]
    [CommMagma k] : K.IsGelfandPair k :=
  fun f g _ _ ↦ TauCeti.countingConvolution_comm f g

/-- For the trivial subgroup, `(G, ⊥)` is a Gelfand pair over a nontrivial commutative semiring
exactly when `G` is commutative. -/
@[simp] theorem isGelfandPair_bot_iff [CommSemiring k] [Nontrivial k] :
    (⊥ : Subgroup G).IsGelfandPair k ↔ ∀ a b : G, a * b = b * a := by
  classical
  refine ⟨fun h a b => ?_, fun h => ?_⟩
  · have := congr_fun (h (Pi.single a 1) (Pi.single b 1) (biInvariant_bot _) (biInvariant_bot _))
      (a * b)
    rw [countingConvolution_single_single, countingConvolution_single_single,
      Pi.single_eq_same, mul_one] at this
    by_contra hab
    rw [Pi.single_eq_of_ne hab] at this
    exact one_ne_zero this
  · let τ : G ≃* G :=
      { Equiv.inv G with map_mul' := fun a b => by simp [mul_inv_rev, h a⁻¹ b⁻¹] }
    exact isGelfandPair_of_mulEquiv τ fun x => ⟨1, one_mem _, 1, one_mem _, by simp [τ]⟩

end Fintype

end Subgroup
