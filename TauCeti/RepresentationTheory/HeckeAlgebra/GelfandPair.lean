/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution

/-!
# Finite Gelfand pairs

For a subgroup `K` of a finite group `G`, a function `f : G → k` is `K`-bi-invariant if
`f (a * x * b) = f x` for all `a b ∈ K`. Counting convolution
`(f ⋆ g) x = ∑ y, f (x * y⁻¹) * g y` preserves bi-invariance in every characteristic, and
`(G, K)` is a **Gelfand pair** over `k` if counting convolution is commutative on the
bi-invariant functions. When the order of `G` is nonzero in `k`, this is the same as
commutativity of the normalized convolution `|G|⁻¹ • (f ⋆ g)`.

**Gelfand's trick**: if inversion maps every double coset `K x K` to itself, then `(G, K)` is a
Gelfand pair over every commutative semiring. More generally it suffices that some automorphism
`τ` of `G` maps every `x⁻¹` into `K x K`; this is `Subgroup.IsHeckeFunction.heckeConv_comm`,
transported along the comparison of counting convolution with Hecke convolution.

For the trivial subgroup every function is bi-invariant, and `(G, ⊥)` is a Gelfand pair over a
nontrivial coefficient ring exactly when `G` is commutative. For `K = G` the bi-invariant functions
are the constants, and `(G, G)` is always a Gelfand pair.

## Main definitions

* `Subgroup.BiInvariant`: invariance under left and right translation by `K`.
* `Subgroup.IsGelfandPair`: commutativity of counting convolution on the bi-invariant functions.

## Main results

* `Subgroup.biInvariant_iff_isHeckeFunction`: on a finite group, bi-invariant functions are the
  Hecke functions.
* `Subgroup.convolution_biinvariant`: counting convolution preserves bi-invariance.
* `Subgroup.gelfand_iff_normalized`: the counting and the normalized Gelfand conditions agree when
  the group order is nonzero in `k`.
* `Subgroup.isGelfandPair_of_mulEquiv`, `Subgroup.gelfand_trick`: Gelfand's trick, with an
  automorphism and with inversion.
* `Subgroup.isGelfandPair_bot_iff`, `Subgroup.isGelfandPair_top`: the trivial and the full
  subgroup.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.1, (1.1)–(1.3).
-/

public section

open TauCeti

namespace Subgroup

variable {k G : Type*} [Group G]

/-- A function is `K`-bi-invariant if it is invariant under left and right translation by
elements of `K`. -/
def BiInvariant (K : Subgroup G) (f : G → k) : Prop :=
  ∀ a b : K, ∀ x : G, f (a * x * b) = f x

/-- The defining property of `Subgroup.BiInvariant`. -/
theorem biInvariant_iff {K : Subgroup G} {f : G → k} :
    K.BiInvariant f ↔ ∀ a b : K, ∀ x : G, f (a * x * b) = f x :=
  Iff.rfl

variable {K : Subgroup G} {f g : G → k}

/-- A bi-invariant function is left `K`-invariant. -/
theorem BiInvariant.mul_left (hf : K.BiInvariant f) (x : G) {a : G} (ha : a ∈ K) :
    f (a * x) = f x := by
  simpa using hf ⟨a, ha⟩ 1 x

/-- A bi-invariant function is right `K`-invariant. -/
theorem BiInvariant.mul_right (hf : K.BiInvariant f) (x : G) {b : G} (hb : b ∈ K) :
    f (x * b) = f x := by
  simpa using hf 1 ⟨b, hb⟩ x

/-- A Hecke function is bi-invariant. -/
theorem IsHeckeFunction.biInvariant [CommSemiring k] (hf : K.IsHeckeFunction f) :
    K.BiInvariant f := fun a b x => by
  rw [hf.mul_right _ b.property, hf.mul_left _ a.property]

/-- On a finite group, a bi-invariant function is a Hecke function. -/
theorem BiInvariant.isHeckeFunction [CommSemiring k] [Finite G] (hf : K.BiInvariant f) :
    K.IsHeckeFunction f :=
  isHeckeFunction_iff.2 ⟨Set.toFinite _, fun x _ ha => ⟨hf.mul_left x ha, hf.mul_right x ha⟩⟩

/-- On a finite group, the bi-invariant functions are the Hecke functions. -/
theorem biInvariant_iff_isHeckeFunction [CommSemiring k] [Finite G] :
    K.BiInvariant f ↔ K.IsHeckeFunction f :=
  ⟨BiInvariant.isHeckeFunction, IsHeckeFunction.biInvariant⟩

/-- Every function is bi-invariant for the trivial subgroup. -/
theorem biInvariant_bot (f : G → k) : (⊥ : Subgroup G).BiInvariant f := fun a b x => by
  rw [(mem_bot.1 a.property : (a : G) = 1), (mem_bot.1 b.property : (b : G) = 1), one_mul,
    mul_one]

/-- The functions that are bi-invariant for the full subgroup are the constant functions. -/
theorem biInvariant_top_iff : (⊤ : Subgroup G).BiInvariant f ↔ ∀ x, f x = f 1 := by
  refine ⟨fun hf x => by simpa using hf.mul_right 1 (mem_top x), fun hf _ _ x => ?_⟩
  rw [hf, hf x]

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

/-- Counting convolution preserves bi-invariance, in every characteristic. -/
theorem convolution_biinvariant [CommSemiring k] (K : Subgroup G) (f g : G → k)
    (hf : K.BiInvariant f) (hg : K.BiInvariant g) :
    K.BiInvariant (countingConvolution f g) :=
  (hf.isHeckeFunction.countingConvolution hg.isHeckeFunction).biInvariant

/-- Normalized convolution preserves bi-invariance. -/
theorem BiInvariant.normalizedConvolution [Semifield k] (hf : K.BiInvariant f)
    (hg : K.BiInvariant g) : K.BiInvariant (normalizedConvolution f g) :=
  (hf.isHeckeFunction.normalizedConvolution hg.isHeckeFunction).biInvariant

/-- If the order of `G` is nonzero in `k`, the counting and the normalized convolution give the
same Gelfand condition. -/
theorem gelfand_iff_normalized [Semifield k] (K : Subgroup G)
    (hcard : (Fintype.card G : k) ≠ 0) :
    K.IsGelfandPair k ↔ ∀ f g : G → k, K.BiInvariant f → K.BiInvariant g →
      normalizedConvolution f g = normalizedConvolution g f := by
  simp only [normalizedConvolution_eq_inv_card_smul_countingConvolution,
    (isUnit_iff_ne_zero.2 (inv_ne_zero hcard)).smul_left_cancel, isGelfandPair_iff]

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
theorem isGelfandPair_top [CommSemiring k] : (⊤ : Subgroup G).IsGelfandPair k :=
  gelfand_trick ⊤ fun x => ⟨⟨x⁻¹ * x⁻¹, mem_top _⟩, 1, by simp [mul_assoc]⟩

/-- Counting convolution of two point masses is the point mass at the product. -/
theorem countingConvolution_single_single [DecidableEq G] [Semiring k] (a b : G) :
    countingConvolution (Pi.single a (1 : k)) (Pi.single b 1) = Pi.single (a * b) 1 := by
  funext x
  rw [countingConvolution_apply, Finset.sum_eq_single b (fun y _ hy => by simp [hy])
    (by simp), Pi.single_eq_same, mul_one]
  by_cases hx : x = a * b
  · simp [hx]
  · rw [Pi.single_eq_of_ne (by rintro rfl; exact hx (by group)), Pi.single_eq_of_ne hx]

/-- For the trivial subgroup, `(G, ⊥)` is a Gelfand pair over a nontrivial commutative semiring
exactly when `G` is commutative. -/
theorem isGelfandPair_bot_iff [CommSemiring k] [Nontrivial k] :
    (⊥ : Subgroup G).IsGelfandPair k ↔ ∀ a b : G, a * b = b * a := by
  classical
  refine ⟨fun h a b => ?_, fun h => ?_⟩
  · have := congr_fun (h (Pi.single a 1) (Pi.single b 1) (biInvariant_bot _) (biInvariant_bot _))
      (a * b)
    rw [countingConvolution_single_single, countingConvolution_single_single,
      Pi.single_eq_same] at this
    by_contra hab
    rw [Pi.single_eq_of_ne hab] at this
    exact one_ne_zero this
  · let τ : G ≃* G :=
      { Equiv.inv G with map_mul' := fun a b => by simp [mul_inv_rev, h a⁻¹ b⁻¹] }
    exact isGelfandPair_of_mulEquiv τ fun x => ⟨1, one_mem _, 1, one_mem _, by simp [τ]⟩

end Fintype

end Subgroup
