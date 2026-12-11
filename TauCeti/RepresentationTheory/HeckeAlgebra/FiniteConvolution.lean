/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.FiniteConvolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.GroupTheory.Coset.Basic

/-!
# Counting and normalized convolution at a finite level

For a finite group `G` and subgroup `K`, counting convolution of bi-invariant functions
is `|K|` times the product in `Subgroup.HeckeFunctionAlgebra`. In particular it closes on
the same space of functions in every characteristic. If the order of `G` is nonzero
in the coefficient semifield, scaling the coset-sum coordinates by `|G| / |K|` gives
coordinates for normalized convolution, in which the subgroup indicator scaled by that
ratio is the identity. If the cast group order vanishes, the normalized functions and
the normalized convolution are zero.
-/

public section

open scoped BigOperators
open TauCeti

namespace Subgroup

variable {A G : Type*} [Group G] {K : Subgroup G} [Fintype G]

/-- Summing over the group counts each left coset `|K|` times in Hecke convolution. The
first function needs right invariance and the second needs left invariance. -/
theorem countingConvolution_apply_eq_natCast_card_mul_heckeConv [CommSemiring A] (K : Subgroup G)
    {f g : G → A}
    (hf : ∀ x : G, ∀ k ∈ K, f (x * k) = f x)
    (hg : ∀ x : G, ∀ k ∈ K, g (k * x) = g x) (x : G) :
    countingConvolution f g x = (Nat.card K : A) * K.heckeConv f g x := by
  classical
  let : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  let F (q : G ⧸ K) := f q.out * g (q.out⁻¹ * x)
  have hterm (y z : G) (hyz : (y : G ⧸ K) = (z : G ⧸ K)) :
      f y * g (y⁻¹ * x) = f z * g (z⁻¹ * x) := by
    have hk : z⁻¹ * y ∈ K := QuotientGroup.eq.mp hyz.symm
    calc
      _ = f (z * (z⁻¹ * y)) * g ((z * (z⁻¹ * y))⁻¹ * x) := by simp
      _ = _ := by rw [hf _ _ hk, mul_inv_rev, mul_assoc, hg _ _ (K.inv_mem hk)]
  rw [countingConvolution_apply_left, ← smul_eq_mul, Nat.cast_smul_eq_nsmul,
    heckeConv_def, finsum_eq_sum_of_fintype, ← relIndex_bot_left,
    ← sum_comp_quotientMapOfLE (bot_le : (⊥ : Subgroup G) ≤ K) F]
  symm
  refine Fintype.sum_equiv (QuotientGroup.quotientBot (G := G)).toEquiv _ _ fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H y =>
    rw [quotientMapOfLE_apply_mk]
    exact hterm _ _ (QuotientGroup.out_eq' (y : G ⧸ K))

/-- On Hecke functions, counting convolution is the Hecke product scaled by the subgroup
order. -/
theorem IsHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv [CommSemiring A]
    {f g : G → A} (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    countingConvolution f g = (Nat.card K : A) • K.heckeConv f g :=
  funext (K.countingConvolution_apply_eq_natCast_card_mul_heckeConv
    (fun _ _ h ↦ hf.mul_right _ h) (fun _ _ h ↦ hg.mul_left _ h))

/-- Counting convolution preserves bi-invariance, even if the subgroup order vanishes
in the coefficient semiring. -/
theorem IsHeckeFunction.countingConvolution [CommSemiring A] {f g : G → A}
    (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    K.IsHeckeFunction (countingConvolution f g) := by
  rw [hf.countingConvolution_eq_natCast_card_smul_heckeConv hg]
  exact (hf.heckeConv hg).smul _

/-- Normalized convolution preserves bi-invariance. -/
theorem IsHeckeFunction.normalizedConvolution [Semifield A] {f g : G → A}
    (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    K.IsHeckeFunction (normalizedConvolution f g) := by
  rw [normalizedConvolution_eq_inv_card_smul_countingConvolution]
  exact (hf.countingConvolution hg).smul _

end Subgroup

namespace Subgroup.HeckeFunctionAlgebra

variable {A G : Type*} [Group G] {K : Subgroup G} [Fintype G] [Semifield A]

/-- Scale a Hecke function by `|G| / |K|`. This gives its coordinates for normalized
convolution when the group order is nonzero in the coefficient semifield. -/
noncomputable def toNormalizedFunction (f : K.HeckeFunctionAlgebra A) : G → A :=
  ((Fintype.card G : A) / (Nat.card K : A)) • ⇑f

/-- The normalized function is the scalar multiple by the ratio of the two orders. -/
theorem toNormalizedFunction_eq_card_div_smul (f : K.HeckeFunctionAlgebra A) :
    f.toNormalizedFunction = ((Fintype.card G : A) / (Nat.card K : A)) • ⇑f :=
  (rfl)

/-- In normalized coordinates each value is scaled by the ratio of the two orders. -/
theorem toNormalizedFunction_apply (f : K.HeckeFunctionAlgebra A) (x : G) :
    f.toNormalizedFunction x = ((Fintype.card G : A) / (Nat.card K : A)) * f x :=
  (rfl)

/-- The zero Hecke function has zero normalized coordinates. -/
@[simp] theorem toNormalizedFunction_zero :
    (0 : K.HeckeFunctionAlgebra A).toNormalizedFunction = 0 := by
  simp [toNormalizedFunction]

/-- Normalized coordinates preserve addition. -/
@[simp] theorem toNormalizedFunction_add (f g : K.HeckeFunctionAlgebra A) :
    (f + g).toNormalizedFunction = f.toNormalizedFunction + g.toNormalizedFunction := by
  simp [toNormalizedFunction, smul_add]

/-- Normalized coordinates preserve scalar multiplication. -/
@[simp] theorem toNormalizedFunction_smul (a : A) (f : K.HeckeFunctionAlgebra A) :
    (a • f).toNormalizedFunction = a • f.toNormalizedFunction := by
  simp only [toNormalizedFunction_eq_card_div_smul, coe_smul, smul_comm a]

/-- The normalized function is bi-invariant. -/
theorem isHeckeFunction_toNormalizedFunction (f : K.HeckeFunctionAlgebra A) :
    K.IsHeckeFunction f.toNormalizedFunction := by
  rw [toNormalizedFunction_eq_card_div_smul]
  exact f.isHeckeFunction.smul _

/-- Recover coset-sum coordinates from a normalized bi-invariant function by scaling
by `|K| / |G|`. The inverse laws require the group order to be nonzero in `A`. -/
noncomputable def ofNormalizedFunction {f : G → A} (hf : K.IsHeckeFunction f) :
    K.HeckeFunctionAlgebra A :=
  ⟨((Nat.card K : A) / (Fintype.card G : A)) • f, hf.smul _⟩

/-- In coset-sum coordinates each normalized value is scaled by `|K| / |G|`. -/
@[simp] theorem ofNormalizedFunction_apply {f : G → A} (hf : K.IsHeckeFunction f) (x : G) :
    ofNormalizedFunction hf x = ((Nat.card K : A) / (Fintype.card G : A)) * f x :=
  (rfl)

/-- Converting normalized coordinates back and forth recovers the original function
when the group order is nonzero. -/
@[simp] theorem toNormalizedFunction_ofNormalizedFunction (hG : (Fintype.card G : A) ≠ 0)
    {f : G → A} (hf : K.IsHeckeFunction f) :
    (ofNormalizedFunction hf).toNormalizedFunction = f := by
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  funext x
  rw [toNormalizedFunction_apply, ofNormalizedFunction_apply, ← mul_assoc, div_mul_div_cancel₀ hK,
    div_self hG, one_mul]

/-- Converting coset-sum coordinates back and forth recovers the original Hecke function
when the group order is nonzero. -/
@[simp] theorem ofNormalizedFunction_toNormalizedFunction (hG : (Fintype.card G : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A) :
    ofNormalizedFunction f.isHeckeFunction_toNormalizedFunction = f := by
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  ext x
  rw [ofNormalizedFunction_apply, toNormalizedFunction_apply, ← mul_assoc, div_mul_div_cancel₀ hG,
    div_self hK, one_mul]

/-- The normalized coordinates recover all bi-invariant functions when the group order is
nonzero. -/
theorem range_toNormalizedFunction (hG : (Fintype.card G : A) ≠ 0) :
    Set.range (toNormalizedFunction : K.HeckeFunctionAlgebra A → G → A) =
      {f | K.IsHeckeFunction f} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact g.isHeckeFunction_toNormalizedFunction
  · intro hf
    exact ⟨ofNormalizedFunction hf, toNormalizedFunction_ofNormalizedFunction hG hf⟩

/-- The normalized coordinates distinguish Hecke algebra elements whenever the group order
is nonzero. -/
theorem toNormalizedFunction_injective (hG : (Fintype.card G : A) ≠ 0) :
    Function.Injective (toNormalizedFunction : K.HeckeFunctionAlgebra A → G → A) := by
  intro f g h
  have hl : Function.LeftInverse
      (fun p : {p : G → A // K.IsHeckeFunction p} ↦ ofNormalizedFunction p.property)
      (fun p : K.HeckeFunctionAlgebra A ↦ ⟨p.toNormalizedFunction,
        p.isHeckeFunction_toNormalizedFunction⟩) := ofNormalizedFunction_toNormalizedFunction hG
  exact hl.injective (Subtype.ext h)

/-- The Hecke algebra unit maps to the subgroup indicator scaled by `|G| / |K|`. -/
@[simp] theorem toNormalizedFunction_one :
    (1 : K.HeckeFunctionAlgebra A).toNormalizedFunction =
      ((Fintype.card G : A) / (Nat.card K : A)) • Set.indicator (K : Set G) 1 := by
  rw [toNormalizedFunction_eq_card_div_smul, coe_one]

/-- Scaling by `|G| / |K|` carries the Hecke algebra product to normalized convolution.
When the group order vanishes in the coefficient semifield, both sides are zero. -/
@[simp] theorem toNormalizedFunction_mul (f g : K.HeckeFunctionAlgebra A) :
    (f * g).toNormalizedFunction =
      normalizedConvolution f.toNormalizedFunction g.toNormalizedFunction := by
  simp only [toNormalizedFunction_eq_card_div_smul,
    normalizedConvolution_eq_inv_card_smul_countingConvolution, countingConvolution_smul_left,
    countingConvolution_smul_right,
    f.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv g.isHeckeFunction, coe_mul,
    smul_smul]
  congr 1
  by_cases hG : (Fintype.card G : A) = 0
  · simp [hG]
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  field_simp

end Subgroup.HeckeFunctionAlgebra

namespace Subgroup.IsHeckeFunction

open HeckeFunctionAlgebra

variable {A G : Type*} [Semifield A] [Group G] [Fintype G] {K : Subgroup G}

-- Match the scaled indicator whether simp keeps Nat.card or rewrites it to Fintype.card.
/-- The subgroup indicator scaled by `|G| / |K|` is a left normalized convolution
identity on bi-invariant functions when the group order is nonzero in the coefficient semifield. -/
@[simp] theorem normalizedConvolution_smul_indicator_one_left
    {f : G → A} (hf : K.IsHeckeFunction f) (hG : (Fintype.card G : A) ≠ 0)
    {c : A} (hc : c = (Fintype.card G : A) / (Nat.card K : A)) :
    TauCeti.normalizedConvolution (c • Set.indicator (K : Set G) 1) f = f := by
  obtain ⟨g, rfl⟩ : f ∈ Set.range
      (toNormalizedFunction : K.HeckeFunctionAlgebra A → G → A) := by
    rwa [range_toNormalizedFunction hG]
  rw [hc, ← toNormalizedFunction_one, ← toNormalizedFunction_mul, one_mul]

/-- The subgroup indicator scaled by `|G| / |K|` is a right normalized convolution
identity on bi-invariant functions when the group order is nonzero in the coefficient semifield. -/
@[simp] theorem normalizedConvolution_smul_indicator_one_right
    {f : G → A} (hf : K.IsHeckeFunction f) (hG : (Fintype.card G : A) ≠ 0)
    {c : A} (hc : c = (Fintype.card G : A) / (Nat.card K : A)) :
    TauCeti.normalizedConvolution f (c • Set.indicator (K : Set G) 1) = f := by
  obtain ⟨g, rfl⟩ : f ∈ Set.range
      (toNormalizedFunction : K.HeckeFunctionAlgebra A → G → A) := by
    rwa [range_toNormalizedFunction hG]
  rw [hc, ← toNormalizedFunction_one, ← toNormalizedFunction_mul, mul_one]

end Subgroup.IsHeckeFunction
