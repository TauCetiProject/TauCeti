/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.FiniteConvolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic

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
  rw [countingConvolution_apply_left]
  calc
    ∑ y : G, f y * g (y⁻¹ * x) =
        ∑ q : G ⧸ (⊥ : Subgroup G), F (quotientMapOfLE (bot_le : ⊥ ≤ K) q) := by
      symm
      refine Fintype.sum_equiv (QuotientGroup.quotientBot (G := G)).toEquiv _ _ fun q ↦ ?_
      induction q using QuotientGroup.induction_on with
      | H y =>
        rw [quotientMapOfLE_apply_mk, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
          QuotientGroup.quotientBot_mk]
        exact hterm _ _ (QuotientGroup.out_eq' (y : G ⧸ K))
    _ = (⊥ : Subgroup G).relIndex K • ∑ q : G ⧸ K, F q :=
      sum_comp_quotientMapOfLE bot_le F
    _ = (Nat.card K : A) * K.heckeConv f g x := by
      rw [relIndex_bot_left, ← Nat.cast_smul_eq_nsmul A, smul_eq_mul, heckeConv_def,
        finsum_eq_sum_of_fintype]

/-- On Hecke functions, counting convolution is the Hecke product scaled by the subgroup
order. -/
theorem IsHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv [CommSemiring A]
    {f g : G → A} (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    countingConvolution f g = (Nat.card K : A) • K.heckeConv f g :=
  funext (K.countingConvolution_apply_eq_natCast_card_mul_heckeConv
    (fun _ _ h ↦ hf.mul_right _ h) (fun _ _ h ↦ hg.mul_left _ h))

/-- Counting convolution commutes on the Hecke functions exactly when the Hecke algebra
is commutative, provided multiplication by the subgroup order is injective. -/
theorem countingConvolution_comm_iff_isMulCommutative [CommSemiring A] (K : Subgroup G)
    (hK : IsLeftRegular (Nat.card K : A)) :
    (∀ f g : G → A, K.IsHeckeFunction f → K.IsHeckeFunction g →
      countingConvolution f g = countingConvolution g f) ↔
      IsMulCommutative (K.HeckeFunctionAlgebra A) := by
  rw [isMulCommutative_iff]
  constructor
  · intro h f g
    have heq := h f g f.isHeckeFunction g.isHeckeFunction
    rw [f.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv g.isHeckeFunction,
      g.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv f.isHeckeFunction] at heq
    apply DFunLike.coe_injective
    rw [HeckeFunctionAlgebra.coe_mul, HeckeFunctionAlgebra.coe_mul]
    exact funext fun x ↦ hK (congrFun heq x)
  · intro h f g hf hg
    rw [hf.countingConvolution_eq_natCast_card_smul_heckeConv hg,
      hg.countingConvolution_eq_natCast_card_smul_heckeConv hf]
    have heq := congrArg DFunLike.coe (h ⟨f, hf⟩ ⟨g, hg⟩)
    simp only [HeckeFunctionAlgebra.coe_mul, HeckeFunctionAlgebra.coe_mk] at heq
    rw [heq]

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

/-- Hecke convolution with a function lifted from the left coset space equals counting
convolution scaled by `Ring.inverse` of the subgroup order when that order is a unit. -/
theorem heckeConv_cosetCoeff_eq_ringInverse_card_mul_countingConvolution {A G : Type*} [Group G]
    {K : Subgroup G} [Fintype G] [CommSemiring A] (hK : IsUnit (Nat.card K : A))
    (f : K.HeckeFunctionAlgebra A) (v : MonoidAlgebra A (G ⧸ K)) (x : G) :
    K.heckeConv (fun y : G ↦ v.coeff (y : G ⧸ K)) f x =
      Ring.inverse (Nat.card K : A) *
        countingConvolution (fun y : G ↦ v.coeff (y : G ⧸ K)) f x := by
  rw [K.countingConvolution_apply_eq_natCast_card_mul_heckeConv
    (fun y _ hg ↦ congrArg v.coeff (QuotientGroup.mk_mul_of_mem y hg))
    (fun _ _ h ↦ f.isHeckeFunction.mul_left _ h), Ring.inverse_mul_cancel_left _ _ hK]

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

/-- Normalized convolution with the normalized coordinates of a Hecke function equals
counting convolution with its coset-sum coordinates divided by the subgroup order. -/
theorem normalizedConvolution_toNormalizedFunction_apply (hG : (Fintype.card G : A) ≠ 0)
    (v : G → A) (f : K.HeckeFunctionAlgebra A) (x : G) :
    normalizedConvolution v f.toNormalizedFunction x =
      (Nat.card K : A)⁻¹ * countingConvolution v f x := by
  rw [normalizedConvolution_apply, toNormalizedFunction_eq_card_div_smul,
    countingConvolution_smul_right, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_assoc (Fintype.card G : A), inv_mul_cancel_left₀ hG]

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
  simp only [toNormalizedFunction_eq_card_div_smul, FunLike.coe_smul, smul_comm a]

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

/-- The zero function has zero coset-sum coordinates. -/
@[simp] theorem ofNormalizedFunction_zero :
    ofNormalizedFunction (K.isHeckeFunction_zero (A := A)) = 0 := by
  ext x
  simp

/-- Conversion to coset-sum coordinates preserves addition. -/
@[simp] theorem ofNormalizedFunction_add {f g : G → A}
    (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    ofNormalizedFunction (hf.add hg) = ofNormalizedFunction hf + ofNormalizedFunction hg := by
  ext x
  simp [mul_add]

/-- Conversion to coset-sum coordinates preserves scalar multiplication. -/
@[simp] theorem ofNormalizedFunction_smul {f : G → A} (hf : K.IsHeckeFunction f) (a : A) :
    ofNormalizedFunction (hf.smul a) = a • ofNormalizedFunction hf := by
  ext x
  simp [smul_eq_mul, mul_left_comm]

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

/-- The scaled subgroup indicator converts to the Hecke algebra unit when the group order
is nonzero in the coefficient semifield. -/
@[simp] theorem ofNormalizedFunction_smul_indicator_one (hG : (Fintype.card G : A) ≠ 0)
    {c : A} (hc : c = (Fintype.card G : A) / (Nat.card K : A)) :
    ofNormalizedFunction ((K.isHeckeFunction_indicator_one (A := A)).smul c) = 1 := by
  subst c
  apply toNormalizedFunction_injective hG
  rw [toNormalizedFunction_ofNormalizedFunction hG, toNormalizedFunction_one]

/-- Converting normalized convolution to coset-sum coordinates gives the Hecke product. -/
@[simp] theorem ofNormalizedFunction_normalizedConvolution {f g : G → A}
    (hf : K.IsHeckeFunction f) (hg : K.IsHeckeFunction g) :
    ofNormalizedFunction (hf.normalizedConvolution hg) =
      ofNormalizedFunction hf * ofNormalizedFunction hg := by
  by_cases hG : (Fintype.card G : A) = 0
  · have hzero {v : G → A} (hv : K.IsHeckeFunction v) : ofNormalizedFunction hv = 0 := by
      ext x
      simp [hG]
    rw [hzero, hzero hf, hzero hg, zero_mul]
  apply toNormalizedFunction_injective hG
  rw [toNormalizedFunction_mul, toNormalizedFunction_ofNormalizedFunction hG,
    toNormalizedFunction_ofNormalizedFunction hG, toNormalizedFunction_ofNormalizedFunction hG]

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
