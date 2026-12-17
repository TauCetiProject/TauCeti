/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Opposite.Congr
public import TauCeti.RingTheory.Morita.Corner.Multiplication.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Opposite

/-!
# Multiplication for the opposite idempotent

Reversing a tensor `x ⊗ y` in `Ae ⊗[eAe] eA` gives `op y ⊗ op x` in the corresponding
tensor product over the corner of the opposite ring. Under this equivalence multiplication
is carried to its opposite. In particular, `IsIdempotentElem.injective_idealMul_op_iff`
transports injectivity between the two sides for an arbitrary ring.

## References

* V. Dlab and C. M. Ringel, [A construction for quasi-hereditary algebras](
  https://www.numdam.org/item/CM_1989__70_2_155_0.pdf), p. 167, Lemma 2.
* N. Gao, S. Koenig and C. Psaroudakis, [Recollements of abelian categories and ideals in
  heredity chains](https://arxiv.org/abs/1804.08848), Remark 2.2, for left-right symmetry.
-/

public section

open scoped Pointwise
open MulOpposite TauCeti

namespace IsIdempotentElem

variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)

-- Both op and unop carry the left ideal Ae onto the corresponding right ideal.
private def reverseFactor {B : Type*} [Ring B] (f : B) (σ : A ≃+ B)
    (h : ∀ a, σ (a * e) = f * σ a) :
    he.InductionBimodule (RingHom.id he.Corner) ≃ₗ[ℤ] ↥(f • (⊤ : Submodule ℤ B)) :=
  (InductionBimodule.toIdeal.restrictScalars ℤ).trans
    (σ.toIntLinearEquiv.ofSubmodules ((Ideal.span {e}).restrictScalars ℤ)
      (f • (⊤ : Submodule ℤ B)) (by
        ext x
        rw [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
          exact ⟨σ b, Submodule.mem_top, (h b).symm⟩
        · rintro ⟨b, -, rfl⟩
          obtain ⟨a, rfl⟩ := σ.surjective b
          exact ⟨a * e, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩, h a⟩))

private theorem coe_reverseFactor {B : Type*} [Ring B] (f : B) (σ : A ≃+ B)
    (h : ∀ a, σ (a * e) = f * σ a) (x : he.InductionBimodule (RingHom.id he.Corner)) :
    (he.reverseFactor f σ h x : B) = σ x.val :=
  congrArg σ (InductionBimodule.coe_toIdeal x)

private theorem reverseFactor_mk {B : Type*} [Ring B] (f : B) (σ : A ≃+ B)
    (h : ∀ a, σ (a * e) = f * σ a) (a : A) :
    he.reverseFactor f σ h (InductionBimodule.mk a) = smulTopRetraction f (σ a) :=
  Subtype.ext (by simp [coe_reverseFactor, h, smul_eq_mul])

private theorem reverseFactor_symm_apply {B : Type*} [Ring B] (f : B) (σ : A ≃+ B)
    (h : ∀ a, σ (a * e) = f * σ a) (y : ↥(f • (⊤ : Submodule ℤ B))) :
    (he.reverseFactor f σ h).symm y = InductionBimodule.mk (σ.symm y.val) := by
  rw [← InductionBimodule.mk_val ((he.reverseFactor f σ h).symm y)]
  congr 1
  exact InductionBimodule.val_toIdeal_symm _

variable (he' : IsIdempotentElem (op e))

/-- Reversal of the tensor factors identifies the domains of multiplication for an idempotent
and its opposite. -/
def idealMulOpEquiv :
    he.Induction (RingHom.id he.Corner) ↥(e • (⊤ : Submodule ℤ A)) ≃ₗ[ℤ]
      he'.Induction (RingHom.id he'.Corner) ↥(op e • (⊤ : Submodule ℤ Aᵐᵒᵖ)) := by
  let f := he.reverseFactor (op e) opAddEquiv (fun _ ↦ rfl)
  let g := he'.reverseFactor e opAddEquiv.symm (fun _ ↦ rfl)
  let τ := he.cornerOpAlgEquiv ℤ he'
  -- The integer module structures on the factors agree after unfolding.
  have hf (c : he.Corner) (x : he.InductionBimodule (RingHom.id he.Corner)) :
      f (op c • x) = τ.symm (op c) • f x :=
    Subtype.ext (by
      erw [coe_reverseFactor, Corner.coe_smul, coe_reverseFactor]
      simp [τ, smul_eq_mul])
  have hg (c : he'.Corner) (x : he'.InductionBimodule (RingHom.id he'.Corner)) :
      g (op c • x) = unop (τ c) • g x :=
    Subtype.ext (by
      erw [coe_reverseFactor, Corner.coe_smul, coe_reverseFactor]
      simp [τ, smul_eq_mul])
  exact BalancedTensorProduct.reverseCongr τ.toEquiv f g hf hg

@[simp]
theorem idealMulOpEquiv_tmul (a : A) (x : ↥(e • (⊤ : Submodule ℤ A))) :
    he.idealMulOpEquiv he' (Induction.tmul he (RingHom.id he.Corner) a x) =
      Induction.tmul he' (RingHom.id he'.Corner) (op x.val) (smulTopRetraction (op e) (op a)) := by
  simp only [idealMulOpEquiv, Induction.tmul_def]
  -- The integer module structures on the quotient agree only after unfolding.
  erw [BalancedTensorProduct.reverseCongr_tmul]
  erw [reverseFactor_mk, reverseFactor_symm_apply]
  -- Both opAddEquiv and its double inverse act by op, so the first factor is
  -- definitionally InductionBimodule.mk (op x.val), as in Induction.tmul_def.
  rfl

@[simp]
theorem idealMulOpEquiv_symm_tmul (a : Aᵐᵒᵖ) (x : ↥(op e • (⊤ : Submodule ℤ Aᵐᵒᵖ))) :
    (he.idealMulOpEquiv he').symm (Induction.tmul he' (RingHom.id he'.Corner) a x) =
      Induction.tmul he (RingHom.id he.Corner) (unop x.val) (smulTopRetraction e (unop a)) := by
  simp only [idealMulOpEquiv, Induction.tmul_def]
  -- The integer module structures on the quotient agree only after unfolding.
  erw [BalancedTensorProduct.reverseCongr_symm_tmul]
  erw [reverseFactor_mk, reverseFactor_symm_apply]
  -- Here opAddEquiv.symm acts by unop on both factors, giving the same
  -- InductionBimodule.mk (unop x.val) as in Induction.tmul_def.
  rfl

/-- Opposition intertwines the two multiplication maps. -/
@[simp]
theorem coe_idealMul_idealMulOpEquiv
    (z : he.Induction (RingHom.id he.Corner) ↥(e • (⊤ : Submodule ℤ A))) :
    (he'.idealMul (he.idealMulOpEquiv he' z) : Aᵐᵒᵖ) = op (he.idealMul z : A) := by
  induction z using Induction.induction_on with
  | tmul a x =>
    have hx : e * (x : A) = x := he.smul_eq_self_of_mem_smul_top x.property
    simp only [idealMulOpEquiv_tmul, coe_idealMul_tmul, coe_smulTopRetraction_apply, smul_eq_mul,
      ← op_mul, mul_assoc, hx]
  | add x y hx hy => simp only [map_add, AddMemClass.coe_add, hx, hy, MulOpposite.op_add]

/-- Inverse reversal transports multiplication back from the opposite ring. -/
@[simp]
theorem coe_idealMul_idealMulOpEquiv_symm
    (z : he'.Induction (RingHom.id he'.Corner) ↥(op e • (⊤ : Submodule ℤ Aᵐᵒᵖ))) :
    (he.idealMul ((he.idealMulOpEquiv he').symm z) : A) = unop (he'.idealMul z : Aᵐᵒᵖ) := by
  obtain ⟨x, rfl⟩ := (he.idealMulOpEquiv he').surjective z
  simp

/-- Injectivity of multiplication onto the ideal of an idempotent is left-right symmetric. -/
theorem injective_idealMul_op_iff (he' : IsIdempotentElem (op e) := congrArg op he.eq) :
    Function.Injective he'.idealMul ↔ Function.Injective he.idealMul := by
  rw [← Function.Injective.of_comp_iff' _ (he.idealMulOpEquiv he').bijective]
  constructor
  · intro h x y hxy
    exact h (Subtype.ext (by simp [hxy]))
  · intro h x y hxy
    exact h (Subtype.ext (by simpa using congrArg Subtype.val hxy))

end IsIdempotentElem
