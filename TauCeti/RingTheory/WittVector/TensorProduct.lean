/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.RingTheory.WittVector.Quotient

import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Tensor products of Witt vectors over perfect rings

For commutative `k`-algebras `R` and `B` and a prime `p`, functoriality of `p`-typical Witt vectors
along the tensor inclusions `R → R ⊗[k] B ← B` gives a `W(R)`-algebra homomorphism
`WittVector.tensorProductMap : W(R) ⊗[W(k)] W(B) →ₐ[W(R)] W(R ⊗[k] B)` sending `x ⊗ₜ y` to
`W(includeLeft) x * W(includeRight) y`.

When `R` and `B` are perfect rings of characteristic `p`, the zeroth Witt coordinates induce an
additive equivalence `(W(R) ⊗[W(k)] W(B)) ⧸ (p) ≃+ R ⊗[k] B` (`WittVector.quotSMulTopTensorEquiv`),
with inverse sending `r ⊗ₜ b` to the class of `teichmuller p r ⊗ₜ teichmuller p b`. When `k` is
also perfect of characteristic `p`, `R ⊗[k] B` is again perfect
(`Algebra.TensorProduct.perfectRing`), so `W(R ⊗[k] B) ⧸ (p) ≃+ R ⊗[k] B` as well; hence
`tensorProductMap` is bijective modulo `p` (`WittVector.bijective_quotSMulTop_map_tensorProductMap`)
and, by `p`-regularity of `W(R ⊗[k] B)`, induces a bijection on `p`-adic completions
(`WittVector.bijective_adicCompletion_map_tensorProductMap`).

## Main definitions

* `WittVector.tensorProductMap`: `W(R) ⊗[W(k)] W(B) →ₐ[W(R)] W(R ⊗[k] B)`.
* `WittVector.quotSMulTopTensorEquiv`:
  `QuotSMulTop (p : W(R)) (W(R) ⊗[W(k)] W(B)) ≃+ R ⊗[k] B`.

## Main results

* `WittVector.tensorProductMap_tmul`: evaluation of `tensorProductMap` on pure tensors.
* `WittVector.quotSMulTopTensorEquiv_mk`: `quotSMulTopTensorEquiv` sends `mk (x ⊗ₜ y)` to
  `x.coeff 0 ⊗ₜ y.coeff 0`.
* `WittVector.quotSMulTopTensorEquiv_symm_tmul`: the inverse of `quotSMulTopTensorEquiv` sends
  `r ⊗ₜ b` to `mk (teichmuller p r ⊗ₜ teichmuller p b)`.
* `WittVector.quotSMulTopPEquiv_quotSMulTop_map_tensorProductMap`: compatibility of
  `tensorProductMap` mod `p` with `quotSMulTopPEquiv` and `quotSMulTopTensorEquiv`.
* `WittVector.bijective_quotSMulTop_map_tensorProductMap`: `tensorProductMap` is bijective mod `p`.
* `WittVector.bijective_adicCompletion_map_tensorProductMap`: `tensorProductMap` induces a
  bijection on `p`-adic completions.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/Periods.lean` (`New.Variety.wittIncludeRight`,
`New.Variety.wittLocConstBaseChange`, `New.Variety.IsReductionMod.comp_wittLocConstBaseChange`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace WittVector

private theorem charP_tensorProduct {p : ℕ} [hp : Fact p.Prime] {k R B : Type*} [CommRing k]
    [CommRing R] [CommRing B] [Algebra k R] [Algebra k B] [CharP k p] [Nontrivial (R ⊗[k] B)] :
    CharP (R ⊗[k] B) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (algebraMap k (R ⊗[k] B)), CharP.cast_eq_zero, map_zero]

private theorem exists_sub_eq_p_mul {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    [PerfectRing A p] {x y : WittVector p A} (h : x.coeff 0 = y.coeff 0) :
    ∃ z, x - y = (p : WittVector p A) * z :=
  Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero (x - y)).mpr <| by
    rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply, h, sub_self])

private theorem mk_tmul_eq_of_coeff_zero_eq_left {p : ℕ} [Fact p.Prime] {k R B : Type*}
    [CommRing k] [CommRing R] [CommRing B]
    [Algebra (WittVector p k) (WittVector p R)] [Algebra (WittVector p k) (WittVector p B)]
    [CharP R p] [PerfectRing R p]
    {x₁ x₂ : WittVector p R} (h : x₁.coeff 0 = x₂.coeff 0) (y : WittVector p B) :
    (Submodule.Quotient.mk (x₁ ⊗ₜ[WittVector p k] y) :
        QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B)) =
      Submodule.Quotient.mk (x₂ ⊗ₜ y) := by
  obtain ⟨z, hz⟩ := exists_sub_eq_p_mul h
  rw [Submodule.Quotient.eq, ← TensorProduct.sub_tmul, hz, ← smul_eq_mul,
    ← TensorProduct.smul_tmul']
  exact Submodule.smul_mem_pointwise_smul (z ⊗ₜ y) (p : WittVector p R) ⊤ trivial

private theorem mk_tmul_eq_of_coeff_zero_eq_right {p : ℕ} [Fact p.Prime] {k R B : Type*}
    [CommRing k] [CommRing R] [CommRing B]
    [Algebra (WittVector p k) (WittVector p R)] [Algebra (WittVector p k) (WittVector p B)]
    [CharP B p] [PerfectRing B p]
    (x : WittVector p R) {y₁ y₂ : WittVector p B} (h : y₁.coeff 0 = y₂.coeff 0) :
    (Submodule.Quotient.mk (x ⊗ₜ[WittVector p k] y₁) :
        QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B)) =
      Submodule.Quotient.mk (x ⊗ₜ y₂) := by
  obtain ⟨z, hz⟩ := exists_sub_eq_p_mul h
  rw [Submodule.Quotient.eq, ← TensorProduct.tmul_sub, hz, ← nsmul_eq_mul,
    TensorProduct.tmul_smul, ← Nat.cast_smul_eq_nsmul (WittVector p R)]
  exact Submodule.smul_mem_pointwise_smul (x ⊗ₜ z) (p : WittVector p R) ⊤ trivial

variable {p : ℕ} [hp : Fact p.Prime] {k R B : Type*} [CommRing k] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k B]
  [Algebra (WittVector p k) (WittVector p R)] [Algebra (WittVector p k) (WittVector p B)]
  (hR : algebraMap (WittVector p k) (WittVector p R) = WittVector.map (algebraMap k R))
  (hB : algebraMap (WittVector p k) (WittVector p B) = WittVector.map (algebraMap k B))

section Map

variable [Algebra (WittVector p R) (WittVector p (R ⊗[k] B))]
  [Algebra (WittVector p k) (WittVector p (R ⊗[k] B))]
  [IsScalarTower (WittVector p k) (WittVector p R) (WittVector p (R ⊗[k] B))]
  (hRB : algebraMap (WittVector p R) (WittVector p (R ⊗[k] B)) =
    WittVector.map Algebra.TensorProduct.includeLeftRingHom)

/-- The canonical `W(R)`-algebra homomorphism `W(R) ⊗[W(k)] W(B) →ₐ[W(R)] W(R ⊗[k] B)` induced by
the left and right tensor inclusions `R → R ⊗[k] B ← B`. -/
def tensorProductMap :
    WittVector p R ⊗[WittVector p k] WittVector p B →ₐ[WittVector p R] WittVector p (R ⊗[k] B) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    { toRingHom := WittVector.map Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun w ↦ by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass]
        rw [hB, IsScalarTower.algebraMap_apply (WittVector p k) (WittVector p R), hR, hRB]
        ext n
        simp [WittVector.map_coeff, Algebra.TensorProduct.includeLeftRingHom_apply] }
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem tensorProductMap_tmul (x : WittVector p R) (y : WittVector p B) :
    tensorProductMap hR hB hRB (x ⊗ₜ y) =
      WittVector.map Algebra.TensorProduct.includeLeftRingHom x *
        WittVector.map Algebra.TensorProduct.includeRight.toRingHom y := by
  simp [tensorProductMap, hRB]

end Map

section Perfect

private def quotSMulTopTensorRaw :
    WittVector p R ⊗[WittVector p k] WittVector p B →+ R ⊗[k] B :=
  TensorProduct.liftAddHom
    { toFun := fun x ↦
        { toFun := fun y ↦ x.coeff 0 ⊗ₜ[k] y.coeff 0
          map_zero' := by simp
          map_add' := fun _ _ ↦ by simp [add_coeff_zero, TensorProduct.tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [add_coeff_zero, TensorProduct.add_tmul] }
    fun c x y ↦ by
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Algebra.smul_def, Algebra.smul_def, hR, hB, mul_coeff_zero, mul_coeff_zero,
        map_coeff, map_coeff, ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]

private theorem quotSMulTopTensorRaw_tmul (x : WittVector p R) (y : WittVector p B) :
    quotSMulTopTensorRaw hR hB (x ⊗ₜ[WittVector p k] y) = x.coeff 0 ⊗ₜ[k] y.coeff 0 := by
  simp [quotSMulTopTensorRaw]

variable [CharP R p]

private def quotSMulTopTensorFwd :
    QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B) →+
      R ⊗[k] B :=
  QuotientAddGroup.lift _ (quotSMulTopTensorRaw hR hB) fun w hw ↦ by
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨u, -, rfl⟩ := hw
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      simp [quotSMulTopTensorRaw_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_coeff_zero]
    | add _ _ ha hb => rw [smul_add]; exact add_mem ha hb

private theorem quotSMulTopTensorFwd_mk (w : WittVector p R ⊗[WittVector p k] WittVector p B) :
    quotSMulTopTensorFwd hR hB (Submodule.Quotient.mk w) = quotSMulTopTensorRaw hR hB w :=
  QuotientAddGroup.lift_mk _ _ _

variable [PerfectRing R p] [CharP B p] [PerfectRing B p]

private def quotSMulTopTensorInv :
    R ⊗[k] B →+
      QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B) :=
  TensorProduct.liftAddHom
    { toFun := fun r ↦
        { toFun := fun b ↦
            Submodule.Quotient.mk (teichmuller p r ⊗ₜ[WittVector p k] teichmuller p b)
          map_zero' := by simp [teichmuller_zero]
          map_add' := fun _ _ ↦ by
            rw [← Submodule.Quotient.mk_add, ← TensorProduct.tmul_add]
            exact mk_tmul_eq_of_coeff_zero_eq_right _ (by simp [add_coeff_zero]) }
      map_zero' := by ext; simp [teichmuller_zero]
      map_add' := fun _ _ ↦ by
        ext; dsimp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← Submodule.Quotient.mk_add, ← TensorProduct.add_tmul]
        exact mk_tmul_eq_of_coeff_zero_eq_left (by simp [add_coeff_zero]) _ }
    fun _ _ _ ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def, map_mul]
      rw [← WittVector.map_teichmuller, ← WittVector.map_teichmuller, ← hR, ← hB,
        ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]

private theorem quotSMulTopTensorInv_tmul (r : R) (b : B) :
    quotSMulTopTensorInv hR hB (r ⊗ₜ[k] b) =
      Submodule.Quotient.mk (teichmuller p r ⊗ₜ[WittVector p k] teichmuller p b) := by
  simp [quotSMulTopTensorInv]

/-- Over perfect `k`-algebras `R` and `B` of characteristic `p`, reducing `W(R) ⊗[W(k)] W(B)`
modulo `p` yields `R ⊗[k] B` via the zeroth Witt coordinates. -/
def quotSMulTopTensorEquiv :
    QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B) ≃+
      R ⊗[k] B where
  toFun := quotSMulTopTensorFwd hR hB
  invFun := quotSMulTopTensorInv hR hB
  map_add' := (quotSMulTopTensorFwd hR hB).map_add
  left_inv q := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [quotSMulTopTensorFwd_mk, quotSMulTopTensorRaw_tmul, quotSMulTopTensorInv_tmul]
      exact (mk_tmul_eq_of_coeff_zero_eq_left (teichmuller_coeff_zero p _) _).trans
        (mk_tmul_eq_of_coeff_zero_eq_right _ (teichmuller_coeff_zero p _))
    | add _ _ ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
  right_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul r b =>
      simp [quotSMulTopTensorInv_tmul, quotSMulTopTensorFwd_mk, quotSMulTopTensorRaw_tmul]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]

@[simp]
theorem quotSMulTopTensorEquiv_mk (x : WittVector p R) (y : WittVector p B) :
    quotSMulTopTensorEquiv hR hB (Submodule.Quotient.mk (x ⊗ₜ[WittVector p k] y)) =
      x.coeff 0 ⊗ₜ[k] y.coeff 0 := by
  simp [quotSMulTopTensorEquiv, quotSMulTopTensorFwd_mk, quotSMulTopTensorRaw_tmul]

@[simp]
theorem quotSMulTopTensorEquiv_symm_tmul (r : R) (b : B) :
    (quotSMulTopTensorEquiv hR hB).symm (r ⊗ₜ[k] b) =
      Submodule.Quotient.mk (teichmuller p r ⊗ₜ[WittVector p k] teichmuller p b) := by
  simp [quotSMulTopTensorEquiv, quotSMulTopTensorInv_tmul]

variable [Algebra (WittVector p R) (WittVector p (R ⊗[k] B))]
  [Algebra (WittVector p k) (WittVector p (R ⊗[k] B))]
  [IsScalarTower (WittVector p k) (WittVector p R) (WittVector p (R ⊗[k] B))]
  (hRB : algebraMap (WittVector p R) (WittVector p (R ⊗[k] B)) =
    WittVector.map Algebra.TensorProduct.includeLeftRingHom)

/-- Compatibility of `tensorProductMap` modulo `p` with `quotSMulTopPEquiv` and
`quotSMulTopTensorEquiv`. -/
@[simp]
theorem quotSMulTopPEquiv_quotSMulTop_map_tensorProductMap
    [CharP (R ⊗[k] B) p] [PerfectRing (R ⊗[k] B) p]
    (q : QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B)) :
    quotSMulTopPEquiv p (R ⊗[k] B) (WittVector p R)
      (QuotSMulTop.map (p : WittVector p R) (tensorProductMap hR hB hRB).toLinearMap q) =
      quotSMulTopTensorEquiv hR hB q := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    simp [mul_coeff_zero, map_coeff, Algebra.TensorProduct.includeLeftRingHom_apply]
  | add _ _ ha hb =>
    simp only [Submodule.Quotient.mk_add, map_add, ha, hb]

variable [CharP k p] [PerfectRing k p]

/-- Over perfect rings `k`, `R`, `B` of characteristic `p`, `tensorProductMap` is bijective
modulo `p`. -/
theorem bijective_quotSMulTop_map_tensorProductMap :
    Function.Bijective (QuotSMulTop.map (p : WittVector p R)
      (tensorProductMap hR hB hRB).toLinearMap) := by
  rcases subsingleton_or_nontrivial (R ⊗[k] B) with _ | _
  · have hQ : Subsingleton (QuotSMulTop (p : WittVector p R)
        (WittVector p R ⊗[WittVector p k] WittVector p B)) :=
      (quotSMulTopTensorEquiv hR hB).injective.subsingleton
    have : Subsingleton (WittVector p (R ⊗[k] B)) :=
      ⟨fun _ _ ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨fun _ _ _ ↦ hQ.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have : CharP (R ⊗[k] B) p := charP_tensorProduct (k := k) (R := R) (B := B)
    refine ((quotSMulTopPEquiv p (R ⊗[k] B) (WittVector p R)).bijective.of_comp_iff' _).mp ?_
    simpa only [Function.comp_def, quotSMulTopPEquiv_quotSMulTop_map_tensorProductMap] using
      (quotSMulTopTensorEquiv hR hB).bijective

/-- Over perfect rings `k`, `R`, `B` of characteristic `p`, `tensorProductMap` induces a bijection
on `p`-adic completions. -/
theorem bijective_adicCompletion_map_tensorProductMap :
    Function.Bijective (AdicCompletion.map (Ideal.span {(p : WittVector p R)})
      (tensorProductMap hR hB hRB).toLinearMap) := by
  have hreg : IsSMulRegular (WittVector p (R ⊗[k] B)) (p : WittVector p R) := by
    rcases subsingleton_or_nontrivial (R ⊗[k] B) with _ | _
    · exact fun _ _ _ ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _
    · have : CharP (R ⊗[k] B) p := charP_tensorProduct (k := k) (R := R) (B := B)
      have hp0 : (p : WittVector p (R ⊗[k] B)) ∈ nonZeroDivisors (WittVector p (R ⊗[k] B)) :=
        p_mem_nonZeroDivisors
      intro x y hxy
      dsimp only at hxy
      rw [Algebra.smul_def, Algebra.smul_def, map_natCast] at hxy
      exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hp0 (x - y)
        (by rw [mul_sub, hxy, sub_self]))
  exact hreg.bijective_adicCompletion_map (bijective_quotSMulTop_map_tensorProductMap hR hB hRB)

end Perfect

end WittVector
