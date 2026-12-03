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

import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.WittVector.Quotient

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

variable [CharP R p] [PerfectRing R p] [CharP B p] [PerfectRing B p]

/-- Over perfect `k`-algebras `R` and `B` of characteristic `p`, reducing `W(R) ⊗[W(k)] W(B)`
modulo `p` yields `R ⊗[k] B` via the zeroth Witt coordinates. -/
def quotSMulTopTensorEquiv :
    QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B) ≃+
      R ⊗[k] B := by
  let Q := QuotSMulTop (p : WittVector p R) (WittVector p R ⊗[WittVector p k] WittVector p B)
  let raw : WittVector p R ⊗[WittVector p k] WittVector p B →+ R ⊗[k] B :=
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
  let fwd : Q →+ R ⊗[k] B := QuotientAddGroup.lift _ raw fun w hw ↦ by
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨u, -, rfl⟩ := hw
    induction u using TensorProduct.inductionOn with
    | tmul x y => simp [raw, TensorProduct.smul_tmul', smul_eq_mul, mul_coeff_zero]
    | add _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  have hmk_l {x₁ x₂ : WittVector p R} (h : x₁.coeff 0 = x₂.coeff 0) (y : WittVector p B) :
      (Submodule.Quotient.mk (x₁ ⊗ₜ[WittVector p k] y) : Q) = Submodule.Quotient.mk (x₂ ⊗ₜ y) := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero (x₁ - x₂)).mpr
      (by rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply, h,
        sub_self]))
    rw [Submodule.Quotient.eq, ← TensorProduct.sub_tmul, hz, ← smul_eq_mul,
      ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem_pointwise_smul (z ⊗ₜ y) (p : WittVector p R) ⊤ trivial
  have hmk_r (x : WittVector p R) {y₁ y₂ : WittVector p B} (h : y₁.coeff 0 = y₂.coeff 0) :
      (Submodule.Quotient.mk (x ⊗ₜ[WittVector p k] y₁) : Q) = Submodule.Quotient.mk (x ⊗ₜ y₂) := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero (y₁ - y₂)).mpr
      (by rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply, h,
        sub_self]))
    rw [Submodule.Quotient.eq, ← TensorProduct.tmul_sub, hz, ← smul_eq_mul, Nat.cast_smul_eq_nsmul,
      ← Nat.cast_smul_eq_nsmul (WittVector p k), ← TensorProduct.smul_tmul, Nat.cast_smul_eq_nsmul,
      ← Nat.cast_smul_eq_nsmul (WittVector p R), ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem_pointwise_smul (x ⊗ₜ z) (p : WittVector p R) ⊤ trivial
  let inv : R ⊗[k] B →+ Q := TensorProduct.liftAddHom
    { toFun := fun r ↦
        { toFun := fun b ↦
            Submodule.Quotient.mk (teichmuller p r ⊗ₜ[WittVector p k] teichmuller p b)
          map_zero' := by simp [teichmuller_zero]
          map_add' := fun _ _ ↦ by
            rw [← Submodule.Quotient.mk_add, ← TensorProduct.tmul_add]
            exact hmk_r _ (by simp [add_coeff_zero]) }
      map_zero' := by ext; simp [teichmuller_zero]
      map_add' := fun _ _ ↦ by
        ext; dsimp only [AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← Submodule.Quotient.mk_add, ← TensorProduct.add_tmul]
        exact hmk_l (by simp [add_coeff_zero]) _ }
    fun _ _ _ ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def, map_mul]
      rw [← WittVector.map_teichmuller, ← WittVector.map_teichmuller, ← hR, ← hB,
        ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]
  refine
    { toFun := fwd
      invFun := inv
      map_add' := fwd.map_add
      left_inv := fun q ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        induction w using TensorProduct.inductionOn with
        | tmul x y =>
          have hfwd : fwd (Submodule.Quotient.mk (x ⊗ₜ y)) = x.coeff 0 ⊗ₜ[k] y.coeff 0 := rfl
          rw [hfwd]
          exact (hmk_l (teichmuller_coeff_zero p _) _).trans (hmk_r _ (teichmuller_coeff_zero p _))
        | add _ _ ha hb => rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
      right_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul r b =>
          have hfwd : fwd (inv (r ⊗ₜ b)) =
              (teichmuller p r).coeff 0 ⊗ₜ[k] (teichmuller p b).coeff 0 := rfl
          rw [hfwd, teichmuller_coeff_zero, teichmuller_coeff_zero]
        | add _ _ ha hb => rw [map_add, map_add, ha, hb] }

@[simp]
theorem quotSMulTopTensorEquiv_mk (x : WittVector p R) (y : WittVector p B) :
    quotSMulTopTensorEquiv hR hB (Submodule.Quotient.mk (x ⊗ₜ[WittVector p k] y)) =
      x.coeff 0 ⊗ₜ[k] y.coeff 0 := by
  rfl

variable [CharP k p] [PerfectRing k p]
  [Algebra (WittVector p R) (WittVector p (R ⊗[k] B))]
  [Algebra (WittVector p k) (WittVector p (R ⊗[k] B))]
  [IsScalarTower (WittVector p k) (WittVector p R) (WittVector p (R ⊗[k] B))]
  (hRB : algebraMap (WittVector p R) (WittVector p (R ⊗[k] B)) =
    WittVector.map Algebra.TensorProduct.includeLeftRingHom)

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
  · have : CharP (R ⊗[k] B) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
      rw [← map_natCast (algebraMap k (R ⊗[k] B)), CharP.cast_eq_zero, map_zero]
    have : ExpChar k p := .prime hp.out
    have : ExpChar R p := .prime hp.out
    have : ExpChar B p := .prime hp.out
    have : PerfectRing (R ⊗[k] B) p := Algebra.TensorProduct.perfectRing p
    let e := quotSMulTopPEquiv p (R ⊗[k] B) (WittVector p R)
    have hcomp : e ∘ QuotSMulTop.map (p : WittVector p R)
        (tensorProductMap hR hB hRB).toLinearMap = quotSMulTopTensorEquiv hR hB := by
      funext q
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      induction w using TensorProduct.inductionOn with
      | tmul x y =>
        simp [e, mul_coeff_zero, map_coeff, Algebra.TensorProduct.includeLeftRingHom_apply]
      | add _ _ ha hb =>
        simp only [Submodule.Quotient.mk_add, Function.comp_apply, map_add] at ha hb ⊢
        rw [ha, hb]
    exact (e.bijective.of_comp_iff' _).mp (hcomp ▸ (quotSMulTopTensorEquiv hR hB).bijective)

/-- Over perfect rings `k`, `R`, `B` of characteristic `p`, `tensorProductMap` induces a bijection
on `p`-adic completions. -/
theorem bijective_adicCompletion_map_tensorProductMap :
    Function.Bijective (AdicCompletion.map (Ideal.span {(p : WittVector p R)})
      (tensorProductMap hR hB hRB).toLinearMap) := by
  have hreg : IsSMulRegular (WittVector p (R ⊗[k] B)) (p : WittVector p R) := by
    rcases subsingleton_or_nontrivial (R ⊗[k] B) with _ | _
    · exact fun _ _ _ ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _
    · have : CharP (R ⊗[k] B) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
        rw [← map_natCast (algebraMap k (R ⊗[k] B)), CharP.cast_eq_zero, map_zero]
      have : ExpChar k p := .prime hp.out
      have : ExpChar R p := .prime hp.out
      have : ExpChar B p := .prime hp.out
      have : PerfectRing (R ⊗[k] B) p := Algebra.TensorProduct.perfectRing p
      intro x y hxy
      dsimp only at hxy
      rw [Algebra.smul_def, Algebra.smul_def, map_natCast] at hxy
      have h0 : (x - y) * (p : WittVector p (R ⊗[k] B)) = 0 := by
        rw [mul_comm, mul_sub, hxy, sub_self]
      refine sub_eq_zero.mp (WittVector.ext fun n ↦ ?_)
      have hn := congrArg (fun w : WittVector p (R ⊗[k] B) ↦ w.coeff (n + 1)) h0
      rw [mul_charP_coeff_succ, zero_coeff] at hn
      exact (‹PerfectRing (R ⊗[k] B) p›.bijective_frobenius).injective
        (by simpa [frobenius_def, zero_pow hp.out.ne_zero] using hn)
  exact hreg.bijective_adicCompletion_map (bijective_quotSMulTop_map_tensorProductMap hR hB hRB)

end Perfect

end WittVector
