/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.CharP.Frobenius.TensorProduct
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.WittVector.Defs

/-!
# Base change of Witt vectors along tensor products of rings with surjective Frobenius

Let `p` be a prime, `k` a commutative ring, and `R`, `B` be `k`-algebras of characteristic `p`
with surjective Frobenius (in particular, perfect rings of characteristic `p`; the tensor product
`R ⊗[k] B` then automatically has surjective Frobenius as well, without needing reducedness).
Given a commutative ring `W₀` mapping onto `k` (such as
`W₀ = ℤ_[p]` for `k = ZMod p`, or `W₀ = W(k)`) and a `W(R)`-algebra `S` in a scalar tower
`W₀ → W(R) → S`, the map `B → R ⊗[k] B` induces an `S`-algebra homomorphism
`TauCeti.WittVector.tensorBaseChange : S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)`.
Modulo `p`, the zeroth
Witt coordinate identifies source and target via `TauCeti.WittVector.tensorModPEquiv`, so
`tensorBaseChange` preserves reductions modulo `p` and, when the target is `p`-torsion-free,
induces a bijection on `(p)`-adic completions.

## Main definitions and results

* `TauCeti.WittVector.frobenius_surjective`, `TauCeti.WittVector.coeff_zero_eq_zero_iff_p_dvd`:
  over a characteristic-`p` ring with surjective Frobenius, the Witt-vector Frobenius is surjective
  and `x.coeff 0 = 0` holds if and only if `p ∣ x`.
* `TauCeti.WittVector.smul_coeff_zero_of_algebraMap_eq_coeff_zero`: compatibility of the zeroth Witt
  coordinate with scalar multiplication in a tower `W₀ → W(R) → R`.
* `TauCeti.WittVector.constantCoeffLinearMap`, `TauCeti.WittVector.constantCoeffLinearMap_apply`:
  zeroth Witt coordinate as an `R`-linear map `W(A) →ₗ[R] A`.
* `TauCeti.WittVector.lTensor_constantCoeff_surjective`,
  `TauCeti.WittVector.lTensor_constantCoeff_exact`,
  `TauCeti.WittVector.rTensor_constantCoeff_bijective`: exactness and bijectivity of tensoring
  `constantCoeff` with an `R`-module.
* `TauCeti.WittVector.tensorModPEquiv`, `TauCeti.WittVector.tensorModPEquiv_tmul`,
  `TauCeti.WittVector.tensorModPEquiv_symm_tmul`: the `S`-linear equivalence
  `S ⊗[W₀] B ≃ₗ[S] S ⊗[W(R)] (R ⊗[k] B)`.
* `TauCeti.WittVector.tensorBaseChange`, `TauCeti.WittVector.tensorBaseChange_tmul`,
  `TauCeti.WittVector.baseChange_constantCoeff_comp_tensorBaseChange`: the `S`-algebra map
  `S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)` and its compatibility modulo `p`.
* `TauCeti.WittVector.surjective_and_exact_comp_tensorBaseChange`: `tensorBaseChange` preserves
  reductions modulo `p`.
* `TauCeti.WittVector.bijective_adicCompletion_map_tensorBaseChange`: when
  `S ⊗[W(R)] W(R ⊗[k] B)` is `p`-torsion-free, `tensorBaseChange` induces a bijection on
  `(p)`-adic completions.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Primitive/Periods.lean`
(`New.Variety.IsReductionMod.comp_of_exact_of_comp`, `New.Variety.wittIncludeRight`,
`New.Variety.wittLocConstBaseChange`, `New.Variety.IsReductionMod.comp_wittLocConstBaseChange`).
-/

public section

noncomputable section

open TensorProduct
open scoped Pointwise

namespace TauCeti.WittVector

open _root_.WittVector

/-- If Frobenius on a characteristic-`p` ring `A` is surjective, then the Witt-vector Frobenius
`WittVector.frobenius : W(A) →+* W(A)` is surjective. -/
theorem frobenius_surjective (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    (hfrob : Function.Surjective (_root_.frobenius A p)) :
    Function.Surjective (frobenius : WittVector p A →+* WittVector p A) := fun x ↦
  ⟨WittVector.mk p fun n ↦ (hfrob (x.coeff n)).choose,
    WittVector.ext fun n ↦ by
      rw [coeff_frobenius_charP]
      exact (hfrob (x.coeff n)).choose_spec⟩

/-- Over a characteristic-`p` ring `A` with surjective Frobenius, a Witt vector `x : W(A)` has
zeroth coordinate `0` if and only if `p ∣ x`. -/
theorem coeff_zero_eq_zero_iff_p_dvd (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p]
    (hfrob : Function.Surjective (_root_.frobenius A p)) (x : WittVector p A) :
    x.coeff 0 = 0 ↔ (p : WittVector p A) ∣ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := frobenius_surjective p hfrob (x.shift 1)
    refine ⟨y, ?_⟩
    rw [mul_comm (p : WittVector p A), ← verschiebung_frobenius, hy]
    simpa using eq_iterate_verschiebung (x := x) (n := 1) (by simp [hx])
  · subst hy
    rw [mul_comm (p : WittVector p A)]
    exact mul_charP_coeff_zero y

/-- If `algebraMap (WittVector p R) R` is the zeroth Witt coordinate in a scalar tower
`W₀ → W(R) → R`, then the zeroth Witt coordinate commutes with `W₀`-scalar multiplication. -/
theorem smul_coeff_zero_of_algebraMap_eq_coeff_zero (p : ℕ) [Fact p.Prime]
    {W₀ R : Type*} [CommRing W₀] [CommRing R] [Algebra W₀ R] [Algebra W₀ (WittVector p R)]
    [Algebra (WittVector p R) R] [IsScalarTower W₀ (WittVector p R) R]
    (hR' : ∀ x : WittVector p R, algebraMap (WittVector p R) R x = x.coeff 0)
    (w : W₀) (x : WittVector p R) :
    (w • x).coeff 0 = w • x.coeff 0 := by
  simpa only [← hR', LinearMap.coe_restrictScalars, Algebra.linearMap_apply] using
    map_smul ((Algebra.linearMap (WittVector p R) R).restrictScalars W₀) w x

section ConstantCoeff

variable (p : ℕ) [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
  [Module R (WittVector p A)] [Module R A]
  (h : ∀ (r : R) (x : WittVector p A), (r • x).coeff 0 = r • x.coeff 0)

/-- The zeroth Witt coordinate `W(A) →ₗ[R] A` as an `R`-linear map. -/
def constantCoeffLinearMap : WittVector p A →ₗ[R] A where
  toFun x := x.coeff 0
  map_add' x y := (constantCoeff : WittVector p A →+* A).map_add x y
  map_smul' := h

@[simp]
theorem constantCoeffLinearMap_apply (x : WittVector p A) :
    constantCoeffLinearMap p h x = x.coeff 0 := (rfl)

/-- `id_M ⊗ constantCoeff : M ⊗[R] W(A) → M ⊗[R] A` is surjective. -/
theorem lTensor_constantCoeff_surjective (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Surjective ((constantCoeffLinearMap p h).lTensor M) :=
  LinearMap.lTensor_surjective M fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩

variable [CharP A p] (hfrob : Function.Surjective (frobenius A p))

include hfrob in
/-- For `A` of characteristic `p` with surjective Frobenius,
`ker (id_M ⊗ constantCoeff) = p • (M ⊗[R] W(A))`. -/
theorem lTensor_constantCoeff_exact (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (fun x : M ⊗[R] WittVector p A ↦ p • x)
      ((constantCoeffLinearMap p h).lTensor M) := by
  have hexact : Function.Exact ((p : R) • LinearMap.id : WittVector p A →ₗ[R] WittVector p A)
      (constantCoeffLinearMap p h) := fun x ↦ by
    simpa [dvd_iff_exists_eq_mul_right, eq_comm, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using
      coeff_zero_eq_zero_iff_p_dvd p hfrob x
  have heq : ⇑(LinearMap.lTensor M ((p : R) • (LinearMap.id : WittVector p A →ₗ[R] _))) =
      fun z : M ⊗[R] WittVector p A ↦ p • z := by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]
    ext z
    simp [Nat.cast_smul_eq_nsmul]
  intro x
  simpa only [heq] using
    lTensor_exact M hexact (fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩) x

include hfrob in
/-- For `A` of characteristic `p` with surjective Frobenius and `B` killed by `p`,
`constantCoeff ⊗ id_B` is bijective. -/
theorem rTensor_constantCoeff_bijective (B : Type*) [AddCommGroup B] [Module R B]
    (hpB : ∀ b : B, p • b = 0) :
    Function.Bijective ((constantCoeffLinearMap p h).rTensor B) := by
  have hbij : Function.Bijective ((constantCoeffLinearMap p h).lTensor B) :=
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      obtain ⟨y, rfl⟩ := (lTensor_constantCoeff_exact p h hfrob B z).mp hz
      exact TauCeti.isTorsionBy_tensorProduct_left (R := R) (N := WittVector p A) (S := ℕ)
        (fun {x} ↦ hpB x) (x := y),
     lTensor_constantCoeff_surjective p h B⟩
  rwa [← LinearMap.lTensor_bij_iff_rTensor_bij]

end ConstantCoeff

section TensorModP

variable (p : ℕ) [Fact p.Prime] {W₀ k R B S : Type*} [CommRing W₀] [CommRing k] [CommRing R]
  [CommRing B] [CommRing S] [Algebra k R] [Algebra k B] [Algebra W₀ k] [Algebra W₀ R] [Algebra W₀ B]
  [IsScalarTower W₀ k R] [IsScalarTower W₀ k B] [Algebra W₀ (WittVector p R)]
  [Algebra (WittVector p R) R] [IsScalarTower W₀ (WittVector p R) R] [Algebra W₀ S]
  [Algebra (WittVector p R) S] [IsScalarTower W₀ (WittVector p R) S]

variable [CharP R p] [CharP B p]
  (hfrobR : Function.Surjective (frobenius R p))
  (hW₀ : Function.Surjective (algebraMap W₀ k))
  (hR' : ∀ x : WittVector p R, algebraMap (WittVector p R) R x = x.coeff 0)

include hfrobR hR' in
private theorem rTensor_algebraLinearMap_bijective :
    Function.Bijective (TensorProduct.AlgebraTensorModule.rTensor (R := W₀)
      (A := WittVector p R) B (Algebra.linearMap (WittVector p R) R)) := by
  have hR := smul_coeff_zero_of_algebraMap_eq_coeff_zero (W₀ := W₀) p hR'
  have h1 := rTensor_constantCoeff_bijective (R := W₀) p hR hfrobR B fun b ↦ by
    rw [← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]
  have hf_eq : constantCoeffLinearMap p hR =
      (Algebra.linearMap (WittVector p R) R).restrictScalars W₀ := (LinearMap.ext hR').symm
  rw [hf_eq] at h1
  rwa [TensorProduct.AlgebraTensorModule.coe_rTensor]

/-- Modulo `p`, `S ⊗[W₀] B ≃ₗ[S] S ⊗[W(R)] (R ⊗[k] B)`, sending `s ⊗ₜ b` to `s ⊗ₜ (1 ⊗ₜ b)`. -/
def tensorModPEquiv : S ⊗[W₀] B ≃ₗ[S] S ⊗[WittVector p R] (R ⊗[k] B) :=
  letI : TensorProduct.CompatibleSMul W₀ k R B :=
    TensorProduct.CompatibleSMul.of_algebraMap_surjective R B hW₀
  (TensorProduct.AlgebraTensorModule.cancelBaseChange W₀ (WittVector p R) S S B).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      ((LinearEquiv.ofBijective _ (rTensor_algebraLinearMap_bijective p hfrobR hR')) ≪≫ₗ
        TensorProduct.equivOfCompatibleSMul k W₀ (WittVector p R) R B)

@[simp]
theorem tensorModPEquiv_tmul (s : S) (b : B) :
    tensorModPEquiv p hfrobR hW₀ hR' (s ⊗ₜ[W₀] b) = s ⊗ₜ[WittVector p R] (1 ⊗ₜ[k] b) := by
  have : TensorProduct.CompatibleSMul W₀ k R B :=
    TensorProduct.CompatibleSMul.of_algebraMap_surjective R B hW₀
  simp [tensorModPEquiv]

@[simp]
theorem tensorModPEquiv_symm_tmul (s : S) (r : R) (b : B) :
    (tensorModPEquiv p hfrobR hW₀ hR').symm (s ⊗ₜ[WittVector p R] (r ⊗ₜ[k] b)) =
      (teichmuller p r • s) ⊗ₜ[W₀] b := by
  apply (tensorModPEquiv p hfrobR hW₀ hR').injective
  simp only [LinearEquiv.apply_symm_apply, tensorModPEquiv_tmul]
  rw [TensorProduct.smul_tmul]
  simp [Algebra.smul_def, hR']

end TensorModP

section TensorBaseChange

variable (p : ℕ) [Fact p.Prime] {W₀ k R B S : Type*} [CommRing W₀] [CommRing k] [CommRing R]
  [CommRing B] [CommRing S] [Algebra k R] [Algebra k B] [Algebra W₀ (WittVector p R)]
  [Algebra W₀ (WittVector p B)] [Algebra (WittVector p R) (WittVector p (R ⊗[k] B))]
  [Algebra W₀ S] [Algebra (WittVector p R) S] [IsScalarTower W₀ (WittVector p R) S]
  (hW : ∀ w : W₀,
    _root_.WittVector.map (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := B)).toRingHom
        (algebraMap W₀ (WittVector p B) w) =
      algebraMap (WittVector p R) (WittVector p (R ⊗[k] B)) (algebraMap W₀ (WittVector p R) w))

/-- The canonical `S`-algebra homomorphism `S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)` sending
`s ⊗ₜ w` to `s ⊗ₜ W(b ↦ 1 ⊗ₜ b)(w)`. -/
def tensorBaseChange :
    S ⊗[W₀] WittVector p B →ₐ[S] S ⊗[WittVector p R] WittVector p (R ⊗[k] B) :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeLeft : S →ₐ[S] S ⊗[WittVector p R] WittVector p (R ⊗[k] B))
    { toRingHom := (Algebra.TensorProduct.includeRight (R := WittVector p R) (A := S)
        (B := WittVector p (R ⊗[k] B))).toRingHom.comp
        (_root_.WittVector.map
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := B)).toRingHom)
      commutes' w := by
        simp only [RingHom.toFun_eq_coe, RingHom.comp_apply, hW]
        simp [Algebra.algebraMap_eq_smul_one (R := WittVector p R),
          IsScalarTower.algebraMap_apply W₀ (WittVector p R) S,
          Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul'] }
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem tensorBaseChange_tmul (s : S) (w : WittVector p B) :
    tensorBaseChange p hW (s ⊗ₜ[W₀] w) =
      s ⊗ₜ[WittVector p R]
        _root_.WittVector.map
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := B)).toRingHom w := by
  simp [tensorBaseChange]

variable [Algebra W₀ k] [Algebra W₀ R] [Algebra W₀ B] [IsScalarTower W₀ k R] [IsScalarTower W₀ k B]
  [Algebra (WittVector p R) R] [IsScalarTower W₀ (WittVector p R) R]
  [CharP R p] [CharP B p]
  (hfrobR : Function.Surjective (frobenius R p))
  (hW₀ : Function.Surjective (algebraMap W₀ k))
  (hR' : ∀ x : WittVector p R, algebraMap (WittVector p R) R x = x.coeff 0)
  (hB : ∀ (w : W₀) (x : WittVector p B), (w • x).coeff 0 = w • x.coeff 0)
  (hRB : ∀ (r : WittVector p R) (x : WittVector p (R ⊗[k] B)), (r • x).coeff 0 = r • x.coeff 0)

/-- Compatibility of `tensorBaseChange` with the zeroth Witt coordinate and `tensorModPEquiv`. -/
theorem baseChange_constantCoeff_comp_tensorBaseChange :
    (constantCoeffLinearMap p hRB).baseChange S ∘ₗ (tensorBaseChange p hW).toLinearMap =
      (tensorModPEquiv p hfrobR hW₀ hR').toLinearMap ∘ₗ
        (constantCoeffLinearMap p hB).baseChange S :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp [map_coeff]

variable (hfrobB : Function.Surjective (frobenius B p))

include hfrobR hW₀ hR' hB hRB hfrobB in
/-- **Reduction modulo `p` of Witt base change.** Any surjective additive homomorphism
`q : S ⊗[W(R)] W(R ⊗[k] B) →+ Y` with kernel `p • _` stays surjective with kernel `p • _` after
precomposition with `tensorBaseChange`. -/
theorem surjective_and_exact_comp_tensorBaseChange {Y : Type*} [AddCommGroup Y]
    {q : S ⊗[WittVector p R] WittVector p (R ⊗[k] B) →+ Y}
    (hq_surj : Function.Surjective q) (hq_exact : Function.Exact (fun x ↦ p • x) q) :
    Function.Surjective (q ∘ tensorBaseChange p hW) ∧
      Function.Exact (fun x ↦ p • x) (q ∘ tensorBaseChange p hW) := by
  have hsrc_surj := lTensor_constantCoeff_surjective (R := W₀) p hB S
  have hsrc_exact := lTensor_constantCoeff_exact (R := W₀) p hB hfrobB S
  have hsq (x : S ⊗[W₀] WittVector p B) :
      ((constantCoeffLinearMap p hRB).lTensor S) (tensorBaseChange p hW x) =
        tensorModPEquiv p hfrobR hW₀ hR' (((constantCoeffLinearMap p hB).lTensor S) x) := by
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_eq_lTensor] using
      LinearMap.congr_fun
        (baseChange_constantCoeff_comp_tensorBaseChange (S := S) p hW hfrobR hW₀ hR' hB hRB) x
  rcases subsingleton_or_nontrivial (R ⊗[k] B) with _ | _
  · have : Subsingleton (WittVector p (R ⊗[k] B)) := inferInstance
    have : Subsingleton Y := hq_surj.subsingleton
    refine ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun x ↦ ?_⟩
    rw [Function.comp_apply, Subsingleton.elim (q _) 0]
    exact iff_of_true rfl <| (hsrc_exact x).mp
      ((tensorModPEquiv p hfrobR hW₀ hR').injective (Subsingleton.elim _ _))
  · have : CharP (R ⊗[k] B) p :=
      TauCeti.charP_of_ringHom_of_prime (algebraMap R (R ⊗[k] B)) p
    have hfrobRB : Function.Surjective (frobenius (R ⊗[k] B) p) :=
      TauCeti.frobenius_surjective_tensorProduct hfrobR hfrobB
    have hker (x : S ⊗[WittVector p R] WittVector p (R ⊗[k] B)) :
        q x = 0 ↔ ((constantCoeffLinearMap p hRB).lTensor S) x = 0 :=
      (hq_exact x).trans (lTensor_constantCoeff_exact (R := WittVector p R) p hRB hfrobRB S x).symm
    refine ⟨fun y ↦ ?_, fun x ↦ by
      rw [Function.comp_apply, hker, hsq, LinearEquiv.map_eq_zero_iff]; exact hsrc_exact x⟩
    obtain ⟨z, rfl⟩ := hq_surj y
    obtain ⟨w, hw⟩ := hsrc_surj ((tensorModPEquiv p hfrobR hW₀ hR').symm
      (((constantCoeffLinearMap p hRB).lTensor S) z))
    refine ⟨w, ?_⟩
    have hdiff : q (tensorBaseChange p hW w - z) = 0 := by
      rw [hker, map_sub, sub_eq_zero, hsq, hw, LinearEquiv.apply_symm_apply]
    simpa [map_sub, sub_eq_zero] using hdiff

include hfrobR hW₀ hR' hB hRB hfrobB in
/-- **Bijectivity on `(p)`-adic completions.** When `S ⊗[W(R)] W(R ⊗[k] B)` is `p`-torsion-free,
`tensorBaseChange` induces a bijection of `(p)`-adic completions. -/
theorem bijective_adicCompletion_map_tensorBaseChange
    (hreg : IsSMulRegular (S ⊗[WittVector p R] WittVector p (R ⊗[k] B)) p) :
    Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : S)}) (tensorBaseChange p hW).toLinearMap) := by
  have hregS : IsSMulRegular (S ⊗[WittVector p R] WittVector p (R ⊗[k] B)) (p : S) := by
    simpa only [IsSMulRegular, Nat.cast_smul_eq_nsmul] using hreg
  have hmkQ_exact : Function.Exact (fun x : S ⊗[WittVector p R] WittVector p (R ⊗[k] B) ↦ p • x)
      (((p : S) • (⊤ : Submodule S
        (S ⊗[WittVector p R] WittVector p (R ⊗[k] B)))).mkQ).toAddMonoidHom := fun x ↦ by
    simp [Submodule.mem_smul_pointwise_iff_exists, Nat.cast_smul_eq_nsmul]
  obtain ⟨hsurj, hexact⟩ := surjective_and_exact_comp_tensorBaseChange p hW hfrobR hW₀ hR' hB hRB
    hfrobB (Submodule.mkQ_surjective _) hmkQ_exact
  refine hregS.bijective_adicCompletion_map
    ⟨QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr fun x hx ↦ by
      obtain ⟨y, hy⟩ := (hexact x).mp ((Submodule.Quotient.mk_eq_zero _).mpr hx)
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨y, Submodule.mem_top, by simpa only [Nat.cast_smul_eq_nsmul] using hy⟩,
     fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨Submodule.Quotient.mk x, by
    simpa only [QuotSMulTop.map_apply_mk, AlgHom.toLinearMap_apply, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply] using hx⟩

end TensorBaseChange

end TauCeti.WittVector
