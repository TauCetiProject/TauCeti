/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.WittVector.MapEquiv
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.CharP.Frobenius.TensorProduct
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.RingTheory.WittVector.Units

/-!
# Base change of Witt vectors along tensor products of rings with surjective Frobenius

Let `p` be a prime, `k` a commutative ring, and `R`, `B` be `k`-algebras of characteristic `p`
with surjective Frobenius (for example, perfect rings of characteristic `p`; the tensor product
`R ⊗[k] B` then automatically has surjective Frobenius as well, without needing reducedness).
Given a commutative ring `W₀` mapping onto `k` (such as
`W₀ = ℤ_[p]` for `k = ZMod p`, or `W₀ = W(k)`) and a `W(R)`-algebra `S` in a scalar tower
`W₀ → W(R) → S`, the map `B → R ⊗[k] B` induces an `S`-algebra homomorphism
`WittVector.tensorBaseChange : S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)`.
Modulo `p`, the zeroth
Witt coordinate identifies source and target via `WittVector.tensorModPEquiv`, so
`tensorBaseChange` preserves reductions modulo `p` and, when the target is `p`-torsion-free,
induces a bijection on `(p)`-adic completions.

For `R`-algebras `A` and `B`, all with surjective Frobenius, the same reduction to the zeroth Witt
coordinate shows that `W(A) ⊗[W(R)] W(B) → W(A ⊗[R] B)` is bijective modulo `p`, and that `W(A)` is
flat, respectively faithfully flat, over `W(R)` modulo `p` if `A` is so over `R`.

## Main definitions and results

* `WittVector.coeff_zero_smul_of_algebraMap_eq_coeff_zero`: the zeroth Witt coordinate
  `W(A) → A` is linear over a ring acting on `A` through `W(A) → A`.
* `WittVector.coeff_zero_smul_of_algebraMap_eq_map`: in particular, for an `R`-algebra `A`, it is
  linear over `W(R)` acting on `A` through `W(R) → R`.
* `WittVector.constantCoeffLinearMap`, `WittVector.constantCoeffLinearMap_apply`:
  zeroth Witt coordinate as an `R`-linear map `W(A) →ₗ[R] A`.
* `WittVector.isSMulReductionMod_constantCoeffLinearMap`: the zeroth coordinate is a reduction
  modulo `p` when `A` has characteristic `p` and surjective Frobenius.
* `WittVector.lTensor_constantCoeff_surjective`,
  `WittVector.lTensor_constantCoeff_exact`,
  `WittVector.rTensor_constantCoeff_bijective`: exactness and bijectivity of tensoring
  `constantCoeff` with an `R`-module.
* `WittVector.tensorModPEquiv`, `WittVector.tensorModPEquiv_tmul`,
  `WittVector.tensorModPEquiv_symm_tmul`: the `S`-linear equivalence
  `S ⊗[W₀] B ≃ₗ[S] S ⊗[W(R)] (R ⊗[k] B)`.
* `WittVector.tensorBaseChange`, `WittVector.tensorBaseChange_tmul`,
  `WittVector.baseChange_constantCoeff_comp_tensorBaseChange`: the `S`-algebra map
  `S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)` and its compatibility modulo `p`.
* `WittVector.surjective_and_exact_comp_tensorBaseChange`: `tensorBaseChange` preserves
  reductions modulo `p`.
* `WittVector.bijective_adicCompletion_map_tensorBaseChange`: when
  `S ⊗[W(R)] W(R ⊗[k] B)` is `p`-torsion-free, `tensorBaseChange` induces a bijection on
  `(p)`-adic completions.
* `WittVector.flat_quotient_span_natCast`, `WittVector.faithfullyFlat_quotient_span_natCast`: for a
  flat, respectively faithfully flat, algebra `A` over `R`, both of characteristic `p` with
  surjective Frobenius, `W(A) ⧸ p W(A)` is flat, respectively faithfully flat, over `W(R) ⧸ (p)`.
* `WittVector.bijective_quotSMulTop_map_productMap`: for `R`-algebras `A` and `B` of characteristic
  `p` with surjective Frobenius, the map `W(A) ⊗[W(R)] W(B) → W(A ⊗[R] B)` is bijective modulo `p`.
* `WittVector.rTensor_injective_of_eq_map`: for an injective map `S → T` of algebras over a field
  `k`, with `S` perfect of characteristic `p`, the map
  `W(S) ⊗[W(k)] Q → W(T) ⊗[W(k)] Q` is injective for every `W(k)`-module `Q`.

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

namespace WittVector

/-- If `W₀ → A` is the composite of `W₀ → W(A)` with the zeroth Witt coordinate, then the zeroth
Witt coordinate `W(A) → A` commutes with `W₀`-scalar multiplication. -/
theorem coeff_zero_smul_of_algebraMap_eq_coeff_zero (p : ℕ) [Fact p.Prime]
    {W₀ A : Type*} [CommSemiring W₀] [CommRing A] [Algebra W₀ A] [Algebra W₀ (WittVector p A)]
    (h : ∀ w : W₀, algebraMap W₀ A w = (algebraMap W₀ (WittVector p A) w).coeff 0)
    (w : W₀) (x : WittVector p A) : (w • x).coeff 0 = w • x.coeff 0 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_coeff_zero, h]

/-- Let `A` be an `R`-algebra. If `W(R)` acts on `W(A)` by functoriality and on `A` through the
zeroth coordinate `W(R) → R`, then the zeroth coordinate `W(A) → A` is `W(R)`-linear. -/
theorem coeff_zero_smul_of_algebraMap_eq_map (p : ℕ) [Fact p.Prime] {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Algebra (WittVector p R) (WittVector p A)]
    [Algebra (WittVector p R) A]
    (hW : ∀ r, algebraMap (WittVector p R) (WittVector p A) r = map (algebraMap R A) r)
    (hA : algebraMap (WittVector p R) A = (algebraMap R A).comp constantCoeff)
    (r : WittVector p R) (x : WittVector p A) : (r • x).coeff 0 = r • x.coeff 0 :=
  coeff_zero_smul_of_algebraMap_eq_coeff_zero p
    (fun r ↦ by rw [hA, hW, map_coeff, RingHom.comp_apply, constantCoeff_apply]) r x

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

variable [CharP A p] (hfrob : Function.Surjective (_root_.frobenius A p))

include hfrob in
/-- For `A` of characteristic `p` with surjective Frobenius, the zeroth Witt coordinate
`W(A) → A` is a reduction modulo `p`. -/
theorem isSMulReductionMod_constantCoeffLinearMap :
    TauCeti.IsSMulReductionMod (p : R) (constantCoeffLinearMap p h) := by
  refine (TauCeti.isSMulReductionMod_iff _ _).2
    ⟨fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩, ?_⟩
  have hp : (fun x : WittVector p A ↦ (p : R) • x) = (p • ·) :=
    funext fun x ↦ Nat.cast_smul_eq_nsmul R p x
  have hcoeff : ⇑(constantCoeffLinearMap p h) = (constantCoeff : WittVector p A →+* A) :=
    funext fun x ↦ by rw [constantCoeffLinearMap_apply, constantCoeff_apply]
  rw [hp, hcoeff]
  exact exact_nsmul_constantCoeff p hfrob

include hfrob in
/-- For `A` of characteristic `p` with surjective Frobenius,
`ker (id_M ⊗ constantCoeff) = p • (M ⊗[R] W(A))`. -/
theorem lTensor_constantCoeff_exact (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (fun x : M ⊗[R] WittVector p A ↦ p • x)
      ((constantCoeffLinearMap p h).lTensor M) := by
  obtain ⟨hs, he⟩ := (TauCeti.isSMulReductionMod_iff _ _).1
    (isSMulReductionMod_constantCoeffLinearMap p h hfrob)
  intro x
  simpa only [Nat.cast_smul_eq_nsmul] using
    (constantCoeffLinearMap p h).exact_smul_lTensor M he hs x

include hfrob in
/-- For `A` of characteristic `p` with surjective Frobenius and `B` killed by `p`,
`constantCoeff ⊗ id_B` is bijective. -/
theorem rTensor_constantCoeff_bijective (B : Type*) [AddCommGroup B] [Module R B]
    (hpB : ∀ b : B, p • b = 0) :
    Function.Bijective ((constantCoeffLinearMap p h).rTensor B) := by
  obtain ⟨hs, he⟩ := (TauCeti.isSMulReductionMod_iff _ _).1
    (isSMulReductionMod_constantCoeffLinearMap p h hfrob)
  exact LinearMap.rTensor_bijective_of_exact_smul he hs fun b ↦ by
    rw [Nat.cast_smul_eq_nsmul]
    exact hpB b

end ConstantCoeff

section TensorModP

variable (p : ℕ) [Fact p.Prime] {W₀ k R B S : Type*} [CommRing W₀] [CommRing k] [CommRing R]
  [CommRing B] [CommRing S] [Algebra k R] [Algebra k B] [Algebra W₀ k] [Algebra W₀ R] [Algebra W₀ B]
  [IsScalarTower W₀ k R] [IsScalarTower W₀ k B] [Algebra W₀ (WittVector p R)]
  [Algebra (WittVector p R) R] [IsScalarTower W₀ (WittVector p R) R] [Algebra W₀ S]
  [Algebra (WittVector p R) S] [IsScalarTower W₀ (WittVector p R) S]

variable [CharP R p] [CharP B p]
  (hfrobR : Function.Surjective (_root_.frobenius R p))
  (hW₀ : Function.Surjective (algebraMap W₀ k))
  (hR' : ∀ x : WittVector p R, algebraMap (WittVector p R) R x = x.coeff 0)

include hfrobR hR' in
private theorem rTensor_algebraLinearMap_bijective :
    Function.Bijective (TensorProduct.AlgebraTensorModule.rTensor (R := W₀)
      (A := WittVector p R) B (Algebra.linearMap (WittVector p R) R)) := by
  have hR := coeff_zero_smul_of_algebraMap_eq_coeff_zero (W₀ := W₀) (A := R) p fun w ↦ by
    rw [IsScalarTower.algebraMap_apply W₀ (WittVector p R) R, hR']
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
  (hfrobR : Function.Surjective (_root_.frobenius R p))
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

variable (hfrobB : Function.Surjective (_root_.frobenius B p))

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
    have hfrobRB : Function.Surjective (_root_.frobenius (R ⊗[k] B) p) :=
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

section FlatModP

variable (p : ℕ) [Fact p.Prime] {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra (WittVector p R) (WittVector p A)]
  [Algebra (WittVector p R) (WittVector p B)] [CharP A p] [CharP B p]
  (hA : ∀ x, algebraMap (WittVector p R) (WittVector p A) x = map (algebraMap R A) x)
  (hB : ∀ x, algebraMap (WittVector p R) (WittVector p B) x = map (algebraMap R B) x)
  (hfrobA : Function.Surjective (_root_.frobenius A p))
  (hfrobB : Function.Surjective (_root_.frobenius B p))

include hA hfrobA in
/-- If `R` and `A` have characteristic `p` and surjective Frobenius, the zeroth coordinate
identifies the module `W(A) ⧸ p W(A)` over `W(R) ⧸ (p)` with the module `A` over `R`. So flatness
and faithful flatness of `A` pass to `W(A) ⧸ p W(A)`. -/
private theorem flat_and_faithfullyFlat_quotient_span_natCast [CharP R p]
    (hfrobR : Function.Surjective (_root_.frobenius R p)) :
    (Module.Flat R A → Module.Flat (WittVector p R ⧸ Ideal.span {(p : WittVector p R)})
      (WittVector p A ⧸ Ideal.span {(p : WittVector p R)} •
        (⊤ : Submodule (WittVector p R) (WittVector p A)))) ∧
    (Module.FaithfullyFlat R A →
      Module.FaithfullyFlat (WittVector p R ⧸ Ideal.span {(p : WittVector p R)})
        (WittVector p A ⧸ Ideal.span {(p : WittVector p R)} •
          (⊤ : Submodule (WittVector p R) (WittVector p A)))) := by
  let W := WittVector p R
  let I := Ideal.span {(p : W)}
  -- `W(R) ⧸ (p) ≃ R` and `W(A) ⧸ p W(A) ≃ A` by the zeroth coordinate
  have hI : RingHom.ker (constantCoeff : W →+* R) = I := by
    ext x
    rw [RingHom.mem_ker, constantCoeff_apply, coeff_zero_eq_zero_iff_p_dvd p hfrobR,
      Ideal.mem_span_singleton]
  let e : W ⧸ I ≃+* R := (Ideal.quotEquivOfEq hI.symm).trans
    (RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective p))
  have he (x : W) : e (Ideal.Quotient.mk I x) = constantCoeff x := by
    simp only [e, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  let := e.toRingHom.toAlgebra
  let := ((algebraMap R A).comp e.toRingHom).toAlgebra
  let := ((algebraMap R A).comp (constantCoeff : W →+* R)).toAlgebra
  have : IsScalarTower W (W ⧸ I) A := .of_algebraMap_eq fun x ↦ by
    simp only [RingHom.algebraMap_toAlgebra, Ideal.Quotient.algebraMap_eq, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, he]
  have : IsScalarTower (W ⧸ I) R A := .of_algebraMap_eq fun x ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Module.FaithfullyFlat (W ⧸ I) R :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (.of_bijective e.bijective)
  let l : WittVector p A →ₗ[W] A :=
    constantCoeffLinearMap p
      (coeff_zero_smul_of_algebraMap_eq_map p hA (RingHom.algebraMap_toAlgebra _))
  have hl : LinearMap.ker l = I • ⊤ := by
    ext x
    rw [LinearMap.mem_ker, constantCoeffLinearMap_apply, coeff_zero_eq_zero_iff_p_dvd p hfrobA,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [Algebra.smul_def, dvd_iff_exists_eq_mul_right, eq_comm]
  have hl' : Function.Surjective l := fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩
  let E := ((Submodule.quotEquivOfEq _ _ hl.symm).trans
    (l.quotKerEquivOfSurjective hl')).extendScalarsOfSurjective (S := W ⧸ I)
      Ideal.Quotient.mk_surjective
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Module.Flat (W ⧸ I) A := .trans (W ⧸ I) R A
    exact .of_linearEquiv E
  · have : Module.FaithfullyFlat (W ⧸ I) A := .trans (W ⧸ I) R A
    exact .of_linearEquiv _ _ E

include hA hfrobA in
/-- **Witt vectors of a flat algebra are flat modulo `p`.** Let `R → A` be flat, where `R` and `A`
have characteristic `p` and surjective Frobenius. Then `W(A) ⧸ p W(A)` is flat over
`W(R) ⧸ (p)`. -/
theorem flat_quotient_span_natCast [CharP R p]
    (hfrobR : Function.Surjective (_root_.frobenius R p)) [Module.Flat R A] :
    Module.Flat (WittVector p R ⧸ Ideal.span {(p : WittVector p R)})
      (WittVector p A ⧸ Ideal.span {(p : WittVector p R)} •
        (⊤ : Submodule (WittVector p R) (WittVector p A))) :=
  (flat_and_faithfullyFlat_quotient_span_natCast p hA hfrobA hfrobR).1 inferInstance

include hA hfrobA in
/-- **Witt vectors of a faithfully flat algebra are faithfully flat modulo `p`.** Let `R → A` be
faithfully flat, where `R` and `A` have characteristic `p` and surjective Frobenius. Then
`W(A) ⧸ p W(A)` is faithfully flat over `W(R) ⧸ (p)`. -/
theorem faithfullyFlat_quotient_span_natCast [CharP R p]
    (hfrobR : Function.Surjective (_root_.frobenius R p)) [Module.FaithfullyFlat R A] :
    Module.FaithfullyFlat (WittVector p R ⧸ Ideal.span {(p : WittVector p R)})
      (WittVector p A ⧸ Ideal.span {(p : WittVector p R)} •
        (⊤ : Submodule (WittVector p R) (WittVector p A))) :=
  (flat_and_faithfullyFlat_quotient_span_natCast p hA hfrobA hfrobR).2 inferInstance

omit [Algebra (WittVector p R) (WittVector p A)] [Algebra (WittVector p R) (WittVector p B)] in
include hfrobA hfrobB in
/-- A Witt vector over `A ⊗[R] B` is divisible by `p` exactly when its zeroth coordinate vanishes,
also when `A ⊗[R] B` is the zero ring. -/
private theorem coeff_zero_eq_zero_iff_p_dvd_tensorProduct (y : WittVector p (A ⊗[R] B)) :
    y.coeff 0 = 0 ↔ (p : WittVector p (A ⊗[R] B)) ∣ y := by
  rcases subsingleton_or_nontrivial (A ⊗[R] B) with _ | _
  · have : y = 0 := Subsingleton.elim _ _
    simp [this]
  have : CharP (A ⊗[R] B) p := TauCeti.charP_of_ringHom_of_prime (algebraMap A (A ⊗[R] B)) p
  exact coeff_zero_eq_zero_iff_p_dvd p
    (TauCeti.frobenius_surjective_tensorProduct hfrobA hfrobB) y

variable [Algebra (WittVector p R) (WittVector p (A ⊗[R] B))]
  {i₁ : WittVector p A →ₐ[WittVector p R] WittVector p (A ⊗[R] B)}
  {i₂ : WittVector p B →ₐ[WittVector p R] WittVector p (A ⊗[R] B)}
  (h₁ : ∀ x, i₁ x = map (algebraMap A (A ⊗[R] B)) x)
  (h₂ : ∀ x, i₂ x = map (Algebra.TensorProduct.includeRight (R := R) (A := A)).toRingHom x)

include hA hB hfrobA hfrobB h₁ h₂ in
/-- **Witt vectors commute with tensor products modulo `p`.** Let `A` and `B` be `R`-algebras of
characteristic `p` with surjective Frobenius. Then the ring map
`W(A) ⊗[W(R)] W(B) → W(A ⊗[R] B)`, given on the factors by functoriality of Witt vectors, is
bijective modulo `p`. -/
theorem bijective_quotSMulTop_map_productMap :
    Function.Bijective (QuotSMulTop.map (p : WittVector p R)
      (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap) := by
  let := (constantCoeff : WittVector p R →+* R).toAlgebra
  let := ((algebraMap R A).comp (constantCoeff : WittVector p R →+* R)).toAlgebra
  let := ((algebraMap R B).comp (constantCoeff : WittVector p R →+* R)).toAlgebra
  have : IsScalarTower (WittVector p R) R A := .of_algebraMap_eq' rfl
  have : IsScalarTower (WittVector p R) R B := .of_algebraMap_eq' rfl
  have hcA := coeff_zero_smul_of_algebraMap_eq_map p hA (RingHom.algebraMap_toAlgebra _)
  have hcB := coeff_zero_smul_of_algebraMap_eq_map p hB (RingHom.algebraMap_toAlgebra _)
  have : CompatibleSMul (WittVector p R) R A B :=
    .of_algebraMap_surjective A B (constantCoeff_surjective p)
  let e : A ⊗[WittVector p R] B ≃ₗ[WittVector p R] A ⊗[R] B :=
    equivOfCompatibleSMul R (WittVector p R) (WittVector p R) A B
  let θ := Algebra.TensorProduct.productMap i₁ i₂
  -- The zeroth coordinate of `θ` is the zeroth coordinate on `W(B)`, followed by that on `W(A)`.
  have hθ (x : WittVector p A ⊗[WittVector p R] WittVector p B) : (θ x).coeff 0 =
      e ((constantCoeffLinearMap p hcA).rTensor B
        ((constantCoeffLinearMap p hcB).lTensor (WittVector p A) x)) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, add_coeff_zero, hx, hy, map_add, map_add, map_add]
    | tmul a b => simp [θ, e, h₁, h₂, mul_coeff_zero, map_coeff]
  have hbij := rTensor_constantCoeff_bijective (R := WittVector p R) p hcA hfrobA B fun b ↦ by
    rw [← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]
  refine ⟨QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr fun x hx ↦ ?_,
    QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr
      (Submodule.eq_top_iff'.mpr fun y ↦ ?_)⟩
  · obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have h0 : (θ x).coeff 0 = 0 :=
      (coeff_zero_eq_zero_iff_p_dvd_tensorProduct p hfrobA hfrobB _).mpr
        ⟨y, by rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (WittVector p R)]; exact hy.symm⟩
    rw [hθ, LinearEquiv.map_eq_zero_iff, _root_.map_eq_zero_iff _ hbij.injective] at h0
    obtain ⟨z, hz⟩ := (lTensor_constantCoeff_exact p hcB hfrobB _ x).mp h0
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨z, trivial, by simpa only [Nat.cast_smul_eq_nsmul] using hz⟩
  · obtain ⟨x, hx⟩ := ((e.surjective.comp hbij.surjective).comp
      (lTensor_constantCoeff_surjective p hcB (WittVector p A))) (y.coeff 0)
    have h0 : (y - θ x).coeff 0 = 0 := by
      rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply, hθ, ← hx]
      exact sub_self _
    obtain ⟨z, hz⟩ := (coeff_zero_eq_zero_iff_p_dvd_tensorProduct p hfrobA hfrobB _).mp h0
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (WittVector p R)] at hz
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, Submodule.smul_mem_pointwise_smul z _ _ trivial,
      by rw [← hz]; exact add_sub_cancel _ _⟩

end FlatModP

section Injective

variable {p : ℕ} [Fact p.Prime] {S T : Type*} [CommRing S] [CommRing T] [PerfectRing S p]
  [IsReduced T] {f : S →+* T}

/-- Multiplication by `p` is injective on the cokernel of `W(S) → W(T)`, for a map `S → T` in
characteristic `p` with `S` perfect and `T` reduced. -/
private theorem eq_zero_of_natCast_smul_eq_zero_quotient_range {O : Type*} [CommRing O]
    [Algebra O (WittVector p S)] [Algebra O (WittVector p T)]
    {g : WittVector p S →ₗ[O] WittVector p T} (hS : (p : S) = 0) (hg : ∀ x, g x = map f x)
    (q : WittVector p T ⧸ LinearMap.range g) (hq : (p : O) • q = 0) : q = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨x, hx⟩ := hq
  rw [hg, Algebra.smul_def, map_natCast] at hx
  -- The zeroth coordinate of `W(f) x` vanishes because that of `p * y` does.
  have hx₀ : f (x.coeff 0) = 0 := by
    rw [← map_coeff, hx, ← constantCoeff_apply, map_mul, map_natCast, ← map_natCast f, hS, map_zero,
      zero_mul]
  -- So `x` can be replaced by `x - [x₀]`, which is divisible by `p`.
  have hx' : x - teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p S)} := by
    rw [← ker_constantCoeff_of_natCast_eq_zero hS, RingHom.mem_ker, map_sub, constantCoeff_apply,
      constantCoeff_apply, teichmuller_coeff_zero, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hx'
  have hz' : (p : WittVector p T) * map f z = p * y := by
    rw [← hx, ← map_natCast (map f), ← map_mul, ← hz, map_sub, map_teichmuller, hx₀,
      teichmuller_zero, sub_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨z, (hg z).trans ((mul_cancel_left_mem_nonZeroDivisors
    p_mem_nonZeroDivisors_of_isReduced).1 hz')⟩

/-- For a field `k` of characteristic `p` with perfect closure `K`, the cokernel of `W(S) → W(T)` is
flat over `W(K)`, for a map `S → T` in characteristic `p` with `S` perfect and `T` reduced. -/
private theorem flat_quotient_range {k : Type*} [Field k] [CharP k p]
    [Algebra (WittVector p (PerfectClosure k p)) (WittVector p S)]
    [Algebra (WittVector p (PerfectClosure k p)) (WittVector p T)]
    {g : WittVector p S →ₗ[WittVector p (PerfectClosure k p)] WittVector p T} (hS : (p : S) = 0)
    (hg : ∀ x, g x = map f x) :
    Module.Flat (WittVector p (PerfectClosure k p)) (WittVector p T ⧸ LinearMap.range g) := by
  have : IsBezout (WittVector p (PerfectClosure k p)) := inferInstance
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, Submodule.eq_bot_iff]
  rintro q ⟨⟨a, ha⟩, hq⟩
  -- Up to a unit, `a` is a power of `p`.
  obtain ⟨m, b, rfl⟩ := exists_eq_pow_p_mul' a (nonZeroDivisors.ne_zero ha)
  replace hq : (p ^ m * b : WittVector p (PerfectClosure k p)) • q = 0 := hq
  clear ha
  induction m with
  | zero => simpa [Units.smul_def] using congrArg (b⁻¹ • ·) hq
  | succ m ih =>
    refine ih (eq_zero_of_natCast_smul_eq_zero_quotient_range hS hg _ ?_)
    rwa [smul_smul, ← mul_assoc, ← pow_succ']

attribute [local instance] mapAlgebra in
/-- The case of a reduced ring `T` of `WittVector.rTensor_injective_of_eq_map`. -/
private theorem rTensor_injective_of_eq_map_of_isReduced {k : Type*} [Field k] [Algebra k S]
    [Algebra k T]
    (hS : (p : S) = 0) (hf : Function.Injective f)
    {g : WittVector p S →ₗ[WittVector p k] WittVector p T} (hg : ∀ x, g x = map f x) (Q : Type*)
    [AddCommGroup Q] [Module (WittVector p k) Q] : Function.Injective (g.rTensor Q) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S ⊗[WittVector p k] Q) :=
      Module.subsingleton (WittVector p S) _
    exact Function.injective_of_subsingleton _
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hS
  have : CharP k p := (algebraMap k S).charP_iff_charP p |>.2 this
  -- The perfect closure `K` of `k` maps to `S`, because `S` is perfect, and hence to `T`.
  let K := PerfectClosure k p
  let j : K →+* S := PerfectRing.lift (PerfectClosure.of k p) (algebraMap k S) p
  let _ : Algebra k K := (PerfectClosure.of k p).toAlgebra
  let _ : Algebra K S := j.toAlgebra
  let _ : Algebra K T := (f.comp j).toAlgebra
  have hj (a : k) : algebraMap k S a = j (algebraMap k K a) :=
    (PerfectRing.lift_comp_apply (PerfectClosure.of k p) (algebraMap k S) p a).symm
  -- The map `f` is `k`-linear, because `g` is `W(k)`-linear.
  have hf' (a : k) : algebraMap k T a = f (algebraMap k S a) := by
    have h : algebraMap (WittVector p k) (WittVector p T) (teichmuller p a) =
        map f (algebraMap (WittVector p k) (WittVector p S) (teichmuller p a)) := by
      rw [← hg, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hg,
        map_one]
    simpa [algebraMap_mapAlgebra, map_coeff] using congr(($h).coeff 0)
  have : IsScalarTower k K S := .of_algebraMap_eq hj
  have : IsScalarTower k K T := .of_algebraMap_eq fun a ↦ (hf' a).trans (congrArg f (hj a))
  have : IsScalarTower (WittVector p k) (WittVector p K) (WittVector p S) :=
    isScalarTower_mapAlgebra
  have : IsScalarTower (WittVector p k) (WittVector p K) (WittVector p T) :=
    isScalarTower_mapAlgebra
  -- Regard `W(f)` as a `W(K)`-linear map `g'`, whose cokernel is flat over `W(K)`.
  let g' : WittVector p S →ₗ[WittVector p K] WittVector p T :=
    (f.wittVectorMapAlgHom fun w ↦ (RingHom.congr_fun (map_comp j f) w).symm).toLinearMap
  have hgf (x) : g' x = map f x := RingHom.wittVectorMapAlgHom_apply f _ x
  have := flat_quotient_range hS hgf
  have hg' : Function.Injective (g'.rTensor (WittVector p K ⊗[WittVector p k] Q)) := by
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range g').mkQ
      (Submodule.mkQ_surjective _) g' ((funext hgf : ⇑g' = _) ▸ map_injective f hf)
      (LinearMap.exact_map_mkQ_range g') _
  -- Tensoring `g` over `W(k)` with `Q` is tensoring `g'` over `W(K)` with `W(K) ⊗ Q`.
  obtain rfl : g = g'.restrictScalars (WittVector p k) :=
    LinearMap.ext fun x ↦ (hg x).trans (hgf x).symm
  let e := AlgebraTensorModule.cancelBaseChange (WittVector p k) (WittVector p K) (WittVector p K)
    (WittVector p S) Q
  let e' := AlgebraTensorModule.cancelBaseChange (WittVector p k) (WittVector p K) (WittVector p K)
    (WittVector p T) Q
  have h : ⇑((g'.restrictScalars (WittVector p k)).rTensor Q) =
      e' ∘ g'.rTensor (WittVector p K ⊗[WittVector p k] Q) ∘ e.symm := funext fun z ↦ by
    simpa [e, e'] using (AlgebraTensorModule.cancelBaseChange_rTensor (P := Q) g' (e.symm z)).symm
  exact h ▸ e'.injective.comp (hg'.comp e.symm.injective)

omit [IsReduced T] in
attribute [local instance] mapAlgebra in
/-- **Injective maps stay injective on Witt vectors after tensoring over a field.** Let `f : S → T`
be an injective map of algebras over a field `k`, with `S` perfect of characteristic `p`, and let
`g : W(S) → W(T)` be `W(f)`, as a `W(k)`-linear map. Then `W(S) ⊗[W(k)] Q → W(T) ⊗[W(k)] Q` is
injective for every `W(k)`-module `Q`.

If `k` is perfect and `T` is reduced, this is because the cokernel of `W(S) → W(T)` is torsion-free,
hence flat, over the discrete valuation ring `W(k)`. For general `k`, the rings `W(S)` and `W(T)`
are algebras over `W` of the perfect closure of `k`. For general `T`, the map from `S` to the
reduced quotient of `T` is still injective, because `S` is reduced. -/
theorem rTensor_injective_of_eq_map {k : Type*} [Field k] [Algebra k S] [Algebra k T]
    (hS : (p : S) = 0) (hf : Function.Injective f)
    {g : WittVector p S →ₗ[WittVector p k] WittVector p T} (hg : ∀ x, g x = map f x) (Q : Type*)
    [AddCommGroup Q] [Module (WittVector p k) Q] : Function.Injective (g.rTensor Q) := by
  let π : T →+* T ⧸ nilradical T := Ideal.Quotient.mk _
  have : IsReduced (T ⧸ nilradical T) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have : IsReduced S := TauCeti.isReduced_of_perfectRing S p
  have hπf : Function.Injective (π.comp f) := (injective_iff_map_eq_zero _).2 fun s hs ↦
    ((IsNilpotent.map_iff hf).1 (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hs))).eq_zero
  let q : WittVector p T →ₗ[WittVector p k] WittVector p (T ⧸ nilradical T) :=
    (π.wittVectorMapAlgHom fun w ↦ (RingHom.congr_fun (map_comp (algebraMap k T) π) w).symm)
      |>.toLinearMap
  have h := rTensor_injective_of_eq_map_of_isReduced hS hπf (g := q ∘ₗ g) (fun x ↦ by
    rw [LinearMap.comp_apply, hg, map_comp]
    exact RingHom.wittVectorMapAlgHom_apply π _ (map f x)) Q
  rw [LinearMap.rTensor_comp, LinearMap.coe_comp] at h
  exact h.of_comp

end Injective

end WittVector
