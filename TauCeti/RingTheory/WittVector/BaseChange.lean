/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.Perfect.TensorProduct

/-!
# Base change of Witt vectors along tensor products of perfect rings

Let `p` be a prime, `k` a perfect commutative ring of characteristic `p`, and `R`, `B` perfect
`k`-algebras of characteristic `p`. Given a commutative ring `W₀` mapping onto `k` (such as
`W₀ = ℤ_[p]` for `k = ZMod p`, or `W₀ = W(k)`) and a `W(R)`-algebra `S` in a scalar tower
`W₀ → W(R) → S`, the map `B → R ⊗[k] B` induces an `S`-algebra homomorphism
`WittVector.tensorBaseChange : S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)`. Modulo `p`, the zeroth
Witt coordinate identifies source and target via `WittVector.tensorModPEquiv`, so
`tensorBaseChange` preserves reductions modulo `p` and, when the target is `p`-torsion-free,
induces a bijection on `(p)`-adic completions.

## Main definitions and results

* `WittVector.constantCoeffLinearMap`, `WittVector.constantCoeffLinearMap_apply`: zeroth Witt
  coordinate as an `R`-linear map `W(A) →ₗ[R] A`.
* `WittVector.lTensor_constantCoeff_surjective`, `WittVector.lTensor_constantCoeff_exact`,
  `WittVector.rTensor_constantCoeff_bijective`: exactness and bijectivity of tensoring
  `constantCoeff` with an `R`-module.
* `WittVector.tensorModPEquiv`, `WittVector.tensorModPEquiv_tmul`: the `S`-linear equivalence
  `S ⊗[W₀] B ≃ₗ[S] S ⊗[W(R)] (R ⊗[k] B)`.
* `WittVector.tensorBaseChange`, `WittVector.tensorBaseChange_tmul`,
  `WittVector.baseChange_constantCoeff_comp_tensorBaseChange`: the `S`-algebra map
  `S ⊗[W₀] W(B) →ₐ[S] S ⊗[W(R)] W(R ⊗[k] B)` and its compatibility modulo `p`.
* `WittVector.surjective_and_exact_comp_tensorBaseChange`: `tensorBaseChange` preserves reductions
  modulo `p`.
* `WittVector.bijective_adicCompletion_map_tensorBaseChange`: when `S ⊗[W(R)] W(R ⊗[k] B)` is
  `p`-torsion-free, `tensorBaseChange` induces a bijection on `(p)`-adic completions.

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

namespace WittVector

section ConstantCoeff

variable (p : ℕ) [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
  [Module R (WittVector p A)] [Module R A]
  (h : ∀ (r : R) (x : WittVector p A), (r • x).coeff 0 = r • x.coeff 0)

/-- The zeroth Witt coordinate `W(A) →ₗ[R] A` as an `R`-linear map. -/
@[expose] def constantCoeffLinearMap : WittVector p A →ₗ[R] A where
  toFun x := x.coeff 0
  map_add' x y := (constantCoeff : WittVector p A →+* A).map_add x y
  map_smul' := h

@[simp]
theorem constantCoeffLinearMap_apply (x : WittVector p A) :
    constantCoeffLinearMap p h x = x.coeff 0 := rfl

/-- `id_M ⊗ constantCoeff : M ⊗[R] W(A) → M ⊗[R] A` is surjective. -/
theorem lTensor_constantCoeff_surjective (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Surjective ((constantCoeffLinearMap p h).lTensor M) :=
  LinearMap.lTensor_surjective M fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩

variable [CharP A p] [PerfectRing A p]

/-- For perfect `A` of characteristic `p`, `ker (id_M ⊗ constantCoeff) = p • (M ⊗[R] W(A))`. -/
theorem lTensor_constantCoeff_exact (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (fun x : M ⊗[R] WittVector p A ↦ p • x)
      ((constantCoeffLinearMap p h).lTensor M) := by
  have hex : Function.Exact ((p : R) • LinearMap.id : WittVector p A →ₗ[R] WittVector p A)
      (constantCoeffLinearMap p h) := fun x ↦ by
    rw [constantCoeffLinearMap_apply, ← mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by simp [← hc, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]⟩⟩
  have heq : ⇑(LinearMap.lTensor M ((p : R) • (LinearMap.id : WittVector p A →ₗ[R] _))) =
      fun z : M ⊗[R] WittVector p A ↦ p • z := funext fun z ↦
    z.inductionOn (fun _ _ ↦ by
      rw [LinearMap.lTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply,
        Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul])
      fun _ _ h₁ h₂ ↦ by rw [map_add, smul_add, h₁, h₂]
  intro x
  simpa only [heq] using
    lTensor_exact M hex (fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩) x

/-- For perfect `A` of characteristic `p` and `B` killed by `p`, `constantCoeff ⊗ id_B` is
bijective. -/
theorem rTensor_constantCoeff_bijective (B : Type*) [AddCommGroup B] [Module R B]
    (hpB : ∀ b : B, p • b = 0) :
    Function.Bijective ((constantCoeffLinearMap p h).rTensor B) := by
  have hsurj : Function.Surjective (constantCoeffLinearMap p h) :=
    fun a ↦ ⟨teichmuller p a, teichmuller_coeff_zero p a⟩
  have hex : Function.Exact ((p : R) • LinearMap.id : WittVector p A →ₗ[R] WittVector p A)
      (constantCoeffLinearMap p h) := fun x ↦ by
    rw [constantCoeffLinearMap_apply, ← mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by simp [← hc, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]⟩⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, LinearMap.rTensor_surjective B hsurj⟩
  obtain ⟨y, rfl⟩ := (rTensor_exact B hex hsurj x).mp hx
  clear hx
  exact y.inductionOn (fun _ _ ↦ by
    rw [LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul,
      smul_tmul, hpB, TensorProduct.tmul_zero]) fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero]

end ConstantCoeff

section TensorModP

variable (p : ℕ) [Fact p.Prime] {W₀ k R B S : Type*} [CommRing W₀] [CommRing k] [CommRing R]
  [CommRing B] [CommRing S] [Algebra k R] [Algebra k B] [Algebra W₀ k] [Algebra W₀ R] [Algebra W₀ B]
  [IsScalarTower W₀ k R] [IsScalarTower W₀ k B] [Algebra W₀ (WittVector p R)]
  [Algebra (WittVector p R) R] [IsScalarTower W₀ (WittVector p R) R] [Algebra W₀ S]
  [Algebra (WittVector p R) S] [IsScalarTower W₀ (WittVector p R) S]
  [CharP R p] [PerfectRing R p] [CharP B p]
  (hW₀ : Function.Surjective (algebraMap W₀ k))
  (hR : ∀ (w : W₀) (x : WittVector p R), (w • x).coeff 0 = w • x.coeff 0)
  (hR' : ∀ x : WittVector p R, algebraMap (WittVector p R) R x = x.coeff 0)

/-- Modulo `p`, `S ⊗[W₀] B ≃ₗ[S] S ⊗[W(R)] (R ⊗[k] B)`, sending `s ⊗ₜ b` to `s ⊗ₜ (1 ⊗ₜ b)`. -/
def tensorModPEquiv : S ⊗[W₀] B ≃ₗ[S] S ⊗[WittVector p R] (R ⊗[k] B) := by
  have : TensorProduct.CompatibleSMul W₀ k R B :=
    ⟨fun a r b ↦ by obtain ⟨w, rfl⟩ := hW₀ a; rw [algebraMap_smul, algebraMap_smul, smul_tmul]⟩
  let f : WittVector p R →ₗ[WittVector p R] R := Algebra.linearMap (WittVector p R) R
  have hbij : Function.Bijective
      (TensorProduct.AlgebraTensorModule.rTensor (R := W₀) (A := WittVector p R) B f) := by
    have h1 := rTensor_constantCoeff_bijective (R := W₀) p hR B fun b ↦ by
      rw [← Nat.cast_smul_eq_nsmul B, CharP.cast_eq_zero, zero_smul]
    have hf_eq : constantCoeffLinearMap p hR = f.restrictScalars W₀ := (LinearMap.ext hR').symm
    rw [hf_eq] at h1
    have heq : ⇑(TensorProduct.AlgebraTensorModule.rTensor (R := W₀) (A := WittVector p R) B f) =
        ⇑(LinearMap.rTensor B (f.restrictScalars W₀)) :=
      funext fun x ↦ x.inductionOn (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
    rwa [heq]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange W₀ (WittVector p R) S S B).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      ((LinearEquiv.ofBijective _ hbij) ≪≫ₗ
        TensorProduct.equivOfCompatibleSMul k W₀ (WittVector p R) R B)

@[simp]
theorem tensorModPEquiv_tmul (s : S) (b : B) :
    tensorModPEquiv p hW₀ hR hR' (s ⊗ₜ[W₀] b) = s ⊗ₜ[WittVector p R] (1 ⊗ₜ[k] b) := by
  simp only [tensorModPEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.equivOfCompatibleSMul, LinearEquiv.coe_mk]
  rw [LinearEquiv.ofBijective_apply, TensorProduct.AlgebraTensorModule.rTensor_tmul,
    Algebra.linearMap_apply, map_one, TensorProduct.mapOfCompatibleSMul_tmul]

end TensorModP

section TensorBaseChange

variable (p : ℕ) [Fact p.Prime] {W₀ k R B S : Type*} [CommRing W₀] [CommRing k] [CommRing R]
  [CommRing B] [CommRing S] [Algebra k R] [Algebra k B] [Algebra W₀ (WittVector p R)]
  [Algebra W₀ (WittVector p B)] [Algebra (WittVector p R) (WittVector p (R ⊗[k] B))]
  [Algebra W₀ S] [Algebra (WittVector p R) S] [IsScalarTower W₀ (WittVector p R) S]
  (hW : ∀ w : W₀,
    WittVector.map (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := B)).toRingHom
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
        (WittVector.map (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := B)).toRingHom)
      commutes' w := by
        dsimp only [RingHom.toFun_eq_coe, RingHom.comp_apply,
          Algebra.TensorProduct.includeRight_apply]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
          hW, Algebra.algebraMap_eq_smul_one (R := WittVector p R), ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply W₀ (WittVector p R) S]
        rfl }
    fun _ _ ↦ Commute.all _ _

@[simp]
theorem tensorBaseChange_tmul (s : S) (w : WittVector p B) :
    tensorBaseChange p hW (s ⊗ₜ[W₀] w) =
      s ⊗ₜ[WittVector p R]
        WittVector.map
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := B)).toRingHom w := by
  simp [tensorBaseChange]

variable [Algebra W₀ k] [Algebra W₀ R] [Algebra W₀ B] [IsScalarTower W₀ k R] [IsScalarTower W₀ k B]
  [Algebra (WittVector p R) R] [IsScalarTower W₀ (WittVector p R) R]
  [CharP R p] [PerfectRing R p] [CharP B p]
  (hW₀ : Function.Surjective (algebraMap W₀ k))
  (hR : ∀ (w : W₀) (x : WittVector p R), (w • x).coeff 0 = w • x.coeff 0)
  (hR' : ∀ x : WittVector p R, algebraMap (WittVector p R) R x = x.coeff 0)
  (hB : ∀ (w : W₀) (x : WittVector p B), (w • x).coeff 0 = w • x.coeff 0)
  (hRB : ∀ (r : WittVector p R) (x : WittVector p (R ⊗[k] B)), (r • x).coeff 0 = r • x.coeff 0)

/-- Compatibility of `tensorBaseChange` with the zeroth Witt coordinate and `tensorModPEquiv`. -/
theorem baseChange_constantCoeff_comp_tensorBaseChange :
    (constantCoeffLinearMap p hRB).baseChange S ∘ₗ (tensorBaseChange p hW).toLinearMap =
      (tensorModPEquiv p hW₀ hR hR').toLinearMap ∘ₗ
        (constantCoeffLinearMap p hB).baseChange S :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp [map_coeff]

variable [CharP k p] [PerfectRing k p] [PerfectRing B p]

include hW₀ hR hR' hB hRB in
/-- **Reduction modulo `p` of Witt base change.** Any surjective additive homomorphism
`q : S ⊗[W(R)] W(R ⊗[k] B) →+ Y` with kernel `p • _` stays surjective with kernel `p • _` after
precomposition with `tensorBaseChange`. -/
theorem surjective_and_exact_comp_tensorBaseChange {Y : Type*} [AddCommGroup Y]
    {q : S ⊗[WittVector p R] WittVector p (R ⊗[k] B) →+ Y}
    (hq_surj : Function.Surjective q) (hq_exact : Function.Exact (fun x ↦ p • x) q) :
    Function.Surjective (q ∘ tensorBaseChange p hW) ∧
      Function.Exact (fun x ↦ p • x) (q ∘ tensorBaseChange p hW) := by
  have hsrc_surj := lTensor_constantCoeff_surjective (R := W₀) p hB S
  have hsrc_exact := lTensor_constantCoeff_exact (R := W₀) p hB S
  have hsq (x : S ⊗[W₀] WittVector p B) :
      ((constantCoeffLinearMap p hRB).lTensor S) (tensorBaseChange p hW x) =
        tensorModPEquiv p hW₀ hR hR' (((constantCoeffLinearMap p hB).lTensor S) x) := by
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.baseChange_eq_lTensor] using
      LinearMap.congr_fun
        (baseChange_constantCoeff_comp_tensorBaseChange (S := S) p hW hW₀ hR hR' hB hRB) x
  rcases subsingleton_or_nontrivial (R ⊗[k] B) with _ | _
  · have : Subsingleton (WittVector p (R ⊗[k] B)) :=
      ⟨fun _ _ ↦ WittVector.ext fun _ ↦ Subsingleton.elim _ _⟩
    have : Subsingleton Y := hq_surj.subsingleton
    refine ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun x ↦ ?_⟩
    rw [Function.comp_apply, Subsingleton.elim (q _) 0]
    exact iff_of_true rfl <| (hsrc_exact x).mp
      ((tensorModPEquiv p hW₀ hR hR').injective (Subsingleton.elim _ _))
  · have : ExpChar k p := ExpChar.prime Fact.out
    have : ExpChar R p := ExpChar.prime Fact.out
    have : ExpChar B p := ExpChar.prime Fact.out
    have : CharP (R ⊗[k] B) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
      rw [← map_natCast (algebraMap k (R ⊗[k] B)), CharP.cast_eq_zero, map_zero]
    have hker (x : S ⊗[WittVector p R] WittVector p (R ⊗[k] B)) :
        q x = 0 ↔ ((constantCoeffLinearMap p hRB).lTensor S) x = 0 :=
      (hq_exact x).trans (lTensor_constantCoeff_exact (R := WittVector p R) p hRB S x).symm
    refine ⟨fun y ↦ ?_, fun x ↦ by
      rw [Function.comp_apply, hker, hsq, LinearEquiv.map_eq_zero_iff]; exact hsrc_exact x⟩
    obtain ⟨z, rfl⟩ := hq_surj y
    obtain ⟨w, hw⟩ := hsrc_surj ((tensorModPEquiv p hW₀ hR hR').symm
      (((constantCoeffLinearMap p hRB).lTensor S) z))
    refine ⟨w, ?_⟩
    have hdiff : q (tensorBaseChange p hW w - z) = 0 := by
      rw [hker, map_sub, sub_eq_zero, hsq, hw, LinearEquiv.apply_symm_apply]
    simpa [map_sub, sub_eq_zero] using hdiff

include hW₀ hR hR' hB hRB in
/-- **Bijectivity on `(p)`-adic completions.** When `S ⊗[W(R)] W(R ⊗[k] B)` is `p`-torsion-free,
`tensorBaseChange` induces a bijection of `(p)`-adic completions. -/
theorem bijective_adicCompletion_map_tensorBaseChange
    (hreg : IsSMulRegular (S ⊗[WittVector p R] WittVector p (R ⊗[k] B)) p) :
    Function.Bijective
      (AdicCompletion.map (Ideal.span {(p : S)}) (tensorBaseChange p hW).toLinearMap) := by
  have hmem_src (n : ℕ) (x : S ⊗[W₀] WittVector p B) :
      x ∈ (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S _) ↔ ∃ y, p ^ n • y = x := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hmem_tgt (n : ℕ) (x : S ⊗[WittVector p R] WittVector p (R ⊗[k] B)) :
      x ∈ (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S _) ↔ ∃ y, p ^ n • y = x := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hmkQ_exact : Function.Exact (fun x : S ⊗[WittVector p R] WittVector p (R ⊗[k] B) ↦ p • x)
      ((Ideal.span {(p : S)} • ⊤ :
        Submodule S (S ⊗[WittVector p R] WittVector p (R ⊗[k] B))).mkQ).toAddMonoidHom :=
    fun x ↦ by
      rw [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← pow_one (Ideal.span {(p : S)}), hmem_tgt 1 x, pow_one]
      rfl
  obtain ⟨hsurj, hexact⟩ := surjective_and_exact_comp_tensorBaseChange p hW hW₀ hR hR' hB hRB
    (Submodule.mkQ_surjective _) hmkQ_exact
  refine AdicCompletion.map_bijective_iff.mpr ⟨hsurj, fun n ↦ ?_⟩
  induction n with
  | zero => intro x _; exact (hmem_src 0 x).mpr ⟨x, one_nsmul x⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy⟩ := (hmem_tgt (n + 1) _).mp hx
    obtain ⟨x', rfl⟩ : ∃ x', p • x' = x := (hexact x).mp <| by
      rw [Function.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← pow_one (Ideal.span {(p : S)}), hmem_tgt 1, pow_one]
      exact ⟨p ^ n • y, by rw [← mul_smul, ← pow_succ', hy]; rfl⟩
    have hx' : x' ∈ (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S _).comap
        (tensorBaseChange p hW).toLinearMap := (hmem_tgt n _).mpr ⟨y, hreg <| by
      simpa only [AlgHom.toLinearMap_apply, map_nsmul, ← mul_smul, ← pow_succ'] using hy⟩
    obtain ⟨z, hz⟩ := (hmem_src n x').mp (ih hx')
    exact (hmem_src (n + 1) _).mpr ⟨z, by rw [pow_succ', mul_smul, hz]⟩

end TensorBaseChange

end WittVector
