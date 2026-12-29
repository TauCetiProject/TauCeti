/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearCharacter
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison.Localized
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.TensorProduct.Action
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.RepresentationTheory.PeriodRing.BaseChange
import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.FiniteExtension
import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Functoriality
import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.FixedRatio
import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue
import TauCeti.RingTheory.WittVector.Frobenius.Fixed

/-!
# Scalar actions of characters trivial on inertia on arbitrary `PadicAlgCl ℓ`-modules

Let `j : Γ → Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` be an open embedding and `ν : Γ →* (PadicAlgCl ℓ)ˣ` a continuous
character trivial on inertia near `1`. Building on the one-dimensional line result
(`TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearCharacter`), we treat an arbitrary
`PadicAlgCl ℓ`-module `V` (in particular any commutative `PadicAlgCl ℓ`-algebra `T`, without
assuming finite-dimensionality over `PadicAlgCl ℓ`) on which a representation `ρ` acts near `1` by
the scalars `ν g`:

* Every element of `B_max` fixed by `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` near `1` is fixed by `φ ^ m ∘ s` for every
  Weil pair `(s, m)` (`TauCeti.GaloisRep.frobGal_eq_of_eventually_eq`), and the same holds on
  `B_max ⊗[ℤ_[ℓ]] W` for any `ℚ_[ℓ]`-vector space `W`
  (`TauCeti.GaloisRep.rTensor_frobGal_eq_of_eventually_eq`).
* There is a single finite extension `L / ℚ_[ℓ]` in `PadicAlgCl ℓ` over which `ρ` becomes
  `B_max`-admissible on all of `V`
  (`TauCeti.GaloisRep.exists_finiteDimensional_isMaxAdmissible_of_scalar`), and in particular `ρ`
  is potentially `B_max`-admissible (`TauCeti.GaloisRep.isPotentiallyMaxAdmissible_of_scalar`).
  For a `ℚ_[ℓ]`-linear representation, the comparison map for `B_cris` is likewise surjective over
  that single finite extension, as proved by
  `TauCeti.GaloisRep.exists_finiteDimensional_periodComparison_bCris_surjective_of_scalar` below.
* If `ρ` also acts by `ν s` at a Weil pair `(j s, m)`, then scalar multiplication by `ν s` is
  unconditionally a linear Frobenius of `(s, m)` on `B_max ⊗ V`
  (`TauCeti.GaloisRep.isLinearFrob_baseChangeToModuleEnd_of_scalar`), so `linearFrob j ρ s m`
  equals scalar multiplication by `ν s`
  (`TauCeti.GaloisRep.linearFrob_eq_baseChangeToModuleEnd_of_scalar`), and `X - C (ν s)` kills
  `(s, m)` unconditionally (`TauCeti.GaloisRep.isKilledBy_X_sub_C_of_scalar`).

This supplies the module-level `B_max`-admissibility, `B_cris`-comparison surjectivity, and
unconditional linear Frobenius / annihilation inputs to
`ShortGRH/CrystallineRepresentationsAndKisinModules` §4.4 (c).

## Main results

* `TauCeti.GaloisRep.frobGal_eq_of_eventually_eq`: elements of `B_max` fixed near `1` are fixed by
  every Weil pair `(s, m)`.
* `TauCeti.GaloisRep.rTensor_frobGal_eq_of_eventually_eq`: elements of `B_max ⊗[ℤ_[ℓ]] W` (for a
  `ℚ_[ℓ]`-vector space `W`) fixed near `1` are fixed by every Weil pair `(s, m)`.
* `TauCeti.GaloisRep.exists_finiteDimensional_isMaxAdmissible_of_scalar` and
  `TauCeti.GaloisRep.exists_finiteDimensional_periodComparison_bCris_surjective_of_scalar` prove
  that one finite extension makes the scalar action of `ν` `B_max`-admissible and makes the
  `B_cris` period comparison map surjective on any `PadicAlgCl ℓ`-module `V`.
* `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_of_scalar`: potential `B_max`-admissibility of
  the scalar action of `ν` on any `PadicAlgCl ℓ`-module `V`.
* `TauCeti.GaloisRep.isLinearFrob_baseChangeToModuleEnd_of_scalar`,
  `TauCeti.GaloisRep.linearFrob_eq_baseChangeToModuleEnd_of_scalar`,
  `TauCeti.GaloisRep.isKilledBy_of_eval_eq_zero_of_scalar`, and
  `TauCeti.GaloisRep.isKilledBy_X_sub_C_of_scalar`: unconditional existence and scalar formula for
  the linear Frobenius of a Weil pair `(j s, m)` and polynomial annihilation.

## Provenance

Adapted and generalized from `New.Period.IsWeilPair.smul_eq_of_fixed_nearOne` in
`src/Lib/PadicHodge/Crystalline/Regularity.lean`, and
`New.Period.IsPotentiallyCrystalline.of_unramified_char` and
`New.Period.isKilledBy_X_sub_C_of_unramified_char` in `src/Lib/PadicHodge/Characters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.
-/

public section

noncomputable section

open TauCeti.Perfectoid TensorProduct Topology Filter Polynomial
open scoped TauCeti.Perfectoid.ACris Polynomial

namespace TauCeti.GaloisRep

/-- Transport `PadicComplexInt.exists_natCast_pow_mul_eq_mul_of_eventually_mul_smul_eq` across the
defeq `PeriodBase ℓ = 𝓞_ℂ_[ℓ]` without asking the kernel to unfold `𝓞_ℂ_[ℓ]`. -/
private theorem exists_natCast_pow_mul_eq_mul_of_eventually_mul_smul_eq_of_heq
    {ℓ : ℕ} [Fact ℓ.Prime] {B : Type} [i : CommRing B]
    [a : Algebra (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) B]
    [s : SMul (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) B]
    (hB : B = Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])
    (hi : HEq i (inferInstance : CommRing (Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])))
    (ha : HEq a (inferInstance :
      Algebra (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) (Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])))
    (hs : HEq s (inferInstance :
      SMul (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])))
    {x b : B} (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1, b * σ • x = σ • b * x) :
    ∃ (r f : ℕ) (_ : f ≠ 0)
      (w : WittVector ℓ (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f)),
      (ℓ : B) ^ r * x = algebraMap (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) B
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w) * b := by
  subst hB
  cases hi
  cases ha
  cases hs
  exact PadicComplexInt.exists_natCast_pow_mul_eq_mul_of_eventually_mul_smul_eq hb h

open scoped TauCeti.GaloisRep.PeriodBase

section WeilPairFixed

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A Witt vector over a finite subfield `𝔽_{ℓ^f} ⊆ PreTilt 𝓞_ℂ_[ℓ] ℓ` is fixed by `φ ^ m ∘ s`
in `B_max` for every Weil pair `(s, m)`. -/
private theorem frobGal_witt_frobeniusFixed_eq {s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} {m : ℕ}
    (hs : IsWeilPair ℓ s m) {f : ℕ} (hf : f ≠ 0)
    (w : WittVector ℓ (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f)) :
    frobGal ℓ m s (algebraMap (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) (BMax ℓ)
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w)) =
      algebraMap (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) (BMax ℓ)
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w) := by
  have hs' : (NormedField.valuation (K := PadicAlgCl ℓ)).valuationSubring.IsFrob
      (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (ℓ ^ m) s⁻¹ :=
    PadicAlgCl.integerValuationSubring_eq_normedField_valuationSubring (p := ℓ) ▸
      isWeilPair_iff.mp hs
  have hres : ∀ a : 𝓞_ℂ_[ℓ],
      a - (PadicComplexInt.galoisEquiv s a) ^ ℓ ^ m ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[ℓ] := fun a ↦ by
    simpa only [RingEquiv.symm_apply_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
      PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal hs'
        (PadicComplexInt.galoisEquiv s a)
  let g : PreTilt 𝓞_ℂ_[ℓ] ℓ →+* PreTilt 𝓞_ℂ_[ℓ] ℓ :=
    ((frobenius (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ) ^ m).comp
      (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom)
  have hr : (PreTilt.residue 𝓞_ℂ_[ℓ] ℓ).comp g = PreTilt.residue 𝓞_ℂ_[ℓ] ℓ :=
    RingHom.ext fun a ↦ by
      simpa only [RingHom.comp_apply, g, RingHom.coe_pow] using
        PreTilt.residue_iterate_frobenius_map hres a
  have hfix := WittVector.map_frobeniusFixedSubring_eq_of_residue_comp_eq ℓ
    (PreTilt.residue 𝓞_ℂ_[ℓ] ℓ) g hr hf w
  have hwitt_eq (y : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
      (WittVector.frobenius (p := ℓ))^[m]
          (WittVector.map (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom) y) =
        WittVector.map g y := by
    ext i
    simp only [WittVector.iterate_frobenius_coeff, WittVector.map_coeff, g, RingHom.comp_apply,
      RingHom.coe_pow, iterate_frobenius]
  rw [frobGal_algebraMap, hwitt_eq, hfix]

/-- Every element of `B_max` fixed by `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` near `1` is fixed by `φ ^ m ∘ s` for
every Weil pair `(s, m)`. -/
theorem frobGal_eq_of_eventually_eq {s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} {m : ℕ}
    (hs : IsWeilPair ℓ s m) {x : BMax ℓ}
    (hx : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1, frobGal ℓ 0 σ x = x) :
    frobGal ℓ m s x = x := by
  have : Nontrivial (BMax ℓ) := by
    obtain ⟨ξ, hξ, _⟩ := PadicComplexInt.exists_ker_fontaineTheta_eq_span ℓ
    exact Perfectoid.BMax.nontrivial ℓ ⟨⟨ξ, hξ⟩⟩
  have hratio : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1,
      (1 : BMax ℓ) * σ • x = σ • (1 : BMax ℓ) * x :=
    hx.mono fun σ hσ ↦ by
      rw [one_mul, smul_one, one_mul]
      simpa only [frobGal_apply, Function.iterate_zero_apply] using hσ
  obtain ⟨r, f, hf, w, hw⟩ :=
    @exists_natCast_pow_mul_eq_mul_of_eventually_mul_smul_eq_of_heq ℓ _ (BMax ℓ)
      inferInstance inferInstance inferInstance rfl HEq.rfl HEq.rfl HEq.rfl x 1
      one_ne_zero hratio
  rw [mul_one] at hw
  have hp : IsUnit (ℓ : BMax ℓ) := by
    simpa using (IsUnit.mk0 (ℓ : ℚ_[ℓ]) (NeZero.ne _)).map (algebraMap ℚ_[ℓ] (BMax ℓ))
  refine (hp.pow r).mul_left_cancel ?_
  calc (ℓ : BMax ℓ) ^ r * frobGal ℓ m s x
      = frobGal ℓ m s ((ℓ : BMax ℓ) ^ r * x) := by rw [map_mul, map_pow, map_natCast]
    _ = frobGal ℓ m s (algebraMap (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) (BMax ℓ)
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w)) := by
        rw [hw]
    _ = algebraMap (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) (BMax ℓ)
          (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w) :=
        frobGal_witt_frobeniusFixed_eq hs hf w
    _ = (ℓ : BMax ℓ) ^ r * x := hw.symm

/-- Every element of `B_max ⊗[ℤ_[ℓ]] W` (for a `ℚ_[ℓ]`-vector space `W`) fixed by
`frobGal ℓ 0 σ ⊗ id` for `σ` near `1` is fixed by `frobGal ℓ m s ⊗ id` for every Weil pair
`(s, m)`. -/
theorem rTensor_frobGal_eq_of_eventually_eq {W : Type*} [AddCommGroup W] [Module ℤ_[ℓ] W]
    [Module ℚ_[ℓ] W] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] W]
    {s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} {m : ℕ} (hs : IsWeilPair ℓ s m)
    {w : BMax ℓ ⊗[ℤ_[ℓ]] W}
    (hw : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1,
      (frobGal ℓ 0 σ).toLinearMap.rTensor W w = w) :
    (frobGal ℓ m s).toLinearMap.rTensor W w = w := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ_[ℓ] W
  let e := (IsLocalization.moduleTensorEquiv (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ] (BMax ℓ) W).symm ≪≫ₗ
    TensorProduct.equivFinsuppOfBasisRight b
  have := IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ] (BMax ℓ) W
  have hsymm (a : BMax ℓ) (v : W) :
      (IsLocalization.moduleTensorEquiv (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ] (BMax ℓ) W).symm
          (a ⊗ₜ[ℤ_[ℓ]] v) = a ⊗ₜ[ℚ_[ℓ]] v :=
    TensorProduct.mapOfCompatibleSMul_tmul ℚ_[ℓ] ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) W a v
  have he (n : ℕ) (σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : BMax ℓ ⊗[ℤ_[ℓ]] W) (i) :
      e ((frobGal ℓ n σ).toLinearMap.rTensor W x) i = frobGal ℓ n σ (e x i) := by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      let f : BMax ℓ →ₐ[ℚ_[ℓ]] BMax ℓ :=
        (frobGal ℓ n σ).extendScalarsOfIsLocalization ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
      have hsmul : frobGal ℓ n σ (b.repr v i • a) = b.repr v i • frobGal ℓ n σ a :=
        map_smul f (b.repr v i) a
      simpa only [e, LinearEquiv.trans_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        hsymm, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] using hsmul.symm
    | add x₁ x₂ h₁ h₂ => simp only [map_add, add_apply, h₁, h₂]
  refine e.injective (Finsupp.ext fun i ↦ ?_)
  rw [he m s w i]
  exact frobGal_eq_of_eventually_eq hs (hw.mono fun σ hσ ↦ by rw [← he 0 σ w i, hσ])

end WeilPairFixed

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module ℤ_[ℓ] V] [Module (PadicAlgCl ℓ) V] [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) V]
  {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ν : Γ →* (PadicAlgCl ℓ)ˣ}
  {ρ : Representation ℤ_[ℓ] Γ V}

/-- The `ℤ_[ℓ]`-linear map `a ↦ a • v` from `PadicAlgCl ℓ` to `V`. -/
private def smulMap (v : V) : PadicAlgCl ℓ →ₗ[ℤ_[ℓ]] V :=
  (LinearMap.toSpanSingleton (PadicAlgCl ℓ) V v).restrictScalars ℤ_[ℓ]

private theorem smulMap_apply (v : V) (a : PadicAlgCl ℓ) : smulMap v a = a • v := rfl

private theorem rTensor_frobGal_baseChangeLsmul (n : ℕ) (σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    (y : BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ) (w : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    (frobGal ℓ n σ).toLinearMap.rTensor V
        (baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V y w) =
      baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V
        ((frobGal ℓ n σ).toLinearMap.rTensor (PadicAlgCl ℓ) y)
        ((frobGal ℓ n σ).toLinearMap.rTensor V w) := by
  induction y using TensorProduct.inductionOn with
  | tmul b a =>
    induction w using TensorProduct.inductionOn with
    | tmul x v =>
      simp only [baseChangeLsmul_tmul_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        map_mul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem map_frobGal_of_scalar (n : ℕ) (σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {f : V →ₗ[ℤ_[ℓ]] V} {c : PadicAlgCl ℓ} (hf : ∀ x : V, f x = c • x)
    (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    TensorProduct.map (frobGal ℓ n σ).toLinearMap f x =
      baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] c)
        ((frobGal ℓ n σ).toLinearMap.rTensor V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hf, LinearMap.rTensor_tmul,
      baseChangeLsmul_tmul_tmul, one_mul]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- If `d` is fixed by `(frobGal ℓ 0 σ) ⊗ (a • ·)` and `u` transforms by `1 ⊗ a⁻¹`, then `u⁻¹ • d`
is fixed by `(frobGal ℓ 0 σ) ⊗ id`. -/
private theorem rTensor_frobGal_baseChangeLsmul_inv_eq {σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ}
    {a : (PadicAlgCl ℓ)ˣ} {u : (BMax ℓ ⊗[ℤ_[ℓ]] PadicAlgCl ℓ)ˣ} {d : BMax ℓ ⊗[ℤ_[ℓ]] V}
    (hd : baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V
      ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ))
      ((frobGal ℓ 0 σ).toLinearMap.rTensor V d) = d)
    (hu : (frobGal ℓ 0 σ).toLinearMap.rTensor (PadicAlgCl ℓ) u.val =
      (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) * u.val) :
    (frobGal ℓ 0 σ).toLinearMap.rTensor V
        (baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V u.inv d) =
      baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V u.inv d := by
  let act := baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V
  let w : BMax ℓ ⊗[ℤ_[ℓ]] V := act u.inv d
  have hdw : act u.val w = d := by
    rw [← mul_apply_eq_comp, ← map_mul, Units.val_inv, map_one, one_apply_eq_self]
  have ha_inv : ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) *
      ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Algebra.TensorProduct.one_def]
  have ha_mul : ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ)) *
      ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Algebra.TensorProduct.one_def]
  have h2 : act (((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) *
      u.val) ((frobGal ℓ 0 σ).toLinearMap.rTensor V w) =
      act (((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) *
        u.val) w := by
    conv_lhs => rw [← hu, ← rTensor_frobGal_baseChangeLsmul, hdw]
    rw [map_mul, mul_apply_eq_comp, hdw]
    calc (frobGal ℓ 0 σ).toLinearMap.rTensor V d
        = act ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ))
            (act ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ))
              ((frobGal ℓ 0 σ).toLinearMap.rTensor V d)) := by
          rw [← mul_apply_eq_comp, ← map_mul, ha_inv, map_one, one_apply_eq_self]
      _ = act ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) d := by rw [hd]
  have hcancel : u.inv * ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ)) *
      (((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] ((a⁻¹ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ)) * u.val) = 1 := by
    rw [mul_assoc u.inv, ← mul_assoc ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ)),
      ha_mul, one_mul, Units.inv_val]
  have h3 := congrArg (act (u.inv * ((1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] (a : PadicAlgCl ℓ)))) h2
  simp only [← mul_apply_eq_comp, ← map_mul, hcancel, map_one, one_apply_eq_self] at h3
  exact h3

/-- **One finite extension suffices for any `PadicAlgCl ℓ`-module.** Let `j : Γ → Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`
be an open embedding and `ν` a continuous character trivial on inertia near `1`. If `ρ` acts on a
`PadicAlgCl ℓ`-module `V` (possibly infinite-dimensional) as multiplication by `ν g` for `g` near
`1`, then there is a single finite extension `L / ℚ_[ℓ]` in `PadicAlgCl ℓ` such that the
restriction of `ρ` to `j⁻¹(Gal(ℚ_ℓᵃˡᵍ/L))` is `B_max`-admissible. -/
theorem exists_finiteDimensional_isMaxAdmissible_of_scalar (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : V, ρ g x = (ν g : PadicAlgCl ℓ) • x) :
    ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
      IsMaxAdmissible (j.comp (L.fixingSubgroup.comap j).subtype)
        (ρ.comp (L.fixingSubgroup.comap j).subtype) := by
  obtain ⟨L₀, hL₀_fin, hL₀_adm⟩ :=
    (isPotentiallyMaxAdmissible_iff_exists_finiteDimensional
      (R := PadicAlgCl ℓ) (ρ := Representation.ofLinearCharacter ν)).mp
      (isPotentiallyMaxAdmissible_ofLinearCharacter hj hν hν_inertia)
  rw [hj.nhds_eq_comap, map_one] at hρ
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp hρ
  obtain ⟨L₁, hL₁_fin, hL₁_sub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[ℓ] (PadicAlgCl ℓ) U).mp
    hU_nhds
  let L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := L₀ ⊔ L₁
  let H := L.fixingSubgroup.comap j
  have hH_le₀ : H ≤ L₀.fixingSubgroup.comap j :=
    Subgroup.comap_mono (IntermediateField.fixingSubgroup_antitone le_sup_left)
  have hH_le₁ : H ≤ L₁.fixingSubgroup.comap j :=
    Subgroup.comap_mono (IntermediateField.fixingSubgroup_antitone le_sup_right)
  have hL_line : IsMaxAdmissible (j.comp H.subtype)
      (((Representation.ofLinearCharacter ν).restrictScalars ℤ_[ℓ]).comp H.subtype) :=
    (Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top (PeriodBase ℓ) _).mpr <|
      ((Perfectoid.maxAdmissible_iff_maxAdmissibleAlong_top (PeriodBase ℓ) _).mp
        hL₀_adm).comp_of_tendsto (Subgroup.inclusion hH_le₀) le_top
  have hspan : Submodule.span ℤ_[ℓ] (⋃ v : V, Set.range (smulMap (ℓ := ℓ) v)) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨v, 1, one_smul _ v⟩)
  refine ⟨L, IntermediateField.finiteDimensional_sup L₀ L₁,
    IsMaxAdmissible.of_span_range_eq_top (ι := V) (U := fun _ ↦ PadicAlgCl ℓ)
      (smulMap (ℓ := ℓ)) (fun _ ↦ hL_line) (fun v g a ↦ ?_) hspan⟩
  have hact : ρ g (a • v) = (ν g : PadicAlgCl ℓ) • (a • v) :=
    hU_sub (hL₁_sub (hH_le₁ g.property)) (a • v)
  simp only [smulMap_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Representation.restrictScalars_apply, Representation.ofLinearCharacter_apply, hact, mul_smul]

/-- **Scalar actions of characters trivial on inertia are potentially `B_max`-admissible.** -/
theorem isPotentiallyMaxAdmissible_of_scalar (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : V, ρ g x = (ν g : PadicAlgCl ℓ) • x) :
    IsPotentiallyMaxAdmissible j ρ := by
  obtain ⟨L, hL_fin, hL_adm⟩ :=
    exists_finiteDimensional_isMaxAdmissible_of_scalar hj hν hν_inertia hρ
  have : FiniteDimensional ℚ_[ℓ] L := hL_fin
  have hrange : Set.range (L.fixingSubgroup.comap j).subtype ∈ (𝓝 1).comap j := by
    rw [Subgroup.coe_subtype, Subtype.range_coe]
    exact Filter.preimage_mem_comap
      ((IntermediateField.fixingSubgroup_isOpen L).mem_nhds L.fixingSubgroup.one_mem)
  exact (isPotentiallyMaxAdmissible_comp_iff hrange).mp hL_adm.potentiallyMaxAdmissible

/-- Transport `B_max`-admissibility of a `ℚ_[ℓ]`-linear representation (viewed over `ℤ_[ℓ]`) to
surjectivity of the `ℚ_[ℓ]`-linear `B_max` period comparison map with `ℤ_[ℓ]`-invariant scalars. -/
private theorem periodComparison_bMax_surjective_of_isMaxAdmissible
    {H W : Type*} [Monoid H] [AddCommGroup W] [Module ℤ_[ℓ] W] [Module ℚ_[ℓ] W]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] W] {jH : H →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρH : Representation ℚ_[ℓ] H W}
    (hadm : IsMaxAdmissible jH (ρH.restrictScalars ℤ_[ℓ])) :
    letI := MulSemiringAction.compHom (BMax ℓ) jH
    haveI : SMulCommClass H ℚ_[ℓ] (BMax ℓ) := SMul.comp.smulCommClass jH
    haveI : SMulCommClass H ℤ_[ℓ] (BMax ℓ) := SMul.comp.smulCommClass jH
    Function.Surjective (ρH.periodComparison (BMax ℓ) ℤ_[ℓ]) := by
  let := MulSemiringAction.compHom (BMax ℓ) jH
  have : SMulCommClass H ℚ_[ℓ] (BMax ℓ) := SMul.comp.smulCommClass jH
  have : SMulCommClass H ℤ_[ℓ] (BMax ℓ) := SMul.comp.smulCommClass jH
  have h1 : Function.Surjective ((ρH.restrictScalars ℤ_[ℓ]).periodComparison (BMax ℓ) ℤ_[ℓ]) :=
    (Perfectoid.maxAdmissible_iff_periodComparison_surjective (PeriodBase ℓ) jH).mp hadm
  have h2 : Function.Surjective
      (((ρH.restrictScalars ℤ_[ℓ]).baseChange ℚ_[ℓ]).periodComparison (BMax ℓ) ℤ_[ℓ]) :=
    (Representation.periodComparison_baseChange_surjective_iff_of_isScalarTower
      ℚ_[ℓ] (BMax ℓ) ℤ_[ℓ] (ρH.restrictScalars ℤ_[ℓ])).mpr h1
  have hint := ((LinearMap.isIntertwiningMap_liftBaseChange_iff
    (ρH.restrictScalars ℤ_[ℓ]) ρH (LinearMap.id : W →ₗ[ℤ_[ℓ]] W)).mpr fun _ _ ↦ by
      simp only [LinearMap.id_apply, Representation.restrictScalars_apply]).isIntertwining
  exact Representation.periodComparison_surjective_of_surjective (BMax ℓ) ℤ_[ℓ]
    ((LinearMap.id : W →ₗ[ℤ_[ℓ]] W).liftBaseChange ℚ_[ℓ]) hint
    (fun w ↦ ⟨1 ⊗ₜ w, by simp⟩) h2

/-- **Surjectivity of the `B_cris` comparison map over one finite extension.** If a
`ℚ_[ℓ]`-linear representation `ρQ` on a `PadicAlgCl ℓ`-module `W` acts near `1` as multiplication
by a continuous character `ν` trivial on inertia near `1`, then there is a single finite extension
`L / ℚ_[ℓ]` in `PadicAlgCl ℓ` over which the period comparison map of `B_cris` is surjective. -/
theorem exists_finiteDimensional_periodComparison_bCris_surjective_of_scalar
    {W : Type*} [AddCommGroup W] [Module ℚ_[ℓ] W] [Module (PadicAlgCl ℓ) W]
    [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) W] {ρQ : Representation ℚ_[ℓ] Γ W}
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : W, ρQ g x = (ν g : PadicAlgCl ℓ) • x) :
    ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
      let H := L.fixingSubgroup.comap j
      let jH := j.comp H.subtype
      let ρH : Representation ℚ_[ℓ] H W := ρQ.comp H.subtype
      letI := MulSemiringAction.compHom (Perfectoid.BCris ℓ (PeriodBase ℓ)) jH
      haveI : SMulCommClass H ℚ_[ℓ] (Perfectoid.BCris ℓ (PeriodBase ℓ)) :=
        SMul.comp.smulCommClass jH
      Function.Surjective
        (ρH.periodComparison (Perfectoid.BCris ℓ (PeriodBase ℓ)) ℚ_[ℓ]) := by
  let : Module ℤ_[ℓ] W := Module.compHom W (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] W :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) W :=
    IsScalarTower.of_algebraMap_smul fun r w ↦ by
      rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), algebraMap_smul]; rfl
  have hρ' : ∀ᶠ g : Γ in 𝓝 1, ∀ x : W, (ρQ.restrictScalars ℤ_[ℓ]) g x = (ν g : PadicAlgCl ℓ) • x :=
    hρ.mono fun g hg x ↦ by simpa only [Representation.restrictScalars_apply] using hg x
  obtain ⟨L, hL_fin, hL_adm⟩ := exists_finiteDimensional_isMaxAdmissible_of_scalar
    (ρ := ρQ.restrictScalars ℤ_[ℓ]) hj hν hν_inertia hρ'
  refine ⟨L, hL_fin, ?_⟩
  let H := L.fixingSubgroup.comap j
  let jH := j.comp H.subtype
  let := MulSemiringAction.compHom (Perfectoid.BCris ℓ (PeriodBase ℓ)) jH
  have : SMulCommClass H ℚ_[ℓ] (Perfectoid.BCris ℓ (PeriodBase ℓ)) := SMul.comp.smulCommClass jH
  have : SMulCommClass ℚ_[ℓ] ℚ_[ℓ] (Perfectoid.BCris ℓ (PeriodBase ℓ)) :=
    ⟨fun a b x ↦ by simp only [Algebra.smul_def]; ring⟩
  let := MulSemiringAction.compHom (BMax ℓ) jH
  have : SMulCommClass H ℚ_[ℓ] (BMax ℓ) := SMul.comp.smulCommClass jH
  have : SMulCommClass H ℤ_[ℓ] (BMax ℓ) := SMul.comp.smulCommClass jH
  let ρH : Representation ℚ_[ℓ] H W := ρQ.comp H.subtype
  have hcomp : (ρQ.restrictScalars ℤ_[ℓ]).comp H.subtype = ρH.restrictScalars ℤ_[ℓ] :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ by
      rw [MonoidHom.comp_apply, Representation.restrictScalars_apply,
        Representation.restrictScalars_apply]
      rfl
  rw [hcomp] at hL_adm
  exact (Perfectoid.periodComparison_bCris_surjective_iff (R := PeriodBase ℓ) ℓ jH ρH
    ℚ_[ℓ] ℤ_[ℓ]).mpr (periodComparison_bMax_surjective_of_isMaxAdmissible hL_adm)

/-- For a Weil pair `(j s, m)`, if `ρ` acts on a `PadicAlgCl ℓ`-module `V` as multiplication by
`ν g` near `1` and by `ν s` at `s`, then scalar multiplication by `ν s` is unconditionally a
linear Frobenius of `(s, m)` on `B_max ⊗ V`. -/
theorem isLinearFrob_baseChangeToModuleEnd_of_scalar (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : V, ρ g x = (ν g : PadicAlgCl ℓ) • x)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m)
    (hρs : ∀ x : V, ρ s x = (ν s : PadicAlgCl ℓ) • x) :
    IsLinearFrob j ρ s m
      (baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V (ν s : PadicAlgCl ℓ)) := by
  obtain ⟨z, hz, hweil, hnear⟩ := exists_bMax_period_of_character hj hν hν_inertia
  obtain ⟨u, rfl⟩ := hz
  rw [isLinearFrob_iff]
  intro d hd
  rw [mem_potentialPeriods_iff, ← map_one j, ← hj.nhds_eq_comap] at hd
  let act := baseChangeLsmul ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V
  let w : BMax ℓ ⊗[ℤ_[ℓ]] V := act u.inv d
  have hdw : act u.val w = d := by
    rw [← mul_apply_eq_comp, ← map_mul, Units.val_inv, map_one, one_apply_eq_self]
  have hw_near : ∀ᶠ g : Γ in 𝓝 1, (frobGal ℓ 0 (j g)).toLinearMap.rTensor V w = w := by
    filter_upwards [hd, hρ, hnear] with g hdg hρg hzg
    refine rTensor_frobGal_baseChangeLsmul_inv_eq (a := ν g) ?_ ?_
    · rw [← map_frobGal_of_scalar 0 (j g) hρg, hdg]
    · simpa only [map_inv] using hzg
  have hw_nhds : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1,
      (frobGal ℓ 0 σ).toLinearMap.rTensor V w = w := by
    rw [← map_one j, ← hj.map_nhds_eq, Filter.eventually_map]
    exact hw_near
  let : Module ℚ_[ℓ] V := Module.compHom V (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V :=
    IsScalarTower.of_algebraMap_smul fun r v ↦ by
      change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ] r) • v = r • v
      rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), algebraMap_smul]
  have hw_weil : (frobGal ℓ m (j s)).toLinearMap.rTensor V w = w :=
    rTensor_frobGal_eq_of_eventually_eq hs hw_nhds
  rw [map_frobGal_of_scalar m (j s) hρs, ← hdw, rTensor_frobGal_baseChangeLsmul, hweil _ m hs,
    hw_weil, hdw, baseChangeLsmul_one_tmul]

/-- For a Weil pair `(j s, m)`, if `ρ` acts on a `PadicAlgCl ℓ`-module `V` as multiplication by
`ν g` near `1` and by `ν s` at `s`, then `linearFrob j ρ s m` equals scalar multiplication by
`ν s`. -/
theorem linearFrob_eq_baseChangeToModuleEnd_of_scalar (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : V, ρ g x = (ν g : PadicAlgCl ℓ) • x)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m)
    (hρs : ∀ x : V, ρ s x = (ν s : PadicAlgCl ℓ) • x) :
    linearFrob j ρ s m =
      baseChangeToModuleEnd ℤ_[ℓ] (BMax ℓ) (PadicAlgCl ℓ) V (ν s : PadicAlgCl ℓ) :=
  have hβ := isLinearFrob_baseChangeToModuleEnd_of_scalar hj hν hν_inertia hρ hs hρs
  hβ.linearFrob.eq (isPotentiallyMaxAdmissible_of_scalar hj hν hν_inertia hρ) hβ

/-- For a Weil pair `(j s, m)`, if `ρ` acts on a `PadicAlgCl ℓ`-module `V` as multiplication by
`ν g` near `1` and by `ν s` at `s`, then every polynomial `P : (PadicAlgCl ℓ)[X]` vanishing at
`ν s` kills `(s, m)` on `B_max ⊗ V`. -/
theorem isKilledBy_of_eval_eq_zero_of_scalar (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : V, ρ g x = (ν g : PadicAlgCl ℓ) • x)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m)
    (hρs : ∀ x : V, ρ s x = (ν s : PadicAlgCl ℓ) • x)
    {P : (PadicAlgCl ℓ)[X]} (hP : P.eval (ν s : PadicAlgCl ℓ) = 0) :
    IsKilledBy j ρ s m P :=
  (isLinearFrob_baseChangeToModuleEnd_of_scalar hj hν hν_inertia hρ hs hρs).isKilledBy
    (isPotentiallyMaxAdmissible_of_scalar hj hν hν_inertia hρ)
    (by rw [Polynomial.eval₂_at_apply, hP, map_zero])

/-- For a Weil pair `(j s, m)`, if `ρ` acts on a `PadicAlgCl ℓ`-module `V` as multiplication by
`ν g` near `1` and by `ν s` at `s`, then `X - C (ν s)` kills `(s, m)` on `B_max ⊗ V`. -/
theorem isKilledBy_X_sub_C_of_scalar (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring ℓ).IsFrob
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ᶠ g : Γ in 𝓝 1, ∀ x : V, ρ g x = (ν g : PadicAlgCl ℓ) • x)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m)
    (hρs : ∀ x : V, ρ s x = (ν s : PadicAlgCl ℓ) • x) :
    IsKilledBy j ρ s m (X - C (ν s : PadicAlgCl ℓ)) :=
  isKilledBy_of_eval_eq_zero_of_scalar hj hν hν_inertia hρ hs hρs
    (by simp only [eval_sub, eval_X, eval_C, sub_self])

end TauCeti.GaloisRep
