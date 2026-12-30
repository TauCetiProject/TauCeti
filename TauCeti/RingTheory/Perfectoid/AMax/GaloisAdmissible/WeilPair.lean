/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius

import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.FixedRatio
import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue
import TauCeti.RingTheory.WittVector.Frobenius.Fixed

/-!
# Weil pairs and the trivial representation on `B_max`-periods

Let `ℓ` be a prime, `B_max = TauCeti.GaloisRep.BMax ℓ` Colmez's period ring, and `(s, m)` a Weil
pair (`TauCeti.GaloisRep.IsWeilPair ℓ s m`), meaning that `s⁻¹` acts on the residue field of
`𝒪[ℚ_ℓᵃˡᵍ]` as `x ↦ x ^ (ℓ ^ m)`. If `a ∈ B_max` is fixed by `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` near `1`, then
`a` is up to a power of `ℓ` a Witt vector over a finite field `𝔽_{ℓ^f}`
(`TauCeti.PadicComplexInt.exists_natCast_pow_mul_eq_mul_of_eventually_mul_mapMonoidHom_eq`), and
`φ ^ m ∘ s` fixes every such Witt vector because it acts trivially on the residue field
(`WittVector.map_frobeniusFixedSubring_eq_of_residue_comp_eq`). Consequently `frobGal ℓ m s a = a`
(`TauCeti.GaloisRep.frobGal_eq_self_of_eventually_eq`).

Applied coordinatewise along a `ℚ_ℓ`-basis of a `ℚ_ℓ`-vector space `V`, this shows that for any
homomorphism `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` whose image contains a neighborhood of `1` and any Weil
pair `(j s, m)`, the identity endomorphism of `B_max ⊗ V` is a linear Frobenius of `(s, m)` on the
trivial representation (`TauCeti.GaloisRep.isLinearFrob_trivial`). Therefore every polynomial over
a scalar ring `R` vanishing at `1` kills `(s, m)` on the trivial representation
(`TauCeti.GaloisRep.isKilledBy_trivial`).

## Main results

* `TauCeti.GaloisRep.frobGal_eq_self_of_eventually_eq`: a Weil pair `(s, m)` fixes every element of
  `B_max` fixed by `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` near `1`.
* `TauCeti.GaloisRep.isLinearFrob_trivial`: the identity is a linear Frobenius of `(s, m)` on the
  trivial representation whenever `(j s, m)` is a Weil pair and `Set.range j ∈ 𝓝 1`.
* `TauCeti.GaloisRep.isKilledBy_trivial`: every polynomial vanishing at `1` kills `(s, m)` on the
  trivial representation whenever `(j s, m)` is a Weil pair and `Set.range j ∈ 𝓝 1`.

## Provenance

`TauCeti.GaloisRep.frobGal_eq_self_of_eventually_eq` is adapted from
`New.Period.IsWeilPair.smul_eq_of_fixed_nearOne` in `src/Lib/PadicHodge/Crystalline/Regularity.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Filter TensorProduct
open scoped TauCeti.Perfectoid.ACris TensorProduct Topology

namespace TauCeti.GaloisRep

open Perfectoid

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem iterate_frobenius_wittVector_eq_map (k : ℕ)
    (z : WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) :
    (WittVector.frobenius (p := ℓ))^[k] z =
      WittVector.map (frobenius (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ ^ k) z := by
  induction k with
  | zero => ext i; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      ← RingHom.comp_apply, ← WittVector.map_comp, ← RingHom.mul_def, ← pow_succ']

/-- Let `(s, m)` be a Weil pair (`TauCeti.GaloisRep.IsWeilPair ℓ s m`). If `a ∈ B_max` is fixed by
`bMaxGaloisAction ℓ σ` for all `σ` near `1` in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)`, then `frobGal ℓ m s a = a`. -/
theorem frobGal_eq_self_of_eventually_eq {s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ} {m : ℕ}
    (hs : IsWeilPair ℓ s m) {a : BMax ℓ}
    (ha : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1, bMaxGaloisAction ℓ σ a = a) :
    frobGal ℓ m s a = a := by
  have hε := isPrimitiveRootSystem_periodRootSystem ℓ
  have : Nontrivial (BMax ℓ) :=
    BMaxAwayPeriod.nontrivial ℓ (periodRootSystem ℓ)
      (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε) hε.untilt_frobeniusEquiv_symm_ne_one
  have hfixed : ∀ᶠ σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ in 𝓝 1,
      (1 : BMax ℓ) * BMaxAwayPeriod.mapMonoidHom
        (smul_xi_mem_span_pair (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε))
        (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period hε) σ a =
      BMaxAwayPeriod.mapMonoidHom
        (smul_xi_mem_span_pair (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε))
        (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period hε) σ 1 * a := by
    filter_upwards [ha] with σ hσ
    rw [map_one, one_mul, one_mul, ← bMaxGaloisAction_apply, hσ]
  obtain ⟨r, f, hf, w, hw⟩ :=
    PadicComplexInt.exists_natCast_pow_mul_eq_mul_of_eventually_mul_mapMonoidHom_eq
      hε one_ne_zero hfixed
  rw [mul_one] at hw
  have hs' : (NormedField.valuation (K := PadicAlgCl ℓ)).valuationSubring.IsFrob
      (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (ℓ ^ m) s⁻¹ :=
    PadicAlgCl.integerValuationSubring_eq_normedField_valuationSubring (p := ℓ) ▸
      isWeilPair_iff.1 hs
  have hres : (PreTilt.residue 𝓞_ℂ_[ℓ] ℓ).comp
      ((frobenius (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ ^ m).comp
        (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom)) =
      PreTilt.residue 𝓞_ℂ_[ℓ] ℓ := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_pow]
    exact PreTilt.residue_iterate_frobenius_map (fun b ↦ by
      simpa only [RingEquiv.symm_apply_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
        PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal hs'
          (PadicComplexInt.galoisEquiv s b)) x
  have hw_fix : (WittVector.frobenius (p := ℓ))^[m]
      (WittVector.map (PreTilt.map ℓ (PadicComplexInt.galoisEquiv s).toRingHom)
        (WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w)) =
      WittVector.map (frobeniusFixedSubring (PreTilt 𝓞_ℂ_[ℓ] ℓ) ℓ f).subtype w := by
    rw [iterate_frobenius_wittVector_eq_map, ← RingHom.comp_apply, ← WittVector.map_comp]
    exact WittVector.map_frobeniusFixedSubring_eq_of_residue_comp_eq ℓ
      (PreTilt.residue 𝓞_ℂ_[ℓ] ℓ) _ hres hf w
  have hmul : frobGal ℓ m s ((ℓ : BMax ℓ) ^ r * a) = (ℓ : BMax ℓ) ^ r * a := by
    rw [hw, frobGal_algebraMap, hw_fix]
  rw [map_mul, map_pow, map_natCast] at hmul
  have hℓ : IsUnit ((ℓ : BMax ℓ) ^ r) := by
    simpa only [map_natCast] using ((BMaxPlus.isUnit_natCast ℓ (periodRootSystem ℓ)).map
      (algebraMap (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ))).pow r
  exact hℓ.mul_left_cancel hmul

private theorem tmul_smul_padic {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] (r : BMax ℓ) (q : ℚ_[ℓ]) (v : V) :
    r ⊗ₜ[ℤ_[ℓ]] (q • v) = (algebraMap ℚ_[ℓ] (BMax ℓ) q * r) ⊗ₜ[ℤ_[ℓ]] v := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[ℓ]) q
  have hs0 : (algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ])) ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors ℚ_[ℓ] le_rfl s.property
  have hsu : IsUnit (algebraMap ℤ_[ℓ] (BMax ℓ) (s : ℤ_[ℓ])) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ)]
    exact (Ne.isUnit hs0).map (algebraMap ℚ_[ℓ] (BMax ℓ))
  have hq : algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ]) * q = algebraMap ℤ_[ℓ] ℚ_[ℓ] a := by
    simpa [mul_comm] using hs
  have hmul : (algebraMap ℤ_[ℓ] (BMax ℓ) (s : ℤ_[ℓ]) * r) ⊗ₜ[ℤ_[ℓ]] (q • v) =
      (algebraMap ℤ_[ℓ] (BMax ℓ) (s : ℤ_[ℓ]) * (algebraMap ℚ_[ℓ] (BMax ℓ) q * r)) ⊗ₜ[ℤ_[ℓ]] v := by
    calc (algebraMap ℤ_[ℓ] (BMax ℓ) (s : ℤ_[ℓ]) * r) ⊗ₜ[ℤ_[ℓ]] (q • v)
        = ((s : ℤ_[ℓ]) • r) ⊗ₜ[ℤ_[ℓ]] (q • v) := by
          rw [← smul_eq_mul, algebraMap_smul (BMax ℓ) (s : ℤ_[ℓ]) r]
      _ = r ⊗ₜ[ℤ_[ℓ]] ((s : ℤ_[ℓ]) • (q • v)) := TensorProduct.smul_tmul (s : ℤ_[ℓ]) r _
      _ = r ⊗ₜ[ℤ_[ℓ]] ((algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ]) * q) • v) := by
          rw [← algebraMap_smul ℚ_[ℓ] (s : ℤ_[ℓ]) (q • v), smul_smul]
      _ = r ⊗ₜ[ℤ_[ℓ]] (a • v) := by rw [hq, algebraMap_smul]
      _ = (a • r) ⊗ₜ[ℤ_[ℓ]] v := (TensorProduct.smul_tmul a r v).symm
      _ = (algebraMap ℤ_[ℓ] (BMax ℓ) (s : ℤ_[ℓ]) *
            (algebraMap ℚ_[ℓ] (BMax ℓ) q * r)) ⊗ₜ[ℤ_[ℓ]] v := by
          congr 1
          rw [← algebraMap_smul (BMax ℓ) a r, smul_eq_mul,
            IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) a, ← hq, map_mul,
            ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) (s : ℤ_[ℓ]), mul_assoc]
  have hinv := congrArg (LinearMap.rTensor V (LinearMap.mulLeft ℤ_[ℓ] hsu.unit⁻¹.val)) hmul
  simpa only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, ← mul_assoc, IsUnit.val_inv_mul,
    one_mul] using hinv

private theorem algHom_bMax_map_padic (φ : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ) (q : ℚ_[ℓ]) :
    φ (algebraMap ℚ_[ℓ] (BMax ℓ) q) = algebraMap ℚ_[ℓ] (BMax ℓ) q := by
  obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[ℓ]) q
  have ht0 : (algebraMap ℤ_[ℓ] ℚ_[ℓ] (t : ℤ_[ℓ])) ≠ 0 :=
    IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors ℚ_[ℓ] le_rfl t.property
  have htu : IsUnit (algebraMap ℤ_[ℓ] (BMax ℓ) (t : ℤ_[ℓ])) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ)]
    exact (Ne.isUnit ht0).map (algebraMap ℚ_[ℓ] (BMax ℓ))
  apply htu.mul_right_cancel
  calc φ (algebraMap ℚ_[ℓ] (BMax ℓ) q) * algebraMap ℤ_[ℓ] (BMax ℓ) (t : ℤ_[ℓ])
      = φ (algebraMap ℚ_[ℓ] (BMax ℓ) q * algebraMap ℤ_[ℓ] (BMax ℓ) (t : ℤ_[ℓ])) := by
          rw [map_mul, φ.commutes]
    _ = φ (algebraMap ℤ_[ℓ] (BMax ℓ) a) := by
          rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) (t : ℤ_[ℓ]), ← map_mul, ht,
            ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) a]
    _ = algebraMap ℤ_[ℓ] (BMax ℓ) a := φ.commutes a
    _ = algebraMap ℚ_[ℓ] (BMax ℓ) q * algebraMap ℤ_[ℓ] (BMax ℓ) (t : ℤ_[ℓ]) := by
          rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) a, ← ht, map_mul,
            ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) (t : ℤ_[ℓ])]

private def bMaxTensorCoord {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    {I : Type*} (b : Module.Basis I ℚ_[ℓ] V) :
    BMax ℓ ⊗[ℤ_[ℓ]] V →ₗ[ℤ_[ℓ]] (I →₀ BMax ℓ) :=
  TensorProduct.lift <| LinearMap.mk₂ ℤ_[ℓ]
    (fun (r : BMax ℓ) (v : V) ↦
      (r • (b.repr v).mapRange (algebraMap ℚ_[ℓ] (BMax ℓ)) (map_zero _) : I →₀ BMax ℓ))
    (fun r₁ r₂ v ↦ by ext i; simp [add_mul])
    (fun c r v ↦ by ext i; simp [Algebra.smul_def])
    (fun r v₁ v₂ ↦ by ext i; simp [mul_add])
    (fun c r v ↦ by
      ext i
      rw [← algebraMap_smul ℚ_[ℓ] c v, map_smul]
      simp only [smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
        Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ)]
      ring)

private theorem bMaxTensorCoord_left_inv {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    {I : Type*} (b : Module.Basis I ℚ_[ℓ] V) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    Finsupp.lsum ℤ_[ℓ] (fun i ↦ (TensorProduct.mk ℤ_[ℓ] (BMax ℓ) V).flip (b i))
      (bMaxTensorCoord b x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    conv_rhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [TensorProduct.tmul_sum]
    dsimp only [bMaxTensorCoord]
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, Finsupp.lsum_apply, Finsupp.sum]
    rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := _)) (fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi])]
    refine (Finset.sum_subset Finsupp.support_mapRange fun i _ hi ↦ ?_).trans ?_
    · simp [Finsupp.notMem_support_iff.mp hi]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.flip_apply, TensorProduct.mk_apply, smul_apply, Finsupp.mapRange_apply,
        smul_eq_mul, mul_comm, tmul_smul_padic]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem bMaxTensorCoord_map {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    {I : Type*} (b : Module.Basis I ℚ_[ℓ] V) (φ : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ)
    (x : BMax ℓ ⊗[ℤ_[ℓ]] V) (i : I) :
    bMaxTensorCoord b (TensorProduct.map φ.toLinearMap LinearMap.id x) i =
      φ (bMaxTensorCoord b x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply]
    dsimp only [bMaxTensorCoord]
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      LinearMap.mk₂_apply, smul_apply, smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul, smul_eq_mul, map_mul, algHom_bMax_map_padic]
  | add x y hx hy => rw [map_add, map_add, map_add, add_apply, add_apply, map_add, hx, hy]

/-- On the trivial representation of `Γ` on a `ℚ_ℓ`-vector space `V`, if `Set.range j ∈ 𝓝 1` and
`(j s, m)` is a Weil pair, then the identity endomorphism of `B_max ⊗ V` is a linear Frobenius
of `(s, m)`. -/
theorem isLinearFrob_trivial {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m) :
    IsLinearFrob j (Representation.trivial ℤ_[ℓ] Γ V) s m 1 := by
  let b := Module.Basis.ofVectorSpace ℚ_[ℓ] V
  have htriv (g : Γ) : Representation.trivial ℤ_[ℓ] Γ V g = LinearMap.id := rfl
  rw [isLinearFrob_iff]
  intro d hd
  rw [mem_potentialPeriods_iff] at hd
  rw [one_apply_eq_self, htriv s]
  have hcoord : bMaxTensorCoord b
      (TensorProduct.map (frobGal ℓ m (j s)).toLinearMap LinearMap.id d) =
      bMaxTensorCoord b d := by
    ext i
    rw [bMaxTensorCoord_map b (frobGal ℓ m (j s)) d i]
    refine frobGal_eq_self_of_eventually_eq hs ?_
    have hnear : ∀ᶠ g : Γ in (𝓝 1).comap j,
        bMaxGaloisAction ℓ (j g) (bMaxTensorCoord b d i) = bMaxTensorCoord b d i := by
      filter_upwards [hd] with g hg
      have hi := DFunLike.congr_fun (congrArg (bMaxTensorCoord b) hg) i
      rw [htriv g, bMaxTensorCoord_map b (frobGal ℓ 0 (j g)) d i] at hi
      simpa [frobGal_apply] using hi
    rw [Filter.eventually_comap] at hnear
    filter_upwards [hnear, hj] with σ hσ hmem
    obtain ⟨g, rfl⟩ := hmem
    exact hσ g rfl
  have hinv := congrArg
    (Finsupp.lsum ℤ_[ℓ] fun i ↦ (TensorProduct.mk ℤ_[ℓ] (BMax ℓ) V).flip (b i)) hcoord
  simpa only [bMaxTensorCoord_left_inv] using hinv.symm

/-- On the trivial representation of `Γ` on a `ℚ_ℓ`-vector space `V` with compatible `R`-module
structure, if `Set.range j ∈ 𝓝 1` and `(j s, m)` is a Weil pair, then every polynomial `P ∈ R[X]`
with `P.eval 1 = 0` kills `(s, m)`. -/
theorem isKilledBy_trivial {Γ V R : Type*} [Monoid Γ] [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [Semiring R] [Module R V]
    [SMulCommClass R ℤ_[ℓ] V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m) {P : Polynomial R} (hP : P.eval 1 = 0) :
    IsKilledBy j (Representation.trivial ℤ_[ℓ] Γ V) s m P := by
  refine (isLinearFrob_trivial hj hs).isKilledBy
    (isMaxAdmissible_trivial j).potentiallyMaxAdmissible ?_
  rw [Polynomial.eval₂_at_one, hP, map_zero]

end TauCeti.GaloisRep
