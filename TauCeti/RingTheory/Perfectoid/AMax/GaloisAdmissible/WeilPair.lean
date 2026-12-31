/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius

import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.FixedRatio
import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue
import TauCeti.RingTheory.WittVector.Frobenius.Basic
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

Applied coordinatewise along a `ℚ_ℓ`-basis of `ℚ_ℓ ⊗[ℤ_ℓ] V` for any `ℤ_ℓ`-module `V`, this shows
that for any homomorphism `j : Γ →* Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` whose image contains a neighborhood of `1` and
any Weil pair `(j s, m)`, the identity endomorphism of `B_max ⊗ V` is a linear Frobenius of `(s, m)`
on the trivial representation (`TauCeti.GaloisRep.isLinearFrob_trivial`). Therefore every polynomial
over a scalar ring `R` vanishing at `1` kills `(s, m)` on the trivial representation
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
    rw [← RingHom.coe_pow, WittVector.frobenius_pow_eq_map_iterateFrobenius,
      iterateFrobenius_eq_pow, ← RingHom.comp_apply, ← WittVector.map_comp]
    exact WittVector.map_frobeniusFixedSubring_eq_of_residue_comp_eq ℓ
      (PreTilt.residue 𝓞_ℂ_[ℓ] ℓ) _ hres hf w
  have hmul : frobGal ℓ m s ((ℓ : BMax ℓ) ^ r * a) = (ℓ : BMax ℓ) ^ r * a := by
    rw [hw, frobGal_algebraMap, hw_fix]
  rw [map_mul, map_pow, map_natCast] at hmul
  have hℓ : IsUnit ((ℓ : BMax ℓ) ^ r) := by
    simpa only [map_natCast] using ((BMaxPlus.isUnit_natCast ℓ (periodRootSystem ℓ)).map
      (algebraMap (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ))).pow r
  exact hℓ.mul_left_cancel hmul

/-- On the trivial representation of `Γ` on a `ℤ_ℓ`-module `V`, if `Set.range j ∈ 𝓝 1` and
`(j s, m)` is a Weil pair, then the identity endomorphism of `B_max ⊗ V` is a linear Frobenius
of `(s, m)`. -/
theorem isLinearFrob_trivial {Γ V : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m) :
    IsLinearFrob j (Representation.trivial ℤ_[ℓ] Γ V) s m 1 := by
  let b := Module.Basis.ofVectorSpace ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] V)
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[ℓ] ℚ_[ℓ] (BMax ℓ) (BMax ℓ) V).symm
  have hmap (φ : BMax ℓ →ₐ[ℤ_[ℓ]] BMax ℓ) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) (i) :
      (b.baseChange (BMax ℓ)).repr (e (TensorProduct.map φ.toLinearMap LinearMap.id x)) i =
        φ ((b.baseChange (BMax ℓ)).repr (e x) i) := by
    let φ' := φ.extendScalarsOfIsLocalization ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
    have he : e (TensorProduct.map φ.toLinearMap LinearMap.id x) =
        TensorProduct.map φ'.toLinearMap LinearMap.id (e x) := by
      induction x using TensorProduct.inductionOn with
      | tmul r v =>
        simp only [e, φ', TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          AlgHom.toLinearMap_apply, AlgHom.extendScalarsOfIsLocalization_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [he, ← b.map_baseChange_repr φ'.toLinearMap]
    simp only [φ', AlgHom.toLinearMap_apply, AlgHom.extendScalarsOfIsLocalization_apply]
  have htriv (g : Γ) : Representation.trivial ℤ_[ℓ] Γ V g = LinearMap.id :=
    Representation.isTrivial_def _ g
  rw [isLinearFrob_iff]
  intro d hd
  rw [mem_potentialPeriods_iff] at hd
  rw [one_apply_eq_self, htriv s]
  have hcoord : (b.baseChange (BMax ℓ)).repr
      (e (TensorProduct.map (frobGal ℓ m (j s)).toLinearMap LinearMap.id d)) =
      (b.baseChange (BMax ℓ)).repr (e d) := by
    ext i
    rw [hmap (frobGal ℓ m (j s)) d i]
    refine frobGal_eq_self_of_eventually_eq hs ?_
    have hnear : ∀ᶠ g : Γ in (𝓝 1).comap j,
        bMaxGaloisAction ℓ (j g) ((b.baseChange (BMax ℓ)).repr (e d) i) =
          (b.baseChange (BMax ℓ)).repr (e d) i := by
      filter_upwards [hd] with g hg
      have hi := DFunLike.congr_fun
        (congrArg (fun x ↦ (b.baseChange (BMax ℓ)).repr (e x)) hg) i
      rw [htriv g, hmap (frobGal ℓ 0 (j g)) d i] at hi
      simpa [frobGal_apply] using hi
    rw [Filter.eventually_comap] at hnear
    filter_upwards [hnear, hj] with σ hσ hmem
    obtain ⟨g, rfl⟩ := hmem
    exact hσ g rfl
  exact (e.injective ((b.baseChange (BMax ℓ)).repr.injective hcoord)).symm

/-- On the trivial representation of `Γ` on a `ℤ_ℓ`-module `V` with compatible `R`-module structure,
if `Set.range j ∈ 𝓝 1` and `(j s, m)` is a Weil pair, then every polynomial `P ∈ R[X]` with
`P.eval 1 = 0` kills `(s, m)`. -/
theorem isKilledBy_trivial {Γ V R : Type*} [Monoid Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]
    [Semiring R] [Module R V] [SMulCommClass R ℤ_[ℓ] V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {s : Γ} {m : ℕ} (hs : IsWeilPair ℓ (j s) m) {P : Polynomial R} (hP : P.eval 1 = 0) :
    IsKilledBy j (Representation.trivial ℤ_[ℓ] Γ V) s m P := by
  refine (isLinearFrob_trivial hj hs).isKilledBy
    (isMaxAdmissible_trivial j).potentiallyMaxAdmissible ?_
  rw [Polynomial.eval₂_at_one, hP, map_zero]

end TauCeti.GaloisRep
