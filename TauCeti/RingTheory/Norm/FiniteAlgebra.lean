/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Norm.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Norms of finite algebras over a field

In a finite-dimensional local algebra, the norm is the norm on the residue field raised to
the length of the local algebra. For a finite-dimensional algebra, multiply these local
contributions over its prime spectrum.

The local determinant proof adapts AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/AlgebraicGeometry/Norm/FibreValues.lean`, lines 43–112 (Apache 2.0).
-/

public section

open IsLocalRing

namespace TauCeti

private theorem det_lsmul_restrict_eq_norm {κ B M : Type*} [CommRing κ] [CommRing B]
    [IsLocalRing B] [Algebra κ B] [AddCommGroup M] [Module B M] [Module κ M]
    [IsScalarTower κ B M] (N : Submodule B M) (e : N ≃ₗ[B] ResidueField B) (b : B) :
    let W := N.restrictScalars κ
    let f := (LinearMap.lsmul B M b).restrictScalars κ
    let hf : W ≤ W.comap f := fun _ hx => N.smul_mem b hx
    LinearMap.det (f.restrict hf) = Algebra.norm κ (residue B b) := by
  let W := N.restrictScalars κ
  let f := (LinearMap.lsmul B M b).restrictScalars κ
  have hf : W ≤ W.comap f := fun _ hx => N.smul_mem b hx
  let eW : W ≃ₗ[κ] ResidueField B :=
    ((Submodule.restrictScalarsEquiv κ B M N).restrictScalars κ).trans (e.restrictScalars κ)
  change LinearMap.det (f.restrict hf) = _
  rw [← LinearMap.det_conj (f.restrict hf) eW, Algebra.norm_apply]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := eW.surjective y
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  change e (b • ⟨x.val, x.property⟩) = _
  rw [e.map_smul, Algebra.smul_def]
  rfl

private theorem det_lsmul_eq_norm_residue_pow {κ B : Type*} [Field κ] [CommRing B]
    [IsLocalRing B] [Algebra κ B] (b : B) (n : ℕ) :
    ∀ (M : Type*) [AddCommGroup M] [Module B M] [Module κ M] [IsScalarTower κ B M]
      [FiniteDimensional κ M], Module.finrank κ M = n →
    LinearMap.det ((LinearMap.lsmul B M b).restrictScalars κ) =
      Algebra.norm κ (residue B b) ^ (Module.length B M).toNat := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ _ _ hn
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [Module.length_eq_zero, LinearMap.det_eq_one_of_subsingleton]
    simp
  have : IsArtinian B M := isArtinian_of_tower κ inferInstance
  have : IsNoetherian B M := isNoetherian_of_tower κ inferInstance
  obtain ⟨N, hN, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule B M)).resolve_left
    top_ne_bot
  have hNs : IsSimpleModule B N := isSimpleModule_iff_isAtom.mpr hN
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hNs
  rw [eq_maximalIdeal hm] at e
  let W := N.restrictScalars κ
  let f := (LinearMap.lsmul B M b).restrictScalars κ
  have hf : W ≤ W.comap f := fun x hx => N.smul_mem b hx
  rw [LinearMap.det_eq_det_mul_det W f hf]
  -- the simple submodule `N ≅ κ(B)`
  let eW : W ≃ₗ[κ] ResidueField B :=
    ((Submodule.restrictScalarsEquiv κ B M N).restrictScalars κ).trans (e.restrictScalars κ)
  have : FiniteDimensional κ (ResidueField B) := eW.finiteDimensional
  have h1 : LinearMap.det (f.restrict hf) = Algebra.norm κ (residue B b) :=
    det_lsmul_restrict_eq_norm N e b
  -- the quotient `M ⧸ N`
  let eQ : (M ⧸ W) ≃ₗ[κ] M ⧸ N := Submodule.Quotient.restrictScalarsEquiv κ N
  have : FiniteDimensional κ (M ⧸ N) := Module.Finite.equiv eQ
  have : IsArtinian B (M ⧸ N) := isArtinian_of_tower κ inferInstance
  have : IsNoetherian B (M ⧸ N) := isNoetherian_of_tower κ inferInstance
  have hfin : Module.finrank κ (M ⧸ N) < n := by
    rw [← eQ.finrank_eq, ← hn, ← Submodule.finrank_quotient_add_finrank W]
    have : 0 < Module.finrank κ W := by
      rw [eW.finrank_eq]; exact Module.finrank_pos
    omega
  have h2 : LinearMap.det (W.mapQ W f hf) =
      Algebra.norm κ (residue B b) ^ (Module.length B (M ⧸ N)).toNat := by
    rw [← ih _ hfin (M ⧸ N) rfl, ← LinearMap.det_conj (W.mapQ W f hf) eQ]
    congr 1
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change eQ (W.mapQ W f hf (eQ.symm (Submodule.Quotient.mk x))) = _
    rw [Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply,
      Submodule.Quotient.restrictScalarsEquiv_mk]
    rfl
  have hlen : Module.length B M = 1 + Module.length B (M ⧸ N) := by
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N), Module.length_eq_one]
  have hne : Module.length B (M ⧸ N) ≠ ⊤ := Module.length_ne_top
  rw [h1, h2, hlen, ENat.toNat_add ENat.one_ne_top hne, ENat.toNat_one, pow_add, pow_one]

/-- The norm of a local algebra over a field is the residue-field norm raised to the
length of the algebra as a module over itself. In the infinite-dimensional case the
native norm is one, and the residue-field norm or the exponent is trivial. -/
theorem Algebra.norm_eq_norm_residue_pow_length {κ B : Type*} [Field κ] [CommRing B]
    [IsLocalRing B] [Algebra κ B] (b : B) :
    Algebra.norm κ b = Algebra.norm κ (residue B b) ^ (Module.length B B).toNat := by
  by_cases h : Module.Finite κ B
  · rw [← det_lsmul_eq_norm_residue_pow b _ B rfl, Algebra.norm_apply]
    rfl
  rw [Algebra.norm_eq_one_of_not_module_finite h]
  by_cases hL : Module.length B B = ⊤
  · simp [hL]
  by_cases hκ : Module.Finite κ (ResidueField B)
  · exfalso
    apply h
    have hκ' : Module.length (ResidueField κ) (ResidueField B) ≠ ⊤ := by
      rw [← Module.length_eq_of_surjective (M := ResidueField B) (residue_surjective (R := κ))]
      exact Module.length_ne_top
    have hfinite : Module.length κ B ≠ ⊤ := by
      rw [IsLocalRing.length_restrictScalars κ B B]
      exact WithTop.mul_ne_top hL hκ'
    have : IsNoetherian κ B := (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp hfinite)).left
    infer_instance
  · rw [Algebra.norm_eq_one_of_not_module_finite hκ, one_pow]

/-- Each prime contributes its residue-field norm with the multiplicity of the corresponding
local Artinian factor. This includes the empty product for a zero algebra. -/
theorem Algebra.norm_eq_finprod_norm_residue_pow_length {K B : Type*} [Field K]
    [CommRing B] [Algebra K B] [Module.Finite K B] (b : B) :
    Algebra.norm K b = ∏ᶠ P : PrimeSpectrum B,
      Algebra.norm K (algebraMap B P.asIdeal.ResidueField b) ^
        (Module.length (Localization.AtPrime P.asIdeal)
          (Localization.AtPrime P.asIdeal)).toNat := by
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  let : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars K
  let (P : PrimeSpectrum B) : Module.Finite K (Localization.AtPrime P.asIdeal) :=
    Module.Finite.of_surjective ((LinearMap.proj P).comp e.toLinearMap)
      ((Function.surjective_eval P).comp e.surjective)
  rw [← Algebra.norm_eq_of_algEquiv e, Algebra.norm_pi, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [show e b P = algebraMap B (Localization.AtPrime P.asIdeal) b from rfl,
    Algebra.norm_eq_norm_residue_pow_length]
  rfl

end TauCeti
