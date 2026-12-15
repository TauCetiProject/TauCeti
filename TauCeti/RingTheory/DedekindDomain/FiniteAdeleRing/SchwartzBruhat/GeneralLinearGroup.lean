/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
import Mathlib.Data.Set.Pointwise.Support
import TauCeti.Topology.Instances.Matrix

/-!
# Schwartz–Bruhat functions and boxes under `GL_n(𝔸_f)`

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles, `S` a set of
finite places and `B_S ⊆ 𝔸_fⁿ` the box of the vectors integral at every place of `S`. For
`g ∈ GL_n(𝔸_f)` let `g_S` be the matrix equal to `g` at the places of `S` and to `1` elsewhere.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul`: `x ↦ Ψ(g x)` is
  Schwartz–Bruhat above `S` when `Ψ` is.
* `Matrix.GeneralLinearGroup.smul_mem_integralBox_iff_cutGL_smul_mem`: for `x` integral outside
  `S`, `g x ∈ B_S` exactly when `g_S x` is integral.

## Attribution

`IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul` is ported from
`New.IsSchwartzBruhat.comp_mulVec` in `src/Lib/Weil/MixedModel/SchwartzBruhat.lean`, and the
integrality criterion is a step of the proof of `New.Space.localInner_boxIndicator_mulVec` in
`src/Lib/Weil/MixedModel/NamedData.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Function
open scoped Pointwise

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (HeightOneSpectrum R)}
  {f : (ι → FiniteAdeleRing R K) → ℂ}

/-- The composite `x ↦ f(g x)` of a Schwartz–Bruhat function above `S` with an invertible matrix
`g` over the finite adeles is Schwartz–Bruhat above `S`. -/
theorem IsSchwartzBruhatAbove.comp_smul (hf : IsSchwartzBruhatAbove S f)
    (g : GL ι (FiniteAdeleRing R K)) :
    IsSchwartzBruhatAbove S fun x ↦ f (g • x) := by
  -- Every `h` commutes with the projection onto `S`, which is a scalar.
  have hproj (h : GL ι (FiniteAdeleRing R K)) (x : ι → FiniteAdeleRing R K) :
      projectPlaces S (h • x) = h • projectPlaces S x := by
    rw [projectPlaces_eq_smul, projectPlaces_eq_smul, smul_comm]
  refine ⟨hf.isLocallyConstant.comp_continuous (continuous_const_smul g),
    fun x ↦ by rw [← hproj, hf.project_eq], ?_⟩
  -- The support of `x ↦ f(g x)` is `g⁻¹ • support f`.
  have hsupp : (support fun x ↦ f (g • x)) = g⁻¹ • support f := by
    simpa only [inv_inv] using support_comp_inv_smul g⁻¹ f
  rw [hsupp, Set.image_smul_comm _ _ _ (hproj g⁻¹)]
  exact hf.isCompact_image_support.smul g⁻¹

/-- **Integrality of a transformed vector at `S`.** For a vector `x` integral at every place
outside `S` and `g ∈ GL_n(𝔸_f)`, `g x` is integral at every place of `S` exactly when `g_S x` is
integral, where `g_S` is `g` at the places of `S` and `1` elsewhere. -/
theorem _root_.Matrix.GeneralLinearGroup.smul_mem_integralBox_iff_cutGL_smul_mem
    (g : GL ι (FiniteAdeleRing R K)) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ integralBox (K := K) Sᶜ) :
    g • x ∈ integralBox S ↔ (isIdempotentElem_indicatorOne (K := K) S).cutGL g • x ∈
      piIntegralAdeles R K ι := by
  set he := isIdempotentElem_indicatorOne (K := K) S
  -- `g_S` agrees with `g` at the places of `S` and with `1` off `S`.
  have hS : projectPlaces S (he.cutGL g • x) = projectPlaces S (g • x) := by
    simp only [projectPlaces_eq_smul, Units.smul_def, Matrix.smul_eq_mulVec, ← mulVec_smul,
      he.val_cutGL_mulVec_smul]
  have hSc : projectPlaces Sᶜ (he.cutGL g • x) = projectPlaces Sᶜ x := by
    simp only [projectPlaces_eq_smul, ← one_sub_indicatorOne, Units.smul_def,
      Matrix.smul_eq_mulVec, ← mulVec_smul, he.val_cutGL_mulVec_one_sub_smul]
  have hmem {y : ι → FiniteAdeleRing R K} :
      y ∈ piIntegralAdeles R K ι ↔ y ∈ integralBox S ∧ y ∈ integralBox Sᶜ := by
    rw [← SetLike.mem_coe, ← coe_integralBox_inter_coe_integralBox_compl S, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe]
  rw [hmem, mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (he.cutGL g • x),
    mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ (he.cutGL g • x), hS, hSc,
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (g • x),
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ x]
  exact (and_iff_left hx).symm

end IsDedekindDomain.FiniteAdeleRing
