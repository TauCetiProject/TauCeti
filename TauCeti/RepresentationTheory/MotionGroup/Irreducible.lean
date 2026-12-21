/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.MotionGroup.Translation
public import TauCeti.Analysis.Fourier.Translation
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-!
# Irreducibility of the plane motion group circle model

At any nonzero complex frequency the circle model has no proper nonzero closed
invariant subspace. Rotations isolate individual Fourier modes. Differentiating one
translation orbit produces the sum of the two adjacent modes up to a nonzero scalar,
and rotation invariance separates them again.

Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.2, p. 167, and Miller, *Lie Theory and Special Functions*, Lemma 3.2, pp. 74–75,
treat the unitary case. Averaging within the subspace avoids any assumption that its
orthogonal complement is invariant under translations.
-/

public noncomputable section

open AddCircle Complex MeasureTheory Matrix.SpecialOrthogonalGroup
open scoped Real

namespace TauCeti.MotionGroup.IsCircleRealization

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local notation "σ" => haarAddCircle (T := 2 * π)
local notation "H" => Lp ℂ 2 σ

variable {R : ℂ} {U : ContRepresentation ℂ (MotionGroup 2) H}
variable {V : Submodule ℂ H}

/-- A closed rotation-invariant subspace contains each Fourier mode occurring with
nonzero coefficient in any of its members. -/
theorem fourierLp_mem (hU : IsCircleRealization R U) (hV : IsClosed (V : Set H))
    (hrot : ∀ α : ℝ, ∀ v ∈ V, U ⟨1, planeRotation α⟩ v ∈ V)
    {f : H} (hf : f ∈ V) {n : ℤ} (hn : AddCircle.fourierCoeff f n ≠ 0) :
    AddCircle.fourierLp 2 n ∈ V := by
  refine V.fourierLp_mem_of_translateLp_mem hV (by simp) (fun θ ↦ ?_) hn
  induction θ using QuotientAddGroup.induction_on with | «H» θ =>
  simpa only [hU.apply_rotation, AddCircle.coe_neg, neg_neg] using hrot (-θ) f hf

/-- A closed invariant subspace containing a mode contains the sum of its neighbors. -/
private theorem adjacent_sum_mem (hU : IsCircleRealization R U) (hR : R ≠ 0)
    (hV : IsClosed (V : Set H)) (hinv : ∀ g, ∀ v ∈ V, U g v ∈ V)
    {n : ℤ} (hn : AddCircle.fourierLp 2 n ∈ V) :
    AddCircle.fourierLp 2 (n + 1) + AddCircle.fourierLp 2 (n - 1) ∈ V := by
  have hd := hU.hasDerivAt_translation_fourierLp 0 n
  simp only [ofReal_zero, zero_mul, neg_zero, exp_zero, one_smul] at hd
  have hmem := hd.hasFDerivAt.apply_mem_of_eventually_sub_mem
    (S := V.restrictScalars ℝ) hV
    (.of_forall fun t ↦ V.sub_mem (hinv (planePolar t 0 0) _ hn)
      (hinv (planePolar 0 0 0) _ hn)) 1
  refine (V.smul_mem_iff (div_ne_zero (mul_ne_zero I_ne_zero hR) two_ne_zero)).mp ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Submodule.restrictScalars_mem] using hmem

/-- **Irreducibility of the circle model.** For nonzero complex frequency, every closed
invariant complex subspace of `L²` is zero or the whole space. -/
theorem irreducible (hU : IsCircleRealization R U) (hR : R ≠ 0)
    (V : Submodule ℂ H) (hV : IsClosed (V : Set H))
    (hinv : ∀ g, ∀ v ∈ V, U g v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  obtain ⟨f, hf, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, hn⟩ : ∃ n, AddCircle.fourierCoeff f n ≠ 0 := by
    by_contra! h
    apply hf₀
    apply AddCircle.fourierBasis.repr.injective
    ext n
    simp [AddCircle.fourierBasis_repr, h]
  have hrot (α : ℝ) := hinv ⟨1, planeRotation α⟩
  have hbase := hU.fourierLp_mem hV hrot hf hn
  have step (k : ℤ) (hk : AddCircle.fourierLp 2 k ∈ V) :
      AddCircle.fourierLp 2 (k + 1) ∈ V ∧ AddCircle.fourierLp 2 (k - 1) ∈ V := by
    have hs := hU.adjacent_sum_mem hR hV hinv hk
    have hplus : AddCircle.fourierLp 2 (k + 1) ∈ V := by
      refine hU.fourierLp_mem hV hrot hs ?_
      rw [← fourierCoeffCLM_apply, map_add]
      have hne : k + 1 ≠ k - 1 := by omega
      simp only [fourierCoeffCLM_apply, fourierCoeff_fourierLp]
      simp [hne]
    exact ⟨hplus, (V.add_mem_iff_right hplus).mp hs⟩
  have hall (k : ℤ) : AddCircle.fourierLp 2 k ∈ V :=
    Int.inductionOn' k n hbase (fun i _ hi ↦ (step i hi).1) (fun i _ hi ↦ (step i hi).2)
  apply top_unique
  rw [← AddCircle.span_fourierLp_closure_eq_top (T := 2 * π) (p := 2) (by simp)]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hall)) hV

end TauCeti.MotionGroup.IsCircleRealization
