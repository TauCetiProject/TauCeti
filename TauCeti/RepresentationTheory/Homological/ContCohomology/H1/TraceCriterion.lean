/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Approximation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.ControlledLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TraceHomotopy

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Bounded trace weights and continuous first cohomology

Let a profinite group act isometrically on an ultrametric ring `E`. Suppose a discrete
coefficient group maps equivariantly with dense image into `E`, and every finite quotient
has a trace-one weight in its fixed ring, with a uniform bound `C` on the weight's norm.
Then every continuous cocycle bounded by `B` has a primitive bounded by `C * B`, provided
`E` is complete.

Finite-quotient approximation retains the cocycle defect. The trace homotopy controls that
defect with the same constant as the primitive. Applying it successively to residual cocycles
and summing the shrinking corrections gives an exact primitive. This is the analytic step
that turns almost integral trace-one elements in a cyclotomic tower into vanishing of first
cohomology of its completed algebraic closure. The existence of those trace-one elements
is a separate ramification-theoretic input.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009),
  §14.1, Lemma 14.1.3, and §14.3, Lemma 14.3.1 and Proposition 14.3.2.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open scoped BigOperators

variable {G A E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup A] [DistribMulAction G A] [ContinuousSMul G (ForcedDiscrete A)]
  [NormedCommRing E] [IsUltrametricDist E] [MulSemiringAction G E]
  [ContinuousSMul G E] [IsIsometricSMul G E]

/-- A uniformly bounded trace-one weight on every finite quotient turns a continuous cocycle
into an arbitrarily accurate coboundary, with a bound on its primitive independent of the
accuracy and of the finite quotient. -/
theorem exists_norm_le_and_norm_sub_d0_le_of_bounded_trace
    {φ : A →+[G] E} (hφ : DenseRange φ) {C : ℝ}
    (htrace : ∀ U : OpenNormalSubgroup G, ∃ α : FixedPoints.subring E U.toSubgroup,
      (∑ᶠ τ : G ⧸ U.toSubgroup, τ • α) = 1 ∧ ‖(α : E)‖ ≤ C)
    {f : G → E} (hf : f ∈ Z1 G E) {B ε : ℝ}
    (hfB : ∀ g, ‖f g‖ ≤ B) (hε : 0 < ε) :
    ∃ b : E, ‖b‖ ≤ C * B ∧ ∀ g, ‖f g - d0 G E b g‖ ≤ ε := by
  classical
  have hB : 0 ≤ B := (norm_nonneg (f 1)).trans (hfB 1)
  have hC₀ : 0 ≤ C := by
    obtain ⟨α, -, hα⟩ := htrace ⟨⊤, by
      simpa only [OpenSubgroup.toSubgroup_top] using (inferInstance : (⊤ : Subgroup G).Normal)⟩
    exact (norm_nonneg _).trans hα
  by_cases hB₀ : B = 0
  · refine ⟨0, by simp [hB₀], fun g ↦ ?_⟩
    simpa using (hfB g).trans (hB₀ ▸ hε.le)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB₀)
  let δ := min B (ε / (C + 1))
  have hδ : 0 < δ := lt_min hBpos (div_pos hε (by linarith))
  obtain ⟨U, c, hcB, ha, hdc⟩ :=
    (⟨f, (mem_Z1_iff.mp hf).1⟩ : C(G, E)).exists_finiteQuotient_cocycle_approx_subring
      (mem_Z1_iff.mp hf).2 hφ hδ (min_le_left _ _) hfB
  let Q := G ⧸ U.toSubgroup
  let S := FixedPoints.subring E U.toSubgroup
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨α, hα, hαC⟩ := htrace U
  have hαsum : ∑ τ : Q, τ • α = 1 := by simpa only [finsum_eq_sum_of_fintype] using hα
  have hsmul (g : G) (x : S) : ((QuotientGroup.mk g : Q) • x : S).val = g • (x : E) := rfl
  have hnormcoe (x : S) : ‖x‖ = ‖(x : E)‖ := rfl
  have hnorm (τ : Q) : ‖τ • α‖ ≤ ‖α‖ := by
    induction τ using QuotientGroup.induction_on with
    | _ g =>
      simp only [hnormcoe, hsmul]
      exact le_of_eq (by simpa only [dist_zero_right, smul_zero] using dist_smul g (α : E) 0)
  let b : S := traceHomotopy α c
  have hb : ‖b‖ ≤ C * B :=
    (norm_traceHomotopy_le hnorm hcB).trans (mul_le_mul_of_nonneg_right hαC hB)
  refine ⟨b, hb, fun g ↦ ?_⟩
  let : SMulDistribClass Q S S := ⟨fun q x y ↦ smul_mul' q x y⟩
  have hd := norm_d0_traceHomotopy_apply_sub_le hαsum hnorm hdc (QuotientGroup.mk g : Q)
  have hdb : ((d0 Q S b (QuotientGroup.mk g) : S) : E) = d0 G E (b : E) g := by
    simp only [d0_apply, AddSubgroupClass.coe_sub, hsmul]
  have hdiff : ‖d0 G E (b : E) g - (c (QuotientGroup.mk g) : E)‖ ≤ C * δ := by
    have hd' := hd.trans (mul_le_mul_of_nonneg_right hαC hδ.le)
    rw [hnormcoe, AddSubgroupClass.coe_sub, hdb] at hd'
    exact hd'
  have hδC : δ ≤ ε ∧ C * δ ≤ ε := by
    have hh : δ * (C + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right B _)
    constructor <;> nlinarith [mul_nonneg hC₀ hδ.le]
  have herr := (IsUltrametricDist.norm_add_le_max
    (f g - (c (QuotientGroup.mk g) : E))
    ((c (QuotientGroup.mk g) : E) - d0 G E (b : E) g)).trans
      (max_le ((ha g).le.trans hδC.1) (by rw [norm_sub_rev]; exact hdiff.trans hδC.2))
  simpa only [sub_add_sub_cancel] using herr

/-- In complete ultrametric coefficients, uniformly bounded trace-one weights on finite
quotients give an exact primitive with the same bound. No bound is lost in taking the limit. -/
theorem exists_d0_eq_and_norm_le_of_bounded_trace [CompleteSpace E]
    {φ : A →+[G] E} (hφ : DenseRange φ) {C : ℝ}
    (htrace : ∀ U : OpenNormalSubgroup G, ∃ α : FixedPoints.subring E U.toSubgroup,
      (∑ᶠ τ : G ⧸ U.toSubgroup, τ • α) = 1 ∧ ‖(α : E)‖ ≤ C)
    {f : G → E} (hf : f ∈ Z1 G E) {B : ℝ} (hfB : ∀ g, ‖f g‖ ≤ B) :
    ∃ b : E, d0 G E b = f ∧ ‖b‖ ≤ C * B := by
  refine exists_d0_eq_and_norm_le_of_approx_preimage_norm_le
    (fun b ↦ continuous_id.smul continuous_const) (q := 1 / 2) (by norm_num) ?_ hf hfB
  intro c hc R hR hcR
  by_cases hR₀ : R = 0
  · refine ⟨0, by simp [hR₀], fun g ↦ ?_⟩
    simpa [hR₀] using hcR g
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR₀)
  obtain ⟨b, hb, herr⟩ := exists_norm_le_and_norm_sub_d0_le_of_bounded_trace
    hφ htrace hc hcR (half_pos hRpos)
  exact ⟨b, hb, fun g ↦ by simpa only [div_eq_mul_inv, one_mul] using herr g⟩

/-- A profinite group has vanishing continuous first cohomology in a complete ultrametric
ring if smooth coefficients are dense and all finite quotients admit trace-one weights
with a uniform norm bound. The coefficient ring retains its norm topology. -/
theorem subsingleton_H1_of_bounded_trace [CompleteSpace E]
    {φ : A →+[G] E} (hφ : DenseRange φ) {C : ℝ}
    (htrace : ∀ U : OpenNormalSubgroup G, ∃ α : FixedPoints.subring E U.toSubgroup,
      (∑ᶠ τ : G ⧸ U.toSubgroup, τ • α) = 1 ∧ ‖(α : E)‖ ≤ C) :
    Subsingleton (H1 G E) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ f =>
    let c : C(G, E) := ⟨f.val, (mem_Z1_iff.mp f.property).1⟩
    obtain ⟨b, hb, -⟩ := exists_d0_eq_and_norm_le_of_bounded_trace hφ htrace f.property
      (B := ‖c‖) (fun g ↦ c.norm_coe_le_norm g)
    rw [H1pi_eq_zero_iff, ← hb]
    exact d0_mem_B1 b

end TauCeti.ContCohomology
