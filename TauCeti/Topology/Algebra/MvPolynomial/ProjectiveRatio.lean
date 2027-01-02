/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.Ratio
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# The topology of quotients of homogeneous polynomials on projective space

Let `P` and `Q` be polynomials over a field `K` with a topology for which addition and
multiplication are continuous. If the topology is T1, then the set `U_Q = {Q ≠ 0}` is open in
projective space (`MvPolynomial.isOpen_projectiveNonvanishingLocus`). If `P` and `Q` are homogeneous
of the same degree and inversion is continuous on `K \ {0}`, then `P / Q` is continuous on `U_Q`
(`MvPolynomial.continuousOn_projectiveRatio`).

Let now `K` be a field with a T1 topology without isolated points, let `P` and `Q ≠ 0` be
homogeneous polynomials of the same degree over `K`, and let `W` be a subset of projective space
with interior points. Then `P / Q` takes the constant value `c` on the part of `W` where `Q` does
not vanish exactly when `P = c Q` (`MvPolynomial.forall_projectiveRatio_eq_iff`).
-/

public section

open MvPolynomial Set Topology
open scoped LinearAlgebra.Projectivization

namespace MvPolynomial

variable {K σ : Type*} [Field K] [TopologicalSpace K]
  {P Q : MvPolynomial σ K} {d : ℕ} {W : Set (ℙ K (σ → K))}

section Continuity

variable [IsTopologicalSemiring K]

/-- The set of points of projective space at which a polynomial does not vanish is open. -/
theorem isOpen_projectiveNonvanishingLocus [T1Space K] (Q : MvPolynomial σ K) :
    IsOpen Q.projectiveNonvanishingLocus := by
  have h : Projectivization.mk' K ⁻¹' Q.projectiveNonvanishingLocus =
      ⋃ a : K, {v : {v : σ → K // v ≠ 0} | eval (a • v.val) Q ≠ 0} := by
    ext v
    simp only [projectiveNonvanishingLocus_def, TauCeti.projectiveZeroLocus_span, mem_preimage,
      mem_compl_iff, mem_ofPred_eq, mem_singleton_iff, forall_eq, Projectivization.mk'_eq_mk,
      Projectivization.submodule_mk, Submodule.mem_span_singleton, forall_exists_index,
      forall_apply_eq_imp_iff, not_forall, mem_iUnion, ne_eq]
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage, h]
  exact isOpen_iUnion fun a ↦ isOpen_compl_singleton.preimage
    (Q.continuous_eval.comp (continuous_subtypeVal.const_smul a))

/-- The quotient `P / Q` of two homogeneous polynomials of the same degree is continuous on the set
`{Q ≠ 0}`. -/
theorem continuousOn_projectiveRatio [ContinuousInv₀ K] (hP : P.IsHomogeneous d)
    (hQ : Q.IsHomogeneous d) :
    ContinuousOn (P.projectiveRatio Q) Q.projectiveNonvanishingLocus := by
  intro x hx
  induction x using Projectivization.ind with | h v hv =>
  refine ContinuousAt.continuousWithinAt ?_
  have h : P.projectiveRatio Q ∘ Projectivization.mk' K =
      fun w : {v : σ → K // v ≠ 0} ↦ eval w.val P / eval w.val Q := by
    ext w
    exact projectiveRatio_mk hP hQ w.property
  have hc : ContinuousAt (P.projectiveRatio Q ∘ Projectivization.mk' K) ⟨v, hv⟩ := by
    rw [h]
    exact (P.continuous_eval.comp continuous_subtypeVal).continuousAt.div
      (Q.continuous_eval.comp continuous_subtypeVal).continuousAt
      ((mk_mem_projectiveNonvanishingLocus_iff hQ hv).1 hx)
  exact Projectivization.isOpenQuotientMap_mk'.continuousAt_comp_iff.1 hc

end Continuity

/-- Let `W` be a subset with interior points of a projective space over a field with a T1 topology
without isolated points. For homogeneous polynomials `P` and `Q ≠ 0` of the same degree, `P / Q`
takes the constant value `c` on the part of `W` where `Q` does not vanish exactly when `P = c Q`. -/
theorem forall_projectiveRatio_eq_iff [T1Space K] [PerfectSpace K]
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hQ0 : Q ≠ 0) (hW : (interior W).Nonempty)
    {c : K} :
    (∀ x ∈ W ∩ Q.projectiveNonvanishingLocus, P.projectiveRatio Q x = c) ↔ P = C c * Q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hW
    induction x using Projectivization.ind with | h v hv =>
    -- The polynomial `(P - c Q) Q` vanishes near `v`.
    have hnear : ∀ᶠ w in 𝓝 v, ∃ hw : w ≠ 0, Projectivization.mk K w hw ∈ W := by
      have h1 := (Projectivization.continuous_mk' (K := K) (V := σ → K)).continuousAt
        (x := ⟨v, hv⟩) (isOpen_interior.mem_nhds hx)
      rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap] at h1
      obtain ⟨t, ht, hts⟩ := h1
      filter_upwards [ht, isOpen_ne.mem_nhds hv] with w hw hw0
      have hmem : (⟨w, hw0⟩ : {v : σ → K // v ≠ 0}) ∈ Subtype.val ⁻¹' t := mem_preimage.2 hw
      exact ⟨hw0, interior_subset (hts hmem)⟩
    have hzero : (P - C c * Q) * Q = 0 := by
      rw [← C_0]
      refine eq_C_of_eventually_eval_eq (a := v) ?_
      filter_upwards [hnear] with w ⟨hw0, hwW⟩
      by_cases hQw : eval w Q = 0
      · simp [hQw]
      · have h2 := h _ ⟨hwW, (mk_mem_projectiveNonvanishingLocus_iff hQ hw0).2 hQw⟩
        rw [projectiveRatio_mk hP hQ, div_eq_iff hQw] at h2
        simp [h2]
    exact sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right hQ0)
  · rintro rfl x ⟨-, hx⟩
    exact projectiveRatio_C_mul_self hQ hx c

end MvPolynomial
