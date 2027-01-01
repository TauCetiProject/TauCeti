/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.Ratio
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Perfect
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Constant quotients of homogeneous polynomials on projective space

Let `K` be a field with a T1 topology without isolated points, let `P` and `Q ≠ 0` be homogeneous
polynomials of the same degree over `K`, and let `W` be a subset of projective space with interior
points. Then `P / Q` takes the constant value `c` on the part of `W` where `Q` does not vanish
exactly when `P = c Q` (`TauCeti.forall_projectiveRatio_eq_iff`).
-/

public section

open MvPolynomial Set Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {K σ : Type*} [Field K] [TopologicalSpace K] [T1Space K] [PerfectSpace K]
  {P Q : MvPolynomial σ K} {d : ℕ} {W : Set (ℙ K (σ → K))}

/-- Let `W` be a subset with interior points of a projective space over a field with a T1 topology
without isolated points. For homogeneous polynomials `P` and `Q ≠ 0` of the same degree, `P / Q`
takes the constant value `c` on the part of `W` where `Q` does not vanish exactly when `P = c Q`. -/
theorem forall_projectiveRatio_eq_iff (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hQ0 : Q ≠ 0) (hW : (interior W).Nonempty) {c : K} :
    (∀ x ∈ W ∩ Q.projectiveNonvanishing, P.projectiveRatio Q x = c) ↔ P = C c * Q := by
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
      · have h2 := h _ ⟨hwW, (mk_mem_projectiveNonvanishing_iff hQ hw0).2 hQw⟩
        rw [projectiveRatio_mk hP hQ, div_eq_iff hQw] at h2
        simp [h2]
    exact sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right hQ0)
  · rintro rfl x ⟨-, hx⟩
    rw [projectiveRatio_def, eval_mul, eval_C,
      mul_div_cancel_right₀ _ ((mem_projectiveNonvanishing_iff hQ).1 hx)]

end TauCeti
