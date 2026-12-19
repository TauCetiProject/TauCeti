/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Approximation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.ControlledLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TraceHomotopy
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import Mathlib.Analysis.Normed.Ring.Basic

import TauCeti.Algebra.Ring.Action.Invariant

/-!
# Controlled trace-one criterion for continuous first cohomology

Let a profinite group act on a seminormed ring with a discrete-continuous action and
on complete ultrametric additive coefficients. Suppose the ring maps densely and
equivariantly into the coefficients by a norm-preserving additive homomorphism.
For every open normal subgroup, assume its fixed subring contains a trace-one
weight of uniformly bounded conjugate norms, with a bound independent of the subgroup.

Finite-quotient cochain approximation followed by trace homotopy then gives a
uniform correction bound and reduces the residual by a factor of one half.
Summing successive corrections yields an exact bounded primitive for every
continuous cocycle, so first continuous cohomology vanishes.

See Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*,
§14.3, Lemma 14.3.1 and Proposition 14.3.2.
-/

public section

namespace TauCeti.ContCohomology

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Quotient

variable {G : Type*} [Group G]

/-- The quotient acts by ring automorphisms on the fixed subring, including for a
noncommutative coefficient ring. Both underlying quotient actions are the existing ones. -/
@[instance_reducible] private def fixedSubringQuotientAction {A : Type*} [Ring A]
    [MulSemiringAction G A] (H : Subgroup G) [H.Normal] :
    MulSemiringAction (G ⧸ H) (FixedPoints.subring A H) where
  __ := (inferInstance : DistribMulAction (G ⧸ H) (FixedPoints.addSubgroup H A))
  __ := (inferInstance : MulDistribMulAction (G ⧸ H) (FixedPoints.submonoid H A))

variable {A : Type*} [SeminormedRing A] [IsUltrametricDist A] [MulSemiringAction G A]

/-- Apply finite trace homotopy inside the subring fixed by a finite-index normal subgroup. -/
private theorem exists_bounded_quotient_trace_homotopy (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (α : FixedPoints.addSubgroup H A)
    (hα : (∑ q : G ⧸ H, ((q • α : FixedPoints.addSubgroup H A) : A)) = 1)
    {C : ℝ}
    (hαbound : ∀ q : G ⧸ H, ‖((q • α : FixedPoints.addSubgroup H A) : A)‖ ≤ C)
    (a : G ⧸ H → FixedPoints.addSubgroup H A) {R D : ℝ}
    (ha : ∀ q, ‖(a q : A)‖ ≤ R)
    (hda : ∀ q r, ‖(d1 (G ⧸ H) (FixedPoints.addSubgroup H A) a (q, r) : A)‖ ≤ D) :
    ∃ b : FixedPoints.addSubgroup H A, ‖(b : A)‖ ≤ C * R ∧
      ∀ q, ‖(d0 (G ⧸ H) (FixedPoints.addSubgroup H A) b q - a q :
        FixedPoints.addSubgroup H A)‖ ≤ C * D := by
  let B := FixedPoints.subring A H
  let Q := G ⧸ H
  let := fixedSubringQuotientAction (A := A) H
  let : SMulDistribClass Q B B := ⟨fun q x y ↦ smul_mul' q x y⟩
  let aB : Q → B := a
  -- Choose a conjugate of maximal norm as the trace-one weight.
  obtain ⟨q₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun q : Q ↦ ‖((q • α : FixedPoints.addSubgroup H A) : A)‖) Finset.univ_nonempty
  let β := q₀ • α
  have hβ : (∑ q : Q, ((q • β : FixedPoints.addSubgroup H A) : A)) = 1 := by
    simp_rw [β, ← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight q₀)
      fun q : Q ↦ ((q • α : FixedPoints.addSubgroup H A) : A)).trans hα
  have hconj (q : Q) : ‖((q • β : FixedPoints.addSubgroup H A) : A)‖ ≤ ‖(β : A)‖ := by
    simp_rw [β, ← mul_smul]
    exact hmax (q * q₀) (Finset.mem_univ _)
  let αB : B := β
  have hsum : ∑ q : Q, q • αB = 1 := by
    apply Subtype.ext
    change B.subtype (∑ q : Q, q • αB) = 1
    rw [map_sum]
    exact hβ
  let b := traceHomotopy αB aB
  have hb : ‖b‖ ≤ ‖αB‖ * R := norm_traceHomotopy_le hconj ha
  have hd (q : Q) : ‖d0 Q B b q - aB q‖ ≤ ‖αB‖ * D :=
    norm_d0_traceHomotopy_apply_sub_le hsum hconj hda q
  have hR : 0 ≤ R := (norm_nonneg (a 1 : A)).trans (ha 1)
  have hD : 0 ≤ D := (norm_nonneg
    (d1 (G ⧸ H) (FixedPoints.addSubgroup H A) a (1, 1) : A)).trans (hda 1 1)
  exact ⟨b, hb.trans (mul_le_mul_of_nonneg_right (hαbound q₀) hR),
    fun q ↦ (hd q).trans (mul_le_mul_of_nonneg_right (hαbound q₀) hD)⟩

end Quotient

section Approximation

variable {G A E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [SeminormedRing A] [MulSemiringAction G A]
  [ContinuousSMul G (ForcedDiscrete A)]
  [NormedAddCommGroup E] [IsUltrametricDist E] [DistribMulAction G E]
  [ContinuousSMul G E]

/-- For an isometric coefficient inclusion, finite-quotient approximation gives the
same norm bound on the descended cochain and a small cocycle defect in the dense coefficients. -/
private theorem exists_norm_controlled_finiteQuotient_approx
    (φ : A →+[G] E) (hdense : DenseRange φ) (hφ : ∀ a : A, ‖φ a‖ = ‖a‖)
    (c : G → E) (hc : c ∈ Z1 G E) {R δ : ℝ} (hbound : ∀ g, ‖c g‖ ≤ R)
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ (U : OpenNormalSubgroup G)
      (a : G ⧸ U.toSubgroup → FixedPoints.addSubgroup U.toSubgroup A),
      (∀ g : G, ‖c g - φ (a (QuotientGroup.mk g))‖ < δ) ∧
      (∀ q, ‖(a q : A)‖ ≤ R) ∧
      ∀ q r, ‖(d1 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup A) a
        (q, r) : A)‖ ≤ δ := by
  let f : C(G, E) := ⟨c, (mem_Z1_iff.mp hc).1⟩
  obtain ⟨U, a, ha, hda⟩ := f.exists_finiteQuotient_approx_d1 φ hdense hδ
  refine ⟨U, a, ha, ?_, ?_⟩
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← hφ]
    have h := ha g
    change ‖c g - φ (a (QuotientGroup.mk g))‖ < δ at h
    have hh := IsUltrametricDist.norm_add_le_max (c g) (-(c g - φ (a (QuotientGroup.mk g))))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at hh
    exact hh.trans (max_le (hbound g) (h.le.trans hδR))
  · intro q r
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
    have hdc : d1 G E c = 0 := d1_apply_eq_zero_iff.mpr (mem_Z1_iff.mp hc).2
    have hh := hda g h
    change ‖d1 G E c (g, h) -
      φ (d1 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup A) a
        (QuotientGroup.mk g, QuotientGroup.mk h))‖ < δ at hh
    rw [hdc, Pi.zero_apply, zero_sub, norm_neg, hφ] at hh
    exact hh.le

-- A bounded trace-one family; the norm condition is needed only for conjugates of the chosen
-- weights, rather than for the action on all dense coefficients.
variable {C : ℝ}
variable (htrace : ∀ U : OpenNormalSubgroup G, ∃ α : FixedPoints.addSubgroup U.toSubgroup A,
  (∑ q : G ⧸ U.toSubgroup, ((q • α : FixedPoints.addSubgroup U.toSubgroup A) : A)) = 1 ∧
    ∀ q : G ⧸ U.toSubgroup,
      ‖((q • α : FixedPoints.addSubgroup U.toSubgroup A) : A)‖ ≤ C)

include htrace

/-- Uniformly bounded trace-one weights at the finite quotients give a uniformly
contracting approximation to every continuous cocycle. -/
theorem exists_approx_primitive_of_bounded_trace_one
    (φ : A →+[G] E) (hdense : DenseRange φ) (hφ : ∀ a : A, ‖φ a‖ = ‖a‖)
    (c : G → E) (hc : c ∈ Z1 G E) (R : ℝ) (hbound : ∀ g, ‖c g‖ ≤ R) :
    ∃ b : E, ‖b‖ ≤ C * R ∧ ∀ g, ‖c g - d0 G E b g‖ ≤ R * (1 / 2) := by
  have hR : 0 ≤ R := (norm_nonneg (c 1)).trans (hbound 1)
  by_cases hR0 : R = 0
  · subst R
    exact ⟨0, by simp, fun g ↦ by simpa [d0_apply] using hbound g⟩
  let M := max C 1
  let δ := R / (2 * M)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hδ : 0 < δ := div_pos (lt_of_le_of_ne hR (Ne.symm hR0)) (by positivity)
  have hδM : M * δ = R / 2 := by dsimp [δ]; field_simp
  have hδR : δ ≤ R / 2 := by
    calc
      δ = 1 * δ := (one_mul δ).symm
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (le_max_right C 1) hδ.le
      _ = R / 2 := hδM
  have hδC : C * δ ≤ R / 2 :=
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hδ.le).trans (le_of_eq hδM)
  obtain ⟨U, a, ha, hab, hdab⟩ := exists_norm_controlled_finiteQuotient_approx φ hdense hφ
    c hc hbound hδ (hδR.trans (by linarith))
  obtain ⟨α, hα, hαbound⟩ := htrace U
  let : IsUltrametricDist A := ⟨fun x y z ↦ by
    simpa only [dist_eq_norm, ← map_sub, hφ] using
      IsUltrametricDist.dist_triangle_max (φ x) (φ y) (φ z)⟩
  obtain ⟨b, hb, hdefect⟩ :=
    exists_bounded_quotient_trace_homotopy U.toSubgroup α hα hαbound a hab hdab
  refine ⟨φ (b : A), by rw [hφ]; exact hb, fun g ↦ ?_⟩
  let q : G ⧸ U.toSubgroup := QuotientGroup.mk g
  have hmap : d0 G E (φ (b : A)) g - φ (a q : A) =
      φ ((d0 (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup A) b q - a q :
        FixedPoints.addSubgroup U.toSubgroup A) : A) := by
    rw [d0_apply, d0_apply]
    change g • φ (b : A) - φ (b : A) - φ (a q : A) = φ (g • (b : A) - b - a q)
    rw [map_sub, map_sub, map_smul]
  have herror : ‖d0 G E (φ (b : A)) g - φ (a q : A)‖ ≤ R / 2 := by
    rw [hmap, hφ]
    exact (hdefect q).trans hδC
  have happrox : ‖c g - φ (a q : A)‖ ≤ R / 2 := (ha g).le.trans hδR
  calc
    ‖c g - d0 G E (φ (b : A)) g‖ =
        ‖(c g - φ (a q : A)) - (d0 G E (φ (b : A)) g - φ (a q : A))‖ := by
      congr 1
      abel
    _ ≤ max ‖c g - φ (a q : A)‖ ‖d0 G E (φ (b : A)) g - φ (a q : A)‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using
        IsUltrametricDist.norm_add_le_max (c g - φ (a q : A))
          (-(d0 G E (φ (b : A)) g - φ (a q : A)))
    _ ≤ R / 2 := max_le happrox herror
    _ = R * (1 / 2) := by ring

/-- A continuous cocycle admits an exact primitive with the same uniform trace-one
bound, by summing geometrically shrinking corrections. -/
theorem exists_primitive_norm_le_of_bounded_trace_one [CompleteSpace E]
    (φ : A →+[G] E) (hdense : DenseRange φ) (hφ : ∀ a : A, ‖φ a‖ = ‖a‖)
    {c : G → E} (hc : c ∈ Z1 G E) {R : ℝ} (hbound : ∀ g, ‖c g‖ ≤ R) :
    ∃ b : E, d0 G E b = c ∧ ‖b‖ ≤ C * R :=
  exists_d0_eq_and_norm_le_of_approx_preimage_norm_le
    (fun b ↦ continuous_id.smul continuous_const) (q := 1 / 2) (C := C) (by norm_num)
    (fun c hc R _ hR ↦
      exists_approx_primitive_of_bounded_trace_one htrace φ hdense hφ c hc R hR)
    hc hbound

/-- A profinite group with uniformly bounded trace-one weights in every finite
quotient has zero first continuous cohomology in its completed coefficients. -/
theorem subsingleton_H1_of_bounded_trace_one [CompleteSpace E]
    (φ : A →+[G] E) (hdense : DenseRange φ) (hφ : ∀ a : A, ‖φ a‖ = ‖a‖) :
    Subsingleton (H1 G E) :=
  subsingleton_H1_of_approx_preimage_norm_le (q := 1 / 2) (C := C) (by norm_num)
    (fun c hc R _ hR ↦
      exists_approx_primitive_of_bounded_trace_one htrace φ hdense hφ c hc R hR)

end Approximation

end TauCeti.ContCohomology
