/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.SphericalFunction
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.MeasureTheory.Integral.Pettis.InnerProduct
import TauCeti.RepresentationTheory.Continuous.Average
import TauCeti.RepresentationTheory.Continuous.Unitary.Averaging

/-!
# Spherical functions and unitary representations

Let `K` be a subgroup of a topological group `G` and `ν` a left invariant probability measure on
`K`. This file relates the positive-definite spherical functions for `(G, K)` to unitary
representations with a line of `K`-fixed vectors.

If the `K`-fixed vectors of a unitary representation `π` are the line through a unit vector `v`
whose orbit is continuous, then `g ↦ ⟪v, π g v⟫` is a spherical function; it is positive definite
by `ContRepresentation.IsUnitary.posSemidef_inner_map_inv_mul`. Conversely, a positive-definite
spherical function is such a coefficient for its GNS representation, which is strongly continuous
and in which the `K`-fixed vectors are the line through the cyclic vector. Compactness of `K` is
not needed.

## Main results

* `ContRepresentation.IsUnitary.isSphericalFunction_inner`: spherical functions from unitary
  representations.
* `ContRepresentation.IsUnitary.invariants_restrict_eq_span_singleton`: if the coefficient of a
  cyclic vector `ξ` is spherical, then the `K`-fixed vectors are the line through `ξ`.
* `Subgroup.IsSphericalFunction.exists_isUnitary`: every positive-definite spherical function
  comes from a strongly continuous unitary representation.
* `Subgroup.isSphericalFunction_and_posSemidef_iff_exists_isUnitary`: the characterization.

## Implementation notes

The forward direction uses the Pettis average of `π k (π y v)` over `k ∈ K`, which is
`K`-fixed. In the converse, the functional equation determines the Dunford integral on
inner products with the cyclic orbit. Density extends the formula to all vectors without
assuming completeness.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §5.2,
  Theorem 5.2.1, pp. 218–220.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §9, (110), p. 30.
-/

public section

open InnerProductSpace MeasureTheory TauCeti
open scoped ComplexConjugate ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [MeasurableSpace G]
  {K : Subgroup G} [OpensMeasurableSpace K] {ν : Measure K}

namespace ContRepresentation.IsUnitary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- **Spherical functions from unitary representations.** If the `K`-fixed vectors of a unitary
representation are the line through a unit vector `v`, and the orbit of `v` is continuous, then
`g ↦ ⟪v, π g v⟫` is a spherical function. It is positive definite by
`ContRepresentation.IsUnitary.posSemidef_inner_map_inv_mul`. -/
theorem isSphericalFunction_inner [CompleteSpace V] [IsProbabilityMeasure ν]
    [MeasurableConstSMul K K] [ν.IsMulLeftInvariant] (hπ : π.IsUnitary) {v : V}
    (hc : Continuous fun g ↦ π g v)
    (hv : ‖v‖ = 1) (hfix : (π.restrict K.subtype).invariants = Submodule.span 𝕜 {v}) :
    K.IsSphericalFunction ν fun g ↦ ⟪v, π g v⟫_𝕜 := by
  have hvK : ∀ k ∈ K, π k v = v :=
    mem_invariants_restrict.1 (hfix ▸ Submodule.mem_span_singleton_self v)
  have hvv : ⟪v, v⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hv]
  refine ⟨continuous_const.inner hc, Subgroup.biInvariant_iff.2 fun a b x ↦ ?_, by simp [hv],
    fun x y ↦ ?_⟩
  · rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      hvK b b.property, hπ.inner_map_right, hvK _ (inv_mem a.property)]
  have hcont : Continuous fun k ↦ (π.restrict K.subtype) k (π y v) := by
    simp only [restrict_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul]
    exact hc.comp (by fun_prop : Continuous fun k : K ↦ (k : G) * y)
  have hz := ((hπ.restrict K.subtype).pettisIntegrable_orbit (μ := ν) hcont).inner_pettisIntegral
  have hzK := pettisIntegral_apply_mem_invariants ν (π.restrict K.subtype) (π y v)
  obtain ⟨c, hcavg⟩ := Submodule.mem_span_singleton.1 (hfix ▸ hzK)
  rw [← hcavg] at hz
  simp only [restrict_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul] at hz
  -- the multiple is `⟪v, π y v⟫`
  have hcy : c = ⟪v, π y v⟫_𝕜 := by
    have h := hz v
    have hk (k : K) : ⟪v, π (k * y) v⟫_𝕜 = ⟪v, π y v⟫_𝕜 := by
      rw [map_mul, mul_apply_eq_comp, hπ.inner_map_right, hvK _ (inv_mem k.property)]
    simpa only [hk, integral_const, probReal_univ, one_smul, inner_smul_right, hvv, mul_one] using h
  have h := hz (π x⁻¹ v)
  rw [inner_smul_right, ← hπ.inner_map_right, hcy, mul_comm] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  simp only [mul_assoc x]
  rw [map_mul π x, mul_apply_eq_comp, hπ.inner_map_right x]

/-- **Uniqueness of the `K`-fixed line.** If `ξ` is a cyclic vector of a unitary representation and
its coefficient `g ↦ ⟪ξ, π g ξ⟫` is a spherical function, then the `K`-fixed vectors are the line
through `ξ`. -/
theorem invariants_restrict_eq_span_singleton (hπ : π.IsUnitary) {ξ : V}
    (hcyc : (Submodule.span 𝕜 (Set.range fun g ↦ π g ξ)).topologicalClosure = ⊤)
    (hφ : K.IsSphericalFunction ν fun g ↦ ⟪ξ, π g ξ⟫_𝕜) :
    (π.restrict K.subtype).invariants = Submodule.span 𝕜 {ξ} := by
  have := hφ.isProbabilityMeasure
  have hc : Continuous fun g ↦ π g ξ := by
    refine continuous_iff_continuousAt.2 fun x ↦
      tendsto_of_tendsto_inner_of_norm_eq (𝕜 := 𝕜)
        (.of_forall fun g ↦ by simp only [hπ.norm_map]) ?_
    have h := hφ.continuous.comp (continuous_const_mul x⁻¹)
    simpa only [Function.comp_def, map_mul, mul_apply_eq_comp, hπ.inner_map_right x⁻¹,
      inv_inv] using h.tendsto x
  -- two vectors agree when they have the same inner products with the orbit of `ξ`
  have hext {a b : V} (h : ∀ x, ⟪π x ξ, a⟫_𝕜 = ⟪π x ξ, b⟫_𝕜) : a = b :=
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hcyc).eq_of_inner_right_of_span
      (Set.forall_mem_range.2 h)
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · have hwK := mem_invariants_restrict.1 hw
    refine Submodule.mem_span_singleton.2 ⟨⟪ξ, w⟫_𝕜, hext fun y ↦ ?_⟩
    have hint := (hπ.restrict K.subtype).weaklyIntegrable_orbit (μ := ν) (ξ := π y ξ) (by
      simp only [restrict_apply, Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul]
      exact hc.comp (by fun_prop : Continuous fun k : K ↦ (k : G) * y))
    let L := (dunfordSetIntegral _ hint Set.univ).comp (innerSL 𝕜)
    have hz (u : V) : L u = ∫ k : K, ⟪u, π (k * y) ξ⟫_𝕜 ∂ν := by
      simp only [L, ContinuousLinearMap.comp_apply, dunfordSetIntegral_apply,
        Measure.restrict_univ, innerSL_apply_apply, restrict_apply, Subgroup.coe_subtype,
        ← mul_apply_eq_comp, ← map_mul]
    have hzξ : L = innerSLFlip 𝕜 (⟪ξ, π y ξ⟫_𝕜 • ξ) := by
      apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hcyc)
      rintro _ ⟨x, rfl⟩
      have h := hφ.integral_eq_mul x⁻¹ y
      rw [hz, innerSLFlip_apply_apply, inner_smul_right, mul_comm, ← inv_inv x,
        ← hπ.inner_map_right, ← h]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      simp only [mul_assoc x⁻¹]
      rw [map_mul π x⁻¹, mul_apply_eq_comp, hπ.inner_map_right x⁻¹]
    -- pair with `w`, which is fixed by `K`
    have hk (k : K) : ⟪w, π (k * y) ξ⟫_𝕜 = ⟪w, π y ξ⟫_𝕜 := by
      rw [map_mul, mul_apply_eq_comp, hπ.inner_map_right, hwK _ (inv_mem k.property)]
    have h : ⟪w, π y ξ⟫_𝕜 = ⟪ξ, π y ξ⟫_𝕜 * ⟪w, ξ⟫_𝕜 := by
      simpa only [hk, hzξ, innerSLFlip_apply_apply, inner_smul_right, integral_const,
        probReal_univ, one_smul] using (hz w).symm
    rw [← inner_conj_symm, ← inner_conj_symm (π y ξ) w, h, inner_smul_left, map_mul]
    simp [mul_comm]
  · rw [Submodule.span_singleton_le_iff_mem, mem_invariants_restrict]
    intro k hk
    refine hext fun x ↦ ?_
    have h := hφ.biInvariant.mul_right x⁻¹ hk
    simpa [map_mul, hπ.inner_map_right x⁻¹] using h

end ContRepresentation.IsUnitary

namespace Subgroup

universe u v

variable {𝕜 : Type u} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [MeasurableSpace G]
  {K : Subgroup G} [OpensMeasurableSpace K] {ν : Measure K} {φ : G → 𝕜}

/-- **Positive-definite spherical functions come from unitary representations**: a
positive-definite spherical function `φ` is `g ↦ ⟪v, π g v⟫` for a strongly continuous unitary
representation `π` on a Hilbert space and a unit vector `v` such that the `K`-fixed vectors are
the line through `v`. The space may be taken in the universe `max u v` of `𝕜` and `G`. -/
theorem IsSphericalFunction.exists_isUnitary (hφ : K.IsSphericalFunction ν φ)
    (hpos : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) :
    ∃ (V : Type (max u v)) (_ : NormedAddCommGroup V) (_ : InnerProductSpace 𝕜 V)
      (_ : CompleteSpace V) (π : ContRepresentation 𝕜 G V) (v : V),
      π.IsUnitary ∧ (∀ w, Continuous fun g ↦ π g w) ∧ ‖v‖ = 1 ∧
        (π.restrict K.subtype).invariants = Submodule.span 𝕜 {v} ∧ ∀ g, φ g = ⟪v, π g v⟫_𝕜 := by
  have h := hpos.inner_gnsVector_one_gnsRepresentation
  exact ⟨hpos.gnsSpace, inferInstance, inferInstance, inferInstance, hpos.gnsRepresentation,
    hpos.gnsVector 1, hpos.isUnitary_gnsRepresentation,
    hpos.continuous_gnsRepresentation_apply hφ.continuous.continuousAt,
    hpos.norm_gnsVector_one hφ.map_one,
    hpos.isUnitary_gnsRepresentation.invariants_restrict_eq_span_singleton (ν := ν)
      hpos.gnsRepresentation_gnsVector_one_dense (by simpa only [h] using hφ), fun g ↦ (h g).symm⟩

/-- **Positive-definite spherical functions and unitary representations.** For a left invariant
probability measure `ν` on `K`, a function on `G` is spherical and positive definite exactly when
it is `g ↦ ⟪v, π g v⟫` for a strongly continuous unitary representation `π` on a Hilbert space
whose `K`-fixed vectors are the line through the unit vector `v`. -/
theorem isSphericalFunction_and_posSemidef_iff_exists_isUnitary [IsProbabilityMeasure ν]
    [MeasurableConstSMul K K] [ν.IsMulLeftInvariant] :
    K.IsSphericalFunction ν φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ↔
      ∃ (V : Type (max u v)) (_ : NormedAddCommGroup V) (_ : InnerProductSpace 𝕜 V)
        (_ : CompleteSpace V) (π : ContRepresentation 𝕜 G V) (v : V),
        π.IsUnitary ∧ (∀ w, Continuous fun g ↦ π g w) ∧ ‖v‖ = 1 ∧
          (π.restrict K.subtype).invariants = Submodule.span 𝕜 {v} ∧ ∀ g, φ g = ⟪v, π g v⟫_𝕜 := by
  refine ⟨fun h ↦ h.1.exists_isUnitary h.2, ?_⟩
  rintro ⟨V, _, _, _, π, v, hπ, hc, hv, hfix, h⟩
  obtain rfl : φ = fun g ↦ ⟪v, π g v⟫_𝕜 := funext h
  exact ⟨hπ.isSphericalFunction_inner (hc v) hv hfix, hπ.posSemidef_inner_map_inv_mul v⟩

end Subgroup
