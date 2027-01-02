/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Geometry.Lie.Haar.CommutatorMap
import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.LieAlgebra

/-!
# The commutator map of an endomorphism of a contracted algebraic group

Let `G = Spec H` be a smooth affine group over a nonarchimedean local field `K`, and let `φ` be an
endomorphism of the Hopf algebra `H`, with differential `dφ` at the identity. It induces an
endomorphism `φ*` of the group of points `G(K)`. Suppose that the iterates of an automorphism of the
topological group `G(K)` commuting with `φ*` contract every point to `1`.

If `det (1 - dφ) ≠ 0`, then the commutator map `x ↦ x / φ* x` is a homeomorphism of `G(K)`, and it
multiplies Haar measure by `|det (1 - dφ)|`. This is deduced from the same statement for Lie groups
in `TauCeti.Geometry.Lie.Haar.CommutatorMap`. It applies to conjugation by a rational point `m` on
the points `N` of a smooth closed subgroup that `m` normalizes: the map is then `n ↦ n m n⁻¹ m⁻¹`,
and the factor is `|det (1 - Ad(m) | Lie N)|`.

## Main results

* `BialgHom.isHomeomorph_commutatorMap_mapDomain_of_tendsto_iterate`: the commutator map is a
  homeomorphism.
* `BialgHom.map_commutatorMap_mapDomain_eq_inv_smul_of_tendsto_iterate`: it multiplies Haar measure
  by `|det (1 - dφ)|`.
* `TauCeti.HopfIdeal.isHomeomorph_commutatorMap_normalizerConj_of_tendsto_iterate`,
  `TauCeti.HopfIdeal.map_commutatorMap_normalizerConj_eq_inv_smul_of_tendsto_iterate`: the same
  for conjugation on a closed subgroup.

## References

* Harish-Chandra, *Harmonic analysis on reductive `p`-adic groups*, Lecture Notes in Mathematics
  162, Springer (1970), for the descent of orbital integrals.
-/

public section

open Filter Function MeasureTheory Measure MonoidHom TauCeti TauCeti.PointTopology Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace BialgHom

variable {K H : Type*} [CommRing H]

/-- The results of this file over a normed local field. -/
private theorem isHomeomorph_and_map_commutatorMap_mapDomain_of_normed [NontriviallyNormedField K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] [HopfAlgebra K H] [Algebra.Smooth K H]
    {φ : H →ₐc[K] H} {D : WithConv (H →ₐ[K] K) ≃* WithConv (H →ₐ[K] K)}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hφD : Function.Commute (mapDomain (A := K) φ) D)
    (hdet : LinearMap.det (1 - Derivation.dualCotangentMap φ) ≠ 0) :
    IsHomeomorph (commutatorMap (mapDomain (A := K) φ)) ∧
      ∀ (D' : WithConv (H →ₐ[K] K) ≃ₜ* WithConv (H →ₐ[K] K)) (_ : ⇑D' = D)
        (_ : MeasurableSpace (WithConv (H →ₐ[K] K))) (_ : BorelSpace (WithConv (H →ₐ[K] K)))
        (μ : Measure (WithConv (H →ₐ[K] K))) (_ : μ.IsHaarMeasure),
        μ.map (commutatorMap (mapDomain (A := K) φ)) =
          ((normalizedAbsoluteValue K (LinearMap.det (1 - Derivation.dualCotangentMap φ)) :
            ℝ≥0) : ℝ≥0∞)⁻¹ • μ := by
  have hφ : ContMDiff 𝓘(K, ModelSpace K H K) 𝓘(K, ModelSpace K H K) ω (mapDomain (A := K) φ) :=
    φ.contMDiff_mapDomain K
  have hconj : LinearMap.det (1 - ((mapDomain (A := K) φ).groupLieAlgebraMap
      𝓘(K, ModelSpace K H K) 𝓘(K, ModelSpace K H K) :
        GroupLieAlgebra 𝓘(K, ModelSpace K H K) (WithConv (H →ₐ[K] K)) →ₗ[K] _)) =
      LinearMap.det (1 - Derivation.dualCotangentMap φ) :=
    LinearMap.det_eq_of_comp_eq (groupLieAlgebraEquiv K H) <| LinearMap.ext fun v ↦ by
      simpa using groupLieAlgebraEquiv_groupLieAlgebraMap φ v
  rw [← hconj] at hdet ⊢
  exact ⟨Lie.isHomeomorph_commutatorMap_of_tendsto_iterate hφ.contMDiffAt hdet hD hφD,
    fun D' hD' _ _ μ _ ↦ Lie.map_commutatorMap_eq_inv_smul_of_tendsto_iterate hφ.contMDiffAt hdet
      (D := D') (by simpa only [hD'] using hD) (by simpa only [hD'] using hφD) μ⟩

variable [Field K] [ValuativeRel K] [HopfAlgebra K H] [Algebra.Smooth K H]

/-- The results of this file for the topology `t` of the normalized absolute value of a local field
with topology `t₀`. These topologies are equal, but not by definition. -/
private theorem isHomeomorph_and_map_commutatorMap_mapDomain {t₀ t : TopologicalSpace K}
    (_ : @IsNonarchimedeanLocalField K _ _ t₀) [IsNonarchimedeanLocalField K]
    (ht : t = @normalizedNormedFieldTopology K _ _ t₀ _)
    {φ : H →ₐc[K] H} {D : WithConv (H →ₐ[K] K) ≃* WithConv (H →ₐ[K] K)}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hφD : Function.Commute (mapDomain (A := K) φ) D)
    (hdet : LinearMap.det (1 - Derivation.dualCotangentMap φ) ≠ 0) :
    IsHomeomorph (commutatorMap (mapDomain (A := K) φ)) ∧
      ∀ (D' : WithConv (H →ₐ[K] K) ≃ₜ* WithConv (H →ₐ[K] K)) (_ : ⇑D' = D)
        (_ : MeasurableSpace (WithConv (H →ₐ[K] K))) (_ : BorelSpace (WithConv (H →ₐ[K] K)))
        (μ : Measure (WithConv (H →ₐ[K] K))) (_ : μ.IsHaarMeasure),
        μ.map (commutatorMap (mapDomain (A := K) φ)) =
          ((normalizedAbsoluteValue K (LinearMap.det (1 - Derivation.dualCotangentMap φ)) :
            ℝ≥0) : ℝ≥0∞)⁻¹ • μ := by
  subst ht
  let _ := @normalizedNontriviallyNormedField K _ _ t₀ _
  exact isHomeomorph_and_map_commutatorMap_mapDomain_of_normed hD hφD hdet

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable {φ : H →ₐc[K] H}
  (hdet : LinearMap.det (1 - Derivation.dualCotangentMap φ) ≠ 0)

include hdet

/-- **The commutator map of an endomorphism of a contracted algebraic group is a homeomorphism on
points** if `det (1 - dφ) ≠ 0`. Here `H` is a smooth Hopf algebra over a nonarchimedean local field
`K`, `dφ` is the differential at the identity of an endomorphism `φ` of `H`, and the iterates of an
automorphism of the group of points commuting with that induced by `φ` contract every point
to `1`. -/
theorem isHomeomorph_commutatorMap_mapDomain_of_tendsto_iterate
    {D : WithConv (H →ₐ[K] K) ≃* WithConv (H →ₐ[K] K)}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hφD : Function.Commute (mapDomain (A := K) φ) D) :
    IsHomeomorph (commutatorMap (mapDomain (A := K) φ)) :=
  (isHomeomorph_and_map_commutatorMap_mapDomain inferInstance
    (normalizedNormedField_topology_eq K).symm hD hφD hdet).1

/-- **The commutator map of an endomorphism of a contracted algebraic group scales Haar measure by
`|det (1 - dφ)|`**: in the situation of
`BialgHom.isHomeomorph_commutatorMap_mapDomain_of_tendsto_iterate`, and if the contracting
automorphism and its inverse are continuous, the image of a Haar measure `μ` under `x ↦ x / φ* x`
is `|det (1 - dφ)|⁻¹ • μ`. -/
theorem map_commutatorMap_mapDomain_eq_inv_smul_of_tendsto_iterate
    {D : WithConv (H →ₐ[K] K) ≃ₜ* WithConv (H →ₐ[K] K)}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hφD : Function.Commute (mapDomain (A := K) φ) D) [MeasurableSpace (WithConv (H →ₐ[K] K))]
    [BorelSpace (WithConv (H →ₐ[K] K))] (μ : Measure (WithConv (H →ₐ[K] K))) [μ.IsHaarMeasure] :
    μ.map (commutatorMap (mapDomain (A := K) φ)) =
      ((normalizedAbsoluteValue K (LinearMap.det (1 - Derivation.dualCotangentMap φ)) :
        ℝ≥0) : ℝ≥0∞)⁻¹ • μ :=
  (isHomeomorph_and_map_commutatorMap_mapDomain inferInstance
    (normalizedNormedField_topology_eq K).symm (D := D.toMulEquiv) (by simpa using hD)
      (by simpa using hφD) hdet).2 D (by simp) _ ‹_› μ ‹_›

end BialgHom

namespace TauCeti.HopfIdeal

variable {K H : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing H] [HopfAlgebra K H] (I : HopfIdeal K H)
  [Algebra.Smooth K (H ⧸ I.toIdeal)] {N : Subgroup (WithConv (H →ₐ[K] K))}
  (hN : N = CommHopfAlgCat.quotientPointsSubgroup (.of K H) I (.of K K))
  (m : Subgroup.normalizer (N : Set (WithConv (H →ₐ[K] K))))
  (hm : (m : WithConv (H →ₐ[K] K)) ∈ MulAction.stabilizer (WithConv (H →ₐ[K] K)) I)
  (hdet : LinearMap.det (1 - I.stabilizerAdjointRepresentation (B := K) ⟨m, hm⟩) ≠ 0)

include hN hdet

/-- The results on closed subgroups, together. -/
private theorem isHomeomorph_and_map_commutatorMap_normalizerConj {D : N ≃* N}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hmD : Function.Commute (N.normalizerConj m) D) :
    IsHomeomorph (commutatorMap (N.normalizerConj m)) ∧
      ∀ (D₁ : N ≃ₜ* N) (_ : ⇑D₁ = D) (_ : MeasurableSpace N) (_ : BorelSpace N)
        (μ : Measure N) (_ : μ.IsHaarMeasure),
        μ.map (commutatorMap (N.normalizerConj m)) =
          ((normalizedAbsoluteValue K (LinearMap.det
            (1 - I.stabilizerAdjointRepresentation (B := K) ⟨m, hm⟩)) : ℝ≥0) : ℝ≥0∞)⁻¹ • μ := by
  subst hN
  have hI : I.conjugate m = I := mem_stabilizer_iff_conjugate_eq_self.mp hm
  let φ := (I.quotientConjugationEquiv I m hI.symm).toBialgHom
  let e := quotientPointsSubgroupContinuousMulEquiv K (.of K H) I
  -- conjugation by `m` on `N` is the map of points given by `φ`
  have he (x) : e (BialgHom.mapDomain φ x) =
      Subgroup.normalizerConj _ m (e x) :=
    Subtype.ext <| by
      simpa only [Subgroup.coe_normalizerConj_apply, InvMemClass.coe_inv, Algebra.ofId_self,
        AlgHom.mapValue_id, MonoidHom.id_apply] using
        coe_quotientPointsSubgroupContinuousMulEquiv_mapDomain_quotientConjugationEquiv
          K I I m hI.symm x
  have hdet' : LinearMap.det (1 - Derivation.dualCotangentMap φ) =
      LinearMap.det (1 - I.stabilizerAdjointRepresentation (B := K) ⟨m, hm⟩) := by
    refine LinearMap.det_eq_of_comp_eq ((Derivation.cotangentLinearEquiv (R := K)
      (A := H ⧸ I.toIdeal) (B := K)).trans (I.quotientLieEquiv (B := K)).toLinearEquiv) ?_
    rw [LinearMap.comp_sub, LinearMap.sub_comp, Module.End.one_eq_id, Module.End.one_eq_id,
      LinearMap.comp_id, LinearMap.id_comp]
    refine congrArg _ (LinearMap.ext fun x ↦ ?_)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LieEquiv.coe_toLinearEquiv] using
        I.quotientLieEquiv_cotangentLinearEquiv_dualCotangentMap ⟨m, hm⟩ x
  -- carry the contracting automorphism over to the points of the coordinate ring of `N`
  let D' := (e.toMulEquiv.trans D).trans e.symm.toMulEquiv
  have hD'D : Function.Semiconj e D' D := fun x ↦ by simp [D']
  have hD' (x) : Tendsto (fun n : ℕ ↦ D'^[n] x) atTop (𝓝 1) := by
    have h := (map_continuous e.symm).tendsto' 1 1 (map_one e.symm) |>.comp (hD (e x))
    exact h.congr fun n ↦ e.symm_apply_eq.2 ((hD'D.iterate_right n).eq x).symm
  have hφD' : Function.Commute (BialgHom.mapDomain (A := K) φ) D' := fun x ↦ e.injective <| by
    rw [he, hD'D.eq, hD'D.eq, he, hmD.eq]
  have hc : commutatorMap (Subgroup.normalizerConj _ m) =
      ⇑e ∘ commutatorMap (BialgHom.mapDomain (A := K) φ) ∘ ⇑e.symm := funext fun x ↦ by
    simpa using (semiconj_commutatorMap e he (e.symm x)).symm
  rw [← hdet'] at hdet ⊢
  have hhomeo := BialgHom.isHomeomorph_commutatorMap_mapDomain_of_tendsto_iterate hdet hD' hφD'
  have he₁ : ⇑e.toHomeomorph = e := by simp
  have he₂ : ⇑e.toHomeomorph.symm = e.symm := by simp
  rw [hc, ← he₁, ← he₂]
  refine ⟨e.toHomeomorph.isHomeomorph.comp (hhomeo.comp e.toHomeomorph.symm.isHomeomorph),
    fun D₁ hD₁ _ _ μ _ ↦ ?_⟩
  borelize (WithConv (H ⧸ I.toIdeal →ₐ[K] K))
  have : (μ.map e.symm).IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hD'' : ⇑((e.trans D₁).trans e.symm) = D' := funext fun x ↦ by simp [D', hD₁]
  have h := BialgHom.map_commutatorMap_mapDomain_eq_inv_smul_of_tendsto_iterate hdet
    (D := (e.trans D₁).trans e.symm) (by simpa only [hD''] using hD')
    (by simpa only [hD''] using hφD') (μ.map e.symm)
  rw [← he₂, ← Homeomorph.toMeasurableEquiv_symm_coe] at h
  rw [← Homeomorph.toMeasurableEquiv_symm_coe, ← Homeomorph.toMeasurableEquiv_coe]
  exact map_conj_eq_smul_of_map_eq_smul _ hhomeo.continuous.measurable.aemeasurable h

/-- **The commutator map of conjugation on a contracted closed subgroup is a homeomorphism.** Let
`N` be the group of rational points of a smooth closed subgroup of `Spec H` over a nonarchimedean
local field, cut out by the Hopf ideal `I`, and let `m` be a rational point that normalizes this
closed subgroup, with `det (1 - Ad(m) | Lie N) ≠ 0`. If the iterates of an automorphism of `N`
commuting with conjugation by `m` contract every element to `1`, then `n ↦ n m n⁻¹ m⁻¹` is a
homeomorphism of `N`. -/
theorem isHomeomorph_commutatorMap_normalizerConj_of_tendsto_iterate {D : N ≃* N}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hmD : Function.Commute (N.normalizerConj m) D) :
    IsHomeomorph (commutatorMap (N.normalizerConj m)) :=
  (I.isHomeomorph_and_map_commutatorMap_normalizerConj hN m hm hdet hD hmD).1

/-- **The commutator map of conjugation on a contracted closed subgroup scales Haar measure by
`|det (1 - Ad(m) | Lie N)|`**: in the situation of
`TauCeti.HopfIdeal.isHomeomorph_commutatorMap_normalizerConj_of_tendsto_iterate`, and if the
contracting automorphism and its inverse are continuous, the image of a Haar measure `μ` on `N`
under `n ↦ n m n⁻¹ m⁻¹` is `|det (1 - Ad(m) | Lie N)|⁻¹ • μ`. -/
theorem map_commutatorMap_normalizerConj_eq_inv_smul_of_tendsto_iterate {D : N ≃ₜ* N}
    (hD : ∀ x, Tendsto (fun n : ℕ ↦ D^[n] x) atTop (𝓝 1))
    (hmD : Function.Commute (N.normalizerConj m) D)
    [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [μ.IsHaarMeasure] :
    μ.map (commutatorMap (N.normalizerConj m)) =
      ((normalizedAbsoluteValue K (LinearMap.det
        (1 - I.stabilizerAdjointRepresentation (B := K) ⟨m, hm⟩)) : ℝ≥0) : ℝ≥0∞)⁻¹ • μ :=
  (I.isHomeomorph_and_map_commutatorMap_normalizerConj hN m hm hdet (D := D.toMulEquiv)
    (by simpa using hD) (by simpa using hmD)).2 D (by simp) _ ‹_› μ ‹_›

end TauCeti.HopfIdeal
