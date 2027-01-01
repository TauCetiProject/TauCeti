/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.Induction
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The trace distribution of a normalized parabolic induction of `GL m F`

Let `F` be a nonarchimedean local field, `P = M N` the standard parabolic subgroup of `G = GL m F`
of the block upper triangular matrices for a ranking of the indices, with block diagonal part `M`
and unipotent radical `N`, and `K = GL m 𝒪[F]`. For a finite-dimensional smooth representation `σ`
of `M` over `ℝ` or `ℂ`, a test function `f` on `G` and Haar measures on `G`, `M`, `N` and `K`, the
trace of `f` on the normalized parabolic induction of `σ` is

`μ(K) / (κ(K) μ_M(M ∩ K) μ_N(N ∩ K)) ∫_M δ_P^{1/2}(a) tr σ(a) ∫_K ∫_N f(k⁻¹ a n k) dn dk da`

(`TauCeti.SmoothRep.traceDistribution_normalizedParabolicIndGL_obj`). So this trace vanishes for
every `σ` if the averaged constant term `a ↦ ∫_K ∫_N f(k⁻¹ a n k) dn dk` of `f` vanishes
(`TauCeti.SmoothRep.traceDistribution_normalizedParabolicIndGL_obj_eq_zero`).

## Main results

* `TauCeti.SmoothRep.traceDistribution_normalizedParabolicIndGL_obj`: the formula for the trace.
* `TauCeti.SmoothRep.traceDistribution_normalizedParabolicIndGL_obj_eq_zero`: the trace vanishes if
  the averaged constant term does.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16, equation (16.1.7).
* G. van Dijk, *Computation of certain induced characters of `𝔭`-adic groups*, Math. Ann. 199
  (1972), 229–240.
-/

public section

noncomputable section

open CategoryTheory HeckeRing.GLn LocallyConstant Matrix MeasureTheory Representation Set
  TauCeti.HaarMeasureWithValues ValuativeRel

open scoped Pointwise

namespace TauCeti.SmoothRep

universe u v v' w

variable {m : Type v'} [Fintype m] [DecidableEq m] {α : Type*} [LinearOrder α] {F : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {b : m → α}

variable {𝕜 : Type u} [RCLike 𝕜] (r : 𝕜ˣ) (W : SmoothRep.{max v v' w} 𝕜 (leviSubgroup b F))
  [FiniteDimensional 𝕜 W.obj] [MeasurableSpace (GL m F)] [BorelSpace (GL m F)]

/-- **The trace distribution of a normalized parabolic induction of `GL m F`.** Let `P = M N` be a
standard parabolic subgroup and `K = GL m 𝒪[F]`, and let `σ` be a finite-dimensional smooth
representation of `M`. The trace of a test function `f` on the normalized parabolic induction of `σ`
is, up to a constant depending only on the Haar measures, the integral over `M` of the averaged
constant term `a ↦ ∫_K ∫_N f(k⁻¹ a n k) dn dk` against `δ_P^{1/2} tr σ`. Here `δ_P^{1/2}` is
`TauCeti.blockModulusChar F b r`, for a square root `r` of the order of the residue field; the
formula holds for every unit `r`. -/
theorem traceDistribution_normalizedParabolicIndGL_obj (hG : HasCofinalUnitProOrder 𝕜 (GL m F))
    (μ : Measure (GL m F)) [μ.IsHaarMeasure] (μM : Measure (leviSubgroup b F)) [μM.IsHaarMeasure]
    (μN : Measure (unitriangularSubgroup b F)) [μN.IsHaarMeasure]
    (κ : Measure (integralGL 𝒪[F] F m)) [κ.IsHaarMeasure] (f : compactlySupported 𝕜 (GL m F) 𝕜) :
    ((normalizedParabolicIndGL.{u, v, v', w} 𝕜 b r).obj W).obj.ρ.traceDistribution hG f
        (ofMeasureRCLike 𝕜 μ) =
      ((μ.real (integralGL 𝒪[F] F m) / (κ.real univ *
          (μM.real ((integralGL 𝒪[F] F m).subgroupOf (leviSubgroup b F)) *
            μN.real ((integralGL 𝒪[F] F m).subgroupOf (unitriangularSubgroup b F)))) : ℝ) : 𝕜) *
        ∫ a : leviSubgroup b F,
          blockModulusChar F b r (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) *
            W.obj.ρ.character a *
          μN.averagedConstantTerm κ (f : LocallyConstant (GL m F) 𝕜) a ∂μM := by
  have : CompactSpace (integralGL 𝒪[F] F m) := compactSpace_integralGL_integer F m
  have hPK : (blockTriangularGroup F b : Set (GL m F)) * (integralGL 𝒪[F] F m : Set (GL m F)) =
      univ := by
    refine eq_univ_of_forall fun g ↦ ?_
    obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup 𝒪[F] b g⁻¹
    exact ⟨p⁻¹, inv_mem hp, k⁻¹, inv_mem hk, by simp [← _root_.mul_inv_rev, ← h]⟩
  let X := (normalizedInflationGL.{u, v, v', w} 𝕜 b r).obj W
  have hM (a) : leviProdUnitriangularHomeomorph b F (a, 1) =
      Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a := by
    rw [leviProdUnitriangularHomeomorph_apply, map_one, mul_one]
  have : ((indFunctor.{u, max v v', w} 𝕜 (blockTriangularGroup F b)).obj
      X).obj.ρ.HasFiniteProjectiveInvariants :=
    hasFiniteProjectiveInvariants_indFunctor_obj.{u, max v v', w} X isClosed_blockTriangularGroup
  -- The induction of `X` is that of `W` by `normalizedParabolicIndGL_eq`, which holds by
  -- definition.
  refine (traceDistribution_indFunctor_obj_of_homeomorph.{u, max v v', w}
    (K := integralGL 𝒪[F] F m) X hG isClosed_blockTriangularGroup
    (leviSubgroup_le_normalizer_unitriangularSubgroup F b) (leviProdUnitriangularHomeomorph b F)
    coe_leviProdUnitriangularHomeomorph_apply
    (fun n ↦ normalizedInflationGL_obj_ρ_eq_one_of_mem_unitriangularSubgroup.{u, v, v', w} r W
      (by simp))
    (isOpen_integralGL_integer F m) hPK (fun a n h ↦ ?_) μ μM μN κ f).trans ?_
  · have := leviProjection_mem_integralGL
      (p := leviProdUnitriangularHomeomorph b F (a, n)) (by simpa using h)
    rwa [leviProjection_leviProdUnitriangularHomeomorph] at this
  · refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun a ↦ congrArg (· * _) ?_))
    rw [character, character, hM, normalizedInflationGL_obj_ρ_apply, leviProjection_inclusion]
    -- Inflation and twisting only change the action, so this is a trace on the module `W.obj`.
    exact map_smul (LinearMap.trace 𝕜 W.obj) _ _

/-- **The trace on a parabolically induced representation vanishes if the averaged constant term
does.** If `∫_K ∫_N f(k⁻¹ a n k) dn dk = 0` for every `a` in the Levi subgroup `M` of `P = M N`,
where `K = GL m 𝒪[F]`, then the trace of `f` on the normalized parabolic induction of every
finite-dimensional smooth representation of `M` is zero. -/
theorem traceDistribution_normalizedParabolicIndGL_obj_eq_zero
    (hG : HasCofinalUnitProOrder 𝕜 (GL m F)) (μ : Measure (GL m F)) [μ.IsHaarMeasure]
    (μN : Measure (unitriangularSubgroup b F)) [μN.IsHaarMeasure]
    (κ : Measure (integralGL 𝒪[F] F m)) [κ.IsHaarMeasure] {f : compactlySupported 𝕜 (GL m F) 𝕜}
    (hf : ∀ a ∈ leviSubgroup b F,
      μN.averagedConstantTerm κ (f : LocallyConstant (GL m F) 𝕜) a = 0) :
    ((normalizedParabolicIndGL.{u, v, v', w} 𝕜 b r).obj W).obj.ρ.traceDistribution hG f
      (ofMeasureRCLike 𝕜 μ) = 0 := by
  rw [traceDistribution_normalizedParabolicIndGL_obj r W hG μ Measure.haar μN κ f]
  simp [fun a : leviSubgroup b F ↦ hf a a.property]

end TauCeti.SmoothRep
