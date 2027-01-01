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
import TauCeti.NumberTheory.LocalField.Haar.ParabolicModulus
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

* `TauCeti.SmoothRep.hasFiniteProjectiveInvariants_normalizedParabolicIndGL_obj`: the normalized
  parabolic induction of a finite-dimensional representation has a trace distribution.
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

/-- The representation `δ_P^{1/2} ⊗ σ` of `P` from which the normalized parabolic induction of `σ`
is smoothly induced. The character is written as in the definition of `normalizedParabolicIndGL`. -/
private abbrev inflation {A : Type u} [CommRing A] (r : Aˣ)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) :
    SmoothRep.{max v v' w} A (blockTriangularGroup F b) :=
  (resFunctor A (continuousLeviProjection b F) ⋙ twist _ (Subgroup.isSmoothCharacter_modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) r)).obj W

/-- In the coordinates `P = M N` an element `a n` acts on `δ_P^{1/2} ⊗ σ` by `δ_P^{1/2}(a) σ(a)`. -/
private theorem inflation_obj_ρ_apply {A : Type u} [CommRing A] (r : Aˣ)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) (a : leviSubgroup b F)
    (n : unitriangularSubgroup b F) :
    (inflation.{u, v, v', w} r W).obj.ρ (leviProdUnitriangularHomeomorph b F (a, n)) =
      (blockModulusChar F b r (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) : A) •
        W.obj.ρ a := by
  have h : blockModulusChar F b r (leviProdUnitriangularHomeomorph b F (a, n)) =
      blockModulusChar F b r (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup a) := by
    rw [leviProdUnitriangularHomeomorph_apply, map_mul,
      Units.blockModulusChar_eq_one_of_mem_unitriangularSubgroup r (p := Subgroup.inclusion _ n)
        n.property, mul_one]
  -- The restriction to `P` acts through the Levi projection, which sends `a n` to `a`.
  have hres : ((resFunctor A (continuousLeviProjection b F)).obj W).obj.ρ
      (leviProdUnitriangularHomeomorph b F (a, n)) = W.obj.ρ a := by
    rw [resFunctor_obj_obj_ρ_apply, continuousLeviProjection_apply,
      leviProjection_leviProdUnitriangularHomeomorph]
  rw [Units.blockModulusChar_def] at h ⊢
  refine LinearMap.ext fun v ↦ (twist_obj_obj_ρ_apply _
    (Subgroup.isSmoothCharacter_modulusChar _ _ _ r)
    ((resFunctor A (continuousLeviProjection b F)).obj W) _ v).trans ?_
  rw [h, hres, Units.smul_def]
  -- Not a rewrite: `v` is typed in the restricted representation, whose module is that of `W`.
  exact (LinearMap.smul_apply _ (W.obj.ρ a) v).symm

/-- The unipotent radical `N` acts trivially on `δ_P^{1/2} ⊗ σ`. -/
private theorem inflation_obj_ρ_apply_one {A : Type u} [CommRing A] (r : Aˣ)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) (n : unitriangularSubgroup b F) :
    (inflation.{u, v, v', w} r W).obj.ρ (leviProdUnitriangularHomeomorph b F (1, n)) = 1 := by
  -- Restriction and twisting only change the action, so `v` is a vector of the module `W.obj`.
  have h (v : W.obj) : ((blockModulusChar F b r
      (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup 1) : A) • W.obj.ρ 1) v = v := by
    simp
  refine LinearMap.ext fun v ↦ ?_
  rw [one_apply_eq_self]
  exact (LinearMap.congr_fun (inflation_obj_ρ_apply r W 1 n) v).trans (h v)

/-- The representation `δ_P^{1/2} ⊗ σ` is finite-dimensional if `σ` is. -/
private theorem finiteDimensional_inflation {A : Type u} [Field A] (r : Aˣ)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) [FiniteDimensional A W.obj] :
    FiniteDimensional A (inflation.{u, v, v', w} r W).obj :=
  -- Restriction and twisting only change the action: both representations have the module `W.obj`.
  inferInstanceAs (FiniteDimensional A W.obj)

/-- Over a field, the normalized parabolic induction of a finite-dimensional smooth representation
of a standard Levi subgroup of `GL m F` has finite projective invariants, so its trace distribution
is defined. -/
instance hasFiniteProjectiveInvariants_normalizedParabolicIndGL_obj {A : Type u} [Field A] (r : Aˣ)
    (W : SmoothRep.{max v v' w} A (leviSubgroup b F)) [FiniteDimensional A W.obj] :
    ((normalizedParabolicIndGL.{u, v, v', w} A b r).obj W).obj.ρ.HasFiniteProjectiveInvariants :=
  have := finiteDimensional_inflation.{u, v, v', w} r W
  hasFiniteProjectiveInvariants_indFunctor_obj.{u, max v v', w} (inflation r W)
    (isClosed_blockTriangularGroup F b)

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
          ∫ k : integralGL 𝒪[F] F m, ∫ n : unitriangularSubgroup b F,
            (f : LocallyConstant (GL m F) 𝕜) ((k : GL m F)⁻¹ * (a * n) * k) ∂μN ∂κ ∂μM := by
  have := finiteDimensional_inflation.{u, v, v', w} r W
  have : CompactSpace (integralGL 𝒪[F] F m) := compactSpace_integralGL_integer F m
  have hPK : (blockTriangularGroup F b : Set (GL m F)) * (integralGL 𝒪[F] F m : Set (GL m F)) =
      univ := by
    refine eq_univ_of_forall fun g ↦ ?_
    obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup b g⁻¹
    exact ⟨p⁻¹, inv_mem hp, k⁻¹, inv_mem hk, by simp [← _root_.mul_inv_rev, ← h]⟩
  have : ((indFunctor.{u, max v v', w} 𝕜 (blockTriangularGroup F b)).obj
      (inflation r W)).obj.ρ.HasFiniteProjectiveInvariants :=
    hasFiniteProjectiveInvariants_normalizedParabolicIndGL_obj.{u, v, v', w} r W
  refine (traceDistribution_indFunctor_obj_of_homeomorph.{u, max v v', w}
    (K := integralGL 𝒪[F] F m) (inflation r W) hG (isClosed_blockTriangularGroup F b)
    (leviSubgroup_le_normalizer_unitriangularSubgroup F b) (leviProdUnitriangularHomeomorph b F)
    coe_leviProdUnitriangularHomeomorph_apply (inflation_obj_ρ_apply_one.{u, v, v', w} r W)
    (isOpen_integralGL_integer F m) hPK (fun a n h ↦ ?_) μ μM μN κ f).trans ?_
  · have := leviProjection_mem_integralGL_integer
      (p := leviProdUnitriangularHomeomorph b F (a, n)) (by simpa using h)
    rwa [leviProjection_leviProdUnitriangularHomeomorph] at this
  · -- Restriction and twisting only change the action, so the trace is that on the module `W.obj`.
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun a ↦ congrArg (· * _)
      ((congrArg (LinearMap.trace 𝕜 W.obj) (inflation_obj_ρ_apply.{u, v, v', w} r W a 1)).trans
        (map_smul _ _ _))))

/-- **The trace on a parabolically induced representation vanishes if the averaged constant term
does.** If `∫_K ∫_N f(k⁻¹ a n k) dn dk = 0` for every `a` in the Levi subgroup `M` of `P = M N`,
where `K = GL m 𝒪[F]`, then the trace of `f` on the normalized parabolic induction of every
finite-dimensional smooth representation of `M` is zero. -/
theorem traceDistribution_normalizedParabolicIndGL_obj_eq_zero
    (hG : HasCofinalUnitProOrder 𝕜 (GL m F)) (μ : Measure (GL m F)) [μ.IsHaarMeasure]
    (μN : Measure (unitriangularSubgroup b F)) [μN.IsHaarMeasure]
    (κ : Measure (integralGL 𝒪[F] F m)) [κ.IsHaarMeasure] {f : compactlySupported 𝕜 (GL m F) 𝕜}
    (hf : ∀ a ∈ leviSubgroup b F, ∫ k : integralGL 𝒪[F] F m, ∫ n : unitriangularSubgroup b F,
      (f : LocallyConstant (GL m F) 𝕜) ((k : GL m F)⁻¹ * (a * n) * k) ∂μN ∂κ = 0) :
    ((normalizedParabolicIndGL.{u, v, v', w} 𝕜 b r).obj W).obj.ρ.traceDistribution hG f
      (ofMeasureRCLike 𝕜 μ) = 0 := by
  have : LocallyCompactSpace (leviSubgroup b F) := isClosed_leviSubgroup.locallyCompactSpace
  rw [traceDistribution_normalizedParabolicIndGL_obj r W hG μ Measure.haar μN κ f]
  simp [fun a : leviSubgroup b F ↦ hf a a.property]

end TauCeti.SmoothRep
