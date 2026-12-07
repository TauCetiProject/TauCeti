/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The Gram operator of a Hermitian metric in a trivialization

Let `E` be a complex vector bundle whose fibres carry real inner products depending continuously
on the base point (`IsContinuousRiemannianBundle`) and invariant under multiplication by `i`, the
real parts of the Hermitian metrics `⟪u, w⟫_ℂ = ⟪u, w⟫ - i ⟪u, i w⟫`
(`Module.Dual.extendRCLike` of `innerₗ`, `TauCeti.conj_extendRCLike_innerₗ`). Read through a
trivialization `t` with model fibre a finite-dimensional complex inner product space `V`, the
Hermitian metric at `x` is the sesquilinear form `(v, w) ↦ ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ` on `V`. This file
represents it by an operator on `V`, its **Gram operator** `G x`:

`⟪v, G x w⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ`,

and shows that `G` can be chosen continuous on the base set of `t`
(`Bundle.Trivialization.exists_continuousOn_inner_apply_eq`). In an orthonormal basis `(bᵢ)` of
`V`, `G x w = ∑ᵢ ⟪t⁻¹ₓ bᵢ, t⁻¹ₓ w⟫_ℂ bᵢ`, whose coefficients are real inner products of
continuous sections of `E` (`ContinuousOn.inner_bundle`).

Any such representing operator has real part the fibre metric,
`re ⟪G x w, v⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫` (`Bundle.Trivialization.re_inner_apply_eq_of_inner_apply_eq`),
and is self-adjoint (`Bundle.Trivialization.isSelfAdjoint_of_inner_apply_eq`). A continuous family
of them is uniformly positive on every compact subset `K` of the base set:
`γ ‖v‖ ^ 2 ≤ re ⟪G x v, v⟫_ℂ` for some `γ > 0` and all `x ∈ K`
(`Bundle.Trivialization.exists_pos_mul_le_re_inner_of_inner_apply_eq`), by compactness of `K`
times the unit sphere of `V`.

The Gram operator turns statements about the Hermitian metric of `E` into statements about
operators on the fixed space `V`. For instance, a fibrewise endomorphism `σ x` of `E` read in the
trivialization as `A x = tₓ ∘ σ x ∘ t⁻¹ₓ` is symmetric for the Hermitian metric exactly when
`G x ∘ A x` is self-adjoint on `V`, and positive exactly when `G x ∘ A x` is.
-/

public section

open Bundle Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {E : B → Type*}
  [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]

/-- **The Gram operator of a Hermitian metric in a trivialization.** Let the fibres of the complex
vector bundle `E` carry real inner products depending continuously on the base point and invariant
under multiplication by `i`, and let `t` be a trivialization whose model fibre `V` is a
finite-dimensional complex inner product space. There is a family of operators `G x` on `V`,
continuous on the base set of `t`, representing the Hermitian metric
`⟪u, w⟫_ℂ = ⟪u, w⟫ - i ⟪u, i w⟫` read through `t`: `⟪v, G x w⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ` for all
`x` in the base set and `v`, `w ∈ V`. -/
theorem exists_continuousOn_inner_apply_eq [IsContinuousRiemannianBundle V E]
    (hE : ∀ x (u w : E x), ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ) :
    ∃ G : B → V →L[ℂ] V, ContinuousOn G t.baseSet ∧ ∀ x ∈ t.baseSet, ∀ v w : V,
      ⟪v, G x w⟫_ℂ =
        Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x v)) (t.symm x w) := by
  set b := stdOrthonormalBasis ℂ V
  -- The coefficient `⟪t⁻¹ₓ bᵢ, t⁻¹ₓ w⟫_ℂ`, as a continuous linear functional of `w`.
  set ℓ : B → _ → V →L[ℂ] ℂ := fun x i ↦ LinearMap.toContinuousLinearMap
    ((Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x (b i)))) ∘ₗ t.symmₗ ℂ x)
  have hℓ {x : B} (hx : x ∈ t.baseSet) (i) (w : V) : ℓ x i w =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x (b i))) (t.symm x w) := by
    simp [ℓ, t.symmₗ_apply hx]
  refine ⟨fun x ↦ ∑ i, (ℓ x i).smulRight (b i), ?_, fun x hx v w ↦ ?_⟩
  · -- The coefficients are real inner products of continuous sections of `E`.
    have hsec (v : V) : ContinuousOn (fun x ↦ (TotalSpace.mk' V x (t.symm x v))) t.baseSet :=
      t.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ mk_mem_prod hx (mem_univ v)
    refine continuousOn_clm_apply.2 fun w ↦ ?_
    simp only [_root_.sum_apply]
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    refine ContinuousOn.congr (f := fun x ↦ ((⟪t.symm x (b i), t.symm x w⟫_ℝ : ℂ) -
        Complex.I * (⟪t.symm x (b i), t.symm x (Complex.I • w)⟫_ℝ : ℂ)) • b i) ?_ fun x hx ↦ ?_
    · exact ((Complex.continuous_ofReal.comp_continuousOn ((hsec (b i)).inner_bundle (hsec w))).sub
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((hsec (b i)).inner_bundle (hsec (Complex.I • w)))))).smul continuousOn_const
    · have hIw : Complex.I • t.symm x w = t.symm x (Complex.I • w) := by
        rw [← t.symmₗ_apply (R := ℂ) hx, ← t.symmₗ_apply (R := ℂ) hx, map_smul]
      rw [ContinuousLinearMap.smulRight_apply, hℓ hx, TauCeti.extendRCLike_innerₗ_apply, hIw]
  · -- `⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ` is the conjugate of `⟪t⁻¹ₓ w, t⁻¹ₓ v⟫_ℂ`, which is complex-linear in
    -- `t⁻¹ₓ v = ∑ᵢ ⟪bᵢ, v⟫ t⁻¹ₓ bᵢ`.
    have hv : t.symm x v = ∑ i, ⟪b i, v⟫_ℂ • t.symm x (b i) := by
      rw [← t.symmₗ_apply (R := ℂ) hx]
      conv_lhs => rw [← b.sum_repr' v]
      simp_rw [map_sum, map_smul, t.symmₗ_apply hx]
    rw [← TauCeti.conj_extendRCLike_innerₗ (hE x) (t.symm x w), hv]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul, inner_conj_symm,
      TauCeti.conj_extendRCLike_innerₗ (hE x), _root_.sum_apply,
      ContinuousLinearMap.smulRight_apply, inner_sum, inner_smul_right, hℓ hx]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [FiniteDimensional ℂ V] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [MemTrivializationAtlas t] in
/-- The real part of the Hermitian metric read through `t` by an operator `G` on `V` is the fibre
metric: if `⟪v, G w⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ` for all `v`, `w`, then
`re ⟪G w, v⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫`. -/
theorem re_inner_apply_eq_of_inner_apply_eq {x : B} {G : V →L[ℂ] V}
    (hG : ∀ v w : V, ⟪v, G w⟫_ℂ =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x v)) (t.symm x w)) (v w : V) :
    RCLike.re ⟪G w, v⟫_ℂ = ⟪t.symm x v, t.symm x w⟫_ℝ := by
  rw [inner_re_symm, hG, RCLike.re_to_complex, TauCeti.re_extendRCLike_innerₗ]

omit [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E] [MemTrivializationAtlas t] in
/-- An operator `G` on `V` representing the Hermitian metric read through `t`,
`⟪v, G w⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ`, is self-adjoint when the fibre metric at `x` is invariant under
multiplication by `i`. -/
theorem isSelfAdjoint_of_inner_apply_eq {x : B}
    (hE : ∀ u w : E x, ⟪Complex.I • u, Complex.I • w⟫_ℝ = ⟪u, w⟫_ℝ) {G : V →L[ℂ] V}
    (hG : ∀ v w : V, ⟪v, G w⟫_ℂ =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x v)) (t.symm x w)) :
    IsSelfAdjoint G :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun v w ↦ by
    rw [ContinuousLinearMap.coe_coe, ← inner_conj_symm, hG, hG,
      TauCeti.conj_extendRCLike_innerₗ hE]

omit [VectorBundle ℝ V E] in
/-- **Uniform positivity of the Gram operator.** If operators `G x` on `V`, continuous on the base
set of `t`, represent the Hermitian metric read through `t`,
`⟪v, G x w⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ w⟫_ℂ`, then they are uniformly positive on every compact subset `K`
of the base set: `γ ‖v‖ ^ 2 ≤ re ⟪G x v, v⟫_ℂ` for some `γ > 0`, all `x ∈ K` and all `v`. -/
theorem exists_pos_mul_le_re_inner_of_inner_apply_eq {G : B → V →L[ℂ] V}
    (hGc : ContinuousOn G t.baseSet) (hG : ∀ x ∈ t.baseSet, ∀ v w : V, ⟪v, G x w⟫_ℂ =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) (t.symm x v)) (t.symm x w))
    {K : Set B} (hK : IsCompact K) (hKt : K ⊆ t.baseSet) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ K, ∀ v : V, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x v, v⟫_ℂ := by
  -- `re ⟪G x v, v⟫_ℂ = ⟪t⁻¹ₓ v, t⁻¹ₓ v⟫` is continuous and positive on `K × S`, `S` the unit
  -- sphere of `V`, so it has a positive lower bound there.
  have hf : ContinuousOn (fun p : B × V ↦ RCLike.re ⟪G p.1 p.2, p.2⟫_ℂ)
      (K ×ˢ Metric.sphere (0 : V) 1) :=
    RCLike.continuous_re.comp_continuousOn ((((hGc.mono hKt).comp continuousOn_fst
      fun (p : B × V) (hp : p ∈ K ×ˢ Metric.sphere (0 : V) 1) ↦ hp.1).clm_apply
        continuousOn_snd).inner continuousOn_snd)
  obtain ⟨γ, hγ, hγK⟩ :=
      (hK.prod (isCompact_sphere (0 : V) 1)).exists_forall_le' hf (a := 0) fun p hp ↦ by
    rw [t.re_inner_apply_eq_of_inner_apply_eq (hG _ (hKt hp.1))]
    exact real_inner_self_pos.2 ((t.symm_apply_ne_zero_iff ℂ (hKt hp.1)).2
      (ne_zero_of_mem_unit_sphere ⟨_, hp.2⟩))
  refine ⟨γ, hγ, fun x hx v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Both sides are quadratic in `v`; rescale `v` to the unit sphere.
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := hγK (x, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hv0.ne']⟩
  simp only [ContinuousLinearMap.map_smul_of_tower, RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← sq, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, inv_pow] at h
  rwa [le_inv_mul_iff₀ (by positivity), mul_comm] at h

end Bundle.Trivialization
