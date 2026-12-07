/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Extend
public import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Complex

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

end Bundle.Trivialization
