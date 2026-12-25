/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.StandardEtale.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Perturbation
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.ChainRule

/-!
# Transport of standard étale presentations

A continuous `A`-algebra automorphism `θ` of `A⟨T₁, …, T_N⟩` preserving `A⁺⟨T₁, …, T_N⟩` in both
directions carries a standard étale presentation `(N, F, k, π)` of `(C, C⁺)` to the presentation
`(N, θ⁻¹ ∘ F, k, π ∘ θ)` of the same pair. Applied to the perturbation `θ_ε(Tᵢ) = Tᵢ + εᵢ`, this
shows that the images of the variables in a presentation may be moved by a small amount.

## Main definitions

* `TauCeti.Huber.StandardEtalePresentation.compContinuousAlgEquiv`: transport along an automorphism.
* `TauCeti.Huber.StandardEtalePresentation.perturb`: transport along a small perturbation.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996),
  Proposition 1.7.1.
-/

public section

namespace TauCeti.Huber.StandardEtalePresentation

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] {Aplus : Pair A} {ϖ : A}
  {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [Algebra A C] {Cplus : Pair C}

/-- **Transport of a standard étale presentation** along a continuous `A`-algebra automorphism `θ`
of `A⟨T₁, …, T_N⟩` preserving `A⁺⟨T₁, …, T_N⟩` in both directions: the presenting map becomes
`π ∘ θ`, the equations become `θ⁻¹ ∘ F`, and the exponent `k` is unchanged. -/
-- Exposed: the statements of the lemmas in this file need `N` to unfold to `P.N`.
@[expose]
noncomputable def compContinuousAlgEquiv (P : StandardEtalePresentation Aplus ϖ Cplus)
    (θ : tateSeries P.N A ≃A[A] tateSeries P.N A)
    (hθ : ∀ f, θ f ∈ tateSeriesPlus P.N A Aplus.plus ↔ f ∈ tateSeriesPlus P.N A Aplus.plus) :
    StandardEtalePresentation Aplus ϖ Cplus where
  isPseudoUniformizer := P.isPseudoUniformizer
  N := P.N
  F i := θ.symm (P.F i)
  F_mem_plus i := (hθ _).mp <| by
    rw [θ.apply_symm_apply]
    exact P.F_mem_plus i
  k := P.k
  π := P.π.comp θ.toAlgEquiv.toAlgHom
  isQuotientMap_π := P.isQuotientMap_π.comp θ.toHomeomorph.isQuotientMap
  ker_π := by
    have hspan : Ideal.span (Set.range fun i ↦ θ.symm (P.F i)) =
        (Ideal.span (Set.range P.F)).comap θ.toAlgEquiv.toRingEquiv.toRingHom := by
      rw [RingEquiv.toRingHom_eq_coe, ← Ideal.map_symm, Ideal.map_span, ← Set.range_comp]
      rfl
    refine SetLike.ext fun f ↦ ?_
    -- The kernel of `π ∘ θ` is by definition the `θ`-preimage of the kernel of `π`. No lemma
    -- applies to the goal before this is spelled out, because the number of variables of the new
    -- structure appears in the type of `f`.
    change θ f ∈ RingHom.ker (P.π : tateSeries P.N A →+* C) ↔
      f ∈ closure (Ideal.span (Set.range fun i ↦ θ.symm (P.F i)) : Set (tateSeries P.N A))
    rw [P.ker_π, hspan]
    exact Set.ext_iff.mp (θ.preimage_closure (Ideal.span (Set.range P.F) : Set _)) f
  mem_plus_iff c := by
    have h : (tateSeriesPlus P.N A Aplus.plus).map
          (P.π.comp θ.toAlgEquiv.toAlgHom : tateSeries P.N A →+* C) =
        (tateSeriesPlus P.N A Aplus.plus).map (P.π : tateSeries P.N A →+* C) := by
      ext x
      simp only [Subring.mem_map]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨θ f, (hθ f).mpr hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨θ.symm f, (hθ _).mp (by rwa [θ.apply_symm_apply]),
          congrArg P.π (θ.apply_symm_apply f)⟩
    rw [h]
    exact P.mem_plus_iff c
  exists_unit_π_jacobian := by
    obtain ⟨u, hu, hk⟩ := P.exists_unit_π_jacobian
    set G := tateSeries.jacobian fun l ↦ θ.symm (tateSeries.X P.N A l)
    set H := tateSeries.jacobian fun l ↦ θ (tateSeries.X P.N A l)
    have hGH : θ G * H = 1 := by
      have h := tateSeries.jacobian_algHom_comp (φ := θ.toAlgEquiv.toAlgHom) θ.continuous
        fun l ↦ θ.symm (tateSeries.X P.N A l)
      have hX : (fun l ↦ θ.toAlgEquiv.toAlgHom (θ.symm (tateSeries.X P.N A l))) =
          tateSeries.X P.N A := funext fun l ↦ θ.apply_symm_apply _
      beta_reduce at h
      rw [hX, tateSeries.jacobian_X] at h
      exact h.symm
    have hHmem : H ∈ tateSeriesPlus P.N A Aplus.plus :=
      tateSeries.jacobian_mem_tateSeriesPlus fun l ↦
        (hθ _).mpr (tateSeries.X_mem_tateSeriesPlus _ l)
    have hJ : tateSeries.jacobian (fun i ↦ θ.symm (P.F i)) =
        θ.symm (tateSeries.jacobian P.F) * G :=
      tateSeries.jacobian_algHom_comp (φ := θ.symm.toAlgEquiv.toAlgHom) θ.symm.continuous P.F
    let v : Cˣ := Units.mkOfMulEqOne (P.π (θ G)) (P.π H) (by rw [← map_mul, hGH, map_one])
    refine ⟨u * v, ?_, ?_⟩
    · -- Project `Units.val (u * v)` and the fields `π`, `F` of the structure being built, to which
      -- the `simp` lemmas below do not apply yet since the structure is not yet defined.
      change (u : C) * P.π (θ G) =
        P.π (θ (tateSeries.jacobian fun i ↦ θ.symm (P.F i)))
      rw [hJ, map_mul θ, θ.apply_symm_apply, map_mul P.π, hu]
    · have hv : P.π H ∈ Cplus.plus := by
        have h := P.toPairHom.map_mem_plus H
          (by rw [Pair.weighted_plus_one_weight Aplus]; exact hHmem)
        rwa [P.toPairHom_toRingHom] at h
      rw [mul_inv_rev, Units.val_mul, mul_left_comm]
      exact mul_mem hv hk

variable (P : StandardEtalePresentation Aplus ϖ Cplus)

section compContinuousAlgEquiv

variable (θ : tateSeries P.N A ≃A[A] tateSeries P.N A)
  (hθ : ∀ f, θ f ∈ tateSeriesPlus P.N A Aplus.plus ↔ f ∈ tateSeriesPlus P.N A Aplus.plus)

/-- Transport does not change the number of variables. -/
@[simp]
theorem compContinuousAlgEquiv_N : (P.compContinuousAlgEquiv θ hθ).N = P.N :=
  rfl

/-- The transported equations are the images of the original ones under `θ⁻¹`. -/
@[simp]
theorem compContinuousAlgEquiv_F (i : Fin P.N) :
    (P.compContinuousAlgEquiv θ hθ).F i = θ.symm (P.F i) :=
  rfl

/-- Transport does not change the exponent `k`. -/
@[simp]
theorem compContinuousAlgEquiv_k : (P.compContinuousAlgEquiv θ hθ).k = P.k :=
  rfl

/-- The transported presenting map is `π ∘ θ`. -/
@[simp]
theorem compContinuousAlgEquiv_π :
    (P.compContinuousAlgEquiv θ hθ).π = P.π.comp θ.toAlgEquiv.toAlgHom :=
  rfl

/-- The defining ideal of the transported presentation is the preimage of the original one. -/
@[simp]
theorem ideal_compContinuousAlgEquiv :
    (P.compContinuousAlgEquiv θ hθ).ideal = P.ideal.comap θ.toAlgEquiv.toRingEquiv.toRingHom := by
  rw [ideal_def, ideal_def, ← (P.compContinuousAlgEquiv θ hθ).ker_π, ← P.ker_π]
  rfl

end compContinuousAlgEquiv

section Perturb

variable (D : PairOfDefinition A) {ε : Fin P.N → tateSeries P.N A}
  (hε : ∀ i, ε i ∈ weightedNhd (fun _ : Fin P.N ↦ ({1} : Set A)) isWeightFamily_one_weight
    (D.idealImage 1))

/-- **Perturbation of a standard étale presentation**: for `εᵢ ∈ I⟨T⟩`, with `I` the ideal of a
pair of definition of `A`, the images `π(Tᵢ)` of the variables may be replaced by
`π(Tᵢ) + π(εᵢ)`. The equations become `θ_ε⁻¹ ∘ F`, where `θ_ε(Tᵢ) = Tᵢ + εᵢ`. -/
-- Exposed: the statements of the lemmas below need `N` to unfold to `P.N`.
@[expose]
noncomputable def perturb : StandardEtalePresentation Aplus ϖ Cplus :=
  P.compContinuousAlgEquiv (perturbXEquiv D hε) fun _ ↦
    perturbXEquiv_mem_weightedSubring_iff_of_isRingOfIntegralElements D
      Aplus.isRingOfIntegralElements hε

/-- Perturbation does not change the number of variables. -/
@[simp]
theorem perturb_N : (P.perturb D hε).N = P.N :=
  rfl

/-- The perturbed equations are the images of the original ones under `θ_ε⁻¹`. -/
@[simp]
theorem perturb_F (i : Fin P.N) : (P.perturb D hε).F i = (perturbXEquiv D hε).symm (P.F i) :=
  rfl

/-- Perturbation does not change the exponent `k`. -/
@[simp]
theorem perturb_k : (P.perturb D hε).k = P.k :=
  rfl

/-- The perturbed presenting map is `π ∘ θ_ε`. -/
@[simp]
theorem perturb_π :
    (P.perturb D hε).π = P.π.comp (perturbXEquiv D hε).toAlgEquiv.toAlgHom :=
  rfl

/-- The defining ideal of the perturbed presentation is the preimage of the original one. -/
@[simp]
theorem perturb_ideal :
    (P.perturb D hε).ideal =
      P.ideal.comap (perturbXEquiv D hε).toAlgEquiv.toRingEquiv.toRingHom :=
  P.ideal_compContinuousAlgEquiv _ _

/-- The chain rule for the perturbed equations: `J(θ_ε⁻¹ F) = θ_ε⁻¹(J F) * J(θ_ε⁻¹ T)`. -/
theorem jacobianMatrix_perturb_F :
    tateSeries.jacobianMatrix (P.perturb D hε).F =
      (tateSeries.jacobianMatrix P.F).map (perturbXEquiv D hε).symm *
        tateSeries.jacobianMatrix fun l ↦ (perturbXEquiv D hε).symm (tateSeries.X P.N A l) :=
  tateSeries.jacobianMatrix_algHom_comp (φ := (perturbXEquiv D hε).symm.toAlgEquiv.toAlgHom)
    (perturbXEquiv D hε).symm.continuous P.F

/-- The perturbed presentation sends `Tᵢ` to `π(Tᵢ) + π(εᵢ)`. -/
@[simp]
theorem perturb_π_X (i : Fin P.N) :
    (P.perturb D hε).π (tateSeries.X P.N A i) = P.π (tateSeries.X P.N A i) + P.π (ε i) := by
  -- `rw [perturb_π]` cannot fire: the number of variables of `P.perturb D hε` occurs in the type
  -- of `π`, and equals `P.N` only by definition.
  change P.π (perturbXEquiv D hε (tateSeries.X P.N A i)) = _
  rw [coe_perturbXEquiv, tateSeries.X_eq_weightedX, perturbX_weightedX, map_add]

end Perturb

end TauCeti.Huber.StandardEtalePresentation
