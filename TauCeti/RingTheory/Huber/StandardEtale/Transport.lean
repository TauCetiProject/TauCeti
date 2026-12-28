/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.StandardEtale.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Transport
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
  ker_π := AlgHom.ker_comp_continuousAlgEquiv P.π θ P.ker_π
  mem_plus_iff c := by
    -- `θ` preserves `A⁺⟨T⟩` in both directions, so `π ∘ θ` and `π` map it to the same subring
    have hcomap : (tateSeriesPlus P.N A Aplus.plus).comap
        (θ.toAlgEquiv.toAlgHom : tateSeries P.N A →+* tateSeries P.N A) =
          tateSeriesPlus P.N A Aplus.plus := by
      ext f
      exact hθ f
    have hmap := Subring.map_comap_eq_self_of_surjective
      (f := (θ.toAlgEquiv.toAlgHom : tateSeries P.N A →+* tateSeries P.N A)) θ.surjective
      (tateSeriesPlus P.N A Aplus.plus)
    rw [hcomap] at hmap
    rw [AlgHom.comp_toRingHom, ← Subring.map_map, hmap]
    exact P.mem_plus_iff c
  -- The new unit is `u * π (θ (det J(θ⁻¹ T)))`; its inverse is bounded because the second factor
  -- has the integral inverse `π (det J(θ T))`.
  exists_unit_π_jacobian := by
    obtain ⟨u, hu, hk⟩ := P.exists_unit_π_jacobian
    set G := tateSeries.jacobian fun l ↦ θ.symm (tateSeries.X P.N A l)
    set H := tateSeries.jacobian fun l ↦ θ (tateSeries.X P.N A l)
    have hGH : θ G * H = 1 := tateSeries.apply_jacobian_symm_mul_jacobian θ
    have hHmem : H ∈ tateSeriesPlus P.N A Aplus.plus :=
      tateSeries.jacobian_mem_tateSeriesPlus fun l ↦
        (hθ _).mpr (tateSeries.X_mem_tateSeriesPlus _ l)
    have hJ : tateSeries.jacobian (fun i ↦ θ.symm (P.F i)) =
        θ.symm (tateSeries.jacobian P.F) * G :=
      tateSeries.jacobian_algHom_comp (φ := θ.symm.toAlgEquiv.toAlgHom) θ.symm.continuous P.F
    let v : Cˣ := Units.mkOfMulEqOne (P.π (θ G)) (P.π H) (by rw [← map_mul, hGH, map_one])
    refine ⟨u * v, ?_, ?_⟩
    · simp only [Units.val_mul, v, Units.val_mkOfMulEqOne, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        ContinuousAlgEquiv.coe_toAlgEquiv]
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
  (rfl)

/-- The transported equations are the images of the original ones under `θ⁻¹`. -/
@[simp]
theorem compContinuousAlgEquiv_F (i : Fin P.N) :
    (P.compContinuousAlgEquiv θ hθ).F i = θ.symm (P.F i) :=
  (rfl)

/-- Transport does not change the exponent `k`. -/
@[simp]
theorem compContinuousAlgEquiv_k : (P.compContinuousAlgEquiv θ hθ).k = P.k :=
  (rfl)

/-- The transported presenting map is `π ∘ θ`. -/
theorem compContinuousAlgEquiv_π :
    (P.compContinuousAlgEquiv θ hθ).π = P.π.comp θ.toAlgEquiv.toAlgHom :=
  (rfl)

/-- The transported presenting map sends `f` to `π(θ f)`. -/
@[simp]
theorem compContinuousAlgEquiv_π_apply (f : tateSeries P.N A) :
    (P.compContinuousAlgEquiv θ hθ).π f = P.π (θ f) :=
  (rfl)

/-- The defining ideal of the transported presentation is the preimage of the original one. -/
theorem ideal_compContinuousAlgEquiv :
    (P.compContinuousAlgEquiv θ hθ).ideal = P.ideal.comap θ.toAlgEquiv.toRingEquiv.toRingHom := by
  rw [ideal_def, ideal_def, ← (P.compContinuousAlgEquiv θ hθ).ker_π, ← P.ker_π]
  exact (RingHom.comap_ker (P.π : tateSeries P.N A →+* C)
    θ.toAlgEquiv.toRingEquiv.toRingHom).symm

/-- A series `f` lies in the transported ideal if and only if `θ f` lies in the original one. -/
@[simp]
theorem mem_ideal_compContinuousAlgEquiv {f : tateSeries P.N A} :
    f ∈ (P.compContinuousAlgEquiv θ hθ).ideal ↔ θ f ∈ P.ideal :=
  SetLike.ext_iff.mp (P.ideal_compContinuousAlgEquiv θ hθ) f

/-- The Jacobian determinant of the transported presentation, by the chain rule. -/
theorem jacobian_compContinuousAlgEquiv :
    (P.compContinuousAlgEquiv θ hθ).jacobian =
      θ.symm P.jacobian * tateSeries.jacobian fun l ↦ θ.symm (tateSeries.X P.N A l) := by
  rw [jacobian_def, jacobian_def]
  exact tateSeries.jacobian_algHom_comp (φ := θ.symm.toAlgEquiv.toAlgHom) θ.symm.continuous P.F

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
  (rfl)

/-- The perturbed equations are the images of the original ones under `θ_ε⁻¹`. -/
@[simp]
theorem perturb_F (i : Fin P.N) : (P.perturb D hε).F i = (perturbXEquiv D hε).symm (P.F i) :=
  (rfl)

/-- Perturbation does not change the exponent `k`. -/
@[simp]
theorem perturb_k : (P.perturb D hε).k = P.k :=
  (rfl)

/-- The perturbed presenting map is `π ∘ θ_ε`. -/
theorem perturb_π :
    (P.perturb D hε).π = P.π.comp (perturbXEquiv D hε).toAlgEquiv.toAlgHom :=
  (rfl)

/-- The perturbed presenting map sends `f` to `π(θ_ε f)`. -/
@[simp]
theorem perturb_π_apply (f : tateSeries P.N A) :
    (P.perturb D hε).π f = P.π (perturbXEquiv D hε f) :=
  (rfl)

/-- The defining ideal of the perturbed presentation is the preimage of the original one. -/
theorem ideal_perturb :
    (P.perturb D hε).ideal =
      P.ideal.comap (perturbXEquiv D hε).toAlgEquiv.toRingEquiv.toRingHom :=
  P.ideal_compContinuousAlgEquiv _ _

/-- A series `f` lies in the perturbed ideal if and only if `θ_ε f` lies in the original one. -/
@[simp]
theorem mem_ideal_perturb {f : tateSeries P.N A} :
    f ∈ (P.perturb D hε).ideal ↔ perturbXEquiv D hε f ∈ P.ideal :=
  SetLike.ext_iff.mp (P.ideal_perturb D hε) f

/-- The Jacobian determinant of the perturbed presentation, by the chain rule. -/
theorem jacobian_perturb :
    (P.perturb D hε).jacobian =
      (perturbXEquiv D hε).symm P.jacobian *
        tateSeries.jacobian fun l ↦ (perturbXEquiv D hε).symm (tateSeries.X P.N A l) :=
  P.jacobian_compContinuousAlgEquiv _ _

/-- The chain rule for the perturbed equations: `J(θ_ε⁻¹ F) = θ_ε⁻¹(J F) * J(θ_ε⁻¹ T)`. -/
theorem jacobianMatrix_perturb_F :
    tateSeries.jacobianMatrix (P.perturb D hε).F =
      (tateSeries.jacobianMatrix P.F).map (perturbXEquiv D hε).symm *
        tateSeries.jacobianMatrix fun l ↦ (perturbXEquiv D hε).symm (tateSeries.X P.N A l) :=
  tateSeries.jacobianMatrix_algHom_comp (φ := (perturbXEquiv D hε).symm.toAlgEquiv.toAlgHom)
    (perturbXEquiv D hε).symm.continuous P.F

/-- The perturbed presentation sends `Tᵢ` to `π(Tᵢ) + π(εᵢ)`. -/
theorem perturb_π_X (i : Fin P.N) :
    (P.perturb D hε).π (tateSeries.X P.N A i) = P.π (tateSeries.X P.N A i) + P.π (ε i) := by
  rw [perturb_π_apply, coe_perturbXEquiv, perturbX_tateSeries_X, map_add]

end Perturb

end TauCeti.Huber.StandardEtalePresentation
