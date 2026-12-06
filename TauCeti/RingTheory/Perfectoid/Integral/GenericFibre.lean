/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.Integral.TensorProduct

/-!
# Completed period base change and generic-fibre identification

For a morphism `R → S` of nonzero integral perfectoid rings, `TauCeti.PreTilt.tensorWittVectorEquiv`
gives an `R`-algebra isomorphism `R ⊗_{W(R♭)} W(S♭) ≃ₐ[R] S`. Since `S` is `p`-adically complete,
completing this isomorphism at `(p)` yields a natural `R`-algebra isomorphism
`(R ⊗_{W(R♭)} W(S♭))^ ≃ₐ[R] S` (`TauCeti.PreTilt.completedTensorWittVectorEquiv`).

Inverting `p` on both sides — for any `R`-algebra `K` localizing `R` away from `p` and any
`S`-algebra `T` localizing `S` away from `p` compatibly with `K` — produces a natural `K`-algebra
isomorphism `K ⊗[R] (R ⊗_{W(R♭)} W(S♭))^ ≃ₐ[K] T` sending `a ⊗ₜ of (r ⊗ₜ w)` to
`a • algebraMap S T (r • θ_S w)` (`TauCeti.PreTilt.localizationTensorCompletedWittVectorEquiv`).
For `(R, K) = (O_C, ℂ_p)` and `S` a `p`-adic test with `T = S[1/p]`, this is the natural
isomorphism `ℂ_p ⊗_{O_C} P_{O_C}(S♭) ≅ T`.

## Main definitions and results

* `TauCeti.PreTilt.completedTensorWittVectorEquiv`: the `R`-algebra isomorphism
  `(R ⊗_{W(R♭)} W(S♭))^ ≃ₐ[R] S`, with `completedTensorWittVectorEquiv_of_tmul` and naturality
  `completedTensorWittVectorEquiv_comp_map`.
* `TauCeti.PreTilt.localizationTensorCompletedWittVectorEquiv`: the `K`-algebra isomorphism
  `K ⊗[R] (R ⊗_{W(R♭)} W(S♭))^ ≃ₐ[K] T`, with
  `localizationTensorCompletedWittVectorEquiv_tmul_of_tmul` and naturality
  `localizationTensorCompletedWittVectorEquiv_comp_map`.

## References

* `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/GenericFibre.lean`
  (`New.Variety.exists_periodAlg_iso_genericAlg`).
-/

public section

open Ideal _root_.WittVector TauCeti.Perfectoid
open scoped TensorProduct

namespace TauCeti.PreTilt

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p S] [Fact ¬IsUnit (p : R)]
  [Fact ¬IsUnit (p : S)] [Algebra (WittVector p (PreTilt R p)) R]
  [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p))]
  [Algebra (WittVector p (PreTilt R p)) S] [IsScalarTower (WittVector p (PreTilt R p)) R S]

variable (p R S) in
/-- Completing `tensorWittVectorEquiv` at `(p)` identifies the `p`-adic completion of
`R ⊗_{W(R♭)} W(S♭)` with `S` as an `R`-algebra. -/
noncomputable def completedTensorWittVectorEquiv
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S))) :
    AdicCompletion (span {(p : R ⊗[WittVector p (PreTilt R p)] WittVector p (PreTilt S p))})
        (R ⊗[WittVector p (PreTilt R p)] WittVector p (PreTilt S p)) ≃ₐ[R] S :=
  (AdicCompletion.congrₐ (tensorWittVectorEquiv p R S hR hS) (by
    rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
    ((AdicCompletion.ofAlgEquiv (span {(p : S)})).restrictScalars R).symm

/-- `completedTensorWittVectorEquiv` sends the completion image of `r ⊗ₜ w` to `r • θ_S w`. -/
@[simp]
theorem completedTensorWittVectorEquiv_of_tmul
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (r : R) (w : WittVector p (PreTilt S p)) :
    completedTensorWittVectorEquiv p R S hR hS
        (AdicCompletion.of (span {(p : R ⊗[WittVector p (PreTilt R p)] WittVector p (PreTilt S p))})
          _ (r ⊗ₜ w)) =
      r • fontaineTheta S p w := by
  simp [completedTensorWittVectorEquiv]

/-- **Naturality of `completedTensorWittVectorEquiv` in `S`.** -/
theorem completedTensorWittVectorEquiv_comp_map {S' : Type*} [CommRing S'] [Algebra R S']
    [IsIntegralPerfectoid p S'] [Fact ¬IsUnit (p : S')]
    [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p))]
    [Algebra (WittVector p (PreTilt R p)) S'] [IsScalarTower (WittVector p (PreTilt R p)) R S']
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (hS' : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p)) =
      WittVector.map (PreTilt.map p (algebraMap R S')))
    (h : S →ₐ[R] S') :
    (completedTensorWittVectorEquiv p R S' hR hS').toAlgHom.comp
        (AdicCompletion.mapₐ (Algebra.TensorProduct.map (AlgHom.id R R) (mapTiltAlgHom hS hS' h))
          (by simp)) =
      h.comp (completedTensorWittVectorEquiv p R S hR hS).toAlgHom := by
  refine AlgHom.ext fun x ↦
    ((AdicCompletion.ofAlgEquiv (span {(p : S')})).restrictScalars R).injective ?_
  have hof : (AdicCompletion.ofAlgEquiv (span {(p : S')})).restrictScalars R
      (h (completedTensorWittVectorEquiv p R S hR hS x)) =
      AdicCompletion.mapₐ h (I := span {(p : S)}) (I' := span {(p : S')}) (by simp)
        ((AdicCompletion.ofAlgEquiv (span {(p : S)})).restrictScalars R
          (completedTensorWittVectorEquiv p R S hR hS x)) := by
    simp [AdicCompletion.mapₐ_of]
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hof]
  simp only [completedTensorWittVectorEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  simp only [← AlgEquiv.coe_toAlgHom, AdicCompletion.toAlgHom_congrₐ, ← AlgHom.comp_apply,
    AdicCompletion.mapₐ_comp]
  exact AdicCompletion.mapₐ_congr
    (fun z ↦ AlgHom.congr_fun (tensorWittVectorEquiv_comp_map hR hS hS' h) z) x

section Localization

variable {K T : Type*} [CommRing K] [Algebra R K] [IsLocalization.Away (p : R) K]
  [CommRing T] [Algebra R T] [Algebra S T] [Algebra K T]
  [IsScalarTower R S T] [IsScalarTower R K T] [IsLocalization.Away (p : S) T]

variable (p R S K T) in
/-- Inverting `p` identifies `K ⊗[R] (R ⊗_{W(R♭)} W(S♭))^` with `T = S[1/p]` as a `K`-algebra,
for any `R`-algebra `K` localizing `R` away from `p` and compatible `S`-algebra `T` localizing `S`
away from `p`. -/
noncomputable def localizationTensorCompletedWittVectorEquiv
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S))) :
    K ⊗[R] AdicCompletion
        (span {(p : R ⊗[WittVector p (PreTilt R p)] WittVector p (PreTilt S p))})
        (R ⊗[WittVector p (PreTilt R p)] WittVector p (PreTilt S p)) ≃ₐ[K] T :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
      (completedTensorWittVectorEquiv p R S hR hS)).trans
    (AlgEquiv.ofBijective
      (Algebra.TensorProduct.lift (Algebra.ofId K T) (IsScalarTower.toAlgHom R S T)
        fun _ _ ↦ .all _ _)
      (by
        have hloc :
            IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers (p : R))) T := by
          simpa [Algebra.algebraMapSubmonoid_powers] using
            (inferInstance : IsLocalization.Away (p : S) T)
        have hbc :=
          ((Algebra.isLocalization_iff_isPushout (Submonoid.powers (p : R)) K).mp hloc).symm.out
        have heq : (Algebra.TensorProduct.lift (Algebra.ofId K T) (IsScalarTower.toAlgHom R S T)
            fun _ _ ↦ .all _ _).toLinearMap = hbc.equiv.toLinearMap :=
          LinearMap.restrictScalars_injective R <| TensorProduct.ext' fun a s ↦ by
            simp [Algebra.smul_def]
        rw [← AlgHom.coe_toLinearMap, heq]
        exact hbc.equiv.bijective))

/-- `localizationTensorCompletedWittVectorEquiv` sends `a ⊗ₜ of (r ⊗ₜ w)` to
`a • algebraMap S T (r • θ_S w)`. -/
@[simp]
theorem localizationTensorCompletedWittVectorEquiv_tmul_of_tmul
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (a : K) (r : R) (w : WittVector p (PreTilt S p)) :
    localizationTensorCompletedWittVectorEquiv p R S K T hR hS
        (a ⊗ₜ[R] AdicCompletion.of
          (span {(p : R ⊗[WittVector p (PreTilt R p)] WittVector p (PreTilt S p))}) _ (r ⊗ₜ w)) =
      a • algebraMap S T (r • fontaineTheta S p w) := by
  simp [localizationTensorCompletedWittVectorEquiv, Algebra.smul_def]

/-- **Naturality of `localizationTensorCompletedWittVectorEquiv` in `S`.** -/
theorem localizationTensorCompletedWittVectorEquiv_comp_map
    {S' T' : Type*} [CommRing S'] [Algebra R S'] [IsIntegralPerfectoid p S'] [Fact ¬IsUnit (p : S')]
    [Algebra (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p))]
    [Algebra (WittVector p (PreTilt R p)) S'] [IsScalarTower (WittVector p (PreTilt R p)) R S']
    [CommRing T'] [Algebra R T'] [Algebra S' T'] [Algebra K T']
    [IsScalarTower R S' T'] [IsScalarTower R K T'] [IsLocalization.Away (p : S') T']
    (hR : algebraMap (WittVector p (PreTilt R p)) R = fontaineTheta R p)
    (hS : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S p)) =
      WittVector.map (PreTilt.map p (algebraMap R S)))
    (hS' : algebraMap (WittVector p (PreTilt R p)) (WittVector p (PreTilt S' p)) =
      WittVector.map (PreTilt.map p (algebraMap R S')))
    (h : S →ₐ[R] S') (hT : T →ₐ[K] T')
    (hhT : ∀ s : S, hT (algebraMap S T s) = algebraMap S' T' (h s)) :
    (localizationTensorCompletedWittVectorEquiv p R S' K T' hR hS').toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K K)
          (AdicCompletion.mapₐ
            (Algebra.TensorProduct.map (AlgHom.id R R) (mapTiltAlgHom hS hS' h))
            (by simp))) =
      hT.comp (localizationTensorCompletedWittVectorEquiv p R S K T hR hS).toAlgHom := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun a ↦ by
      simp [localizationTensorCompletedWittVectorEquiv])
    (AlgHom.ext fun x ↦ ?_)
  have hnat := AlgHom.congr_fun (completedTensorWittVectorEquiv_comp_map hR hS hS' h) x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hnat
  simp [localizationTensorCompletedWittVectorEquiv, hnat, hhT]

end Localization

end TauCeti.PreTilt
