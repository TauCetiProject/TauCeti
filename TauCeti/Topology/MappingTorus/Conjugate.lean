/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MappingTorus.Basic

/-!
# Conjugacy invariance of mapping tori

Let `F` be a topological space and `φ, ψ : F ≃ₜ F` homeomorphisms of `F`. If `e : F ≃ₜ F`
intertwines `φ` and `ψ` (`e ∘ φ = ψ ∘ e`), then `e` induces a homeomorphism of mapping tori
`MappingTorus φ ≃ₜ MappingTorus ψ`, with inverse induced by `e⁻¹`. In particular, if
`ψ = e * φ * e⁻¹` is conjugate to `φ`, then the mapping tori `MappingTorus φ` and
`MappingTorus ψ` are homeomorphic.

The forward map is `MappingTorus.map φ ψ e h`; the inverse is `MappingTorus.map ψ φ e.symm h'`,
where `h'` is the reversed semiconjugacy (`e.symm ∘ ψ = φ ∘ e.symm`). The two maps are mutually
inverse by `MappingTorus.map_comp` and `MappingTorus.map_id`, using `e.symm ∘ e = id` and
`e ∘ e.symm = id`.

On mapping-torus classes, the homeomorphism `M_{e φ e⁻¹} → M_φ` (or `M_φ → M_{e φ e⁻¹}`) acts on
representatives by `[x, t] ↦ [e x, t]`; see `homeomorphOfSemiconj_mk`.

## Main results

* `TauCeti.MappingTorus.homeomorphOfSemiconj`: a semiconjugacy by a homeomorphism `e` induces a
  homeomorphism `MappingTorus φ ≃ₜ MappingTorus ψ`.
* `TauCeti.MappingTorus.homeomorphOfConjugate`: `MappingTorus φ ≃ₜ MappingTorus (e * φ * e⁻¹)`.
* `TauCeti.MappingTorus.homeomorphOfSemiconj_mk` and `homeomorphOfConjugate_mk`: their action on
  mapping-torus classes.
-/

public section

noncomputable section

open scoped Topology

namespace TauCeti

namespace MappingTorus

variable {F : Type*} [TopologicalSpace F]

/-- The reverse semiconjugacy induced by a homeomorphism `e` intertwining `φ` and `ψ`. -/
private theorem semiconj_symm (e : F ≃ₜ F) {φ ψ : F ≃ₜ F}
    (h : Function.Semiconj e.toContinuousMap φ ψ) :
    Function.Semiconj e.symm.toContinuousMap ψ φ := by
  intro x
  apply e.injective
  change e (e.symm (ψ x)) = e (φ (e.symm x))
  rw [e.apply_symm_apply]
  simpa using (h (e.symm x)).symm

/-- **Semiconjugacy invariance of mapping tori.** A homeomorphism `e : F ≃ₜ F` intertwining
`φ` and `ψ` (`e ∘ φ = ψ ∘ e`) induces a homeomorphism
`MappingTorus φ ≃ₜ MappingTorus ψ`, sending `[x, t]` to `[e x, t]`. -/
def homeomorphOfSemiconj (e : F ≃ₜ F) {φ ψ : F ≃ₜ F}
    (h : Function.Semiconj e.toContinuousMap φ ψ) :
    MappingTorus φ ≃ₜ MappingTorus ψ where
  toFun := MappingTorus.map φ ψ e.toContinuousMap h
  invFun := MappingTorus.map ψ φ e.symm.toContinuousMap (semiconj_symm e h)
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := MappingTorus.mk_surjective φ z
    simp
  right_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := MappingTorus.mk_surjective ψ z
    simp
  continuous_toFun := (MappingTorus.map φ ψ e.toContinuousMap h).continuous
  continuous_invFun :=
    (MappingTorus.map ψ φ e.symm.toContinuousMap (semiconj_symm e h)).continuous

/-- The semiconjugacy homeomorphism acts on mapping-torus classes by `[x, t] ↦ [e x, t]`. -/
@[simp]
theorem homeomorphOfSemiconj_mk (e : F ≃ₜ F) {φ ψ : F ≃ₜ F}
    (h : Function.Semiconj e.toContinuousMap φ ψ) (x : F) (t : ℝ) :
    homeomorphOfSemiconj e h (MappingTorus.mk φ x t) =
      MappingTorus.mk ψ (e x) t :=
  MappingTorus.map_mk φ ψ e.toContinuousMap h x t

/-- **Conjugacy invariance of mapping tori.** Conjugate monodromies `φ` and `e * φ * e⁻¹` have
homeomorphic mapping tori. -/
def homeomorphOfConjugate (e φ : F ≃ₜ F) :
    MappingTorus φ ≃ₜ MappingTorus (e * φ * e⁻¹) :=
  homeomorphOfSemiconj e (by
    intro x
    simp [Homeomorph.mul_apply])

/-- The conjugacy homeomorphism sends `[x, t]` to `[e x, t]`. -/
@[simp]
theorem homeomorphOfConjugate_mk (e φ : F ≃ₜ F) (x : F) (t : ℝ) :
    homeomorphOfConjugate e φ (MappingTorus.mk φ x t) =
      MappingTorus.mk (e * φ * e⁻¹) (e x) t :=
  homeomorphOfSemiconj_mk e _ x t

end MappingTorus

end TauCeti
