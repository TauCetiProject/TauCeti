/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.AmbientIsotopic.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Topology.Order.ProjIcc

/-!
# Isotopies through homeomorphisms on topological manifolds

Extend the isotopy in time by its endpoint maps. The level-preserving map on the product
with the real line is an open embedding by invariance of domain (Hatcher, *Algebraic
Topology*, Theorem 2B.3). Restriction to the unit interval yields a homeomorphism when
all slices are onto.
-/

public noncomputable section

open Function Module Set Topology unitInterval

namespace TauCeti.AmbientIsotopy

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y]

include E in
/-- An isotopy starting at a homeomorphism onto a finite-dimensional boundaryless manifold
with onto slices gives an ambient isotopy of that manifold. -/
def ofIsotopyOnManifold (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)}
    (F : Isotopy (f₀ : C(X, Y)) f₁) (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    AmbientIsotopy Y := by
  let l (p : I × Y) : ℝ × Y := ((p.1 : ℝ), p.2)
  let q (p : I × Y) : I × Y := (p.1, F (p.1, f₀.symm p.2))
  let t (r : ℝ) : I := projIcc (0 : ℝ) 1 zero_le_one r
  let Q (p : ℝ × Y) : ℝ × Y := (p.1, F (t p.1, f₀.symm p.2))
  have hQ : Continuous Q := continuous_fst.prodMk
    (F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (f₀.symm.continuous.comp continuous_snd)))
  have hinj : Injective Q := by
    rintro ⟨s, y⟩ ⟨s', y'⟩ h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    exact Prod.ext rfl (f₀.symm.injective ((F.isEmbedding_apply (t s)).injective he))
  let : ChartedSpace (ℝ × E) (ℝ × Y) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ E) (ℝ × Y))
  have hQemb := hQ.isOpenEmbedding_of_injective (E := ℝ × E) (F := ℝ × E) hinj rfl
  have hl : IsEmbedding l := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hcomp : l ∘ q = Q ∘ l := by
    funext p
    have ht : t p.1 = p.1 := projIcc_of_mem zero_le_one p.1.property
    change ((p.1 : ℝ), F (p.1, f₀.symm p.2)) = ((p.1 : ℝ), F (t p.1, f₀.symm p.2))
    rw [ht]
  have hq : IsEmbedding q := hl.of_comp_iff.1 (hcomp ▸ hQemb.isEmbedding.comp hl)
  have hsurj : Surjective q := by
    rintro ⟨t, y⟩
    obtain ⟨x, hx⟩ := hF t y
    exact ⟨(t, f₀ x), by simpa [q] using hx⟩
  exact
    { toFun := fun p ↦ F (p.1, f₀.symm p.2)
      continuous_toFun := F.continuous.comp (by fun_prop)
      isHomeomorph_total' := (hq.toHomeomorphOfSurjective hsurj).isHomeomorph
      map_zero_left' := fun y ↦ by simp }

include E in
@[simp]
theorem ofIsotopyOnManifold_apply (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)}
    (F : Isotopy (f₀ : C(X, Y)) f₁) (hF : ∀ t, Surjective fun x ↦ F (t, x)) (p : I × Y) :
    (ofIsotopyOnManifold (E := E) f₀ F hF).toContinuousMap p = F (p.1, f₀.symm p.2) := by
  unfold ofIsotopyOnManifold
  rfl

include E in
/-- The ambient isotopy carries the initial homeomorphism to the final embedding. -/
theorem final_ofIsotopyOnManifold_apply (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)}
    (F : Isotopy (f₀ : C(X, Y)) f₁) (hF : ∀ t, Surjective fun x ↦ F (t, x)) (x : X) :
    (ofIsotopyOnManifold (E := E) f₀ F hF).final (f₀ x) = f₁ x := by
  simp

end TauCeti.AmbientIsotopy

namespace TauCeti

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E Y]

include E in
/-- An isotopy of a homeomorphism onto a boundaryless manifold through onto slices
witnesses that its endpoints are ambient isotopic. -/
theorem Isotopy.ambientIsotopic_of_surjective (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)}
    (F : Isotopy (f₀ : C(X, Y)) f₁) (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    AmbientIsotopic (f₀ : C(X, Y)) f₁ := by
  refine ambientIsotopic_def.2 ⟨AmbientIsotopy.ofIsotopyOnManifold (E := E) f₀ F hF, ?_⟩
  ext x
  exact AmbientIsotopy.final_ofIsotopyOnManifold_apply (E := E) f₀ F hF x

end TauCeti
