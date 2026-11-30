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

An isotopy starting at a homeomorphism onto a finite-dimensional boundaryless manifold,
with onto slices, induces an ambient isotopy. Its endpoints are therefore ambient isotopic.
The level-preserving total map is a homeomorphism: extend the time parameter to the real line
using the endpoint maps, apply invariance of domain there, and restrict back to the unit interval.
See Hatcher, *Algebraic Topology*, Theorem 2B.3, for invariance of domain.

## Main definitions

* `TauCeti.Isotopy.totalMap`: the level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))`.
* `TauCeti.AmbientIsotopy.ofIsotopy`: the ambient isotopy induced by an isotopy whose
  total map is a homeomorphism.

## Main results

* `TauCeti.Isotopy.isEmbedding_totalMap`: for an isotopy starting at a homeomorphism `f₀` onto a
  finite-dimensional boundaryless manifold, the total map is an embedding.
* `TauCeti.Isotopy.isHomeomorph_totalMap`: with onto slices it is a homeomorphism.
* `TauCeti.Isotopy.ambientIsotopic_of_surjective`: the endpoints of such an isotopy are
  ambient isotopic.
-/

public noncomputable section

open Function Module Set Topology unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy (f₀ : C(X, Y)) f₁)

namespace Isotopy

/-- The level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` of an isotopy starting at a
homeomorphism `f₀`. -/
def totalMap : C(I × Y, I × Y) where
  toFun p := (p.1, F (p.1, f₀.symm p.2))
  continuous_toFun := continuous_fst.prodMk (F.continuous.comp (by fun_prop))

@[simp]
theorem totalMap_apply (p : I × Y) : F.totalMap f₀ p = (p.1, F (p.1, f₀.symm p.2)) := (rfl)

/-- The level-preserving total map is injective, since every time slice is. -/
theorem injective_totalMap : Injective (F.totalMap f₀) := by
  rintro ⟨t, y⟩ ⟨t', y'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact Prod.ext rfl (f₀.symm.injective ((F.isEmbedding_apply t).injective h))

/-- Onto time slices give a surjective level-preserving total map. -/
theorem surjective_totalMap (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    Surjective (F.totalMap f₀) := by
  rintro ⟨t, y⟩
  obtain ⟨x, hx⟩ := hF t y
  exact ⟨(t, f₀ x), by simpa using hx⟩

end Isotopy

namespace AmbientIsotopy

variable (htotal : IsHomeomorph (F.totalMap f₀))

/-- An isotopy starting at a homeomorphism induces an ambient isotopy if its
level-preserving total map is a homeomorphism. -/
def ofIsotopy : AmbientIsotopy Y where
  toFun p := F (p.1, f₀.symm p.2)
  continuous_toFun := F.continuous.comp (by fun_prop)
  isHomeomorph_total' := htotal
  map_zero_left' := fun y ↦ by simp

@[simp]
theorem ofIsotopy_apply (p : I × Y) :
    (ofIsotopy f₀ F htotal).toContinuousMap p = F (p.1, f₀.symm p.2) := by
  rfl

/-- The total map of the induced ambient isotopy is the total map of the isotopy. -/
@[simp]
theorem totalMap_ofIsotopy : (ofIsotopy f₀ F htotal).totalMap = F.totalMap f₀ :=
  ContinuousMap.ext fun p ↦ by simp

/-- The ambient isotopy traced by an isotopy carries its starting map to its endpoint. -/
theorem final_ofIsotopy_apply (x : X) : (ofIsotopy f₀ F htotal).final (f₀ x) = f₁ x := by
  simp

end AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E Y]

include E in
/-- For an isotopy starting at a homeomorphism `f₀` onto a finite-dimensional boundaryless
manifold, the level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` is an embedding. -/
theorem Isotopy.isEmbedding_totalMap (F : Isotopy (f₀ : C(X, Y)) f₁) :
    IsEmbedding (F.totalMap f₀) := by
  -- Extend the total map to `ℝ × Y` by keeping the endpoint maps constant outside `[0, 1]`.
  -- The extension is an open embedding by invariance of domain; restrict it back to `I × Y`.
  let l (p : I × Y) : ℝ × Y := ((p.1 : ℝ), p.2)
  let t (r : ℝ) : I := projIcc (0 : ℝ) 1 zero_le_one r
  let Q (p : ℝ × Y) : ℝ × Y := (p.1, (F.totalMap f₀ (t p.1, p.2)).2)
  have hQ : Continuous Q := continuous_fst.prodMk (continuous_snd.comp
    ((F.totalMap f₀).continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      continuous_snd)))
  have hinj : Injective Q := by
    rintro ⟨s, y⟩ ⟨s', y'⟩ h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    have h' : F.totalMap f₀ (t s, y) = F.totalMap f₀ (t s, y') := Prod.ext rfl he
    exact Prod.ext rfl (Prod.ext_iff.1 (F.injective_totalMap f₀ h')).2
  -- `ModelProd ℝ E` is a type synonym for `ℝ × E`; re-type the product charts so that
  -- invariance of domain applies with model `ℝ × E`, whose finrank matches by `rfl`.
  let : ChartedSpace (ℝ × E) (ℝ × Y) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ E) (ℝ × Y))
  have hQemb := hQ.isOpenEmbedding_of_injective (E := ℝ × E) (F := ℝ × E) hinj rfl
  have hl : IsEmbedding l := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hcomp : l ∘ F.totalMap f₀ = Q ∘ l := by
    funext p
    have ht : t p.1 = p.1 := projIcc_of_mem zero_le_one p.1.property
    simp [l, Q, ht]
  exact hl.of_comp_iff.1 (by rw [hcomp]; exact hQemb.isEmbedding.comp hl)

include E in
/-- For an isotopy starting at a homeomorphism `f₀` onto a finite-dimensional boundaryless
manifold, with onto slices, the level-preserving total map is a homeomorphism. -/
theorem Isotopy.isHomeomorph_totalMap (F : Isotopy (f₀ : C(X, Y)) f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    IsHomeomorph (F.totalMap f₀) :=
  ((F.isEmbedding_totalMap (E := E) f₀).toHomeomorphOfSurjective
    (F.surjective_totalMap f₀ hF)).isHomeomorph

include E in
/-- An isotopy starting at a homeomorphism `f₀` onto a finite-dimensional boundaryless manifold,
through onto slices, witnesses that its endpoints are ambient isotopic. -/
theorem Isotopy.ambientIsotopic_of_surjective (F : Isotopy (f₀ : C(X, Y)) f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    AmbientIsotopic (f₀ : C(X, Y)) f₁ := by
  have htotal := F.isHomeomorph_totalMap (E := E) f₀ hF
  refine ambientIsotopic_def.2 ⟨AmbientIsotopy.ofIsotopy f₀ F htotal, ?_⟩
  ext x
  exact AmbientIsotopy.final_ofIsotopy_apply f₀ F htotal x

end TauCeti
