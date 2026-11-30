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
-/

public noncomputable section

open Function Module Set Topology unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy (f₀ : C(X, Y)) f₁)

namespace Isotopy

/-- Onto time slices give a surjective level-preserving total map. -/
theorem surjective_totalMap (F : Isotopy (f₀ : C(X, Y)) f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    Surjective fun p : I × Y ↦ (p.1, F (p.1, f₀.symm p.2)) := by
  rintro ⟨t, y⟩
  obtain ⟨x, hx⟩ := hF t y
  exact ⟨(t, f₀ x), by simpa using hx⟩

end Isotopy

namespace AmbientIsotopy

variable (htotal : IsHomeomorph fun p : I × Y ↦ (p.1, F (p.1, f₀.symm p.2)))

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

/-- The ambient isotopy traced by an isotopy carries its starting map to its endpoint. -/
theorem final_ofIsotopy_apply (x : X) : (ofIsotopy f₀ F htotal).final (f₀ x) = f₁ x := by
  simp

end AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E Y]

include E in
/-- The level-preserving total map of an isotopy of a boundaryless manifold is
an embedding. Extend the motion in time by keeping its endpoint maps constant. -/
theorem Isotopy.isEmbedding_totalMap (F : Isotopy (f₀ : C(X, Y)) f₁) :
    IsEmbedding fun p : I × Y ↦ (p.1, F (p.1, f₀.symm p.2)) := by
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
    exact Prod.ext rfl (congrArg (fun s ↦ F (s, f₀.symm p.2)) ht.symm)
  exact hl.of_comp_iff.1 (by rw [hcomp]; exact hQemb.isEmbedding.comp hl)

include E in
/-- For an isotopy of a boundaryless manifold with onto slices, the level-preserving
total map is a homeomorphism. -/
theorem Isotopy.isHomeomorph_totalMap (F : Isotopy (f₀ : C(X, Y)) f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    IsHomeomorph fun p : I × Y ↦ (p.1, F (p.1, f₀.symm p.2)) :=
  ((F.isEmbedding_totalMap (E := E) f₀).toHomeomorphOfSurjective
    (F.surjective_totalMap f₀ hF)).isHomeomorph

include E in
/-- An isotopy of a homeomorphism onto a boundaryless manifold through onto slices
witnesses that its endpoints are ambient isotopic. -/
theorem Isotopy.ambientIsotopic_of_surjective (F : Isotopy (f₀ : C(X, Y)) f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    AmbientIsotopic (f₀ : C(X, Y)) f₁ := by
  have htotal := F.isHomeomorph_totalMap (E := E) f₀ hF
  refine ambientIsotopic_def.2 ⟨AmbientIsotopy.ofIsotopy f₀ F htotal, ?_⟩
  ext x
  exact AmbientIsotopy.final_ofIsotopy_apply f₀ F htotal x

end TauCeti
