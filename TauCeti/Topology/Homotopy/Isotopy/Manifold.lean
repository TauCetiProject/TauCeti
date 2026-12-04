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
See Hatcher, *Algebraic Topology*, Theorem 2B.3, for invariance of domain. The total map
`TauCeti.Isotopy.totalMap` and the induced ambient isotopy `TauCeti.AmbientIsotopy.ofIsotopy` are
defined in `TauCeti.Topology.Homotopy.Isotopy.Basic`.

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
  (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E Y]

include E in
/-- For an isotopy starting at a homeomorphism `f₀` onto a finite-dimensional boundaryless
manifold, the level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` is an embedding. -/
theorem Isotopy.isEmbedding_totalMap (F : Isotopy f₀.toContinuousMap f₁) :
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
    have h' : F.totalMap f₀ (t s, y) = F.totalMap f₀ (t s, y') := Prod.ext (by simp) he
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
theorem Isotopy.isHomeomorph_totalMap (F : Isotopy f₀.toContinuousMap f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    IsHomeomorph (F.totalMap f₀) :=
  ((F.isEmbedding_totalMap (E := E) f₀).toHomeomorphOfSurjective
    (F.surjective_totalMap f₀ hF)).isHomeomorph

include E in
/-- An isotopy starting at a homeomorphism `f₀` onto a finite-dimensional boundaryless manifold,
through onto slices, witnesses that its endpoints are ambient isotopic. -/
theorem Isotopy.ambientIsotopic_of_surjective (F : Isotopy f₀.toContinuousMap f₁)
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    AmbientIsotopic f₀.toContinuousMap f₁ := by
  have htotal := F.isHomeomorph_totalMap (E := E) f₀ hF
  refine ambientIsotopic_def.2 ⟨AmbientIsotopy.ofIsotopy f₀ F htotal, ?_⟩
  ext x
  exact AmbientIsotopy.final_ofIsotopy_apply f₀ F htotal x

end TauCeti
