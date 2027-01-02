/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Examples
public import TauCeti.Topology.CategoryTheory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import TauCeti.Topology.CategoryTheory.ComposableArrows

/-!
# The topological nerve of a pair groupoid

For a topological space `X`, `TauCeti.PairGroupoid.nerveHomeomorph` identifies strings of `n`
arrows in `Codiscrete X` with their `n + 1` vertices in the product topology. Under this
homeomorphism, simplicial restriction reindexes the vertices along the simplex map
(`TauCeti.PairGroupoid.nerveHomeomorph_map_apply`).
-/

public noncomputable section

open CategoryTheory Opposite Topology
open scoped Simplicial

namespace TauCeti.PairGroupoid

variable {X : Type*} [TopologicalSpace X]

/-- A string of `n` arrows in a pair groupoid is determined by its `n + 1` vertices. -/
def nerveHomeomorph (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ComposableArrows (Codiscrete X) n ≃ₜ (Fin (n + 1) → X) where
  toEquiv := Codiscrete.equivFun
  continuous_toFun := continuous_pi fun i ↦
    ((objectHomeomorph X).continuous.comp
      (ComposableArrows.continuous_obj IsTopologicalGroupoid.continuous_source i)).congr
        fun F ↦ objectHomeomorph_apply X (F.obj i)
  continuous_invFun := ComposableArrows.continuous_iff.mpr fun i j _ ↦ by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    refine ((continuous_apply j).prodMk (continuous_apply i)).congr fun x ↦ ?_
    rw [Function.comp_apply, arrowHomeomorph_apply, ComposableArrows.totalArrow_def]
    -- The inverse of `Codiscrete.equivFun` builds the string with objects `⟨x i⟩`.
    rfl

@[simp]
theorem nerveHomeomorph_apply (n : ℕ) (F : ComposableArrows (Codiscrete X) n) (i : Fin (n + 1)) :
    nerveHomeomorph X n F i = (F.obj i).as := (rfl)

@[simp]
theorem nerveHomeomorph_symm_obj (n : ℕ) (x : Fin (n + 1) → X) (i : Fin (n + 1)) :
    (((nerveHomeomorph X n).symm x).obj i).as = x i := (rfl)

/-- Two strings of arrows in a pair groupoid agree once their vertices do. -/
theorem composableArrows_ext {n : ℕ} {F H : ComposableArrows (Codiscrete X) n}
    (h : ∀ i, (F.obj i).as = (H.obj i).as) : F = H :=
  (nerveHomeomorph X n).injective (funext h)

/-- Simplicial restriction reindexes the vertices of a string along the simplex map. -/
theorem nerveHomeomorph_map_apply {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (F : (topologicalNerve (Codiscrete X)) _⦋n⦌) (i : Fin (m + 1)) :
    nerveHomeomorph X m ((topologicalNerve (Codiscrete X)).map f.op F) i =
      nerveHomeomorph X n F (f.toOrderHom i) :=
  (nerveHomeomorph_apply m _ _).trans <|
    (congrArg Codiscrete.as (CategoryTheory.nerve.map_obj f F i)).trans
      (nerveHomeomorph_apply n _ _).symm

end TauCeti.PairGroupoid
