/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.DoubleAlong.Basic

/-!
# Maps of doubles

A continuous map of pairs defines a continuous map on the doubles. A homeomorphism carrying
the distinguished subset onto the distinguished subset gives a homeomorphism of doubles.
-/

public noncomputable section

open Set

namespace TauCeti.DoubleAlong

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}

/-- A continuous map of pairs acts on the double by the same map on both sheets. -/
def mapPair (f : C(X, Y)) (hf : MapsTo f A B) : C(DoubleAlong A, DoubleAlong B) :=
  desc A ((inl B).comp f) ((inr B).comp f) fun a ↦ (inl_eq_inr_iff B).2 ⟨rfl, hf a.property⟩

/-- The map on the double restricts to the given map on the first sheet. -/
@[simp]
theorem mapPair_inl (f : C(X, Y)) (hf : MapsTo f A B) (x : X) :
    mapPair f hf (inl A x) = inl B (f x) :=
  desc_inl A _ _ _ x

/-- The map on the double restricts to the given map on the second sheet. -/
@[simp]
theorem mapPair_inr (f : C(X, Y)) (hf : MapsTo f A B) (x : X) :
    mapPair f hf (inr A x) = inr B (f x) :=
  desc_inr A _ _ _ x

/-- Folding the sheets commutes with the map on the double. -/
@[simp]
theorem fold_mapPair (f : C(X, Y)) (hf : MapsTo f A B) (z : DoubleAlong A) :
    fold B (mapPair f hf z) = f (fold A z) := by
  induction z using DoubleAlong.induction_on <;> simp

/-- A homeomorphism of pairs gives a homeomorphism of the actual quotient doubles. -/
def mapPairHomeomorph (f : X ≃ₜ Y) (hf : ∀ x, f x ∈ B ↔ x ∈ A) :
    DoubleAlong A ≃ₜ DoubleAlong B := by
  let g : C(X, Y) := ⟨f, f.continuous⟩
  let k : C(Y, X) := ⟨f.symm, f.symm.continuous⟩
  have hg : MapsTo g A B := fun x hx ↦ (hf x).2 hx
  have hk : MapsTo k B A := fun y hy ↦ (hf (f.symm y)).1 (by simpa using hy)
  refine {
    toFun := mapPair g hg
    invFun := mapPair k hk
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (mapPair g hg).continuous
    continuous_invFun := (mapPair k hk).continuous }
  · intro z
    induction z using DoubleAlong.induction_on with
    | hl x =>
      exact (congrArg (mapPair k hk) (mapPair_inl g hg x)).trans
        ((mapPair_inl k hk (g x)).trans (congrArg (inl A) (f.symm_apply_apply x)))
    | hr x =>
      exact (congrArg (mapPair k hk) (mapPair_inr g hg x)).trans
        ((mapPair_inr k hk (g x)).trans (congrArg (inr A) (f.symm_apply_apply x)))
  · intro z
    induction z using DoubleAlong.induction_on with
    | hl y =>
      exact (congrArg (mapPair g hg) (mapPair_inl k hk y)).trans
        ((mapPair_inl g hg (k y)).trans (congrArg (inl B) (f.apply_symm_apply y)))
    | hr y =>
      exact (congrArg (mapPair g hg) (mapPair_inr k hk y)).trans
        ((mapPair_inr g hg (k y)).trans (congrArg (inr B) (f.apply_symm_apply y)))

/-- The forward continuous map of the homeomorphism is the map of the two quotient sheets. -/
theorem mapPairHomeomorph_toContinuousMap (f : X ≃ₜ Y) (hf : ∀ x, f x ∈ B ↔ x ∈ A) :
    (⟨mapPairHomeomorph f hf, (mapPairHomeomorph f hf).continuous⟩ :
      C(DoubleAlong A, DoubleAlong B)) =
      mapPair (⟨f, f.continuous⟩ : C(X, Y)) (fun x hx ↦ (hf x).2 hx) := (rfl)

end TauCeti.DoubleAlong
