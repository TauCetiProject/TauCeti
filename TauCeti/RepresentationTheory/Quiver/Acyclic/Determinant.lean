/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Determinants of matrices supported on the paths of an acyclic quiver

On the vertices of an acyclic quiver, "there is a path from `a` to `b`" is a partial order. A square
matrix indexed by the vertices whose `(a, b)` entry vanishes when there is no path from `a` to `b`
is therefore triangular for any linear extension of this order, and its determinant is the product
of its diagonal entries.

Two such matrices occur for the path algebra. If the `(a, b)` entry of `A` counts the arrows
`a ⟶ b`, then `det (1 - r A) = 1` for every scalar `r`: at `r = 1` this is the matrix of the
Euler form, and at `r = q` it is the inverse of the graded Cartan matrix, up to a transpose. The
matrix that counts the paths from `a` to `b` also has determinant one.

## Main results

* `TauCeti.Quiver.IsAcyclic.det_eq_prod_diag`: a matrix supported on the paths of an acyclic quiver
  has the product of its diagonal entries as determinant.
* `TauCeti.Quiver.IsAcyclic.det_one_sub_smul_card_hom`: `det (1 - r A) = 1`.
* `TauCeti.Quiver.IsAcyclic.det_card_path`: the path-counting matrix has determinant one.

## References

* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
-/

public section

namespace TauCeti.Quiver.IsAcyclic

open _root_.Quiver

universe u v

variable {V : Type u} [Quiver.{v} V] [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- **A matrix supported on the paths of an acyclic quiver has the product of its diagonal entries
as determinant**: if the `(a, b)` entry vanishes whenever there is no path from `a` to `b`, the
matrix is triangular for the partial order given by the paths. -/
theorem det_eq_prod_diag (h : Quiver.IsAcyclic V) {M : Matrix V V R}
    (hM : ∀ a b, IsEmpty (Path a b) → M a b = 0) : M.det = ∏ a, M a a := by
  let : PartialOrder V :=
    { le a b := Nonempty (Path b a)
      le_refl _ := ⟨Path.nil⟩
      le_trans _ _ _ := fun ⟨p⟩ ⟨q⟩ ↦ ⟨q.comp p⟩
      le_antisymm _ _ := fun ⟨p⟩ ⟨q⟩ ↦ h.eq_of_paths q p }
  exact Matrix.det_eq_prod_diag_of_apply_eq_zero_of_not_le fun a b hab ↦
    hM a b (not_nonempty_iff.mp hab)

/-- **The determinant of `1 - r A` is one for an acyclic quiver**, where the `(a, b)` entry of `A`
counts the arrows `a ⟶ b`. No finiteness of the arrow types is needed, as `Nat.card` is zero on
infinite types. -/
theorem det_one_sub_smul_card_hom (h : Quiver.IsAcyclic V) (r : R) :
    (1 - r • Matrix.of fun a b : V ↦ (Nat.card (a ⟶ b) : R)).det = 1 := by
  rw [h.det_eq_prod_diag fun a b hab ↦ ?_]
  · have := h.isEmpty_hom_self
    simp
  · have hne : a ≠ b := by
      rintro rfl
      exact hab.false Path.nil
    have : IsEmpty (a ⟶ b) := ⟨fun e ↦ hab.false e.toPath⟩
    simp [hne]

/-- **The path-counting matrix of an acyclic quiver has determinant one.** Infinitely many paths
between two vertices count as zero, by the convention for `Nat.card`. -/
theorem det_card_path (h : Quiver.IsAcyclic V) :
    (Matrix.of fun a b : V ↦ (Nat.card (Path a b) : R)).det = 1 := by
  rw [h.det_eq_prod_diag fun a b hab ↦ by simp]
  simp [h.card_path_self]

end TauCeti.Quiver.IsAcyclic
