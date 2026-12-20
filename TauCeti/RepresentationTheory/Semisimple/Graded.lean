/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimple graded representations

Let `ρ` be a representation of a monoid `G` on a vector space `V` with a basis `b`, and give each
vector of `b` an integral weight. If each `ρ g` sends a vector of weight `m` into the span of the
vectors of weight at least `m`, then the graded representation of `ρ` keeps only the components of
weight `m`. This file proves that each finite-dimensional representation has a basis and weights
with a semisimple graded representation.

The proof is an induction on the dimension. If `ρ` is not semisimple, then it has a stable subspace
without a stable complement. Bases of this subspace and of the quotient give a basis of `V`, and a
shift of the weights puts the subspace in larger weights.

## Main declarations

* `Representation.IsSemisimpleGraded`: `σ` is the graded representation of `ρ` for a basis with
  weights, and it is semisimple.
* `Representation.exists_isSemisimpleGraded`: each finite-dimensional representation has a
  semisimple graded representation.
-/

public section

namespace Representation

universe u

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- `σ` is the graded representation of `ρ` for the basis `b` with the weights `w`, and it is
semisimple. -/
structure IsSemisimpleGraded (ρ σ : Representation k G V) {ι : Type*} (b : Module.Basis ι k V)
    (w : ι → ℤ) : Prop where
  /-- The graded representation is semisimple. -/
  isSemisimpleRepresentation : σ.IsSemisimpleRepresentation
  /-- The matrix of `ρ g` is block triangular: `ρ g` does not decrease weights. -/
  blockTriangular (g : G) :
    (b.toMatrix fun j ↦ ρ g (b j)).BlockTriangular (OrderDual.toDual ∘ w)
  /-- The matrix of `σ g` is the block diagonal part of the matrix of `ρ g`. -/
  toMatrix_eq (g : G) : (b.toMatrix fun j ↦ σ g (b j)) =
    (b.toMatrix fun j ↦ ρ g (b j)).blockDiagonalPart w

/-- Graded representations of a stable subspace and of the quotient give a graded representation of
the space. -/
private theorem isSemisimpleGraded_sumQuot {ρ : Representation k G V} {U : Submodule k V}
    (hU : ∀ g, U ≤ U.comap (ρ g)) {ι κ : Type*} {σ : Representation k G U}
    {τ : Representation k G (V ⧸ U)} {b : Module.Basis ι k U} {c : Module.Basis κ k (V ⧸ U)}
    {v : ι → ℤ} {w : κ → ℤ} (h : IsSemisimpleGraded (ρ.subrepresentation U hU) σ b v)
    (h' : IsSemisimpleGraded (ρ.quotient U hU) τ c w) {N : ℤ} (hN : ∀ i j, w j < v i + N) :
    ∃ π : Representation k G V,
      IsSemisimpleGraded ρ π (b.sumQuot c) (Sum.elim (fun i ↦ v i + N) w) := by
  let e : V ≃ₗ[k] U × (V ⧸ U) := (b.sumQuot c).equiv (b.prod c) (_root_.Equiv.refl _)
  let π : Representation k G V := (σ.prod τ).transport e.symm
  have hπ (g : G) (x : V) : π g x = e.symm ((σ.prod τ) g (e x)) :=
    transport_apply _ e.symm g x
  have he (x : U × (V ⧸ U)) : (b.sumQuot c).repr (e.symm x) = (b.prod c).repr x := by
    simp [e]
  have heb (j : ι ⊕ κ) : e (b.sumQuot c j) = b.prod c j :=
    (b.sumQuot c).equiv_apply j (b.prod c) (_root_.Equiv.refl _)
  have := h.isSemisimpleRepresentation
  have := h'.isSemisimpleRepresentation
  have hρ (g : G) (i : ι ⊕ κ) (j : ι) : (b.sumQuot c).repr (ρ g (b.sumQuot c (Sum.inl j))) i =
      Sum.elim (b.repr (ρ.subrepresentation U hU g (b j))) 0 i := by
    rw [Module.Basis.sumQuot_inl]
    rcases i with i | i
    · simpa only [Sum.elim_inl, subrepresentation_apply, LinearMap.restrict_apply] using
        Module.Basis.sumQuot_repr_inl_of_mem b c _ (hU g (b j).property) i
    · simpa only [Sum.elim_inr, Pi.zero_apply] using
        Module.Basis.sumQuot_repr_inr_of_mem b c _ (hU g (b j).property) i
  have hρ' (g : G) (i j : κ) : (b.sumQuot c).repr (ρ g (b.sumQuot c (Sum.inr j))) (Sum.inr i) =
      c.repr (ρ.quotient U hU g (c j)) i := by
    rw [Module.Basis.sumQuot_repr_inr, ← Module.Basis.sumQuot_inr b c j, quotient_apply,
      Submodule.mapQ_apply, Submodule.mkQ_apply]
  have hσ (g : G) (i j : ι ⊕ κ) : (b.sumQuot c).repr (π g (b.sumQuot c j)) i =
      (b.prod c).repr ((σ.prod τ) g (b.prod c j)) i := by rw [hπ, heb, he]
  refine ⟨π, ⟨((σ.prod τ).transportEquiv e.symm).isSemisimpleRepresentation_iff.mp inferInstance,
    fun g ↦ ?_, fun g ↦ ?_⟩⟩
  · rintro (i | i) (j | j) hij
    · rw [Module.Basis.toMatrix_apply, hρ]
      exact h.blockTriangular g (by simpa using hij)
    · exact absurd (OrderDual.toDual_lt_toDual.mp hij) (hN i j).not_gt
    · rw [Module.Basis.toMatrix_apply, hρ, Sum.elim_inr, Pi.zero_apply]
    · rw [Module.Basis.toMatrix_apply, hρ']
      exact h'.blockTriangular g hij
  · ext (i | i) (j | j) <;>
      rw [Matrix.blockDiagonalPart_apply, Module.Basis.toMatrix_apply, hσ]
    · rw [Module.Basis.toMatrix_apply, hρ]
      simpa [Module.Basis.toMatrix_apply, Matrix.blockDiagonalPart_apply] using
        congr_fun₂ (h.toMatrix_eq g) i j
    · simp [(hN i j).ne']
    · simp [(hN j i).ne]
    · rw [Module.Basis.toMatrix_apply, hρ']
      simpa [Module.Basis.toMatrix_apply, Matrix.blockDiagonalPart_apply] using
        congr_fun₂ (h'.toMatrix_eq g) i j

/-- **Each finite-dimensional representation has a semisimple graded representation**, for a basis
with integral weights. -/
theorem exists_isSemisimpleGraded {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) {n : ℕ} (hn : Module.finrank k V = n) :
    ∃ (b : Module.Basis (Fin n) k V) (w : Fin n → ℤ) (σ : Representation k G V),
      IsSemisimpleGraded ρ σ b w := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
  by_cases hρ : ρ.IsSemisimpleRepresentation
  · exact ⟨Module.finBasisOfFinrankEq k V hn, 0, ρ, ⟨hρ, fun g i j hij ↦ absurd hij (lt_irrefl _),
      fun g ↦ by ext i j; simp [Matrix.blockDiagonalPart_apply]⟩⟩
  · obtain ⟨U, hU⟩ : ∃ U : Subrepresentation ρ, ¬ ∃ U', IsCompl U U' := by
      by_contra h
      push Not at h
      exact hρ ⟨h⟩
    have hbot : U.toSubmodule ≠ ⊥ := fun h ↦ hU ⟨⊤, by
      rw [← Subrepresentation.toSubmodule_bot (ρ := ρ), Subrepresentation.toSubmodule_inj] at h
      rw [h]
      exact isCompl_bot_top⟩
    have htop : U.toSubmodule ≠ ⊤ := fun h ↦ hU ⟨⊥, by
      rw [← Subrepresentation.toSubmodule_top (ρ := ρ), Subrepresentation.toSubmodule_inj] at h
      rw [h]
      exact isCompl_top_bot⟩
    have hadd := U.toSubmodule.finrank_quotient_add_finrank
    have h1 : 0 < Module.finrank k U.toSubmodule := Submodule.one_le_finrank_iff.mpr hbot
    have h2 := Submodule.finrank_lt htop
    have hst (g : G) : U.toSubmodule ≤ U.toSubmodule.comap (ρ g) :=
      fun _ hx ↦ U.apply_mem_toSubmodule g hx
    obtain ⟨b, v, σ, hb⟩ := ih _ (hn ▸ h2) (ρ.subrepresentation _ hst) rfl
    obtain ⟨c, w, τ, hc⟩ := ih (Module.finrank k (V ⧸ U.toSubmodule)) (by omega)
      (ρ.quotient _ hst) rfl
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i j, w j < v i + N := by
      obtain ⟨N, hN⟩ := (Set.finite_range fun x : _ × _ ↦ w x.2 - v x.1).bddAbove
      exact ⟨N + 1, fun i j ↦ by have := hN ⟨(i, j), rfl⟩; simp only at this; omega⟩
    obtain ⟨π, hπ⟩ := isSemisimpleGraded_sumQuot hst hb hc hN
    let f : Fin (Module.finrank k U.toSubmodule) ⊕ Fin (Module.finrank k (V ⧸ U.toSubmodule)) ≃
      Fin n := finSumFinEquiv.trans (finCongr (by omega))
    exact ⟨(b.sumQuot c).reindex f, Sum.elim (fun i ↦ v i + N) w ∘ f.symm, π,
      ⟨hπ.isSemisimpleRepresentation,
        fun g i j hij ↦ by
          simpa [Module.Basis.toMatrix_apply] using hπ.blockTriangular g (i := f.symm i) hij,
        fun g ↦ by
          ext i j
          simpa [Module.Basis.toMatrix_apply, Matrix.blockDiagonalPart_apply] using
            congr_fun₂ (hπ.toMatrix_eq g) (f.symm i) (f.symm j)⟩⟩

end Representation
