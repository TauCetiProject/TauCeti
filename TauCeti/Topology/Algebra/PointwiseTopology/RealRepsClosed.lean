/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Closedness of real representations of finitely generated groups

Let `Γ` be a group with generating family `s : S → Γ` (finite or not). The space
`Γ →* GL(Fin n, ℂ)` carries the topology of pointwise convergence (`TauCeti.PointwiseTopology`)
and `GL(Fin n, ℂ)` has the matrix-group topology. Entrywise complex conjugation is a continuous
group homomorphism `conj : GL(Fin n, ℂ) →* GL(Fin n, ℂ)`, and its fixed subgroup `C` is closed.

Because `s` generates `Γ`, a representation `ρ : Γ →* GL(Fin n, ℂ)` has image contained in `C`
exactly when `ρ(s i) ∈ C` for every generator `i`. Hence the set of representations fixed pointwise
by complex conjugation is a finite intersection of preimages of the closed set `C` under the
continuous evaluations `ρ ↦ ρ (s i)`, and is therefore closed.

This is the representation-level closedness statement in `SurfaceGroupCharacterVarieties` §4.2:
the real representations are closed among the complex representations of `Γ` in `GLₙ`. It uses
only the matrix-group topology and the pointwise topology; no scheme point topology is involved.

## Main result

* `TauCeti.PointwiseTopology.isClosed_setOf_conj_fixed_reps`: the set
  `{ρ : Γ →* GL(Fin n, ℂ) | ∀ γ, conj (ρ γ) = ρ γ}` is closed.
-/

public section

noncomputable section

open Matrix Topology
open scoped TauCeti.PointwiseTopology

namespace TauCeti.PointwiseTopology

/-- Entrywise complex conjugation as a group homomorphism of `GL(Fin n, ℂ)`. -/
private def conjHom (n : ℕ) : GL (Fin n) ℂ →* GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ)

/-- The fixed subgroup of entrywise complex conjugation in `GL(Fin n, ℂ)`. -/
private def fixedSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℂ) where
  carrier := {g | conjHom n g = g}
  one_mem' := by
    change conjHom n 1 = 1
    exact map_one _
  mul_mem' := by
    intro a b ha hb
    change conjHom n (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change conjHom n a⁻¹ = a⁻¹
    rw [map_inv, ha]

/-- The fixed subgroup of entrywise complex conjugation is closed in the matrix-group topology. -/
private lemma fixedSubgroup_closed (n : ℕ) :
    IsClosed (fixedSubgroup n : Set (GL (Fin n) ℂ)) := by
  have hcont : Continuous (conjHom n) :=
    Continuous.generalLinearGroup_map (n := Fin n) Complex.continuous_conj
  have h : IsClosed {g : GL (Fin n) ℂ | conjHom n g = g} :=
    isClosed_eq hcont continuous_id
  simpa [fixedSubgroup] using h

/-- Membership in a subgroup is detected on a generating family. -/
private theorem forall_mem_fixedSubgroup_iff_generators {Γ S : Type*} [Group Γ]
    (n : ℕ) (s : S → Γ) (hs : Subgroup.closure (Set.range s) = ⊤)
    (ρ : Γ →* GL (Fin n) ℂ) :
    (∀ γ : Γ, ρ γ ∈ fixedSubgroup n) ↔ ∀ i : S, ρ (s i) ∈ fixedSubgroup n := by
  constructor
  · intro h i
    exact h (s i)
  · intro h γ
    let N : Subgroup Γ := (fixedSubgroup n).comap ρ
    have hN : Subgroup.closure (Set.range s) ≤ N := by
      rw [Subgroup.closure_le]
      rintro x ⟨i, rfl⟩
      exact h i
    have hγ : γ ∈ Subgroup.closure (Set.range s) := by
      rw [hs]
      exact Subgroup.mem_top γ
    exact hN hγ

/-- **Real representations are closed among complex representations.** In the pointwise topology
on `Γ →* GL(Fin n, ℂ)`, the set of representations fixed pointwise by entrywise complex
conjugation is closed. -/
theorem isClosed_setOf_conj_fixed_reps {Γ S : Type*} [Group Γ] (n : ℕ)
    (s : S → Γ) (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsClosed {ρ : Γ →* GL (Fin n) ℂ | ∀ γ : Γ,
      Matrix.GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ) (ρ γ) = ρ γ} := by
  let C := fixedSubgroup n
  have hset : {ρ : Γ →* GL (Fin n) ℂ | ∀ γ : Γ,
        Matrix.GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ) (ρ γ) = ρ γ} =
      ⋂ i : S, {ρ : Γ →* GL (Fin n) ℂ | ρ (s i) ∈ C} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_mem_fixedSubgroup_iff_generators n s hs ρ
  rw [hset]
  exact isClosed_iInter fun i => (fixedSubgroup_closed n).preimage (continuous_eval (s i))

end TauCeti.PointwiseTopology
