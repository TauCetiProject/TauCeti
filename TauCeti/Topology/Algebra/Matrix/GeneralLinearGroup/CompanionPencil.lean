/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.LinearAlgebra.Matrix.Companion.Pencil
import TauCeti.Topology.Algebra.Group.Units.Unipotent

/-!
# The path from a polynomial to its companion pencil

Let `R` be a topological ring with a continuous action of `ℝ`, not necessarily commutative, let `p`
be a polynomial over `R` of degree at most `d`, and let `z : R` be such that `p(z)` is a unit. Then
`diag(1, …, 1, p(z))` is joined to the companion pencil `TauCeti.companionPencil d p z` by a path
of invertible matrices of size `d + 1` (`TauCeti.exists_joined_diagonal_companionPencil`): the two
differ by unipotent factors on either side, and unipotent matrices are joined to the identity.

Applied to an algebra of loops, this replaces an invertible polynomial loop, up to stabilization
and homotopy, by a loop of degree one, which is the linearization step in the proof of Bott
periodicity.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247, §3.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra ℝ R]
  [ContinuousSMul ℝ R]

/-- **Linearization of an invertible polynomial**: if the value `q` at `z` of a polynomial `p` of
degree at most `d` over a topological real algebra is a unit, then the invertible matrix
`diag(1, …, 1, q)` is joined to the companion pencil of `p` at `z` by a path of invertible
matrices. -/
theorem exists_joined_diagonal_companionPencil {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) {z : R}
    {q : Rˣ} (hq : (q : R) = p.eval z) :
    ∃ P : GL (Fin (d + 1)) R, (P : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companionPencil d p z ∧
      Joined (GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ ↦ Rˣ) 1 q)) P := by
  -- The pencil is `L * diag(1, …, 1, q) * V` with `L` and `V` unipotent.
  obtain ⟨L, hL⟩ := isUnit_lastRowTransvection fun k : Fin d ↦ (divX^[d - k] p).eval z
  obtain ⟨V, hV⟩ := isUnit_one_sub_smul_superdiagonalShift (d + 1) z
  have hL₁ : Joined 1 L := Units.joined_one_of_isNilpotent_sub_one <| by
    rw [hL]
    exact isNilpotent_lastRowTransvection_sub_one _
  have hV₁ : Joined 1 V := Units.joined_one_of_isNilpotent_sub_one <| by
    rw [hV]
    exact (isUpperUnitriangular_one_sub_smul_superdiagonalShift _ z).isNilpotent_sub_one
  have hD : (GeneralLinearGroup.diagonal (Fin.snoc (n := d) (α := fun _ ↦ Rˣ) 1 q)).val =
      diagonal (Fin.snoc (n := d) (α := fun _ ↦ R) 1 (p.eval z)) := by
    rw [GeneralLinearGroup.coe_diagonal_apply, ← hq]
    congr 1
    ext i
    induction i using Fin.lastCases <;> simp
  refine ⟨L * GeneralLinearGroup.diagonal (Fin.snoc (α := fun _ ↦ Rˣ) 1 q) * V, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, hL, hV, hD, companionPencil_eq_mul hp]
  · simpa only [one_mul, mul_one] using (hL₁.mul (Joined.refl _)).mul hV₁

end TauCeti
