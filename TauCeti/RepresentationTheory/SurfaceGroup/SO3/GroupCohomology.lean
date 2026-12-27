/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
public import TauCeti.RepresentationTheory.SurfaceGroup.SO3
import TauCeti.RepresentationTheory.Invariants

/-!
# The deformation cohomology of flat `SO(n)`-connections on a closed surface

A tuple `y = (A₁, B₁, …, A_g, B_g)` of rotations with `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = 1` is the holonomy
`ρ : π → SO(n)`, `a_j ↦ A_j⁻¹`, `b_j ↦ B_j⁻¹`, of a flat `SO(n)`-connection on the closed oriented
surface of genus `g`, whose fundamental group is
`π = S⁺(g, 0) = ⟨a₁, b₁, …, a_g, b_g | a₁⁻¹ b₁⁻¹ a₁ b₁ ⋯ a_g⁻¹ b_g⁻¹ a_g b_g⟩`
(`TauCeti.SurfaceGroup.Orientable g 0`). Composing with the adjoint action
`Ad_R X = R X Rᵀ` of `SO(n)` on its Lie algebra `so(n)`
(`TauCeti.specialOrthogonalAdjointRepresentation`) gives the representation
`so(n)_(Ad ρ)` of `π` (`TauCeti.SpecialOrthogonalDeformation.adjointRepresentation`). Over `ℝ`,
its group cohomology is the deformation cohomology of the connection: `H⁰(π, so(n)_(Ad ρ))`, the
invariants, is the Lie algebra of the centralizer of the holonomy, the one-cocycles
`Z¹(π, so(n)_(Ad ρ))` are the Zariski tangent space of the representation variety `Hom(π, SO(n))`
at `ρ`, and `H¹(π, so(n)_(Ad ρ))` is the tangent space of the moduli of flat connections at a
smooth point.

The invariants are the elements of `so(n)` fixed by the adjoint action of every entry of `y`
(`TauCeti.SpecialOrthogonalDeformation.mem_invariants_adjointRepresentation_iff`). For `n = 3`,
over a field `K` with `2 ≠ 0`, identify `so(3)` with `K³` by the hat map (`TauCeti.soThreeEquiv`).
The adjoint action is then the rotation of `K³`, so the dot product of `K³` is a nondegenerate
invariant form on `so(3)_(Ad ρ)`
(`TauCeti.SpecialOrthogonalDeformation.isInvariantForm_adjointRepresentation_soThreeForm`), and
the dimension formulas for self-dual representations of surface groups give

`dim Z¹(π, so(3)_(Ad ρ)) = 6g - 3 + dim H⁰`, `dim H¹(π, so(3)_(Ad ρ)) = 6g - 6 + 2 dim H⁰`

(`TauCeti.SpecialOrthogonalDeformation.finrank_cocycles₁_adjointRepresentation_add_three`,
`TauCeti.SpecialOrthogonalDeformation.finrank_H1_adjointRepresentation_add_six`).

**The class `w₂ ≠ 0`.** Lift the entries of `y` along the double cover `SU(2) → SO(3)`. The
commutator product of the lift is `1` or `-1`; the tuples whose lifts have commutator product `-1`
form the class `TauCeti.relationSetSO3 (-1) g` of the flat `SO(3)`-bundle with second
Stiefel–Whitney class `w₂ ≠ 0`. For such a tuple the invariants vanish
(`invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3`, in the namespace
`TauCeti.SpecialOrthogonalDeformation`).
Indeed, the rotation of an element `g` of `SU(2)` fixes `u ∈ ℝ³` exactly when `g` commutes with
the traceless Hermitian matrix `pauli u` (`TauCeti.SU2.toSO3_mulVec_eq_self_iff`), and a traceless
matrix commuting with every entry of a lift with commutator product `-1` is zero
(`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`). Hence every flat `SO(3)`-connection
in the class `w₂ ≠ 0` is irreducible in the infinitesimal sense, and

`dim Z¹(π, so(3)_(Ad ρ)) = 6g - 3`, `dim H¹(π, so(3)_(Ad ρ)) = 6g - 6`

(`finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3` and
`finrank_H1_adjointRepresentation_of_mem_relationSetSO3`, in the namespace
`TauCeti.SpecialOrthogonalDeformation`).
This holds without assuming that the stabilizer of `y` in `SO(3)` is trivial: it is a finite
group (`TauCeti.finite_stabilizer_toSO3Tuple`), which may be a Klein four-group
(`TauCeti.exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv`), and a finite group
has zero Lie algebra, in accordance with `H⁰ = 0`. In genus one the formulas give `H¹ = 0` and
`dim Z¹ = 3 = dim SO(3)`: there the deformations of `y` are infinitesimal conjugations.

## Main definitions

* `TauCeti.SpecialOrthogonalDeformation.adjointRepresentation y hy`: the representation
  `so(n)_(Ad ρ)` of `S⁺(g, 0)`, with `a_j` acting by `Ad(A_j⁻¹)` and `b_j` by `Ad(B_j⁻¹)`.

## Main results

All declarations are in the namespace `TauCeti.SpecialOrthogonalDeformation`.

* `mem_invariants_adjointRepresentation_iff`: the invariants are the elements of `so(n)` fixed by
  the adjoint action of every entry of `y`.
* `isInvariantForm_adjointRepresentation_soThreeForm`: the dot product on `so(3)` is invariant.
* `finrank_cocycles₁_adjointRepresentation_add_three`,
  `finrank_H1_adjointRepresentation_add_six`: the dimensions of `Z¹` and `H¹` for `SO(3)`.
* `invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3`: in the class `w₂ ≠ 0` the
  invariants vanish.
* `finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3`,
  `finrank_H1_adjointRepresentation_of_mem_relationSetSO3`: in the class `w₂ ≠ 0`,
  `dim Z¹ = 6g - 3` and `dim H¹ = 6g - 6`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1 (the Zariski tangent space `Z¹(π; 𝔤_(Ad ρ))` and the
  dimension of `H¹`).
* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607, §§2–3 (the obstruction class `w₂` of an `SO(3)`
  representation).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke
  Mathematical Journal 80 (1995), 737–756, §§1–2.
-/

public section

open Matrix LieAlgebra.Orthogonal groupCohomology Module TauCeti.SurfaceGroup
open scoped commutatorElement

namespace TauCeti

namespace SpecialOrthogonalDeformation

section Representation

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {g : ℕ}

/-- **The adjoint representation of the surface group at a flat `SO(n)`-connection.** For a tuple
`y = (A₁, B₁, …, A_g, B_g)` of rotations with `⁅A₁, B₁⁆ ⋯ ⁅A_g, B_g⁆ = 1`, the representation
`so(n)_(Ad ρ)` of `S⁺(g, 0)` in which `a_j` acts by `Ad(A_j⁻¹)` and `b_j` by `Ad(B_j⁻¹)`: the
adjoint representation of the holonomy `ρ : a_j ↦ A_j⁻¹, b_j ↦ B_j⁻¹`. -/
noncomputable def adjointRepresentation
    (y : Fin g → specialOrthogonalGroup n R × specialOrthogonalGroup n R)
    (hy : commutatorProduct g y = 1) : Representation R (Orientable g 0) (so n R) :=
  (specialOrthogonalAdjointRepresentation n R).comp <|
    Orientable.lift (fun j ↦ (y j).1⁻¹) (fun j ↦ (y j).2⁻¹) Fin.elim0 <|
      (orientableWord_inv_eq_commutatorProduct y).trans hy

variable (y : Fin g → specialOrthogonalGroup n R × specialOrthogonalGroup n R)
  (hy : commutatorProduct g y = 1)

/-- The generator `a_j` acts by `Ad(A_j⁻¹)`. -/
@[simp]
theorem adjointRepresentation_a (j : Fin g) :
    adjointRepresentation y hy (Orientable.a g 0 j) =
      specialOrthogonalAdjointRepresentation n R (y j).1⁻¹ := by
  simp [adjointRepresentation]

/-- The generator `b_j` acts by `Ad(B_j⁻¹)`. -/
@[simp]
theorem adjointRepresentation_b (j : Fin g) :
    adjointRepresentation y hy (Orientable.b g 0 j) =
      specialOrthogonalAdjointRepresentation n R (y j).2⁻¹ := by
  simp [adjointRepresentation]

/-- The inverse `a_j⁻¹` acts by `Ad(A_j)`. -/
@[simp]
theorem adjointRepresentation_inv_a (j : Fin g) :
    adjointRepresentation y hy (Orientable.a g 0 j)⁻¹ =
      specialOrthogonalAdjointRepresentation n R (y j).1 := by
  simp [adjointRepresentation]

/-- The inverse `b_j⁻¹` acts by `Ad(B_j)`. -/
@[simp]
theorem adjointRepresentation_inv_b (j : Fin g) :
    adjointRepresentation y hy (Orientable.b g 0 j)⁻¹ =
      specialOrthogonalAdjointRepresentation n R (y j).2 := by
  simp [adjointRepresentation]

/-- **The invariants of `so(n)_(Ad ρ)`** are the elements of `so(n)` fixed by the adjoint action
of every entry of the tuple. -/
theorem mem_invariants_adjointRepresentation_iff (X : so n R) :
    X ∈ (adjointRepresentation y hy).invariants ↔
      ∀ j, specialOrthogonalAdjointRepresentation n R (y j).1 X = X ∧
        specialOrthogonalAdjointRepresentation n R (y j).2 X = X := by
  -- Invariance is tested on the generators `a_j`, `b_j`, and an operator fixes `X` exactly when
  -- its inverse does.
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ (PresentedGroup.closure_range_of _)]
  have hfix (R' : specialOrthogonalGroup n R) :
      specialOrthogonalAdjointRepresentation n R R'⁻¹ X = X ↔
        specialOrthogonalAdjointRepresentation n R R' X = X := by
    rw [Representation.inv_apply_eq_iff, eq_comm]
  simp only [Set.forall_mem_range]
  constructor
  · intro h j
    exact ⟨(hfix _).1 (by simpa [← Orientable.a_def] using h (.a j)),
      (hfix _).1 (by simpa [← Orientable.b_def] using h (.b j))⟩
  · rintro h (j | j | k)
    · simpa [← Orientable.a_def, hfix] using (h j).1
    · simpa [← Orientable.b_def, hfix] using (h j).2
    · exact k.elim0

end Representation

/-! ### The adjoint representation of `SO(3)` -/

section Three

variable {K : Type} [Field K] [NeZero (2 : K)] {g : ℕ}
  (y : Fin g → specialOrthogonalGroup (Fin 3) K × specialOrthogonalGroup (Fin 3) K)
  (hy : commutatorProduct g y = 1)

/-- **The invariants of `so(3)_(Ad ρ)`, in `K³`**: the vectors fixed by every entry of the
tuple. -/
theorem soThreeEquiv_mem_invariants_adjointRepresentation_iff (u : Fin 3 → K) :
    soThreeEquiv K u ∈ (adjointRepresentation y hy).invariants ↔
      ∀ j, ((y j).1 : Matrix (Fin 3) (Fin 3) K) *ᵥ u = u ∧
        ((y j).2 : Matrix (Fin 3) (Fin 3) K) *ᵥ u = u := by
  rw [mem_invariants_adjointRepresentation_iff]
  simp [(soThreeEquiv K).injective.eq_iff]

/-- **The dot product is an invariant form on `so(3)_(Ad ρ)`**: rotations preserve the dot
product of `K³`. -/
theorem isInvariantForm_adjointRepresentation_soThreeForm :
    TauCeti.Representation.IsInvariantForm (adjointRepresentation y hy) (soThreeForm K) :=
  isInvariantForm_specialOrthogonalAdjointRepresentation_soThreeForm.comp _

/-- **The framed dimension for `SO(3)`**:
`dim Z¹(π, so(3)_(Ad ρ)) + 3 = 6g + dim H⁰(π, so(3)_(Ad ρ))`. -/
theorem finrank_cocycles₁_adjointRepresentation_add_three :
    finrank K (cocycles₁ (Rep.of (adjointRepresentation y hy))) + 3 =
      6 * g + finrank K (adjointRepresentation y hy).invariants := by
  have := Representation.finrank_cocycles₁_orientable_add_finrank_of_isInvariantForm
    (adjointRepresentation y hy) (isInvariantForm_adjointRepresentation_soThreeForm y hy)
    nondegenerate_soThreeForm
  rw [finrank_so_three] at this
  omega

/-- **The Euler formula for `SO(3)`**:
`dim H¹(π, so(3)_(Ad ρ)) + 6 = 6g + 2 dim H⁰(π, so(3)_(Ad ρ))`. -/
theorem finrank_H1_adjointRepresentation_add_six :
    finrank K (H1 (Rep.of (adjointRepresentation y hy))) + 6 =
      6 * g + 2 * finrank K (adjointRepresentation y hy).invariants := by
  have := Representation.finrank_H1_orientable_add_two_mul_finrank_of_isInvariantForm
    (adjointRepresentation y hy) (isInvariantForm_adjointRepresentation_soThreeForm y hy)
    nondegenerate_soThreeForm
  rw [finrank_so_three] at this
  omega

end Three

/-! ### The class `w₂ ≠ 0` -/

section SecondStiefelWhitney

variable {g : ℕ} {y : Fin g → specialOrthogonalGroup (Fin 3) ℝ × specialOrthogonalGroup (Fin 3) ℝ}
  (hy : commutatorProduct g y = 1)

/-- **Flat `SO(3)`-connections in the class `w₂ ≠ 0` are infinitesimally irreducible**: if the
lifts of `y` to `SU(2)` have commutator product `-1`, then no nonzero element of `so(3)` is fixed
by the adjoint action of every entry of `y`. -/
theorem invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3
    (h : y ∈ relationSetSO3 (-1) g) :
    (adjointRepresentation y hy).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun X hX ↦ ?_
  obtain ⟨u, rfl⟩ := (soThreeEquiv ℝ).surjective X
  obtain ⟨x, hx, rfl⟩ := mem_relationSetSO3.mp h
  simp only [soThreeEquiv_mem_invariants_adjointRepresentation_iff, toSO3Tuple_apply] at hX
  -- `pauli u` is traceless and commutes with every entry of the lift `x`, so it is zero.
  have hpauli : pauli u = 0 :=
    eq_zero_of_commute_relationSet_of_trace_eq_zero (IsPrimitiveRoot.neg_one 0 (by norm_num)) hx
      (pauli u) (fun j ↦ ⟨(SU2.toSO3_mulVec_eq_self_iff.mp (hX j).1).symm,
        (SU2.toSO3_mulVec_eq_self_iff.mp (hX j).2).symm⟩) (trace_pauli u)
  rw [pauli_injective (hpauli.trans (map_zero pauli).symm), map_zero]

/-- **The framed dimension in the class `w₂ ≠ 0`**: `dim Z¹(π, so(3)_(Ad ρ)) = 6g - 3`. -/
theorem finrank_cocycles₁_adjointRepresentation_of_mem_relationSetSO3
    (h : y ∈ relationSetSO3 (-1) g) :
    finrank ℝ (cocycles₁ (Rep.of (adjointRepresentation y hy))) = 6 * g - 3 := by
  have := finrank_cocycles₁_adjointRepresentation_add_three y hy
  rw [invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3 hy h, finrank_bot] at this
  omega

/-- **The deformation space in the class `w₂ ≠ 0` has dimension `6g - 6`**:
`dim H¹(π, so(3)_(Ad ρ)) = 6g - 6` for every flat `SO(3)`-connection on the bundle with
`w₂ ≠ 0`. -/
theorem finrank_H1_adjointRepresentation_of_mem_relationSetSO3
    (h : y ∈ relationSetSO3 (-1) g) :
    finrank ℝ (H1 (Rep.of (adjointRepresentation y hy))) = 6 * g - 6 := by
  have := finrank_H1_adjointRepresentation_add_six y hy
  rw [invariants_adjointRepresentation_eq_bot_of_mem_relationSetSO3 hy h, finrank_bot] at this
  omega

end SecondStiefelWhitney

end SpecialOrthogonalDeformation

end TauCeti
