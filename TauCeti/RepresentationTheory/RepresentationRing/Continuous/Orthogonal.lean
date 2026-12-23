/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RepresentationRing.Compact
public import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.BlockSubgroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The block subgroups detect the representation ring of the orthogonal group

The orthogonal group `O(n)` is compact, so its representation ring
`TauCeti.contRepRing 𝕜 (Matrix.orthogonalGroup n ℝ)` over `𝕜 = ℝ` or `ℂ` is detected by
characters. Every orthogonal matrix is conjugate in `O(n)` to a block matrix of signs `±1` and plane
rotations, an element of the image of a block embedding
`TauCeti.orthogonalBlockHom e : O(1)^s × SO(2)^r →ₜ* O(n)`
(`TauCeti.exists_mul_orthogonalBlockHom_mul_inv_eq`). Hence a virtual representation of `O(n)`
is determined by its restrictions to the block subgroups `O(1)^s × SO(2)^r`, `s + 2r = n`
(`TauCeti.eq_of_forall_contRepRingRes_orthogonalBlockHom_eq`).

This is how Atiyah and Singer compute the `O(n)`-equivariant index of the Bott class of `ℝⁿ`: the
external product theorem gives its value on each block subgroup from the cases of `O(1)` acting
on `ℝ` and `SO(2)` acting on `ℝ²`, and detection then gives it on `O(n)`. Neither family alone
suffices: the maximal torus `SO(2)^r` of `SO(n)` misses the elements of determinant `-1`, and the
finite group `O(1)^n` of diagonal sign matrices misses the plane rotations by irrational angles, so
it cannot detect `R(O(2))`. Together the block subgroups separate the determinant from the trivial
representation, since the determinant of a block matrix is the product of its `O(1)` signs
(`TauCeti.det_orthogonalBlockHom`).

## Main results

* `TauCeti.eq_of_forall_contRepRingRes_orthogonalBlockHom_eq`: two virtual continuous
  representations of `O(n)` with the same restriction to every block subgroup are equal.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §4, for the reduction from `O(n)` to the subgroups `O(1)^a × SO(2)^b`.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **The block subgroups detect the representation ring of `O(n)`.** Two virtual continuous
representations of the orthogonal group `O(n)` over `ℝ` or `ℂ` are equal as soon as their
restrictions along every block embedding `O(1)^s × SO(2)^r →ₜ* O(n)` agree. -/
theorem eq_of_forall_contRepRingRes_orthogonalBlockHom_eq
    {x y : contRepRing 𝕜 (orthogonalGroup n ℝ)}
    (h : ∀ (s r : ℕ) (e : Fin s ⊕ Fin 2 × Fin r ≃ n),
      contRepRingRes 𝕜 (orthogonalBlockHom e) x = contRepRingRes 𝕜 (orthogonalBlockHom e) y) :
    x = y :=
  eq_of_forall_contRepRingRes_eq (fun i : Σ s r : ℕ, Fin s ⊕ Fin 2 × Fin r ≃ n ↦
      orthogonalBlockHom i.2.2)
    (fun g ↦ by
      obtain ⟨s, r, e, p, c, hg⟩ := exists_mul_orthogonalBlockHom_mul_inv_eq g
      exact ⟨⟨s, r, e⟩, p, c, hg⟩)
    fun i ↦ h i.1 i.2.1 i.2.2

end TauCeti
