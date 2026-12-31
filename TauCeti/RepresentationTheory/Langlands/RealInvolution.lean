/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic

/-!
# The Buzzard–Gee involution of a real parameter on points

Let `r` be an L-algebraic real Weil parameter in the Galois form of the L-group.
Its restriction to `ℂˣ` extends algebraically to the complexification of the Deligne
torus with values in the dual group. Write `A` for this extension on complex points
in split coordinates, followed by inclusion into the L-group. Thus for all `z : ℂˣ`,
`r (includeComplex z) = A (z, conj z)`. In particular,
`r (includeComplex (-1)) = A (-1, -1)`.

Conjugation by `r j` interchanges the two factors in `A`, so `r j` commutes with `A (i, i)`.
Since `j ^ 2 = includeComplex (-1)`, the product `A (i, i) * r j` has square one whenever
`i ^ 2 = -1`.

The results here assume the relations needed for each calculation separately.
In particular, for two units with equal squares, interchange at `(-1, 1)` suffices
to give conjugacy by the image of a point of the split torus.

See K. Buzzard and T. Gee, *The conjectural connections between automorphic
representations and Galois representations*, Lemma 2.3.2 (arXiv:1009.0785).
-/

public section

noncomputable section

open TauCeti TauCeti.ClassFieldTheory WeilGroupReal

namespace MonoidHom

section

variable {H : Type*} [MulOne H]
  (A : ℂˣ × ℂˣ →* H) (r : WeilGroupReal →* H)

/-- The element `A (i, i) * r j`. For an L-algebraic real parameter `r` with
algebraic extension `A`, this has square one when `i ^ 2 = -1`. -/
def realInvolution (i : ℂˣ) : H := A (i, i) * r j

theorem realInvolution_def (i : ℂˣ) : realInvolution A r i = A (i, i) * r j :=
  (rfl)

/-- Interchanging the factors of the split torus leaves the element unchanged. -/
@[simp]
theorem realInvolution_comp_prodComm (i : ℂˣ) :
    realInvolution (A.comp ((MulEquiv.prodComm : ℂˣ × ℂˣ ≃* ℂˣ × ℂˣ) : _ →* _)) r i =
      realInvolution A r i := by
  simp only [realInvolution, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    MulEquiv.coe_prodComm, Prod.swap_prod_mk]

/-- For a homomorphism `B` on the complex points of the Deligne torus,
the product can be evaluated directly on the diagonal cocharacter. -/
theorem realInvolution_comp_complexSplitting_symm
    (B : WithConv (DeligneTorus.S →ₐ[ℝ] ℂ) →* H) (i : ℂˣ) :
    realInvolution (B.comp ((DeligneTorus.complexSplitting ℂ).symm : _ →* _)) r i =
      B (DeligneTorus.diagonal ℂ i) * r j := by
  rw [realInvolution, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    ← DeligneTorus.complexSplitting_diagonal i, MulEquiv.symm_apply_apply]

/-- Compatibility with homomorphisms of the ambient group. -/
theorem map_realInvolution {Q : Type*} [MulOne Q] (f : H →* Q) (i : ℂˣ) :
    f (realInvolution A r i) = realInvolution (f.comp A) (f.comp r) i := by
  simp only [realInvolution, map_mul, MonoidHom.comp_apply]

/-- Under a projection killing the torus, the element lies over the image of `j`. -/
theorem map_realInvolution_of_comp_eq_one {Q : Type*} [MulOneClass Q] (q : H →* Q)
    (hq : q.comp A = 1) (i : ℂˣ) :
    q (realInvolution A r i) = q (r j) := by
  rw [map_realInvolution, hq, realInvolution, one_apply, one_mul, MonoidHom.comp_apply]

end

variable {H : Type*} [Monoid H] (A : ℂˣ × ℂˣ →* H) (r : WeilGroupReal →* H)

/-- The relation at minus one and commutation on the diagonal imply
that the element has square one. -/
theorem realInvolution_sq {i : ℂˣ} (hi : i ^ 2 = -1)
    (h : r (includeComplex (-1)) = A (-1, -1)) (hc : Commute (A (i, i)) (r j)) :
    realInvolution A r i ^ 2 = 1 := by
  have he : (i, i) ^ 2 * (-1, -1) = (1 : ℂˣ × ℂˣ) := by
    ext <;> simp [hi]
  rw [realInvolution, hc.mul_pow, ← map_pow, ← map_pow, j_sq, h, ← map_mul, he, map_one]

/-- Intertwining identity for the change of sign, with explicit torus element. -/
theorem mul_realInvolution_eq_realInvolution_neg_mul (i : ℂˣ)
    (hs : r j * A (-1, 1) = A (1, -1) * r j) :
    A (-1, 1) * realInvolution A r i = realInvolution A r (-i) * A (-1, 1) := by
  rw [realInvolution, realInvolution, mul_assoc (A (-i, -i)), hs,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  simp

/-- If the units have equal squares and `r j` interchanges the two sign values,
there is an intertwining element in the torus image. -/
theorem exists_mul_realInvolution_eq {i i' : ℂˣ} (hi : i ^ 2 = i' ^ 2)
    (hs : r j * A (-1, 1) = A (1, -1) * r j) :
    ∃ t, A t * realInvolution A r i = realInvolution A r i' * A t := by
  rcases Units.eq_or_eq_neg_of_sq_eq_sq i' i hi.symm with rfl | h
  · exact ⟨1, by simp⟩
  · rw [h]
    exact ⟨(-1, 1), mul_realInvolution_eq_realInvolution_neg_mul A r i hs⟩

end MonoidHom
