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

Let `r` be the real Weil homomorphism in the Galois form of the L-group.
Write `A` for the extension of its restriction to the complex points
of the split Deligne torus, followed by inclusion of the dual group.
A real point has coordinates `(z, star z)`. The involution uses
the diagonal complex point `(i, i)` at a square root of minus one.

The two calculations below need the interchange of coordinates by
`r j` only on the diagonal and at `(-1, 1)`. Changing the square root
conjugates the answer by a point in the image of the torus, hence by
an element of the connected dual group in the application.

See LanglandsParametersAndPacketsDictionary §3.4 and
Buzzard–Gee, Lemma 2.3.2 (arXiv:1009.0785).
-/

public section

noncomputable section

open TauCeti.ClassFieldTheory WeilGroupReal

namespace TauCeti.Langlands

section

variable {H : Type*} [MulOne H]
  (A : ℂˣ × ℂˣ →* H) (r : WeilGroupReal →* H)

/-- The Buzzard–Gee element with the two torus coordinates written separately. -/
def realInvolution (i : ℂˣ) : H := A (i, i) * r j

/-- Interchanging the factors of the split torus leaves the element unchanged. -/
theorem realInvolution_swap (i : ℂˣ) :
    realInvolution (A.comp MulEquiv.prodComm.toMonoidHom) r i = realInvolution A r i := by
  rfl

/-- The diagonal is the base change of the real diagonal cocharacter. -/
theorem realInvolution_diagonal
    (B : WithConv (DeligneTorus.S →ₐ[ℝ] ℂ) →* H) (i : ℂˣ) :
    realInvolution (B.comp (DeligneTorus.complexSplitting ℂ).symm.toMonoidHom) r i =
      B (DeligneTorus.diagonal ℂ i) * r j := by
  rw [realInvolution, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← DeligneTorus.complexSplitting_diagonal i, MulEquiv.symm_apply_apply]

/-- Compatibility with homomorphisms of the ambient group. -/
theorem map_realInvolution {Q : Type*} [MulOne Q] (f : H →* Q) (i : ℂˣ) :
    f (realInvolution A r i) = realInvolution (f.comp A) (f.comp r) i :=
  map_mul f _ _

/-- Under a projection killing the torus, the element lies over the image of `j`. -/
theorem realInvolution_projection {Q : Type*} [MulOneClass Q] (q : H →* Q)
    (hq : q.comp A = 1) (i : ℂˣ) :
    q (realInvolution A r i) = q (r j) := by
  rw [map_realInvolution, hq, realInvolution, one_apply, one_mul]
  rfl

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
theorem realInvolution_neg (i : ℂˣ) (hs : r j * A (-1, 1) = A (1, -1) * r j) :
    A (-1, 1) * realInvolution A r i = realInvolution A r (-i) * A (-1, 1) := by
  rw [realInvolution, realInvolution, mul_assoc (A (-i, -i)), hs,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  simp

/-- Any two choices give conjugate values, with conjugator in the
torus image. This uses only equality of the two squares. -/
theorem exists_mul_realInvolution_eq {i i' : ℂˣ} (hi : i ^ 2 = i' ^ 2)
    (hs : r j * A (-1, 1) = A (1, -1) * r j) :
    ∃ t, A t * realInvolution A r i = realInvolution A r i' * A t := by
  have he : (i' : ℂ) ^ 2 = (i : ℂ) ^ 2 := congrArg Units.val hi.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · rw [show i' = i from Units.ext h]
    exact ⟨1, by simp⟩
  · rw [show i' = -i from Units.ext h]
    exact ⟨(-1, 1), realInvolution_neg A r i hs⟩

end TauCeti.Langlands
