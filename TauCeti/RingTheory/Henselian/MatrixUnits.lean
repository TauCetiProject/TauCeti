/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import TauCeti.RingTheory.Idempotents.Lifting.MatrixUnits
import TauCeti.RingTheory.Henselian.Integral

/-!
# Lifting matrix units over a Henselian local ring

Let `A` be a Henselian local ring and `R` an `A`-algebra, not necessarily commutative, that is
integral over `A`, such as a Cayley–Hamilton algebra or a module-finite algebra. Let `f : R → S`
be a surjective map of `A`-algebras whose kernel lies in the Jacobson radical of `R`, such that the
maximal ideal of `A` acts by zero on `S`; for instance `S` may be the radical quotient of `R`, a
finite-dimensional algebra over the residue field. Then complete systems of matrix units in `S`
lift to `R`, and so do block systems: if `S ≅ ∏_b M_{n_b}(k)`, the block idempotents and the matrix
units of every block lift simultaneously.

Idempotents lift along `f` by the Henselian property, one integral element at a time
(`Function.Surjective.surjOn_isIdempotentElem_of_henselianRing`), and matrix units lift along any
surjection with kernel in the radical along which idempotents lift
(`CompleteOrthogonalIdempotents.lift_matrixUnits_of_ker_le_jacobson`). The algebra `R` need not be
finitely generated as an `A`-module.

This is the first step in recognising a Cayley–Hamilton algebra with split residually
multiplicity-free determinant as a generalized matrix algebra, and in reconstructing a
representation from a residually absolutely irreducible determinant: the lifted matrix units cut
`R` into blocks whose diagonal corners are matrix algebras over their rank-one corners.

## Main results

* `TauCeti.IsMatrixUnits.lift_of_henselianRing`: complete systems of matrix units lift.
* `CompleteOrthogonalIdempotents.lift_matrixUnits_of_henselianRing`: block systems of matrix
  units lift.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, proof of Theorem 2.22, p. 34.
-/

public section

open IsLocalRing TauCeti

variable {A R S : Type*} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)] [Ring R]
  [Algebra A R] [Algebra.IsIntegral A R] [Ring S] [Algebra A S]
  (hS : ∀ a ∈ maximalIdeal A, algebraMap A S a = 0) {f : R →ₐ[A] S} (hf : Function.Surjective f)
  (hJ : RingHom.ker (f : R →+* S) ≤ Ring.jacobson R)
include hS hf hJ

/-- **Matrix units lift over a Henselian local ring.** Let `A` be a Henselian local ring, `R` an
integral `A`-algebra and `f : R → S` a surjective map of `A`-algebras whose kernel lies in the
Jacobson radical of `R`, such that the maximal ideal of `A` acts by zero on `S`. A complete system
of matrix units in `S` is the image of a complete system of matrix units in `R`. -/
theorem TauCeti.IsMatrixUnits.lift_of_henselianRing {n : Type*} [Fintype n] [DecidableEq n]
    {Ē : n → n → S} (hĒ : IsMatrixUnits Ē) :
    ∃ E : n → n → R, IsMatrixUnits E ∧ ∀ i j, f (E i j) = Ē i j :=
  hĒ.lift_of_ker_le_jacobson (f := (f : R →+* S)) hJ
    (hf.surjOn_isIdempotentElem_of_henselianRing hS)

/-- **Block systems of matrix units lift over a Henselian local ring.** Let `A` be a Henselian
local ring, `R` an integral `A`-algebra and `f : R → S` a surjective map of `A`-algebras whose
kernel lies in the Jacobson radical of `R`, such that the maximal ideal of `A` acts by zero on `S`.
Suppose that for each block `b`, the family `Ē b` satisfies `Ēᵢⱼ Ēₖₗ = δⱼₖ Ēᵢₗ`, and that the block
idempotents `∑ᵢ Ē b i i` form a complete family of orthogonal idempotents, as for the matrix units
of the factors of `S ≅ ∏_b M_{n_b}(k)`. Then `Ē` is the image of a family `E` in `R` with the same
properties. -/
theorem CompleteOrthogonalIdempotents.lift_matrixUnits_of_henselianRing {ι : Type*} [Fintype ι]
    {n : ι → Type*} [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)] {Ē : (b : ι) → n b → n b → S}
    (hc : CompleteOrthogonalIdempotents fun b ↦ ∑ i, Ē b i i)
    (hĒ : ∀ b i j k l, Ē b i j * Ē b k l = if j = k then Ē b i l else 0) :
    ∃ E : (b : ι) → n b → n b → R, CompleteOrthogonalIdempotents (fun b ↦ ∑ i, E b i i) ∧
      (∀ b i j k l, E b i j * E b k l = if j = k then E b i l else 0) ∧
      ∀ b i j, f (E b i j) = Ē b i j :=
  hc.lift_matrixUnits_of_ker_le_jacobson (f := (f : R →+* S)) hJ
    (hf.surjOn_isIdempotentElem_of_henselianRing hS) hĒ
