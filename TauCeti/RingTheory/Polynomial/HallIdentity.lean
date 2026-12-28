/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.AdjoinRoot.Card
import TauCeti.RingTheory.DedekindDomain.HallIdentity

/-!
# Hall's identity over a polynomial ring

Let `F` be a field with `q` elements and `f` an irreducible polynomial over `F` of degree `d`. The
residue field `F[X] ⧸ (f)` has `q ^ d` elements, so Hall's identity over the principal ideal domain
`F[X]` (`Irreducible.sum_inv_natCard_linearEquiv`) is a formula in `q` and `d`.

## Main result

* `Irreducible.sum_inv_natCard_linearEquiv_polynomial`: the inverse automorphism counts of the
  modules `∏ i, F[X] ⧸ (f ^ μ i)`, over the partitions `μ` of `n`, have sum
  `q ^ (d (n choose 2)) / ∏_{i=1}^{n} (q ^ (d i) - 1)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Lemma 1.10.9.
-/

public section

open Finset Polynomial

/-- **Hall's identity over `F[X]`**, Stanley's Lemma 1.10.9 in length `n`: over a field `F` with `q`
elements, for an irreducible polynomial `f` of degree `d`, the modules `∏ i, F[X] ⧸ (f ^ μ i)`, one
for each partition `μ` of `n`, satisfy
`∑ 1 / |Aut| = q ^ (d (n choose 2)) / ∏_{i=1}^{n} (q ^ (d i) - 1)`. -/
theorem Irreducible.sum_inv_natCard_linearEquiv_polynomial {F : Type*} [Field F] [Finite F]
    {f : F[X]} (hf : Irreducible f) (n : ℕ) :
    ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, F[X] ⧸ Ideal.span {f ^ μ.parts.toList.get i}) ≃ₗ[F[X]]
          Π i : Fin μ.parts.toList.length, F[X] ⧸ Ideal.span {f ^ μ.parts.toList.get i}) : ℚ)⁻¹ =
      (Nat.card F : ℚ) ^ (f.natDegree * n.choose 2) /
        ∏ i ∈ range n, ((Nat.card F : ℚ) ^ (f.natDegree * (i + 1)) - 1) := by
  have hcard : Nat.card (F[X] ⧸ Ideal.span {f}) = Nat.card F ^ f.natDegree :=
    (Nat.card_congr (quotientSpanAlgEquivAdjoinRoot f).toEquiv).trans
      (AdjoinRoot.natCard_eq_pow_natDegree (leadingCoeff_ne_zero.mpr hf.ne_zero).isUnit)
  have : Finite (F[X] ⧸ Ideal.span {f}) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ Nat.card_pos.ne')
  rw [hf.sum_inv_natCard_linearEquiv, hcard]
  simp only [Nat.cast_pow, pow_mul]
