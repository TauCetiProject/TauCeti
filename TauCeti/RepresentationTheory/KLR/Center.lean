/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Polynomial.Centralizer.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.InvariantFree
public import Mathlib.Algebra.Central.Defs

/-!
# The centre of the quiver Hecke algebra

The families of polynomials indexed by colour sequences that are invariant under simultaneous
permutation of variables and sequence labels act centrally on the finite-colour quiver Hecke
algebra `Rₙ` through `∑ᵢ fᵢ(y) e(i)`. This file proves that they form the whole centre, and that
`Rₙ` is a free module over them. Both hold over every commutative coefficient ring and for all
parameters; over a nonzero ring, and when there is a colour sequence of length `n`, the rank is
`(n!)²`.

The centre is computed in the faithful polynomial representation: the image of a central element
commutes with the sequence projections, the dots and the crossing components, so it is
multiplication by an invariant family, and faithfulness identifies the element with that family.
Freeness combines the expansion `TauCeti.KLR.QuiverHeckeAlgebra.crossingPolynomialFamilyEquiv`
of the basis theorem, by which every element of `Rₙ` is uniquely `∑_w ψ_(ω w) f_w(y)` for
polynomial families `f_w` and any chosen reduced words `ω w`, with the
freeness of the polynomial families over the invariant families (of rank `n!` over a nonzero
ring when there is a colour sequence of length `n`).

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.instIsCentralInvariantPolynomialFamilies`: the centre of `Rₙ` is
  the invariant polynomial families, as an `Algebra.IsCentral` instance.
* `TauCeti.KLR.QuiverHeckeAlgebra.center_eq_map_invariantPolynomialFamilies`: the central elements
  of `Rₙ` are the images of the invariant families.
* `TauCeti.KLR.QuiverHeckeAlgebra.finrank_invariantPolynomialFamilies`: over a nonzero ring, and
  when there is a colour sequence, `Rₙ` has rank `(n!)²` over its centre.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, §2.3 (the centre of `R(ν)` and the freeness of `R(ν)`
  over it).
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
* The nilHecke analogue is `TauCeti.NilHeckeAlgebra.instIsCentralSymmetricSubalgebra`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial BraidGroup Module

variable {I k : Type*} [Fintype I] [decI : DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- Every central element of the quiver Hecke algebra is the evaluation of an invariant
polynomial family. -/
theorem exists_polynomialFamilyMap_eq_of_mem_center {a : QuiverHeckeAlgebra P n}
    (ha : a ∈ Subalgebra.center k (QuiverHeckeAlgebra P n)) :
    ∃ f ∈ invariantPolynomialFamilies I (Fin n) k, polynomialFamilyMap P n f = a := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  -- The polynomial representation below uses the equality decision of the presented algebra,
  -- while the commutant calculation uses the one of the auxiliary order.
  have hdec : (fun a b : I => LinearOrder.toDecidableEq a b) = decI := Subsingleton.elim _ _
  let ρ := polynomialRepresentation P n P.crossingFactor
    (fun i j _ => P.crossingFactor_mul_rename_swap i j)
  have hc (b : QuiverHeckeAlgebra P n) : Commute (ρ a) (ρ b) :=
    ((commute_iff_eq a b).mpr (Subalgebra.mem_center_iff.mp ha b).symm).map ρ
  have hE (i : Fin n → I) : Commute (ρ a)
      (LinearMap.mulLeft k (Pi.single i (1 : MvPolynomial (Fin n) k))) := by
    convert hc (e i) using 1
    refine LinearMap.ext fun f => ?_
    simp [ρ, ← Pi.single_mul_left]
  have hX (r : Fin n) : Commute (ρ a)
      (LinearMap.mulLeft k (fun _ : Fin n → I => (X r : MvPolynomial (Fin n) k))) := by
    convert hc (y r) using 1
    refine LinearMap.ext fun f => ?_
    simp [ρ, Pi.smul_def, Pi.mul_def]
  have hC (r : Fin (n - 1)) (i : Fin n → I) : Commute (ρ a)
      (polynomialCrossingComponent P.crossingFactor (strand_ne_strandSucc r) i
        (i ∘ Equiv.swap (strand r) (strandSucc r)) (i (strand r)) (i (strandSucc r))) := by
    convert hc (psi r * e i) using 1
    refine LinearMap.ext fun f => ?_
    subst hdec
    simp [ρ, transposition_eq_swap]
  obtain ⟨hT, hf⟩ :=
    (P.commute_mulLeft_single_one_and_const_X_and_polynomialCrossingComponent_all_iff
      (ρ a)).mp
      ⟨fun i => by convert hE i, hX, fun r i => by convert hC r i⟩
  refine ⟨ρ a 1, hf, polynomialRepresentation_injective P n P.crossingFactor
    (fun i j _ => P.crossingFactor_mul_rename_swap i j) ?_⟩
  rw [hT]
  refine LinearMap.ext fun f => ?_
  simp [ρ]

/-- **The centre of the quiver Hecke algebra is the invariant polynomial families**: the
finite-colour quiver Hecke algebra is a central algebra over them, over every commutative ring
and for all parameters. -/
instance instIsCentralInvariantPolynomialFamilies :
    Algebra.IsCentral (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) where
  out a ha := by
    obtain ⟨f, hf, rfl⟩ := exists_polynomialFamilyMap_eq_of_mem_center P n
      (Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp ha))
    exact ⟨⟨f, hf⟩, algebraMap_invariantPolynomialFamilies_apply P n _⟩

/-- The central elements of the quiver Hecke algebra are exactly the evaluations of the
invariant polynomial families. -/
theorem center_eq_map_invariantPolynomialFamilies :
    Subalgebra.center k (QuiverHeckeAlgebra P n) =
      (invariantPolynomialFamilies I (Fin n) k).map (polynomialFamilyMap P n) := by
  ext a
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := exists_polynomialFamilyMap_eq_of_mem_center P n ha
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact polynomialFamilyMap_mem_center hf

/-- The quiver Hecke algebra is a free module over its centre, the invariant polynomial
families. -/
instance : Module.Free (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) :=
  .of_equiv (crossingPolynomialFamilyEquiv P (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord)

/-- **The rank of the quiver Hecke algebra over its centre** is `(n!)²`, over every nonzero
commutative ring, whenever there is a colour sequence of length `n`. -/
@[simp]
theorem finrank_invariantPolynomialFamilies [Nontrivial k] [Nonempty (Fin n → I)] :
    finrank (invariantPolynomialFamilies I (Fin n) k) (QuiverHeckeAlgebra P n) =
      n.factorial ^ 2 := by
  rw [← (crossingPolynomialFamilyEquiv P (permCoxeterSystem n).reducedWord
      (permCoxeterSystem n).isReduced_reducedWord
      (permCoxeterSystem n).wordProd_reducedWord).finrank_eq,
    finrank_pi_fintype, KLR.finrank_invariantPolynomialFamilies]
  simp [Fintype.card_perm, sq]

end TauCeti.KLR.QuiverHeckeAlgebra
