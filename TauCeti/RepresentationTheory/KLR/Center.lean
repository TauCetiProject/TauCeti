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
Freeness combines the basis theorem, by which every element of `Rₙ` is uniquely
`∑_w ψ_(ω w) f_w(y)` for polynomial families `f_w` and any chosen reduced words `ω w`, with the
freeness of the polynomial families over the invariant families (of rank `n!` over a nonzero
ring when there is a colour sequence of length `n`).

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.instIsCentralInvariantPolynomialFamilies`: the centre of `Rₙ` is
  the invariant polynomial families, as an `Algebra.IsCentral` instance.
* `TauCeti.KLR.QuiverHeckeAlgebra.center_eq_map_invariantPolynomialFamilies`: the central elements
  of `Rₙ` are the images of the invariant families.
* `TauCeti.KLR.QuiverHeckeAlgebra.crossingPolynomialFamilyEquiv`: the expansion
  `∑_w ψ_(ω w) f_w(y)` identifies `n!` copies of the polynomial families with `Rₙ`, linearly over
  the invariant families.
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
    (show Commute a b from (Subalgebra.mem_center_iff.mp ha b).symm).map ρ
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
  refine ⟨ρ a 1, hf, polynomialRepresentation_crossingFactor_injective P n ?_⟩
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

variable {n} (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))

/-- The map sending a family `f` of polynomial families indexed by permutations to
`∑_w ψ_(ω w) f_w(y)`, linear over the invariant polynomial families. -/
private def crossingPolynomialFamilyMap :
    (Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k) →ₗ[
      invariantPolynomialFamilies I (Fin n) k] QuiverHeckeAlgebra P n where
  toFun f := ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (f w)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' z f := by
    rw [RingHom.id_apply, Algebra.smul_def (A := QuiverHeckeAlgebra P n),
      algebraMap_invariantPolynomialFamilies_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Pi.smul_apply, Subalgebra.smul_def, smul_eq_mul, map_mul, ← mul_assoc, ← mul_assoc,
      (Subalgebra.mem_center_iff.mp (polynomialFamilyMap_mem_center z.property) _)]

private theorem crossingPolynomialFamilyMap_apply
    (f : Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k) :
    crossingPolynomialFamilyMap P ω f =
      ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (f w) := (rfl)

variable (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
  (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)

include hω hprod in
private theorem crossingPolynomialFamilyMap_bijective :
    Function.Bijective (crossingPolynomialFamilyMap P ω) := by
  classical
  -- The map sends the product of the monomial bases to the basis of the basis theorem.
  let b := Pi.basis fun _ : Equiv.Perm (Fin n) =>
    Pi.basis fun _ : Fin n → I => MvPolynomial.basisMonomials (Fin n) k
  let e : (Σ _ : Equiv.Perm (Fin n), Σ _ : Fin n → I, Fin n →₀ ℕ) ≃
      Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) :=
    (Equiv.sigmaEquivProd _ _).trans
      (Equiv.prodCongr (.refl _) ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)))
  have h : (crossingPolynomialFamilyMap P ω).restrictScalars k =
      (b.equiv (basisOfReducedWords P n ω hω hprod) e).toLinearMap := by
    refine b.ext fun x => ?_
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, basisOfReducedWords_apply,
      LinearMap.restrictScalars_apply, crossingPolynomialFamilyMap_apply,
      Finset.sum_eq_single x.1 (fun w _ hw => by simp [b, hw]) (by simp)]
    simp [b, e, Pi.basis_apply, polynomialFamilyMap_single, mul_assoc]
  rw [← LinearMap.coe_restrictScalars k, h]
  exact (b.equiv (basisOfReducedWords P n ω hω hprod) e).bijective

/-- **Expansion along crossings with polynomial-family coefficients.** For any
reduced word `ω w` of each permutation `w`, every element of `Rₙ` is uniquely
`∑_w ψ_(ω w) f_w(y)` for polynomial families `f_w`. The equivalence is linear over the invariant
polynomial families, which act centrally on `Rₙ` and by multiplication on the families. -/
def crossingPolynomialFamilyEquiv :
    (Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k) ≃ₗ[
      invariantPolynomialFamilies I (Fin n) k] QuiverHeckeAlgebra P n :=
  .ofBijective (crossingPolynomialFamilyMap P ω)
    (crossingPolynomialFamilyMap_bijective P ω hω hprod)

/-- The equivalence sends a family of polynomial families `f` to `∑_w ψ_(ω w) f_w(y)`. -/
@[simp]
theorem crossingPolynomialFamilyEquiv_apply
    (f : Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k) :
    crossingPolynomialFamilyEquiv P ω hω hprod f =
      ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (f w) := (rfl)

variable (n)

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
