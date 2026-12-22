/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Length
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.RepresentationTheory.KLR.PolynomialNilCoxeter.Basic
public import TauCeti.RepresentationTheory.KLR.Scalars
public import TauCeti.RepresentationTheory.KLR.Spanning
public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basis
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees
import Mathlib.Tactic.NoncommRing

/-!
# The PBW theorem: the associated graded of the crossing filtration

The crossing filtration of the quiver Hecke algebra `Rₙ`
(`TauCeti.KLR.QuiverHeckeAlgebra.crossingFiltration`) counts crossings. Here it is extended by
zero to negative degrees, as `TauCeti.KLR.QuiverHeckeAlgebra.crossingFiltrationInt`, and its
associated graded algebra `gr Rₙ` is realized through the Rees algebra
(`TauCeti.laurentCoeffSubalgebra.AssociatedGraded`).

In `gr Rₙ` the crossings satisfy the nilCoxeter relations, and they move polynomials in the dots
and the sequence idempotents exactly by the corresponding permutation, without the Demazure
corrections, which have fewer crossings. Precisely, modulo words with fewer crossings:

* two reduced words for the same permutation give the same crossing product, and a non-reduced
  word vanishes (`TauCeti.KLR.QuiverHeckeAlgebra.psi_prod_mem_crossingFiltration_of_not_isReduced`
  and `TauCeti.KLR.QuiverHeckeAlgebra.psi_prod_sub_psi_prod_mem_crossingFiltration_of_isReduced`);
* a crossing word `ψ_ω` moves a polynomial family `∑ᵢ fᵢ(y) e(i)` to the family transformed by the
  permutation of `ω`, acting on both the variables and the sequence labels
  (`psi_prod_mul_polynomialFamilyMap_sub_mem_crossingFiltrationInt`).

These are exactly the relations of the polynomial–nilCoxeter algebra
`TauCeti.KLR.polynomialNilCoxeterAlgebra`, so its universal property gives an algebra map
`TauCeti.KLR.QuiverHeckeAlgebra.toCrossingAssociatedGraded` to `gr Rₙ`. It sends
`f e(i) T_w` to the symbol of `f(y) e(i) ψ_ω` in degree `ℓ(w)`, for every reduced word `ω` of `w`.
It is surjective, by straightening: the crossing filtration is spanned by such normal forms.
It is injective, by the basis theorem: the crossing filtration is spanned by the basis vectors
`ψ_ω y^a e(i)` with at most that many crossings, so their symbols are linearly independent
(`TauCeti.laurentCoeffSubalgebra.linearIndependent_totalSymbol`), and the comparison map sends the
basis term `w(y^a) e(w i) T_w` to the symbol of `ψ_ω y^a e(i)`. Hence it is an isomorphism, the
PBW property `gr Rₙ ≅ Pol ⊗ NCₙ`. All of this holds over every commutative ring and for all
parameters.

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.crossingFiltrationInt`: the crossing filtration indexed by `ℤ`.
* `TauCeti.KLR.QuiverHeckeAlgebra.CrossingAssociatedGraded`: its associated graded algebra.
* `TauCeti.KLR.QuiverHeckeAlgebra.toCrossingAssociatedGraded`: the comparison map from the
  polynomial–nilCoxeter algebra.
* `TauCeti.KLR.QuiverHeckeAlgebra.crossingAssociatedGradedEquiv`: the PBW isomorphism.
* `TauCeti.KLR.QuiverHeckeAlgebra.crossingAssociatedGradedBasis`: the basis of the associated
  graded algebra by the symbols of the quiver Hecke basis vectors.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.toCrossingAssociatedGraded_polynomialNilCoxeterTerm`: the value
  on `f e(i) T_w`.
* `TauCeti.KLR.QuiverHeckeAlgebra.toCrossingAssociatedGraded_polynomialNilCoxeterTerm_mem`: it
  lies in the degree `ℓ(w)` piece of the associated graded algebra.
* `TauCeti.KLR.QuiverHeckeAlgebra.toCrossingAssociatedGraded_surjective` and
  `TauCeti.KLR.QuiverHeckeAlgebra.toCrossingAssociatedGraded_injective`: the comparison map is
  bijective.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, for the PBW property: the
  associated graded of the crossing filtration is `k^(I)[y] ≀ ⁰Hₙ`.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

open MvPolynomial TauCeti.laurentCoeffSubalgebra TauCeti.BraidGroup

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

section IntegerFiltration

/-- The crossing filtration indexed by the integers: the `m`-th piece of the crossing filtration
in degree `m ≥ 0`, and zero in negative degrees. -/
def crossingFiltrationInt (p : ℤ) : Submodule k (QuiverHeckeAlgebra P n) :=
  Graded.extendByZero (crossingFiltration P n) p

variable {P n}

/-- In nonnegative degrees, the integer crossing filtration is the crossing filtration. -/
@[simp]
theorem crossingFiltrationInt_natCast (m : ℕ) :
    crossingFiltrationInt P n m = crossingFiltration P n m :=
  Graded.extendByZero_natCast _ m

/-- In negative degrees, the integer crossing filtration vanishes. -/
theorem crossingFiltrationInt_of_neg {p : ℤ} (hp : p < 0) : crossingFiltrationInt P n p = ⊥ :=
  Graded.extendByZero_of_neg _ hp

/-- An element with at most `m` crossings lies in every degree `p ≥ m` of the integer crossing
filtration. -/
theorem mem_crossingFiltrationInt_of_mem {m : ℕ} {p : ℤ} (hp : (m : ℤ) ≤ p)
    {a : QuiverHeckeAlgebra P n} (ha : a ∈ crossingFiltration P n m) :
    a ∈ crossingFiltrationInt P n p := by
  lift p to ℕ using (Nat.cast_nonneg m).trans hp
  rw [crossingFiltrationInt_natCast]
  exact crossingFiltration_mono (by exact_mod_cast hp) ha

/-- The integer crossing filtration is multiplicative and contains the unit in degree zero. -/
instance : SetLike.GradedMonoid (crossingFiltrationInt P n) where
  one_mem := mem_crossingFiltrationInt_of_mem (m := 0) le_rfl one_mem_crossingFiltration
  mul_mem _ _ _ _ ha hb := Graded.mul_mem_extendByZero mul_mem_crossingFiltration ha hb

/-- The unit lies in degree one, so the Rees algebra of the integer crossing filtration
contains its parameter. -/
theorem one_mem_crossingFiltrationInt_one :
    (1 : QuiverHeckeAlgebra P n) ∈ crossingFiltrationInt P n 1 :=
  mem_crossingFiltrationInt_of_mem (m := 0) zero_le_one one_mem_crossingFiltration

variable (P n) in
/-- The associated graded algebra `⨁ₚ Fₚ / Fₚ₋₁` of the crossing filtration of the quiver
Hecke algebra. -/
abbrev CrossingAssociatedGraded : Type _ :=
  AssociatedGraded (crossingFiltrationInt P n) one_mem_crossingFiltrationInt_one

end IntegerFiltration

variable {P n}

section Straightening

/-- Polynomial families in the dots have no crossings. -/
theorem polynomialFamilyMap_mem_crossingFiltration (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n f ∈ crossingFiltration P n 0 := by
  rw [polynomialFamilyMap_apply]
  exact sum_mem fun i _ => by
    simpa using mul_mem_crossingFiltration (orderedProdEval_y_mem_crossingFiltration (f i))
      (e_mem_crossingFiltration (P := P) i)

private theorem polynomialFamilyMap_mem_crossingFiltrationInt
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    polynomialFamilyMap P n f ∈ crossingFiltrationInt P n 0 :=
  mem_crossingFiltrationInt_of_mem (m := 0) le_rfl (polynomialFamilyMap_mem_crossingFiltration f)

private theorem psi_prod_mem_crossingFiltrationInt (ω : List (Fin (n - 1))) :
    (ω.map (psi (P := P))).prod ∈ crossingFiltrationInt P n ω.length :=
  mem_crossingFiltrationInt_of_mem le_rfl (psi_prod_mem_crossingFiltration ω)

/-- A crossing word moves a polynomial family to the family transformed by its permutation,
acting on both the variables and the sequence labels, up to words with fewer crossings. -/
theorem psi_prod_mul_polynomialFamilyMap_sub_mem_crossingFiltrationInt
    (ω : List (Fin (n - 1)))
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    (ω.map (psi (P := P))).prod * polynomialFamilyMap P n f -
        polynomialFamilyMap P n
          (sequencePolynomialAction k I n ((permCoxeterSystem n).wordProd ω) f) *
          (ω.map psi).prod ∈
      crossingFiltrationInt P n (ω.length - 1) := by
  induction ω generalizing f with
  | nil => simp
  | cons r ω ih =>
    set g := sequencePolynomialAction k I n ((permCoxeterSystem n).wordProd ω) f
    have hg : sequencePolynomialAction k I n ((permCoxeterSystem n).wordProd (r :: ω)) f =
        fun i => rename (Equiv.swap (strand r) (strandSucc r))
          (g (i ∘ Equiv.swap (strand r) (strandSucc r))) := by
      funext i
      rw [CoxeterSystem.wordProd_cons, map_mul, AlgEquiv.mul_apply, permCoxeterSystem_simple,
        sequencePolynomialAction_apply, transposition_eq_swap]
    -- One crossing moves `F(g)` up to the Demazure correction `F(∂ g)`, which has no crossings.
    have hstep := psi_mul_polynomialFamilyMap (P := P) r g
    set c : (Fin n → I) → MvPolynomial (Fin n) k := fun i =>
      if i (strand r) = i (strandSucc r) then demazure k (strand_ne_strandSucc r) (g i) else 0
    have hsplit : ((r :: ω).map (psi (P := P))).prod * polynomialFamilyMap P n f -
        polynomialFamilyMap P n
          (sequencePolynomialAction k I n ((permCoxeterSystem n).wordProd (r :: ω)) f) *
          ((r :: ω).map psi).prod =
        psi r * ((ω.map psi).prod * polynomialFamilyMap P n f -
          polynomialFamilyMap P n g * (ω.map psi).prod) -
          polynomialFamilyMap P n c * (ω.map psi).prod := by
      rw [hg, List.map_cons, List.prod_cons, mul_sub,
        ← mul_assoc (psi r) (polynomialFamilyMap _ _ g), hstep]
      noncomm_ring
    rw [hsplit]
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    refine sub_mem ?_ ?_
    · simpa only [Nat.cast_one, add_comm (1 : ℤ), sub_add_cancel] using SetLike.mul_mem_graded
        (mem_crossingFiltrationInt_of_mem (m := 1) le_rfl (psi_mem_crossingFiltration (P := P) r))
        (ih f)
    · simpa only [zero_add] using SetLike.mul_mem_graded
        (polynomialFamilyMap_mem_crossingFiltrationInt c)
        (psi_prod_mem_crossingFiltrationInt (P := P) ω)

private theorem psi_prod_mem_crossingFiltrationInt_of_not_isReduced {ω : List (Fin (n - 1))}
    (hω : ¬(permCoxeterSystem n).IsReduced ω) :
    (ω.map (psi (P := P))).prod ∈ crossingFiltrationInt P n (ω.length - 1) := by
  obtain _ | ⟨r, ω'⟩ := ω
  · exact absurd (by simp [CoxeterSystem.IsReduced]) hω
  · refine mem_crossingFiltrationInt_of_mem (m := ω'.length) (by simp) ?_
    exact psi_prod_mem_crossingFiltration_of_not_isReduced hω (List.length_cons ..)

private theorem psi_prod_sub_psi_prod_mem_crossingFiltrationInt {ω ω' : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (hω' : (permCoxeterSystem n).IsReduced ω')
    (hprod : (permCoxeterSystem n).wordProd ω = (permCoxeterSystem n).wordProd ω') :
    (ω.map (psi (P := P))).prod - (ω'.map psi).prod ∈ crossingFiltrationInt P n (ω.length - 1) := by
  obtain _ | ⟨r, τ⟩ := ω
  · have hlen : ω'.length = 0 := by
      rw [← hω'.eq, ← hprod, CoxeterSystem.wordProd_nil, CoxeterSystem.length_one]
    simp [List.eq_nil_of_length_eq_zero hlen]
  · refine mem_crossingFiltrationInt_of_mem (m := τ.length) (by simp) ?_
    exact psi_prod_sub_psi_prod_mem_crossingFiltration_of_isReduced hω hω' hprod
      (List.length_cons ..)

end Straightening

section Comparison

variable (P n) in
/-- The symbols of the polynomial families in degree zero. -/
private def coeffSymbol :
    ((Fin n → I) → MvPolynomial (Fin n) k) →ₐ[k] CrossingAssociatedGraded P n where
  toFun f := totalSymbol _ one_mem_crossingFiltrationInt_one 0 (polynomialFamilyMap P n f)
  map_one' := by rw [map_one, totalSymbol_zero_one]
  map_mul' f g := by
    rw [map_mul, totalSymbol_mul_totalSymbol _ (polynomialFamilyMap_mem_crossingFiltrationInt f)
      (polynomialFamilyMap_mem_crossingFiltrationInt g), add_zero]
  map_zero' := by rw [map_zero, totalSymbol_zero]
  map_add' f g := by
    rw [map_add, totalSymbol_add _ (polynomialFamilyMap_mem_crossingFiltrationInt f)
      (polynomialFamilyMap_mem_crossingFiltrationInt g)]
  commutes' c := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      totalSymbol_smul _ (SetLike.one_mem_graded (crossingFiltrationInt P n)),
      totalSymbol_zero_one, ← Algebra.algebraMap_eq_smul_one]

private theorem coeffSymbol_apply (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    coeffSymbol P n f =
      totalSymbol _ one_mem_crossingFiltrationInt_one 0 (polynomialFamilyMap P n f) :=
  (rfl)

variable (P n) in
/-- The symbol of the crossing product along the chosen reduced word of `w`, in degree `ℓ(w)`. -/
private def crossingSymbol (w : Equiv.Perm (Fin n)) : CrossingAssociatedGraded P n :=
  totalSymbol _ one_mem_crossingFiltrationInt_one ((permCoxeterSystem n).length w)
    (((permCoxeterSystem n).reducedWord w).map (psi (P := P))).prod

private theorem psi_prod_reducedWord_mem (w : Equiv.Perm (Fin n)) :
    (((permCoxeterSystem n).reducedWord w).map (psi (P := P))).prod ∈
      crossingFiltrationInt P n ((permCoxeterSystem n).length w) := by
  have h := psi_prod_mem_crossingFiltrationInt (P := P) ((permCoxeterSystem n).reducedWord w)
  rwa [CoxeterSystem.length_reducedWord] at h

/-- The crossing symbol can be computed along any reduced word. -/
private theorem crossingSymbol_eq {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) :
    crossingSymbol P n ((permCoxeterSystem n).wordProd ω) =
      totalSymbol _ one_mem_crossingFiltrationInt_one ω.length (ω.map (psi (P := P))).prod := by
  set w := (permCoxeterSystem n).wordProd ω
  have hℓ : (permCoxeterSystem n).length w = ω.length := hω.eq
  have hlen : ((permCoxeterSystem n).reducedWord w).length = ω.length := by
    rw [CoxeterSystem.length_reducedWord, hℓ]
  rw [crossingSymbol, hℓ]
  refine totalSymbol_eq_of_sub_mem _ ?_
  have h := psi_prod_sub_psi_prod_mem_crossingFiltrationInt (P := P)
    ((permCoxeterSystem n).isReduced_reducedWord w) hω
    ((permCoxeterSystem n).wordProd_reducedWord w)
  rwa [hlen] at h

private theorem crossingSymbol_one : crossingSymbol P n 1 = 1 := by
  simpa using crossingSymbol_eq (P := P) (ω := []) (by simp [CoxeterSystem.IsReduced])

private theorem crossingSymbol_mul (u v : Equiv.Perm (Fin n)) :
    crossingSymbol P n u * crossingSymbol P n v =
      if (permCoxeterSystem n).length (u * v) =
          (permCoxeterSystem n).length u + (permCoxeterSystem n).length v then
        crossingSymbol P n (u * v) else 0 := by
  set ω := (permCoxeterSystem n).reducedWord u ++ (permCoxeterSystem n).reducedWord v
  have hprod : (permCoxeterSystem n).wordProd ω = u * v := by
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_reducedWord,
      CoxeterSystem.wordProd_reducedWord]
  have hlen : (ω.length : ℤ) = (permCoxeterSystem n).length u + (permCoxeterSystem n).length v := by
    simp [ω, CoxeterSystem.length_reducedWord]
  have hsym : crossingSymbol P n u * crossingSymbol P n v =
      totalSymbol _ one_mem_crossingFiltrationInt_one ω.length (ω.map (psi (P := P))).prod := by
    rw [crossingSymbol, crossingSymbol, totalSymbol_mul_totalSymbol _ (psi_prod_reducedWord_mem u)
      (psi_prod_reducedWord_mem v), ← hlen]
    simp only [ω, List.map_append, List.prod_append]
  rw [hsym]
  split_ifs with h
  · have hred : (permCoxeterSystem n).IsReduced ω :=
      ((permCoxeterSystem n).isReduced_reducedWord u).append_of_length_mul
        ((permCoxeterSystem n).isReduced_reducedWord v)
        (by rwa [CoxeterSystem.wordProd_reducedWord, CoxeterSystem.wordProd_reducedWord])
    rw [← crossingSymbol_eq hred, hprod]
  · have hred : ¬(permCoxeterSystem n).IsReduced ω := by
      rw [CoxeterSystem.IsReduced, hprod, List.length_append, CoxeterSystem.length_reducedWord,
        CoxeterSystem.length_reducedWord]
      exact h
    exact totalSymbol_eq_zero_of_mem _ (psi_prod_mem_crossingFiltrationInt_of_not_isReduced hred)

private theorem crossingSymbol_mul_coeffSymbol (w : Equiv.Perm (Fin n))
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    crossingSymbol P n w * coeffSymbol P n f =
      coeffSymbol P n (sequencePolynomialAction k I n w f) * crossingSymbol P n w := by
  have hψ := psi_prod_reducedWord_mem (P := P) w
  rw [crossingSymbol, coeffSymbol_apply, coeffSymbol_apply,
    totalSymbol_mul_totalSymbol _ hψ (polynomialFamilyMap_mem_crossingFiltrationInt f),
    totalSymbol_mul_totalSymbol _ (polynomialFamilyMap_mem_crossingFiltrationInt _) hψ, add_zero,
    zero_add]
  refine totalSymbol_eq_of_sub_mem _ ?_
  have h := psi_prod_mul_polynomialFamilyMap_sub_mem_crossingFiltrationInt (P := P)
    ((permCoxeterSystem n).reducedWord w) f
  rwa [CoxeterSystem.wordProd_reducedWord, CoxeterSystem.length_reducedWord] at h

variable (P n) in
/-- The comparison map from the polynomial–nilCoxeter algebra to the associated graded of the
crossing filtration. It sends a polynomial family `f` to the degree zero symbol of
`∑ᵢ fᵢ(y) e(i)`, and `T_w` to the degree `ℓ(w)` symbol of a reduced crossing word for `w`. -/
def toCrossingAssociatedGraded :
    polynomialNilCoxeterAlgebra k I n →ₐ[k] CrossingAssociatedGraded P n :=
  (permCoxeterSystem n).skewNilCoxeterLift (sequencePolynomialAction k I n) (coeffSymbol P n)
    (crossingSymbol P n) crossingSymbol_one crossingSymbol_mul crossingSymbol_mul_coeffSymbol

/-- The comparison map sends the coefficient `f` to the degree zero symbol of `∑ᵢ fᵢ(y) e(i)`. -/
@[simp]
theorem toCrossingAssociatedGraded_skewNilCoxeterCoeff
    (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    toCrossingAssociatedGraded P n
        ((permCoxeterSystem n).skewNilCoxeterCoeff (sequencePolynomialAction k I n) f) =
      totalSymbol _ one_mem_crossingFiltrationInt_one 0 (polynomialFamilyMap P n f) :=
  (CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterCoeff _ _ _ _ _ _ _ f).trans (coeffSymbol_apply f)

/-- The comparison map sends `T_w` to the symbol of `ψ_ω` in degree `ℓ(w)`, for any reduced word
`ω` of `w`. -/
theorem toCrossingAssociatedGraded_skewNilCoxeterT {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) :
    toCrossingAssociatedGraded P n ((permCoxeterSystem n).skewNilCoxeterT
        (sequencePolynomialAction k I n) ((permCoxeterSystem n).wordProd ω)) =
      totalSymbol _ one_mem_crossingFiltrationInt_one ω.length (ω.map (psi (P := P))).prod := by
  rw [toCrossingAssociatedGraded, CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterT,
    crossingSymbol_eq hω]

/-- The comparison map sends `f e(i) T_w` to the symbol of `f(y) e(i) ψ_ω` in degree `ℓ(w)`, for
any reduced word `ω` of `w`. -/
theorem toCrossingAssociatedGraded_polynomialNilCoxeterTerm (i : Fin n → I)
    {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω)
    (p : MvPolynomial (Fin n) k) :
    toCrossingAssociatedGraded P n
        (polynomialNilCoxeterTerm k (Fin n → I) n (sequenceLabelAction n I)
          i ((permCoxeterSystem n).wordProd ω) p) =
      totalSymbol _ one_mem_crossingFiltrationInt_one ω.length
        (orderedProdEval y p * e i * (ω.map (psi (P := P))).prod) := by
  rw [polynomialNilCoxeterTerm_apply, toCrossingAssociatedGraded,
    CoxeterSystem.skewNilCoxeterLift_smul_skewNilCoxeterT, crossingSymbol_eq hω, coeffSymbol_apply,
    totalSymbol_mul_totalSymbol _ (polynomialFamilyMap_mem_crossingFiltrationInt _)
      (psi_prod_mem_crossingFiltrationInt ω), zero_add, polynomialFamilyMap_single]

/-- The comparison map sends `f e(i) T_w` to the degree `ℓ(w)` piece of the associated graded
algebra. -/
theorem toCrossingAssociatedGraded_polynomialNilCoxeterTerm_mem (i : Fin n → I)
    (w : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    toCrossingAssociatedGraded P n
        (polynomialNilCoxeterTerm k (Fin n → I) n (sequenceLabelAction n I) i w p) ∈
      gradedPiece (crossingFiltrationInt P n) one_mem_crossingFiltrationInt_one
        ((permCoxeterSystem n).length w) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [toCrossingAssociatedGraded_polynomialNilCoxeterTerm i hω, hω.eq]
  exact totalSymbol_mem_gradedPiece _ _ _

private theorem crossingSymbol_mem_range (w : Equiv.Perm (Fin n)) :
    crossingSymbol P n w ∈ (toCrossingAssociatedGraded P n).range :=
  ⟨_, CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterT _ _ _ _ _ _ _ w⟩

private theorem coeffSymbol_mem_range (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    coeffSymbol P n f ∈ (toCrossingAssociatedGraded P n).range :=
  ⟨_, CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterCoeff _ _ _ _ _ _ _ f⟩

/-- The symbol of a normal form `ψ_ω y^a e(i)` with `ℓ(ω) ≤ m` in degree `m` is in the range. -/
private theorem totalSymbol_psi_prod_mul_mem_range {m : ℕ} (w : Equiv.Perm (Fin n))
    (hw : (permCoxeterSystem n).length w ≤ m) (q : MvPolynomial (Fin n) k) (i : Fin n → I) :
    totalSymbol _ one_mem_crossingFiltrationInt_one m
        ((((permCoxeterSystem n).reducedWord w).map (psi (P := P))).prod * orderedProdEval y q *
          e i) ∈
      (toCrossingAssociatedGraded P n).range := by
  have hx : orderedProdEval y q * e i = polynomialFamilyMap P n (Pi.single i q) :=
    (polynomialFamilyMap_single i q).symm
  rcases hw.lt_or_eq with hlt | heq
  · rw [totalSymbol_eq_zero_of_mem]
    · exact zero_mem _
    · have hmem := SetLike.mul_mem_graded (psi_prod_reducedWord_mem (P := P) w)
        (polynomialFamilyMap_mem_crossingFiltrationInt (Pi.single i q))
      rw [add_zero] at hmem
      rw [mul_assoc, hx]
      exact SetLike.GradedMonoid.monotone_of_one_mem_one _ one_mem_crossingFiltrationInt_one
        (by omega) hmem
  · rw [mul_assoc, hx, ← heq, ← add_zero ((permCoxeterSystem n).length w : ℤ),
      ← totalSymbol_mul_totalSymbol _ (psi_prod_reducedWord_mem w)
        (polynomialFamilyMap_mem_crossingFiltrationInt _)]
    exact mul_mem (crossingSymbol_mem_range w) (coeffSymbol_mem_range _)

/-- **PBW surjection.** The polynomial–nilCoxeter algebra maps onto the associated graded
algebra of the crossing filtration. -/
theorem toCrossingAssociatedGraded_surjective :
    Function.Surjective (toCrossingAssociatedGraded P n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  intro x _
  suffices h : (⊤ : Submodule k (CrossingAssociatedGraded P n)) ≤
      Subalgebra.toSubmodule (toCrossingAssociatedGraded P n).range from h Submodule.mem_top
  rw [← iSup_range_symbol one_mem_crossingFiltrationInt_one]
  refine iSup_le fun p => ?_
  rintro _ ⟨⟨b, hb⟩, rfl⟩
  rw [← totalSymbol_of_mem _ hb]
  rcases lt_or_ge p 0 with hp | hp
  · rw [crossingFiltrationInt_of_neg hp, Submodule.mem_bot] at hb
    rw [hb, totalSymbol_zero]
    exact zero_mem _
  lift p to ℕ using hp
  have hspan := crossingFiltration_eq_span (P := P) (n := n) (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord p
  rw [crossingFiltrationInt_natCast, hspan] at hb
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, a, i, rfl⟩ := hx
    exact totalSymbol_psi_prod_mul_mem_range w hw _ i
  | zero => simp
  | add x z hx hz hxr hzr =>
    rw [← hspan] at hx hz
    rw [totalSymbol_add _ (mem_crossingFiltrationInt_of_mem le_rfl hx)
      (mem_crossingFiltrationInt_of_mem le_rfl hz)]
    exact add_mem hxr hzr
  | smul c x hx hxr =>
    rw [← hspan] at hx
    rw [totalSymbol_smul _ (mem_crossingFiltrationInt_of_mem le_rfl hx)]
    exact Subalgebra.smul_mem _ hxr c

end Comparison

section Isomorphism

variable (P n) in
/-- The quiver Hecke basis along the chosen reduced words of all permutations. -/
private abbrev reducedWordBasis :=
  basisOfReducedWords P n (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord

/-- The integer crossing filtration is spanned by the basis vectors with at most that many
crossings. -/
private theorem span_reducedWordBasis_eq_crossingFiltrationInt (p : ℤ) :
    Submodule.span k (reducedWordBasis P n ''
        {x | ((permCoxeterSystem n).length x.1 : ℤ) ≤ p}) = crossingFiltrationInt P n p := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [crossingFiltrationInt_of_neg hp, Submodule.span_eq_bot]
    rintro _ ⟨x, hx, -⟩
    exact absurd hx (by simp only [Set.mem_ofPred_eq, not_le]; omega)
  lift p to ℕ using hp
  rw [crossingFiltrationInt_natCast, crossingFiltration_eq_span (P := P)
    (permCoxeterSystem n).reducedWord (permCoxeterSystem n).isReduced_reducedWord
    (permCoxeterSystem n).wordProd_reducedWord p]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨w, a, i⟩, hw, rfl⟩
    exact ⟨w, by exact_mod_cast hw, a, i, (basisOfReducedWords_apply P n _ _ _ (w, a, i)).symm⟩
  · rintro ⟨w, hw, a, i, rfl⟩
    exact ⟨(w, a, i), by exact_mod_cast hw, basisOfReducedWords_apply P n _ _ _ (w, a, i)⟩

/-- Reindex the quiver Hecke basis by the term `f e(i) T_w` of the polynomial–nilCoxeter
algebra whose symbol it represents: moving `y^a e(i)` to the left of `ψ_w` transforms it by `w`. -/
private def basisIndexEquiv :
    Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) ≃
      (Σ _ : Fin n → I, Fin n →₀ ℕ) × Equiv.Perm (Fin n) where
  toFun x := (⟨sequenceLabelAction n I x.1 x.2.2, Finsupp.domCongr x.1 x.2.1⟩, x.1)
  invFun y := (y.2, (Finsupp.domCongr y.2).symm y.1.2, (sequenceLabelAction n I y.2).symm y.1.1)
  left_inv x := by simp only [Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  right_inv y := by simp only [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The comparison map sends the polynomial–nilCoxeter term `w(y^a) e(w i) T_w` to the symbol of
the basis vector `ψ_w y^a e(i)` in degree `ℓ(w)`. -/
private theorem toCrossingAssociatedGraded_basis_basisIndexEquiv
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    toCrossingAssociatedGraded P n (polynomialNilCoxeterBasis k (Fin n → I) n
        (sequenceLabelAction n I) (basisIndexEquiv x)) =
      totalSymbol _ one_mem_crossingFiltrationInt_one ((permCoxeterSystem n).length x.1)
        (basisOfReducedWords P n ω hω hprod x) := by
  obtain ⟨w, a, i⟩ := x
  have hlen : (ω w).length = (permCoxeterSystem n).length w := by
    rw [← (hω w).eq, hprod]
  have hterm := toCrossingAssociatedGraded_polynomialNilCoxeterTerm (P := P)
    (sequenceLabelAction n I w i) (hω w) (rename w (monomial a (1 : k)))
  rw [hprod, hlen] at hterm
  have hmono : (Finsupp.domCongr w a : Fin n →₀ ℕ) = a.mapDomain w :=
    Finsupp.equivMapDomain_eq_mapDomain w a
  rw [basisIndexEquiv, Equiv.coe_fn_mk, polynomialNilCoxeterBasis_apply, hmono, ← rename_monomial,
    hterm, basisOfReducedWords_apply]
  refine (totalSymbol_eq_of_sub_mem _ ?_).symm
  have h := psi_prod_mul_polynomialFamilyMap_sub_mem_crossingFiltrationInt (P := P) (ω w)
    (Pi.single i (monomial a 1))
  rwa [hprod, hlen,
    labelPolynomialAction_single, polynomialFamilyMap_single, polynomialFamilyMap_single,
    ← mul_assoc] at h

/-- **PBW injectivity.** The comparison map from the polynomial–nilCoxeter algebra to the
associated graded of the crossing filtration is injective: it sends the basis of the
polynomial–nilCoxeter algebra to the symbols of the quiver Hecke basis, which are linearly
independent. -/
theorem toCrossingAssociatedGraded_injective :
    Function.Injective (toCrossingAssociatedGraded P n) := by
  set b := polynomialNilCoxeterBasis k (Fin n → I) n (sequenceLabelAction n I)
  have hli : LinearIndependent k (toCrossingAssociatedGraded P n ∘ b) := by
    rw [← linearIndependent_equiv basisIndexEquiv]
    convert linearIndependent_totalSymbol one_mem_crossingFiltrationInt_one
      (reducedWordBasis P n).linearIndependent (fun x => ((permCoxeterSystem n).length x.1 : ℤ))
      span_reducedWordBasis_eq_crossingFiltrationInt using 1
    funext x
    exact toCrossingAssociatedGraded_basis_basisIndexEquiv
      (permCoxeterSystem n).reducedWord (permCoxeterSystem n).isReduced_reducedWord
      (permCoxeterSystem n).wordProd_reducedWord x
  have h := b.injective_constr_of_linearIndependent (R₂ := k)
    (v := fun x => (toCrossingAssociatedGraded P n).toLinearMap (b x)) hli
  rwa [b.constr_self k (toCrossingAssociatedGraded P n).toLinearMap] at h

variable (P n) in
/-- **The PBW theorem for quiver Hecke algebras.** The associated graded algebra of the crossing
filtration is the polynomial–nilCoxeter algebra, over every commutative ring and for all
parameters. -/
def crossingAssociatedGradedEquiv :
    polynomialNilCoxeterAlgebra k I n ≃ₐ[k] CrossingAssociatedGraded P n :=
  AlgEquiv.ofBijective (toCrossingAssociatedGraded P n)
    ⟨toCrossingAssociatedGraded_injective, toCrossingAssociatedGraded_surjective⟩

/-- The PBW isomorphism is the comparison map. -/
@[simp]
theorem crossingAssociatedGradedEquiv_apply (x : polynomialNilCoxeterAlgebra k I n) :
    crossingAssociatedGradedEquiv P n x = toCrossingAssociatedGraded P n x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The algebra homomorphism underlying the PBW isomorphism is the comparison map. -/
@[simp]
theorem crossingAssociatedGradedEquiv_toAlgHom :
    (crossingAssociatedGradedEquiv P n).toAlgHom = toCrossingAssociatedGraded P n :=
  (rfl)

/-- The inverse PBW isomorphism cancels the comparison map. -/
@[simp]
theorem crossingAssociatedGradedEquiv_symm_toCrossingAssociatedGraded
    (x : polynomialNilCoxeterAlgebra k I n) :
    (crossingAssociatedGradedEquiv P n).symm (toCrossingAssociatedGraded P n x) = x := by
  rw [← crossingAssociatedGradedEquiv_apply, AlgEquiv.symm_apply_apply]

/-- The comparison map cancels the inverse PBW isomorphism. -/
@[simp]
theorem toCrossingAssociatedGraded_crossingAssociatedGradedEquiv_symm
    (x : CrossingAssociatedGraded P n) :
    toCrossingAssociatedGraded P n ((crossingAssociatedGradedEquiv P n).symm x) = x := by
  rw [← crossingAssociatedGradedEquiv_apply, AlgEquiv.apply_symm_apply]

variable (P n) in
/-- **PBW basis of the associated graded algebra.** The symbols of the quiver Hecke basis
vectors `ψ_w y^a e(i)` in their crossing degrees `ℓ(w)` form a basis of the associated graded
algebra of the crossing filtration. It is the basis of the polynomial–nilCoxeter algebra carried
across the PBW isomorphism. -/
def crossingAssociatedGradedBasis :
    Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) k
      (CrossingAssociatedGraded P n) :=
  -- `(crossingAssociatedGradedEquiv P n).toLinearEquiv` times out synthesizing ring instances on
  -- the operator model, so the linear equivalence is built from the comparison map directly.
  ((polynomialNilCoxeterBasis k (Fin n → I) n (sequenceLabelAction n I)).reindex
    basisIndexEquiv.symm).map
    (LinearEquiv.ofBijective (toCrossingAssociatedGraded P n).toLinearMap
      (show Function.Bijective (toCrossingAssociatedGraded P n).toLinearMap from
        ⟨toCrossingAssociatedGraded_injective, toCrossingAssociatedGraded_surjective⟩))

/-- For any choice of reduced words, the symbols of the corresponding quiver Hecke basis
vectors are the PBW basis, independently of that choice. -/
theorem crossingAssociatedGradedBasis_eq_totalSymbol
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    crossingAssociatedGradedBasis P n x =
      totalSymbol _ one_mem_crossingFiltrationInt_one ((permCoxeterSystem n).length x.1)
        (basisOfReducedWords P n ω hω hprod x) := by
  rw [crossingAssociatedGradedBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, LinearEquiv.ofBijective_apply, AlgHom.toLinearMap_apply]
  exact toCrossingAssociatedGraded_basis_basisIndexEquiv ω hω hprod x

/-- The PBW basis vector indexed by `(w, a, i)` is the symbol in degree `ℓ(w)` of the quiver
Hecke basis vector `ψ_w y^a e(i)`. -/
@[simp]
theorem crossingAssociatedGradedBasis_apply
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    crossingAssociatedGradedBasis P n x =
      totalSymbol _ one_mem_crossingFiltrationInt_one ((permCoxeterSystem n).length x.1)
        (basisOfReducedWords P n (permCoxeterSystem n).reducedWord
          (permCoxeterSystem n).isReduced_reducedWord
          (permCoxeterSystem n).wordProd_reducedWord x) :=
  crossingAssociatedGradedBasis_eq_totalSymbol _ _ _ x

/-- The comparison map sends the polynomial–nilCoxeter basis term `w(y^a) e(w i) T_w` to the PBW
basis vector indexed by `(w, a, i)`. -/
theorem toCrossingAssociatedGraded_polynomialNilCoxeterBasis (w : Equiv.Perm (Fin n))
    (a : Fin n →₀ ℕ) (i : Fin n → I) :
    toCrossingAssociatedGraded P n (polynomialNilCoxeterBasis k (Fin n → I) n
        (sequenceLabelAction n I) ⟨⟨sequenceLabelAction n I w i, Finsupp.domCongr w a⟩, w⟩) =
      crossingAssociatedGradedBasis P n (w, a, i) :=
  (toCrossingAssociatedGraded_basis_basisIndexEquiv _ _ _ (w, a, i)).trans
    (crossingAssociatedGradedBasis_apply (w, a, i)).symm

/-- The PBW isomorphism sends the polynomial–nilCoxeter basis term `w(y^a) e(w i) T_w` to the
PBW basis vector indexed by `(w, a, i)`. -/
theorem crossingAssociatedGradedEquiv_polynomialNilCoxeterBasis (w : Equiv.Perm (Fin n))
    (a : Fin n →₀ ℕ) (i : Fin n → I) :
    crossingAssociatedGradedEquiv P n (polynomialNilCoxeterBasis k (Fin n → I) n
        (sequenceLabelAction n I) ⟨⟨sequenceLabelAction n I w i, Finsupp.domCongr w a⟩, w⟩) =
      crossingAssociatedGradedBasis P n (w, a, i) := by
  rw [crossingAssociatedGradedEquiv_apply, toCrossingAssociatedGraded_polynomialNilCoxeterBasis]

/-- The inverse PBW isomorphism sends the PBW basis vector indexed by `(w, a, i)` to the
polynomial–nilCoxeter basis term `w(y^a) e(w i) T_w`. -/
theorem crossingAssociatedGradedEquiv_symm_crossingAssociatedGradedBasis
    (w : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) (i : Fin n → I) :
    (crossingAssociatedGradedEquiv P n).symm (crossingAssociatedGradedBasis P n (w, a, i)) =
      polynomialNilCoxeterBasis k (Fin n → I) n (sequenceLabelAction n I)
        ⟨⟨sequenceLabelAction n I w i, Finsupp.domCongr w a⟩, w⟩ := by
  rw [AlgEquiv.symm_apply_eq, crossingAssociatedGradedEquiv_polynomialNilCoxeterBasis]

end Isomorphism

end TauCeti.KLR.QuiverHeckeAlgebra
