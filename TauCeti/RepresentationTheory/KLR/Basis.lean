/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation
public import TauCeti.RepresentationTheory.KLR.Polynomial.Independence
public import TauCeti.RepresentationTheory.KLR.Spanning
public import TauCeti.RingTheory.MvPolynomial.Basic

/-!
# The quiver Hecke basis theorem

For any choice of reduced expression for each permutation, the products
`ψ_ω y^a e(i)` form a basis of the finite-colour quiver Hecke algebra over its coefficient
ring. The polynomial representation is faithful for every factorization of the parameters.
Both results hold over arbitrary commutative rings, including rings with zero divisors,
and do not require homogeneous parameters.

The action of a crossing word is identified with `polynomialCrossingWord`, so the
independence of the polynomial normal-form operators combines with straightening in the
presented algebra.

Grouping the basis by crossing word, `crossingPolynomialFamilyEquiv` writes every element of the
algebra uniquely as `∑_w ψ_(ω w) f_w(y)` for polynomial families `f_w`, linearly over the
invariant polynomial families.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3,
  Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

open _root_.MvPolynomial TauCeti.BraidGroup

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)
  (F : I → I → MvPolynomial (Fin 2) k)
  (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)

/-- A crossing word sends a single polynomial summand to the summand obtained by its
permutation, applying the corresponding coloured polynomial crossing word. -/
@[simp]
theorem polynomialRepresentation_psi_prod_single (ω : List (Fin (n - 1)))
    (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF ((ω.map psi).prod) (Pi.single i p) =
      Pi.single (i ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n)))
        (polynomialCrossingWord F ω i p) := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih,
      polynomialRepresentation_psi_single, polynomialCrossingWord_cons, mul_apply_eq_comp]
    congr 1
    funext t
    simp [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple,
      Function.comp_apply]

/-- The polynomial action of `ψ_ω p(y)e(i)` is the normal-form operator with polynomial
coefficient on its input. This identifies algebraic normal forms with the independent
operators. -/
@[simp]
theorem polynomialRepresentation_psi_prod_mul_orderedProdEval_mul_e
    (ω : List (Fin (n - 1))) (i : Fin n → I) (p : MvPolynomial (Fin n) k) :
    polynomialRepresentation P n F hF
        ((ω.map psi).prod * orderedProdEval y p * e i) =
      polynomialCrossingWordTerm F ω i p := by
  apply LinearMap.ext
  intro f
  funext j
  simp only [map_mul, mul_apply_eq_comp, polynomialRepresentation_e_apply,
    polynomialRepresentation_orderedProdEval_y_apply, ← Pi.single_smul, smul_eq_mul,
    polynomialRepresentation_psi_prod_single, polynomialCrossingWordTerm_apply]

private theorem linearIndependent_polynomialRepresentation_normalForm
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ i w, (permCoxeterSystem n).IsReduced (ω i w))
    (hprod : ∀ i w, (permCoxeterSystem n).wordProd (ω i w) = w) :
    LinearIndependent k (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      polynomialRepresentation P n F hF
        (((ω x.2.2 x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) * e x.2.2)) := by
  let idx : (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) →
      (Σ _ : Fin n → I, Σ _ : Equiv.Perm (Fin n), Fin n →₀ ℕ) :=
    fun x => ⟨x.2.2, x.1, x.2.1⟩
  have hinj : Function.Injective idx :=
    Function.LeftInverse.injective (g := fun y => (y.2.1, y.2.2, y.1)) (fun _ => rfl)
  have h := (P.linearIndependent_polynomialCrossingWordTerm F hF ω hω hprod).comp idx hinj
  convert h using 1
  funext x
  simpa only [Function.comp_apply, idx] using
    polynomialRepresentation_psi_prod_mul_orderedProdEval_mul_e P n F hF (ω x.2.2 x.1) x.2.2
      (monomial x.2.1 (1 : k))

/-- **The independence half of the quiver Hecke basis theorem.** For every choice of reduced
expressions depending on the source sequence, the crossing-dot-idempotent normal forms are
independent over the coefficient ring. No domain or homogeneity assumption is needed. -/
theorem linearIndependent_psi_mul_monomial_mul_e
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ i w, (permCoxeterSystem n).IsReduced (ω i w))
    (hprod : ∀ i w, (permCoxeterSystem n).wordProd (ω i w) = w) :
    LinearIndependent k (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.2.2 x.1).map (psi (P := P))).prod *
        orderedProdEval y (monomial x.2.1 (1 : k)) * e x.2.2) := by
  obtain ⟨F, hF⟩ := P.exists_mul_rename_swap_eq_Q
  exact LinearIndependent.of_comp
    (polynomialRepresentation P n F hF).toLinearMap
    (linearIndependent_polynomialRepresentation_normalForm P n F hF ω hω hprod)

/-- **The quiver Hecke basis theorem.** Choose any reduced expression `ω w` for each
permutation. The elements `ψ_(ω w) y^a e(i)` form a basis over the coefficient ring. -/
def basisOfReducedWords (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) k
      (QuiverHeckeAlgebra P n) :=
  Module.Basis.mk (linearIndependent_psi_mul_monomial_mul_e P n (fun _ => ω)
    (fun _ => hω) (fun _ => hprod))
    (span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω hprod).ge

/-- A basis vector is its prescribed reduced crossing word, dot monomial and source
idempotent, in that order. -/
@[simp]
theorem basisOfReducedWords_apply (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    basisOfReducedWords P n ω hω hprod x =
      ((ω x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) * e x.2.2 :=
  Module.Basis.mk_apply _ _ x

/-- The quiver Hecke algebra is free over every commutative coefficient ring. -/
instance : Module.Free k (QuiverHeckeAlgebra P n) :=
  .of_basis (basisOfReducedWords P n (permCoxeterSystem n).reducedWord
    (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord)

/-- The polynomial representation is faithful for every factorization of the relation
polynomials over any commutative coefficient ring. -/
theorem polynomialRepresentation_injective :
    Function.Injective (polynomialRepresentation P n F hF) :=
  LinearMap.injective_of_linearIndependent
    (f := (polynomialRepresentation P n F hF).toLinearMap)
    (span_psi_mul_monomial_mul_e_eq_top (permCoxeterSystem n).reducedWord
      (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord)
    (linearIndependent_polynomialRepresentation_normalForm P n F hF
      (fun _ => (permCoxeterSystem n).reducedWord)
      (fun _ => (permCoxeterSystem n).isReduced_reducedWord)
      (fun _ => (permCoxeterSystem n).wordProd_reducedWord))

variable {P n} in
/-- Two elements of the quiver Hecke algebra are equal if they act in the same way on every single
polynomial summand of the polynomial representation with ordered parameter factors. -/
theorem eq_of_polynomialRepresentation_single_eq [LinearOrder I] {x z : QuiverHeckeAlgebra P n}
    (h : ∀ (i : Fin n → I) (p : MvPolynomial (Fin n) k),
      polynomialRepresentation P n P.crossingFactor
          (fun i j _ => P.crossingFactor_mul_rename_swap i j) x (Pi.single i p) =
        polynomialRepresentation P n P.crossingFactor
          (fun i j _ => P.crossingFactor_mul_rename_swap i j) z (Pi.single i p)) :
    x = z :=
  polynomialRepresentation_injective P n _ _ (LinearMap.pi_ext h)

variable {n} (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))

/-- The map sending a family `f` of polynomial families indexed by permutations to
`∑_w ψ_(ω w) f_w(y)`, linear over the invariant polynomial families. -/
private def crossingPolynomialFamilyMap :
    (Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k) →ₗ[
      invariantPolynomialFamilies I (Fin n) k] QuiverHeckeAlgebra P n :=
  let φ : ((Fin n → I) → MvPolynomial (Fin n) k) →ₐ[
      invariantPolynomialFamilies I (Fin n) k] QuiverHeckeAlgebra P n :=
    { (polynomialFamilyMap P n).toRingHom with
      commutes' := fun f => by
        simp [algebraMap_invariantPolynomialFamilies_apply, Subalgebra.algebraMap_apply] }
  LinearMap.lsum (invariantPolynomialFamilies I (Fin n) k) _
    (invariantPolynomialFamilies I (Fin n) k) fun w =>
      LinearMap.mulLeft _ ((ω w).map psi).prod ∘ₗ φ.toLinearMap

private theorem crossingPolynomialFamilyMap_apply
    (f : Equiv.Perm (Fin n) → (Fin n → I) → MvPolynomial (Fin n) k) :
    crossingPolynomialFamilyMap P ω f =
      ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (f w) := by
  simp [crossingPolynomialFamilyMap, LinearMap.sum_apply]

variable (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
  (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)

include hω hprod in
private theorem crossingPolynomialFamilyMap_bijective :
    Function.Bijective (crossingPolynomialFamilyMap P ω) := by
  rw [← LinearMap.coe_restrictScalars k]
  refine MvPolynomial.bijective_of_apply_single_monomial (basisOfReducedWords P n ω hω hprod) _
    fun w a i => ?_
  rw [basisOfReducedWords_apply, LinearMap.restrictScalars_apply, crossingPolynomialFamilyMap,
    LinearMap.lsum_piSingle]
  simp [polynomialFamilyMap_single, mul_assoc]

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
      ∑ w, ((ω w).map psi).prod * polynomialFamilyMap P n (f w) :=
  crossingPolynomialFamilyMap_apply P ω f

/-- Right multiplication by a polynomial family multiplies each reduced-word coefficient by
that family. -/
@[simp]
theorem crossingPolynomialFamilyEquiv_symm_mul_polynomialFamilyMap
    (x : QuiverHeckeAlgebra P n) (f : (Fin n → I) → MvPolynomial (Fin n) k) :
    (crossingPolynomialFamilyEquiv P ω hω hprod).symm (x * polynomialFamilyMap P n f) =
      fun w ↦ (crossingPolynomialFamilyEquiv P ω hω hprod).symm x w * f := by
  rw [LinearEquiv.symm_apply_eq, crossingPolynomialFamilyEquiv_apply]
  nth_rewrite 1 [← (crossingPolynomialFamilyEquiv P ω hω hprod).apply_symm_apply x]
  rw [crossingPolynomialFamilyEquiv_apply]
  simp only [Finset.sum_mul, map_mul, mul_assoc]

end TauCeti.KLR.QuiverHeckeAlgebra
