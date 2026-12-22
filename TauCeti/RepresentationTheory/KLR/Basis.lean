/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Representation
public import TauCeti.RepresentationTheory.KLR.Polynomial.Independence
public import TauCeti.RepresentationTheory.KLR.Spanning

/-!
# The quiver Hecke basis theorem

For any choice of reduced expression for each permutation, the products
`ψ_ω y^a e(i)` form a basis of the finite-colour quiver Hecke algebra over its coefficient
ring. The polynomial representation with ordered parameter factors is faithful.
Both results hold over arbitrary commutative rings, including rings with zero divisors,
and do not require homogeneous parameters.

The action of a crossing word is identified with `polynomialCrossingWord`, so the
independence of the polynomial normal-form operators combines with straightening in the
presented algebra. The basis itself requires no ordering of the colours: an auxiliary
well-order is used only to prove independence.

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

variable {I k : Type*} [Fintype I] [decI : DecidableEq I] [CommRing k]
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

variable {F hF}

private theorem linearIndependent_polynomialRepresentation_normalForm [ordI : LinearOrder I]
    (ω : (Fin n → I) → Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ i w, (permCoxeterSystem n).IsReduced (ω i w))
    (hprod : ∀ i w, (permCoxeterSystem n).wordProd (ω i w) = w) :
    LinearIndependent k (fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      polynomialRepresentation P n P.crossingFactor (fun i j _ =>
        P.crossingFactor_mul_rename_swap i j)
        (((ω x.2.2 x.1).map psi).prod * orderedProdEval y (monomial x.2.1 (1 : k)) * e x.2.2)) := by
  let idx : (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) →
      (Σ _ : Fin n → I, Σ _ : Equiv.Perm (Fin n), Fin n →₀ ℕ) :=
    fun x => ⟨x.2.2, x.1, x.2.1⟩
  have hinj : Function.Injective idx :=
    Function.LeftInverse.injective (g := fun y => (y.2.1, y.2.2, y.1)) (fun _ => rfl)
  have h := (P.linearIndependent_polynomialCrossingWordTerm ω hω hprod).comp idx hinj
  -- The operator theorem uses the equality decision induced by the colour order.
  rw [Subsingleton.elim ordI.toDecidableEq decI] at h
  convert h using 1
  funext x
  simpa only [Function.comp_apply, idx] using
    polynomialRepresentation_psi_prod_mul_orderedProdEval_mul_e P n P.crossingFactor
      (fun i j _ => P.crossingFactor_mul_rename_swap i j) (ω x.2.2 x.1) x.2.2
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
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact LinearIndependent.of_comp
    (polynomialRepresentation P n P.crossingFactor
      (fun i j _ => P.crossingFactor_mul_rename_swap i j)).toLinearMap
    (linearIndependent_polynomialRepresentation_normalForm P n ω hω hprod)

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

/-- The polynomial representation with ordered parameter factors is faithful over every
commutative coefficient ring. -/
theorem polynomialRepresentation_crossingFactor_injective [LinearOrder I] :
    Function.Injective (polynomialRepresentation P n P.crossingFactor
      (fun i j _ => P.crossingFactor_mul_rename_swap i j)) :=
  LinearMap.injective_of_linearIndependent
    (f := (polynomialRepresentation P n P.crossingFactor
      (fun i j _ => P.crossingFactor_mul_rename_swap i j)).toLinearMap)
    (span_psi_mul_monomial_mul_e_eq_top (permCoxeterSystem n).reducedWord
      (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord)
    (linearIndependent_polynomialRepresentation_normalForm P n
      (fun _ => (permCoxeterSystem n).reducedWord)
      (fun _ => (permCoxeterSystem n).isReduced_reducedWord)
      (fun _ => (permCoxeterSystem n).wordProd_reducedWord))

omit [Fintype I] [DecidableEq I] in
/-- A linear map out of families of polynomial families is bijective once it sends each
single-monomial family, supported at `(w, s)` with monomial `a`, to the basis vector at
`(w, a, s)`. Both crossing expansions, over all sequences and at a fixed content, are read off
from their basis theorems this way. -/
theorem bijective_of_apply_single_monomial {W S σ M : Type*} [Finite W] [Finite S]
    [DecidableEq W] [DecidableEq S] [AddCommGroup M] [Module k M]
    (B : Module.Basis (W × (σ →₀ ℕ) × S) k M) (Φ : (W → S → MvPolynomial σ k) →ₗ[k] M)
    (hΦ : ∀ w a s, Φ (Pi.single w (Pi.single s (MvPolynomial.monomial a 1))) = B (w, a, s)) :
    Function.Bijective Φ := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite S
  -- `Φ` sends the product of the monomial bases to `B`, reindexed.
  let b := Pi.basis fun _ : W => Pi.basis fun _ : S => MvPolynomial.basisMonomials σ k
  let e : (Σ _ : W, Σ _ : S, σ →₀ ℕ) ≃ W × (σ →₀ ℕ) × S :=
    (Equiv.sigmaEquivProd _ _).trans
      (Equiv.prodCongr (.refl _) ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)))
  have h : Φ = (b.equiv B e).toLinearMap := b.ext fun x => by
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
    simp [b, e, Pi.basis_apply, hΦ]
  rw [h]
  exact (b.equiv B e).bijective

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
  refine bijective_of_apply_single_monomial (basisOfReducedWords P n ω hω hprod) _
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
end TauCeti.KLR.QuiverHeckeAlgebra
