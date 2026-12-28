/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Polynomial.Independence
public import TauCeti.RepresentationTheory.KLR.Sequence

/-!
# Independent polynomial normal forms of fixed content

`contentPolynomialCrossingWordTerm` is the operator of a normal form `ψ_ω p(y)e(i)`
on the polynomial module indexed by sequences of content `ν`. Its output is in the
summand indexed by `w • i`, where `w` is the product of the crossing word.

For any factorization of the parameter polynomials these operators, with monomials for `p` and one
reduced word for each permutation and source sequence, are linearly independent over
any commutative coefficient ring. This is the independence input for the basis theorem
of the fixed-content quiver Hecke algebra, including when the colour set is infinite.

The proof transfers `Parameters.linearIndependent_polynomialCrossingWordTerm` along
extension by zero from fixed-content families to all sequence families. No polynomial
representation of the presented algebra, domain assumption, or finiteness assumption
on the colour set is needed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, Propositions 3.7–3.8.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {I k : Type*} [CommRing k] {ν : I →₀ ℕ}

/-- Multiply a source polynomial by `p`, apply a crossing word, and insert the result
in the transported sequence summand of the fixed-content polynomial module. -/
def contentPolynomialCrossingWordTerm [DecidableEq I] (F : I → I → MvPolynomial (Fin 2) k)
    (ω : List (Fin (ν.degree - 1))) (i : Seq ν) :
    MvPolynomial (Fin ν.degree) k →ₗ[k]
      Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k) :=
  (LinearMap.compRight k
    ((LinearMap.single k (fun _ : Seq ν => MvPolynomial (Fin ν.degree) k)
      ((permCoxeterSystem ν.degree).wordProd ω • i)).comp
        (polynomialCrossingWord F ω i))).comp
    ((LinearMap.lcomp k _ (LinearMap.proj i)).comp
      (LinearMap.mul k (MvPolynomial (Fin ν.degree) k)))

/-- A normal-form operator reads its source and is supported on the permuted sequence. -/
@[simp]
theorem contentPolynomialCrossingWordTerm_apply [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (ω : List (Fin (ν.degree - 1))) (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k)
    (f : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialCrossingWordTerm F ω i p f =
      Pi.single ((permCoxeterSystem ν.degree).wordProd ω • i)
        (polynomialCrossingWord F ω i (p * f i)) := (rfl)

/-- Extend the output by zero and restrict the input to the fixed-content sequences. -/
private def extendContentOperator :
    Module.End k (Seq ν → MvPolynomial (Fin ν.degree) k) →ₗ[k]
      Module.End k ((Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :=
  (LinearMap.compRight k
    (Function.ExtendByZero.linearMap k (MvPolynomial (Fin ν.degree) k)
      (fun i : Seq ν => (i : Fin ν.degree → I)))).comp
    (LinearMap.lcomp k _ (LinearMap.funLeft k _ (fun i : Seq ν =>
      (i : Fin ν.degree → I))))

private theorem extendContentOperator_term [DecidableEq I]
    (F : I → I → MvPolynomial (Fin 2) k)
    (ω : List (Fin (ν.degree - 1))) (i : Seq ν) (p : MvPolynomial (Fin ν.degree) k) :
    extendContentOperator (contentPolynomialCrossingWordTerm F ω i p) =
      polynomialCrossingWordTerm F ω i p := by
  apply LinearMap.ext
  intro f
  funext j
  have hi : Function.Injective (fun i : Seq ν => (i : Fin ν.degree → I)) :=
    Subtype.val_injective
  have hsmul (w : Equiv.Perm (Fin ν.degree)) :
      ((w • i : Seq ν) : Fin ν.degree → I) = i ∘ (w⁻¹ : Equiv.Perm (Fin ν.degree)) :=
    funext fun r => Seq.smul_apply w i r
  simp only [extendContentOperator, LinearMap.comp_apply, LinearMap.compRight_apply,
    LinearMap.lcomp_apply, contentPolynomialCrossingWordTerm_apply,
    polynomialCrossingWordTerm_apply, Function.ExtendByZero.linearMap_apply, hi.extend_single,
    hsmul, LinearMap.funLeft_apply]

/-- Monomial normal-form operators of fixed content are linearly independent for any
factorization of the parameter polynomials. Reduced expressions may be chosen separately
for every source sequence. -/
theorem Parameters.linearIndependent_contentPolynomialCrossingWordTerm [DecidableEq I]
    {A : SymmetrizableDatum I} (P : Parameters A k) (F : I → I → MvPolynomial (Fin 2) k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (ω : Seq ν → Equiv.Perm (Fin ν.degree) → List (Fin (ν.degree - 1)))
    (hω : ∀ i w, (permCoxeterSystem ν.degree).IsReduced (ω i w))
    (hprod : ∀ i w, (permCoxeterSystem ν.degree).wordProd (ω i w) = w) :
    LinearIndependent k (fun b : Σ _ : Seq ν,
        Σ _ : Equiv.Perm (Fin ν.degree), Fin ν.degree →₀ ℕ =>
      contentPolynomialCrossingWordTerm F (ω b.1 b.2.1) b.1 (monomial b.2.2 1)) := by
  let ω' (c : Fin ν.degree → I) (w : Equiv.Perm (Fin ν.degree)) :=
    if h : (List.ofFn c : Multiset I) = ν.toMultiset then ω ⟨c, h⟩ w
    else (permCoxeterSystem ν.degree).reducedWord w
  have hred : ∀ c w, (permCoxeterSystem ν.degree).IsReduced (ω' c w) := by
    intro c w
    dsimp only [ω']
    split_ifs
    · exact hω _ _
    · exact (permCoxeterSystem ν.degree).isReduced_reducedWord w
  have hval : ∀ c w, (permCoxeterSystem ν.degree).wordProd (ω' c w) = w := by
    intro c w
    dsimp only [ω']
    split_ifs
    · exact hprod _ _
    · exact (permCoxeterSystem ν.degree).wordProd_reducedWord w
  let idx : (Σ _ : Seq ν, Σ _ : Equiv.Perm (Fin ν.degree), Fin ν.degree →₀ ℕ) →
      (Σ _ : Fin ν.degree → I, Σ _ : Equiv.Perm (Fin ν.degree), Fin ν.degree →₀ ℕ) :=
    Sigma.map (fun i : Seq ν => (i : Fin ν.degree → I)) fun _ => id
  have hinj : Function.Injective idx :=
    Subtype.val_injective.sigma_map fun _ => Function.injective_id
  have h := (P.linearIndependent_polynomialCrossingWordTerm F hF ω' hred hval).comp idx hinj
  apply LinearIndependent.of_comp extendContentOperator
  convert h using 1
  funext b
  simp only [Function.comp_apply, extendContentOperator_term]
  have hword : ω' (b.1 : Fin ν.degree → I) b.2.1 = ω b.1 b.2.1 :=
    dite_eq_left b.1.property
  simp only [idx, Sigma.map, hword, id_eq]

end TauCeti.KLR
