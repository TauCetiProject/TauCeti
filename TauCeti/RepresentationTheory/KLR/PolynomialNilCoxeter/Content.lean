/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.PolynomialNilCoxeter.Basic
public import TauCeti.RepresentationTheory.KLR.Polynomial.Content.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The polynomial–nilCoxeter algebra of fixed content

For a content `ν`, permutations move both the strand variables and the labels in `Seq ν`.
The skew nilCoxeter algebra for this action has terms `f e(i) T_w` with the product
prescribed by matching colour sequences and adding Coxeter lengths. Its monomial–permutation
basis is the model for the basis of the crossing-associated graded of `R(ν)`.

The construction uses the existing regular skew nilCoxeter algebra. Unlike the full product
on all sequences for infinitely many colours, its polynomial coefficient algebra has finitely
many summands for every colour type. Restriction from the all-sequence model is surjective
and preserves its standard terms. Over a commutative ring the fixed-content model is finite free
over invariant polynomial families, with rank `(ν.degree!)²` when the ring is nonzero.
No Cartan datum or crossing parameters are needed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial Module

variable {I : Type*}

section Semiring

variable (ν : I →₀ ℕ) (k : Type*) [CommSemiring k]

/-- The simultaneous action on strand variables and labels of the prescribed content. -/
abbrev contentSequencePolynomialAction :=
  labelPolynomialAction k (Seq ν) ν.degree (MulAction.toPermHom _ _)

/-- The fixed-content polynomial–nilCoxeter algebra, with its regular-operator realization. -/
abbrev contentPolynomialNilCoxeterAlgebra :=
  (permCoxeterSystem ν.degree).skewNilCoxeterAlgebra
    (contentSequencePolynomialAction ν k)

section Restriction

/-- Restrict the coefficients and embed them in the fixed-content model. -/
private def restrictedNilCoxeterCoeff :
    ((Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) →ₐ[k]
      contentPolynomialNilCoxeterAlgebra ν k :=
  ((permCoxeterSystem ν.degree).skewNilCoxeterCoeff (contentSequencePolynomialAction ν k)).comp
    (AlgHom.pi fun i : Seq ν =>
      Pi.evalAlgHom k (fun _ : Fin ν.degree → I => MvPolynomial (Fin ν.degree) k) i)

private theorem restrictedNilCoxeterCoeff_action (w : Equiv.Perm (Fin ν.degree))
    (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :
    restrictedNilCoxeterCoeff ν k (sequencePolynomialAction k I ν.degree w f) =
      (permCoxeterSystem ν.degree).skewNilCoxeterCoeff (contentSequencePolynomialAction ν k)
        (contentSequencePolynomialAction ν k w (fun i : Seq ν => f i)) := by
  unfold restrictedNilCoxeterCoeff
  simp only [AlgHom.comp_apply]
  congr 1
  funext i
  simp only [AlgHom.pi_apply, Pi.evalAlgHom_apply]
  rw [sequencePolynomialAction_apply, labelPolynomialAction_apply]
  apply congrArg (rename w)
  apply congrArg f
  funext r
  simp [MulAction.toPermHom, MulAction.toPerm, Seq.smul_apply]

/-- Restriction of the all-sequence polynomial–nilCoxeter model to one content.
It restricts coefficient families and preserves the standard nilCoxeter elements. -/
def restrictPolynomialNilCoxeter : polynomialNilCoxeterAlgebra k I ν.degree →ₐ[k]
    contentPolynomialNilCoxeterAlgebra ν k :=
  (permCoxeterSystem ν.degree).skewNilCoxeterLift (sequencePolynomialAction k I ν.degree)
    (restrictedNilCoxeterCoeff ν k)
    ((permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k))
    (CoxeterSystem.skewNilCoxeterT_one ..)
    (fun u v => CoxeterSystem.skewNilCoxeterT_mul _ _ u v)
    (fun w f => by
      rw [restrictedNilCoxeterCoeff_action]
      exact (permCoxeterSystem ν.degree).skewNilCoxeterT_mul_skewNilCoxeterCoeff
        (contentSequencePolynomialAction ν k) w (fun i : Seq ν => f i))

/-- Restriction keeps a polynomial family's values at sequences of the prescribed content. -/
@[simp]
theorem restrictPolynomialNilCoxeter_skewNilCoxeterCoeff
    (f : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) :
    restrictPolynomialNilCoxeter ν k
        ((permCoxeterSystem ν.degree).skewNilCoxeterCoeff
          (sequencePolynomialAction k I ν.degree) f) =
      (permCoxeterSystem ν.degree).skewNilCoxeterCoeff (contentSequencePolynomialAction ν k)
        (fun i : Seq ν => f i) :=
  CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterCoeff ..

/-- Restriction preserves a standard nilCoxeter element. -/
@[simp]
theorem restrictPolynomialNilCoxeter_skewNilCoxeterT (w : Equiv.Perm (Fin ν.degree)) :
    restrictPolynomialNilCoxeter ν k
        ((permCoxeterSystem ν.degree).skewNilCoxeterT (sequencePolynomialAction k I ν.degree) w) =
      (permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k) w :=
  CoxeterSystem.skewNilCoxeterLift_skewNilCoxeterT ..

/-- Restriction sends a term with a fixed-content label to the corresponding fixed-content term. -/
@[simp]
theorem restrictPolynomialNilCoxeter_polynomialNilCoxeterTerm (i : Seq ν)
    (w : Equiv.Perm (Fin ν.degree))
    (p : MvPolynomial (Fin ν.degree) k) :
    restrictPolynomialNilCoxeter ν k
        (polynomialNilCoxeterTerm k (Fin ν.degree → I) ν.degree
          (sequenceLabelAction ν.degree I) i w p) =
      polynomialNilCoxeterTerm k (Seq ν) ν.degree (MulAction.toPermHom _ _) i w p := by
  classical
  rw [polynomialNilCoxeterTerm_apply, polynomialNilCoxeterTerm_apply,
    ← CoxeterSystem.skewNilCoxeterCoeff_mul, map_mul,
    restrictPolynomialNilCoxeter_skewNilCoxeterCoeff,
    restrictPolynomialNilCoxeter_skewNilCoxeterT, CoxeterSystem.skewNilCoxeterCoeff_mul]
  congr 1
  funext j
  simp only [Pi.single_apply, funext_iff, Seq.ext_iff]

/-- Restriction kills a term whose label has a different multiset of colours. -/
@[simp]
theorem restrictPolynomialNilCoxeter_polynomialNilCoxeterTerm_of_content_ne
    (i : Fin ν.degree → I) (w : Equiv.Perm (Fin ν.degree))
    (p : MvPolynomial (Fin ν.degree) k)
    (hi : (List.ofFn i : Multiset I) ≠ ν.toMultiset) :
    restrictPolynomialNilCoxeter ν k
        (polynomialNilCoxeterTerm k (Fin ν.degree → I) ν.degree
          (sequenceLabelAction ν.degree I) i w p) = 0 := by
  classical
  have hzero : (fun j : Seq ν =>
      (Pi.single i p : (Fin ν.degree → I) → MvPolynomial (Fin ν.degree) k) j) = 0 := by
    funext j
    have hji : (j : Fin ν.degree → I) ≠ i := by
      intro h
      exact hi (h ▸ j.ofFn_eq)
    simp [hji]
  rw [polynomialNilCoxeterTerm_apply, ← CoxeterSystem.skewNilCoxeterCoeff_mul, map_mul,
    restrictPolynomialNilCoxeter_skewNilCoxeterCoeff, hzero, map_zero, zero_mul]

/-- Every fixed-content term, hence every element of the model, lifts to the all-sequence model. -/
theorem restrictPolynomialNilCoxeter_surjective :
    Function.Surjective (restrictPolynomialNilCoxeter ν k) := by
  suffices h : LinearMap.range (restrictPolynomialNilCoxeter ν k).toLinearMap = ⊤ from
    LinearMap.range_eq_top.mp h
  rw [eq_top_iff,
    ← (polynomialNilCoxeterBasis k (Seq ν) ν.degree (MulAction.toPermHom _ _)).span_eq,
    Submodule.span_le]
  rintro _ ⟨⟨⟨i, a⟩, w⟩, rfl⟩
  exact ⟨polynomialNilCoxeterTerm k (Fin ν.degree → I) ν.degree
    (sequenceLabelAction ν.degree I) i w (monomial a 1), by simp⟩

end Restriction

end Semiring

section Ring

variable (ν : I →₀ ℕ) (k : Type*) [CommRing k]

/-- The fixed-content polynomial–nilCoxeter model is free over invariant polynomial families. -/
instance instFreeContentPolynomialNilCoxeter :
    Free (contentPolynomialInvariants ν k) (contentPolynomialNilCoxeterAlgebra ν k) :=
  Module.Free.trans (S := Seq ν → MvPolynomial (Fin ν.degree) k)

/-- The fixed-content model is finite over invariant polynomial families. -/
instance instFiniteContentPolynomialNilCoxeter :
    Module.Finite (contentPolynomialInvariants ν k) (contentPolynomialNilCoxeterAlgebra ν k) :=
  Module.Finite.trans (Seq ν → MvPolynomial (Fin ν.degree) k) _

/-- Over a nonzero ring the model has rank `(ν.degree!)²` over invariant polynomial families. -/
@[simp]
theorem finrank_contentPolynomialNilCoxeterAlgebra [Nontrivial k] :
    finrank (contentPolynomialInvariants ν k) (contentPolynomialNilCoxeterAlgebra ν k) =
      ν.degree.factorial ^ 2 := by
  rw [← Module.finrank_mul_finrank (contentPolynomialInvariants ν k)
    (Seq ν → MvPolynomial (Fin ν.degree) k), finrank_contentPolynomialInvariants,
    finrank_eq_nat_card_basis ((permCoxeterSystem ν.degree).skewNilCoxeterBasis
      (contentSequencePolynomialAction ν k)), Nat.card_perm, Nat.card_fin, pow_two]

end Ring

end TauCeti.KLR
