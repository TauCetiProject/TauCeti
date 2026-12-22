/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Head

/-!
# Composition multiplicities of proper standards

On a nonzero finite-length quotient of a standard module, the head contributes one copy
of its labelled simple. Strictly lower support of the radical means that this accounts
for the entire stratum. For a partial order it suffices to check the diagonal entry.

## References

* I. Ágoston, V. Dlab and E. Lukács,
  [Stratified algebras](https://agostoni.web.elte.hu/papers/stratified.pdf),
  Definition 1.1, for the totally ordered case.
* A. Frisk,
  [Two-step tilting for standardly stratified algebras](https://admjournal.luguniv.edu.ua/index.php/adm/article/download/998/527),
  §2.1, (wPS3), p. 40, for the strictly lower support condition in a preorder.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I) (i : I)
  {M : ModuleCat.{v} R}

variable [IsNoetherian R M] [IsArtinian R M]

section Preorder

variable [Preorder I]

variable [IsNoetherian R (properStandard D i)] [IsArtinian R (properStandard D i)]

private theorem properStandard_multiplicities :
    jordanHolderMultiplicity R (properStandard D i) (D.L i) = 1 ∧
      ∀ j, ¬ j < i → j ≠ i → jordanHolderMultiplicity R (properStandard D i) (D.L j) = 0 := by
  have h := supportedOn_jacobson_properStandard D i
  rw [← ker_properStandardHead D i] at h
  exact (D.supportedOn_ker_iff_jordanHolderMultiplicity i (properStandardHead D i)
    (s := {j | j < i}) (lt_irrefl i)).1 h

/-- The diagonal composition multiplicity of a finite-length proper standard is one. -/
theorem jordanHolderMultiplicity_properStandard_eq_one :
    jordanHolderMultiplicity R (properStandard D i) (D.L i) = 1 :=
  (properStandard_multiplicities D i).1

/-- All other composition factors of a finite-length proper standard lie strictly below
its label. In particular every other label in its stratum has multiplicity zero. -/
theorem jordanHolderMultiplicity_properStandard_eq_zero {j : I} (hj : ¬ j < i) (hne : j ≠ i) :
    jordanHolderMultiplicity R (properStandard D i) (D.L j) = 0 :=
  (properStandard_multiplicities D i).2 j hj hne

end Preorder

/-- **Largest quotient with head multiplicity one.** For a partial order, a nonzero
finite-length quotient of the standard factors uniquely through the proper standard
exactly when the labelled simple occurs once. -/
theorem existsUnique_properStandardπ_comp_eq_iff_jordanHolderMultiplicity_eq_one
    [PartialOrder I] (q : standardQuotient D.P i ⟶ M) [Epi q] (hq : q ≠ 0) :
    (∃! f : properStandard D i ⟶ M, properStandardπ D i ≫ f = q) ↔
      jordanHolderMultiplicity R M (D.L i) = 1 := by
  rw [existsUnique_properStandardπ_comp_eq_iff, map_jacobson_of_standardQuotient,
    supportedOn_jacobson_iff_jordanHolderMultiplicity_eq_one_of_standardQuotient D i q hq]

end TauCeti.StratifiedAlgebras
