/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Length
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.HomMultiplicity
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom
import TauCeti.RingTheory.Length.Free

/-!
# Weighted reciprocity for prestandard stratifications

A standard flag of `M` computes the length of `Hom(M, properCostandard ι j)`. The only contributing
factor is `Δ(j)`, and its contribution is the length of the endomorphism ring of
the simple `L(j)`. Positivity alone detects a nonzero multiplicity, even if the weight is infinite.
Over an Artin algebra this weight is finite and positive, so
the number of occurrences of each label is independent of the flag.

For a projective cover `P(i)`, computing the same length along a composition
series of `properCostandard ι j` gives weighted BGG reciprocity. The two weights need not be equal.
The proof keeps distinct labels in a common stratum.

## References

* I. Ágoston, V. Dlab and E. Lukács, [Stratified algebras](
  https://agostoni.web.elte.hu/papers/stratified.pdf), Theorem 2.5,
  for the division algebra weights over a field.
* A. Frisk, *Dlab's theorem and tilting modules for stratified algebras*,
  J. Algebra 314 (2007), 507–537, §4.1, Lemma 6 (preprint numbering),
  for preorders over an algebraically closed field.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {A : Type u} [Ring A] {I : Type w} {E : I → ModuleCat.{v} A}

namespace IsPrestandardlyStratified

variable [Preorder I] {D : LabelledCovers.{u, v} A I} {ι : ∀ i, D.L i ⟶ E i}

variable [∀ i, Injective (E i)] {M : ModuleCat.{v} A}
  {B : ExactStructure (ModuleCat.{v} A)}
  (R : Type*) [CommRing R] [Algebra R A]
  (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))

include h hι

/-- A proper costandard detects its label in a standard flag with weight
the endomorphism length of the corresponding simple. -/
theorem length_hom_properCostandard
    (hM : B.hasFiniteFlag (ObjectProperty.ofObj (standardQuotient D.P)).isoClosure M) (j : I) :
    Module.length R (M ⟶ properCostandard ι j) =
      hM.multiplicities j * Module.length R (Module.End A (D.L j)) := by
  let := HasExt.standard (ModuleCat.{v} A)
  have := (hι j).mono
  rw [hM.length_hom_eq_multiplicities_mul R
    (fun i hne ↦ hom_standardQuotient_properCostandard_eq_zero
      (fun _ ↦ ⟨ι i, (hι i).mono⟩) (fun _ ↦ inferInstance) (fun _ ↦ ⟨ι j, hι j⟩) hne)
    (fun _ ↦ h.ext_standardQuotient_properCostandard_eq_zero hι),
    (standardProperCostandardHomLinearEquiv ι j R).length_eq,
    (ModuleCat.homLinearEquiv (S := R) (M := D.L j) (N := D.L j)).length_eq]

/-- On a preorder, a proper costandard detects exactly the nonzero multiplicities
of its label in a standard flag. No finiteness of the endomorphism weight is needed. -/
theorem multiplicities_ne_zero_iff_exists_properCostandard_hom_ne_zero
    (hM : B.hasFiniteFlag (ObjectProperty.ofObj (standardQuotient D.P)).isoClosure M) (j : I) :
    hM.multiplicities j ≠ 0 ↔ ∃ g : M ⟶ properCostandard ι j, g ≠ 0 := by
  have hw : Subsingleton (M ⟶ properCostandard ι j) ↔ hM.multiplicities j = 0 := by
    simpa [Module.length_eq_zero_iff, not_subsingleton (Module.End A (D.L j))] using
      congrArg (· = 0) (h.length_hom_properCostandard ℤ hι hM j)
  rw [← nontrivial_iff_exists_ne, ← not_subsingleton_iff_nontrivial, hw]

/-- Every labelled standard flag computes the same multiplicity at a label of
finite endomorphism weight. For Artin algebras the weight condition is automatic. -/
theorem standard_multiplicities_apply_eq_card [DecidableEq I]
    (hM : B.hasFiniteFlag (ObjectProperty.ofObj (standardQuotient D.P)).isoClosure M)
    {B' : ExactStructure (ModuleCat.{v} A)} {P : ObjectProperty (ModuleCat.{v} A)}
    {n : ℕ} {F : ExactStructure.FiniteFlag B' P M n} {l : Fin n → I}
    (hl : F.IsLabeling (standardQuotient D.P) l) (j : I)
    (hw : 0 < (Module.length R (Module.End A (D.L j))).toNat := by
      apply TauCeti.length_end_toNat_pos_of_isSimpleModule) :
    hM.multiplicities j = (Finset.univ.filter fun m ↦ l m = j).card := by
  let := HasExt.standard (ModuleCat.{v} A)
  refine hM.multiplicities_apply_eq_card_of_length_hom R
    (fun i hne ↦ hom_standardQuotient_properCostandard_eq_zero
      (fun _ ↦ ⟨ι i, (hι i).mono⟩) (fun _ ↦ inferInstance) (fun _ ↦ ⟨ι j, hι j⟩) hne)
    (fun _ ↦ h.ext_standardQuotient_properCostandard_eq_zero hι) ?_ hl
  have := (hι j).mono
  rwa [(standardProperCostandardHomLinearEquiv ι j R).length_eq,
    (ModuleCat.homLinearEquiv (S := R) (M := D.L j) (N := D.L j)).length_eq]

/-- **Weighted BGG reciprocity** for the projective at `i` and the proper costandard
at `j`. Only the latter needs finite length over the algebra. -/
theorem weighted_reciprocity (i j : I)
    [IsNoetherian A (properCostandard ι j)] [IsArtinian A (properCostandard ι j)] :
    (h.hasFiniteFlag_standardQuotient_P i).multiplicities j *
        Module.length R (Module.End A (D.L j)) =
      jordanHolderMultiplicity A (properCostandard ι j) (D.L i) *
        Module.length R (Module.End A (D.L i)) := by
  rw [← h.length_hom_properCostandard R hι,
    (ModuleCat.homLinearEquiv (S := R) (M := D.P i) (N := properCostandard ι j)).length_eq]
  exact (D.cover i).length_linearMap_eq_jordanHolderMultiplicity_mul_length_end _

/-- The dimension formula over a field. In the infinite-dimensional case
`Module.finrank` records an infinite weight as zero.

For a finite-dimensional algebra, also import
`TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.ArtinAlgebra`.
Then finite length gives both the Noetherian and Artinian instances on the proper costandard.
```lean
obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
  (isFiniteLength_properCostandard k ι j ((ModuleCat.isEssentialMono_iff _).mp (hι j)).2)
``` -/
theorem weighted_reciprocity_finrank (k : Type*) [Field k] [Algebra k A] (i j : I)
    [IsNoetherian A (properCostandard ι j)] [IsArtinian A (properCostandard ι j)] :
    (h.hasFiniteFlag_standardQuotient_P i).multiplicities j *
        Module.finrank k (Module.End A (D.L j)) =
      jordanHolderMultiplicity A (properCostandard ι j) (D.L i) *
        Module.finrank k (Module.End A (D.L i)) := by
  simpa only [ENat.toNat_mul, ENat.toNat_natCast, Module.toNat_length_eq_finrank] using
    congrArg ENat.toNat (h.weighted_reciprocity k hι i j)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras
