/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support

/-!
# Multiplicities above an essential simple socle

Every nonzero submodule contains the essential simple socle. For a finite-length
submodule, maps killing that socle detect precisely the additional composition factors.
When the labels form a preorder, the test includes all labels in the same stratum.
For a partial order and a submodule already supported below or at the given label,
only the diagonal multiplicity remains to be tested.

## References

* A. Frisk, [Two-step tilting for standardly stratified algebras](
  https://admjournal.luguniv.edu.ua/index.php/adm/article/view/998),
  Algebra and Discrete Mathematics 3 (2004), no. 3, 38–59, §2.1, p. 40, dual of (wPS3).
* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), §1, Lemma 1.6.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} (i : I) (p : Submodule R (E i)) (hp : p ≠ ⊥)
  [IsNoetherian R p] [IsArtinian R p] [Simple (L i)] (hi : IsInjectiveEnvelope (ι i).hom)

include hi hp in
/-- The excluded multiplicities must already be accounted for by the marked submodule. -/
theorem le_properCostandardSubmodule_iff_multiplicity_eq [LT I]
    (hL : ∀ j, ¬j < i → Simple (L j))
    (hι : ∀ j, ¬j < i → IsInjectiveEnvelope (ι j).hom) :
    p ≤ properCostandardSubmodule ι i ↔ ∀ j, ¬j < i →
      jordanHolderMultiplicity R p (L j) = jordanHolderMultiplicity R (L i) (L j) := by
  have hne : p.subtype ≠ 0 := fun h ↦ hp (by simpa using congrArg LinearMap.range h)
  have hle := (hi.isEssential_range.range_le_range_of_ne_zero hne).trans_eq p.range_subtype
  rw [le_properCostandardSubmodule_iff ι i (fun j hj ↦ (hι j hj).injective_obj) p hle]
  let e := LinearEquiv.ofInjective (ι i).hom hi.injective
  let q := (LinearMap.range (ι i).hom).submoduleOf p
  let a : q ≃ₗ[R] L i := (Submodule.submoduleOfEquivOfLe hle).trans e.symm
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  have := hL j hj
  refine ((hι j hj).forall_eq_zero_of_submodule_iff_jordanHolderMultiplicity_eq q).trans ?_
  rw [jordanHolderMultiplicity_eq_of_linearEquiv a (L j)]

include hi hp in
/-- For distinct representatives at the tested labels, only the diagonal contributes. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity [LT I] [DecidableEq I]
    (hL : ∀ j, ¬j < i → Simple (L j))
    (hι : ∀ j, ¬j < i → IsInjectiveEnvelope (ι j).hom)
    (hd : ∀ j, ¬j < i → Nonempty (L i ≅ L j) → j = i) :
    p ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → jordanHolderMultiplicity R p (L j) = if j = i then 1 else 0 := by
  rw [le_properCostandardSubmodule_iff_multiplicity_eq i p hp hi hL hι]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  split
  · subst j
    rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl R _)]
  next hne =>
    have h : IsEmpty (L i ≃ₗ[R] L j) := ⟨fun b ↦ hne (hd j hj ⟨b.toModuleIso⟩)⟩
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ h]

include hi hp in
/-- Inside the ordinary costandard, a partial order leaves only the diagonal test.
No distinctness of the representatives is required. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_one [PartialOrder I]
    (hL : ∀ j, ¬j ≤ i → Simple (L j))
    (hι : ∀ j, ¬j ≤ i → IsInjectiveEnvelope (ι j).hom)
    (hs : p ≤ LinearMap.range (costandardι E i).hom) :
    p ≤ properCostandardSubmodule ι i ↔ jordanHolderMultiplicity R p (L i) = 1 := by
  have hsup := (le_range_costandardι_iff_jordanHolderMultiplicity i hL
    (ι := fun j _ ↦ ι j) hι p).mp hs
  have h₁ : ∀ j, ¬j < i → Simple (L j) := by
    intro j hj
    by_cases h : j = i
    · subst j
      infer_instance
    exact hL j (fun hji ↦ hj (lt_of_le_of_ne hji h))
  have h₂ : ∀ j, ¬j < i → IsInjectiveEnvelope (ι j).hom := by
    intro j hj
    by_cases h : j = i
    · subst j
      exact hi
    exact hι j (fun hji ↦ hj (lt_of_le_of_ne hji h))
  rw [le_properCostandardSubmodule_iff_multiplicity_eq i p hp hi h₁ h₂]
  have hone := jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
    (L i) (LinearEquiv.refl R (L i))
  constructor
  · exact fun h ↦ (h i (lt_irrefl i)).trans hone
  intro h j hj
  by_cases he : j = i
  · subst j
    exact h.trans hone.symm
  have hn : ¬j ≤ i := fun hji ↦ hj (lt_of_le_of_ne hji he)
  have hz : jordanHolderMultiplicity R p (L j) = 0 :=
    by_contra fun hne ↦ hn (hsup j hne)
  have hempty : IsEmpty (L i ≃ₗ[R] L j) := by
    refine ⟨fun e ↦ ?_⟩
    rw [← jordanHolderMultiplicity_congr e, h] at hz
    exact one_ne_zero hz
  rw [hz, jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ hempty]

end TauCeti.StratifiedAlgebras
