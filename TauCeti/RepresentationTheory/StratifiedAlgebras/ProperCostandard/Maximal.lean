/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
import TauCeti.Algebra.Module.Injective.Envelope.CompositionFactor
import TauCeti.RingTheory.SimpleModule.Essential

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
  (i : I) (hL : ∀ j, Simple (L j)) (hd : ∀ j, Nonempty (L i ≅ L j) → j = i)
  {ι : ∀ j, L j ⟶ E j} (hι : ∀ j, IsInjectiveEnvelope (ι j).hom)
  (p : Submodule R (E i)) (hp : p ≠ ⊥)

variable [IsNoetherian R p] [IsArtinian R p]

include hL hd hι hp

/-- All factors outside the strict lower set come from the distinguished simple.
For a preorder this also rules out other simples in the same stratum. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity [LT I] [DecidableEq I] :
    p ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → jordanHolderMultiplicity R p (L j) = if j = i then 1 else 0 := by
  have : ∀ j, Injective (E j) := fun j ↦ (hι j).injective_obj
  have hne : p.subtype ≠ 0 := fun h ↦ hp (by simpa using congrArg LinearMap.range h)
  have hle := ((hι i).isEssential_range.range_le_range_of_ne_zero hne).trans_eq p.range_subtype
  rw [le_properCostandardSubmodule_iff ι i p hle]
  let e := LinearEquiv.ofInjective (ι i).hom (hι i).injective
  let q := (LinearMap.range (ι i).hom).submoduleOf p
  let a : q ≃ₗ[R] L i := (Submodule.submoduleOfEquivOfLe hle).trans e.symm
  have : IsSimpleModule R q := IsSimpleModule.congr a
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  refine ((hι j).forall_eq_zero_of_submodule_iff_jordanHolderMultiplicity_eq q).trans ?_
  split
  · subst j
    rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ a]
  next hj =>
    have h : IsEmpty (q ≃ₗ[R] L j) :=
      ⟨fun b ↦ hj (hd j ⟨(a.symm.trans b).toModuleIso⟩)⟩
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ h]

/-- For a partial order, a nonzero finite-length submodule of the ordinary costandard
lies in the proper costandard exactly when its diagonal multiplicity is one. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_one [PartialOrder I]
    (hs : p ≤ LinearMap.range (costandardι E i).hom) :
    p ≤ properCostandardSubmodule ι i ↔ jordanHolderMultiplicity R p (L i) = 1 := by
  classical
  have hsup := (le_range_costandardι_iff_jordanHolderMultiplicity i (fun j _ ↦ hL j)
    (ι := fun j _ ↦ ι j) (fun j _ ↦ hι j) p).mp hs
  rw [le_properCostandardSubmodule_iff_jordanHolderMultiplicity i hL hd hι p hp]
  constructor
  · intro h
    simpa using h i (lt_irrefl i)
  · intro h j hj
    split
    · subst j
      exact h
    next hji =>
      by_contra hn
      exact hj (lt_of_le_of_ne (hsup j hn) hji)

end TauCeti.StratifiedAlgebras
