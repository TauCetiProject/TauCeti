/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
import TauCeti.Algebra.Module.LinearMap.Defs

/-!
# Multiplicities above an essential simple socle

Every nonzero submodule contains the essential simple socle. For a finite-length
submodule, maps killing that socle detect precisely the additional composition factors.
When the labels form a preorder, the test includes all labels in the same stratum.
For a partial order and a submodule already supported below or at the given label,
only the diagonal multiplicity remains to be tested.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {M : ModuleCat.{v} R}

private theorem hom_eq_zero_on_submodule_iff {S J : ModuleCat.{v} R} [Simple S]
    {e : S ⟶ J} (he : IsInjectiveEnvelope e.hom)
    [IsNoetherian R M] [IsArtinian R M] (q : Submodule R M) :
    (∀ f : M →ₗ[R] J, (∀ x ∈ q, f x = 0) → f = 0) ↔
      jordanHolderMultiplicity R M S = jordanHolderMultiplicity R q S := by
  rw [jordanHolderMultiplicity_eq_submodule_add_quotient q, Nat.add_eq_left,
    ← not_ne_iff, he.jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
  constructor
  · rintro h ⟨g, hg⟩
    apply hg
    apply (LinearMap.comp_eq_zero_iff_of_surjective q.mkQ_surjective g).mp
    exact h _ fun x hx ↦ by simp [(Submodule.Quotient.mk_eq_zero q).mpr hx]
  · intro h f hf
    have hker : q ≤ LinearMap.ker f := fun x hx ↦ hf x hx
    have hg : q.liftQ f hker = 0 := by_contra fun hn ↦ h ⟨_, hn⟩
    rw [← Submodule.liftQ_mkQ q f hker, hg, LinearMap.zero_comp]

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  (i : I) (hL : ∀ j, Simple (L j)) (hd : ∀ j, Nonempty (L i ≅ L j) → j = i)
  {ι : ∀ j, L j ⟶ E j} (hι : ∀ j, IsInjectiveEnvelope (ι j).hom)
  (p : Submodule R (E i)) (hp : p ≠ ⊥)

include hL hι hp in
private theorem range_le_of_ne_bot :
    LinearMap.range (ι i).hom ≤ p := by
  obtain ⟨hinj, hess⟩ := (ModuleCat.isEssentialMono_iff _).mp (hι i).isEssentialMono
  have ha : IsAtom (LinearMap.range (ι i).hom) := isSimpleModule_iff_isAtom.mp
    (IsSimpleModule.congr (LinearEquiv.ofInjective _ hinj).symm)
  exact (isLeast_ne_bot_iff_isAtom_and_isEssential.mpr ⟨ha, hess⟩).2 hp

variable [IsNoetherian R p] [IsArtinian R p]

include hL hd hι hp

/-- All factors outside the strict lower set come from the distinguished simple.
For a preorder this also rules out other simples in the same stratum. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity [LT I] [DecidableEq I] :
    p ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → jordanHolderMultiplicity R p (L j) = if j = i then 1 else 0 := by
  have : ∀ j, Injective (E j) := fun j ↦ (hι j).injective_obj
  have hle := range_le_of_ne_bot i hL hι p hp
  rw [le_properCostandardSubmodule_iff ι i p hle]
  let e := LinearEquiv.ofInjective (ι i).hom
    ((ModuleCat.isEssentialMono_iff _).mp (hι i).isEssentialMono).1
  let q := (LinearMap.range (ι i).hom).submoduleOf p
  let a : q ≃ₗ[R] L i := (Submodule.submoduleOfEquivOfLe hle).trans e.symm
  have : IsSimpleModule R q := IsSimpleModule.congr a
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  refine (hom_eq_zero_on_submodule_iff (M := ModuleCat.of R p) (hι j) q).trans ?_
  split
  · subst j
    rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ a]
  next hj =>
    have h : IsEmpty (q ≃ₗ[R] L j) :=
      ⟨fun b ↦ hj (hd j ⟨(a.symm.trans b).toModuleIso⟩)⟩
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ h]

/-- Inside the ordinary costandard for a partial order, the proper costandard
is the largest submodule with diagonal multiplicity one when it has finite length. -/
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
