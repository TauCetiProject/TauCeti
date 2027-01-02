/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Support
public import TauCeti.Algebra.Module.Injective.Envelope.CompositionFactor

/-!
# Multiplicities above an essential simple socle

For any finite-length submodule, maps killing its intersection with the marked image
detect the additional composition factors. If the image is an essential simple socle,
every nonzero submodule contains it.
When the labels form a preorder, the test includes all labels in the same stratum.
At a singleton stratum, a submodule already supported below or at the given label
needs only the diagonal multiplicity test. This applies in particular to partial orders.

## References

* A. Frisk, [Two-step tilting for standardly stratified algebras](
  https://admjournal.luguniv.edu.ua/index.php/adm/article/view/998),
  Algebra and Discrete Mathematics 3 (2004), no. 3, 38–59, §2.1, p. 40, dual of (wPS3).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  {ι : ∀ j, L j ⟶ E j} (i : I) (p : Submodule R (E i))
  [IsNoetherian R p] [IsArtinian R p]

/-- At every excluded label the multiplicity in a submodule must already occur in
its intersection with the marked image, viewed as a submodule of `p`. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_submoduleOf [LT I]
    (hL : ∀ j, ¬j < i → Simple (L j))
    (hι : ∀ j, ¬j < i → IsInjectiveEnvelope (ι j).hom) :
    p ≤ properCostandardSubmodule ι i ↔ ∀ j, ¬j < i →
      jordanHolderMultiplicity R p (L j) =
        jordanHolderMultiplicity R ((LinearMap.range (ι i).hom).submoduleOf p) (L j) := by
  rw [le_properCostandardSubmodule_iff ι i (fun j hj ↦ (hι j hj).injective_obj) p]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  have := hL j hj
  exact (hι j hj).forall_eq_zero_of_submodule_iff_jordanHolderMultiplicity_eq
    ((LinearMap.range (ι i).hom).submoduleOf p)

variable (hp : p ≠ ⊥) [Simple (L i)]

section

variable (hi : IsEssential (LinearMap.range (ι i).hom))

include hi hp in
/-- For a nonzero submodule containing the essential simple socle, membership is tested
by comparing its multiplicities at excluded labels with those of the socle. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq [LT I]
    (hL : ∀ j, ¬j < i → Simple (L j))
    (hι : ∀ j, ¬j < i → IsInjectiveEnvelope (ι j).hom) :
    p ≤ properCostandardSubmodule ι i ↔ ∀ j, ¬j < i →
      jordanHolderMultiplicity R p (L j) = jordanHolderMultiplicity R (L i) (L j) := by
  rw [le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_submoduleOf i p hL hι]
  simp only [hi.jordanHolderMultiplicity_submoduleOf_range_eq hp]

include hi hp in
/-- For distinct representatives at the tested labels, only the diagonal contributes. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_ite
    [LT I] [DecidableEq I]
    (hL : ∀ j, ¬j < i → Simple (L j))
    (hι : ∀ j, ¬j < i → IsInjectiveEnvelope (ι j).hom)
    (hd : ∀ j, ¬j < i → Nonempty (L i ≅ L j) → j = i) :
    p ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → jordanHolderMultiplicity R p (L j) = if j = i then 1 else 0 := by
  rw [le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq i p hp hi hL hι]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
  split
  · subst j
    rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl R _)]
  next hne =>
    have h : IsEmpty (L i ≃ₗ[R] L j) := ⟨fun b ↦ hne (hd j hj ⟨b.toModuleIso⟩)⟩
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ h]

end

variable (hi : IsInjectiveEnvelope (ι i).hom)

include hi hp in
/-- At a singleton stratum, a nonzero submodule of the ordinary costandard lies in
the proper costandard exactly when the marked simple occurs once. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_one_of_singleton_stratum
    [Preorder I] (hsingle : ∀ j, j ≤ i → i ≤ j → j = i)
    (hs : p ≤ LinearMap.range (costandardι E i).hom) :
    p ≤ properCostandardSubmodule ι i ↔ jordanHolderMultiplicity R p (L i) = 1 := by
  have := hi.injective_obj
  let q := (LinearMap.range (ι i).hom).submoduleOf p
  have hdiag := hi.forall_eq_zero_of_submodule_iff_jordanHolderMultiplicity_eq q
  rw [hi.isEssential_range.jordanHolderMultiplicity_submoduleOf_range_eq hp (L i),
    jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (LinearEquiv.refl R _)]
    at hdiag
  rw [← hdiag]
  constructor
  · intro h
    exact eq_zero_of_le_properCostandardSubmodule ι i h (lt_irrefl i)
  intro h x hx
  refine (mem_properCostandardSubmodule_iff ι i x).mpr fun j hj f hf ↦ ?_
  by_cases hji : j ≤ i
  · have hji_eq := hsingle j hji (not_lt_iff_le_imp_ge.mp hj hji)
    subst j
    have he : f.hom.comp p.subtype = 0 := by
      have hker : LinearMap.range (ι i).hom ≤ LinearMap.ker f.hom :=
        LinearMap.range_le_ker_iff.mpr (ModuleCat.hom_ext_iff.mp hf)
      exact h _ fun _ hy ↦ hker hy
    exact DFunLike.congr_fun he (⟨x, hx⟩ : p)
  · obtain ⟨y, rfl⟩ := hs hx
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (costandardι_comp_eq_zero E i hji f)) y

include hi hp in
/-- Inside the ordinary costandard, a partial order leaves only the diagonal test.
No distinctness of the representatives is required. -/
theorem le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_one [PartialOrder I]
    (hs : p ≤ LinearMap.range (costandardι E i).hom) :
    p ≤ properCostandardSubmodule ι i ↔ jordanHolderMultiplicity R p (L i) = 1 :=
  le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_one_of_singleton_stratum
    i p hp hi (fun _ hji hij ↦ le_antisymm hji hij) hs

omit p [IsNoetherian R p] [IsArtinian R p] [Simple (L i)] in
/-- Outside the strictly lower labels, the only composition factor of the proper costandard at
`i` is its socle `L i`, which occurs once. -/
theorem jordanHolderMultiplicity_properCostandard_of_not_lt
    (hL : ∀ k, Simple (L k)) (hd : ∀ i j, Nonempty (L i ≅ L j) → i = j)
    [∀ j, Injective (E j)] [LT I] [DecidableEq I]
    (hι : ∀ i, IsEssentialMono (ι i)) {i j : I} (hj : ¬ j < i)
    [IsNoetherian R (properCostandard ι i)] [IsArtinian R (properCostandard ι i)] :
    jordanHolderMultiplicity R (properCostandard ι i) (L j) = if j = i then 1 else 0 := by
  have := hL i
  have hE (k : I) : IsInjectiveEnvelope (ι k).hom :=
    (isInjectiveEnvelope_iff_injective_and_isEssentialMono _).mpr ⟨inferInstance, hι k⟩
  have hp : properCostandardSubmodule ι i ≠ ⊥ := by
    intro h
    have := (hι i).mono
    have := Submodule.subsingleton_iff_eq_bot.mpr h
    exact Simple.not_isZero (L i) (Limits.IsZero.of_mono (properCostandardSocle ι i)
      (ModuleCat.isZero_of_subsingleton (properCostandard ι i)))
  exact (le_properCostandardSubmodule_iff_jordanHolderMultiplicity_eq_ite i _ hp
    (hE i).isEssential_range (fun k _ ↦ hL k) (fun k _ ↦ hE k)
    (fun k _ h ↦ (hd i k h).symm)).mp le_rfl j hj

end TauCeti.StratifiedAlgebras
