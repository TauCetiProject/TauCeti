/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Cotrace.Support

/-!
# Costandard submodules

For an ordered family of injective hulls E, the costandard at a label i is the largest
submodule of E i admitting no nonzero maps to the excluded hulls E j, where j ≰ i.
This includes incomparable labels. The construction makes sense for any family and relation.
The factorization of maps from a left orthogonal object needs no injectivity.
Injectivity of the excluded targets ensures that the costandard itself is left orthogonal.

## References

* V. Dlab and C. M. Ringel, [The module theoretical approach to quasi-hereditary
  algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf), §1,
  definition of costandards and the dual of Lemma 1.2. Here the construction uses
  left modules over arbitrary rings.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (E : I → ModuleCat.{v} R) (i : I)

/-- The submodule of the hull at i killed by all maps to hulls at labels j ≰ i. -/
abbrev costandard : ModuleCat.{v} R :=
  Module.cotraceSubmodule (fun j : {j // ¬j ≤ i} ↦ E j) (E i)

/-- The inclusion of a costandard in its ambient module. -/
def costandardι : costandard E i ⟶ E i :=
  Module.cotraceι (fun j : {j // ¬j ≤ i} ↦ E j) (E i)

/-- The cotrace inclusion for the excluded labels is the costandard inclusion. -/
@[simp]
theorem cotraceι_eq_costandardι :
    Module.cotraceι (fun j : {j // ¬j ≤ i} ↦ E j) (E i) = costandardι E i :=
  (rfl)

instance : Mono (costandardι E i) := by
  rw [← cotraceι_eq_costandardι]
  infer_instance

/-- The underlying linear map is the native submodule inclusion. -/
@[simp↓]
theorem costandardι_hom :
    (costandardι E i).hom =
      (Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i)).subtype := by
  rw [← cotraceι_eq_costandardι, Module.cotraceι_hom]

/-- The image of the inclusion is the cotrace of the excluded family. -/
@[simp↓]
theorem range_costandardι :
    LinearMap.range (costandardι E i).hom =
      Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i) := by
  rw [costandardι_hom, Submodule.range_subtype]

/-- The costandard admits no nonzero map into an excluded injective module. -/
theorem costandard_hom_eq_zero (j : I) (hji : ¬j ≤ i) [Injective (E j)]
    (f : costandard E i ⟶ E j) : f = 0 :=
  Module.hom_cotraceSubmodule_eq_zero (fun k : {k // ¬k ≤ i} ↦ E k) (E i) ⟨j, hji⟩ f

/-- A nonzero map between costandards forces the label of the target to lie below
the label of the source. Only the ambient module at the target label must be injective. -/
theorem le_of_costandard_hom_ne_zero {i j : I} [Injective (E j)]
    {f : costandard E i ⟶ costandard E j} (hf : f ≠ 0) : j ≤ i := by
  by_contra hji
  exact hf (Limits.zero_of_comp_mono (costandardι E j)
    (costandard_hom_eq_zero E i j hji (f ≫ costandardι E j)))

variable (M : ModuleCat.{v} R) (hM : ∀ j, ¬j ≤ i → ∀ f : M ⟶ E j, f = 0)

/-- Every map from a module left orthogonal to the excluded family factors through the
costandard inclusion, uniquely and additively. -/
def costandardHomEquiv (hM : ∀ j, ¬j ≤ i → ∀ f : M ⟶ E j, f = 0) :
    (M ⟶ costandard E i) ≃+ (M ⟶ E i) :=
  Module.cotraceHomEquiv (fun j : {j // ¬j ≤ i} ↦ E j) (E i) M (fun j ↦ hM j j.property)

/-- The forward map is postcomposition with the costandard inclusion. -/
@[simp]
theorem costandardHomEquiv_apply (f : M ⟶ costandard E i) :
    costandardHomEquiv E i M hM f = f ≫ costandardι E i := by
  rw [costandardHomEquiv, Module.cotraceHomEquiv_apply, cotraceι_eq_costandardι]

/-- The inverse map is the unique factorization through the costandard inclusion. -/
@[reassoc (attr := simp)]
theorem costandardHomEquiv_symm_apply_ι (g : M ⟶ E i) :
    (costandardHomEquiv E i M hM).symm g ≫ costandardι E i = g := by
  rw [← costandardHomEquiv_apply E i M hM, AddEquiv.apply_symm_apply]

/-- A map into the ambient module factors through the costandard precisely when all
its composites to the excluded family vanish. -/
theorem existsUnique_comp_costandardι_iff (g : M ⟶ E i) :
    (∃! f : M ⟶ costandard E i, f ≫ costandardι E i = g) ↔
      ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, g ≫ f = 0 := by
  rw [← cotraceι_eq_costandardι, ← Module.range_le_cotraceFamily_iff_existsUnique,
    Module.range_le_cotraceFamily_iff_comp_eq_zero, Subtype.forall]

end TauCeti.StratifiedAlgebras
