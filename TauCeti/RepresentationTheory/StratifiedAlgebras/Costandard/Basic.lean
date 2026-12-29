/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Cotrace.Coreflection

/-!
# Costandard submodules

For an ordered family of injective hulls E, the costandard at a label i is the largest
submodule of E i admitting no nonzero maps to the excluded hulls E j, where j ≰ i.
This includes incomparable labels. The construction makes sense for any family and relation.
A map into E i factors through the costandard precisely when its composites into the
excluded family vanish. In particular, every map from a left orthogonal module factors.
Injectivity of the excluded targets ensures that the costandard itself is left orthogonal.

The projective-side constructions `TauCeti.StratifiedAlgebras.standardQuotient` and
`TauCeti.StratifiedAlgebras.standardQuotientHomEquiv` are the model for this API.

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

/-- The costandard admits no nonzero map into an excluded injective module. -/
theorem costandard_hom_eq_zero (j : I) (hji : ¬j ≤ i) [Injective (E j)]
    (f : costandard E i ⟶ E j) : f = 0 :=
  Module.cotraceSubmodule_hom_eq_zero (fun k : {k // ¬k ≤ i} ↦ E k) (E i) ⟨j, hji⟩ f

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

/-- The cotrace Hom equivalence for the excluded labels is the costandard equivalence. -/
@[simp]
theorem cotraceHomEquiv_eq_costandardHomEquiv
    (h : ∀ j : {j // ¬j ≤ i}, ∀ f : M ⟶ E j, f = 0) :
    Module.cotraceHomEquiv (fun j : {j // ¬j ≤ i} ↦ E j) (E i) M h =
      costandardHomEquiv E i M (fun j hj ↦ h ⟨j, hj⟩) := (rfl)

/-- The forward map is postcomposition with the costandard inclusion. -/
@[simp]
theorem costandardHomEquiv_apply (f : M ⟶ costandard E i) :
    costandardHomEquiv E i M hM f = f ≫ costandardι E i := by
  rw [costandardHomEquiv, Module.cotraceHomEquiv_apply, cotraceι_eq_costandardι]

/-- Restrict a map to the costandard when its composites to the excluded family vanish. -/
def costandardLift {M : ModuleCat.{v} R} (g : M ⟶ E i)
    (hg : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, g ≫ f = 0) : M ⟶ costandard E i :=
  Module.cotraceLift (fun j : {j // ¬j ≤ i} ↦ E j) (E i) M g
    ((Module.range_le_cotraceFamily_iff_comp_eq_zero _ _ _ g).2 fun j ↦ hg j j.property)

/-- The cotrace lift for the excluded labels is the costandard lift. -/
@[simp]
theorem cotraceLift_eq_costandardLift {M : ModuleCat.{v} R} (g : M ⟶ E i)
    (h : LinearMap.range g.hom ≤
      Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i)) :
    Module.cotraceLift (fun j : {j // ¬j ≤ i} ↦ E j) (E i) M g h =
      costandardLift E i g (fun j hj ↦
        (Module.range_le_cotraceFamily_iff_comp_eq_zero (fun k : {k // ¬k ≤ i} ↦ E k)
          (E i) M g).1 h ⟨j, hj⟩) := (rfl)

/-- The underlying linear map of the lift is the codomain restriction to the costandard. -/
@[simp]
theorem costandardLift_hom {M : ModuleCat.{v} R} (g : M ⟶ E i)
    (hg : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, g ≫ f = 0) :
    (costandardLift E i g hg).hom =
      g.hom.codRestrict (Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i))
        (fun x ↦ ((Module.range_le_cotraceFamily_iff_comp_eq_zero
          (fun j : {j // ¬j ≤ i} ↦ E j) (E i) M g).2 fun j ↦ hg j j.property)
            (LinearMap.mem_range_self g.hom x)) := by
  rw [costandardLift, Module.cotraceLift_hom]

/-- Postcomposition with the costandard inclusion recovers the original map. -/
@[reassoc (attr := simp)]
theorem costandardLift_ι {M : ModuleCat.{v} R} (g : M ⟶ E i)
    (hg : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, g ≫ f = 0) :
    costandardLift E i g hg ≫ costandardι E i = g := by
  rw [costandardLift, ← cotraceι_eq_costandardι, Module.cotraceLift_ι]

instance {M : ModuleCat.{v} R} (g : M ⟶ E i) [Mono g]
    (hg : ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, g ≫ f = 0) :
    Mono (costandardLift E i g hg) :=
  mono_of_mono_fac (costandardLift_ι E i g hg)

/-- The inverse of the Hom equivalence restricts the map to the costandard. -/
@[simp]
theorem costandardHomEquiv_symm_apply (g : M ⟶ E i) :
    (costandardHomEquiv E i M hM).symm g =
      costandardLift E i g (fun j hj f ↦ hM j hj (g ≫ f)) := by
  rw [costandardHomEquiv, Module.cotraceHomEquiv_symm_apply, costandardLift]

/-- Every map from the ambient module to an excluded label kills the costandard. -/
theorem costandardι_comp_eq_zero {k : I} (hk : ¬k ≤ i) (f : E i ⟶ E k) :
    costandardι E i ≫ f = 0 :=
  (Module.range_le_cotraceFamily_iff_comp_eq_zero
    (fun j : {j // ¬j ≤ i} ↦ E j) (E i) _ (costandardι E i)).mp
    (by simp only [costandardι_hom, Submodule.range_subtype, le_refl]) ⟨k, hk⟩ f

/-- An ambient map carries the costandard into the costandard at a higher label. -/
theorem costandardι_comp_comp_eq_zero
    {I : Type w} [Preorder I] {E : I → ModuleCat.{v} R} {i j k : I} (hij : i ≤ j) (hk : ¬k ≤ j)
    (g : E i ⟶ E j) (f : E j ⟶ E k) : (costandardι E i ≫ g) ≫ f = 0 := by
  rw [Category.assoc]
  exact costandardι_comp_eq_zero E i (fun hki ↦ hk (hki.trans hij)) _

/-- A map into the ambient module factors through the costandard precisely when all
its composites to the excluded family vanish. -/
theorem existsUnique_comp_costandardι_iff (g : M ⟶ E i) :
    (∃! f : M ⟶ costandard E i, f ≫ costandardι E i = g) ↔
      ∀ j, ¬j ≤ i → ∀ f : E i ⟶ E j, g ≫ f = 0 := by
  rw [← cotraceι_eq_costandardι, ← Module.range_le_cotraceFamily_iff_existsUnique,
    Module.range_le_cotraceFamily_iff_comp_eq_zero, Subtype.forall]

/-- A monomorphism with costandard image identifies its source with the costandard. -/
noncomputable def costandardIsoOfRangeEq {N : ModuleCat.{v} R} (u : N ⟶ E i) [Mono u]
    (h : LinearMap.range u.hom =
      Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i)) :
    N ≅ costandard E i :=
  ((LinearEquiv.ofInjective u.hom ((ModuleCat.mono_iff_injective u).mp inferInstance)).trans
    (LinearEquiv.ofEq _ _ h)).toModuleIso

/-- The recognition isomorphism recovers the original embedding. -/
@[reassoc (attr := simp)]
theorem costandardIsoOfRangeEq_hom_ι {N : ModuleCat.{v} R} (u : N ⟶ E i) [Mono u]
    (h : LinearMap.range u.hom =
      Module.cotraceFamily R (fun j : {j // ¬j ≤ i} ↦ ↥(E j)) (E i)) :
    (costandardIsoOfRangeEq E i u h).hom ≫ costandardι E i = u := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, costandardι_hom, costandardIsoOfRangeEq,
    LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]

variable {E} {E' : I → ModuleCat.{v} R}

/-- Transport costandards along pointwise isomorphisms of the ambient modules. -/
def costandardIso (e : ∀ j, E j ≅ E' j) (i : I) : costandard E i ≅ costandard E' i :=
  Module.cotraceSubmoduleCongr (fun j : {j // ¬j ≤ i} ↦ e j) (e i)

/-- Transport is compatible with the costandard inclusions. -/
@[reassoc (attr := simp)]
theorem costandardIso_hom_ι (e : ∀ j, E j ≅ E' j) (i : I) :
    (costandardIso e i).hom ≫ costandardι E' i = costandardι E i ≫ (e i).hom := by
  rw [costandardIso, ← cotraceι_eq_costandardι, ← cotraceι_eq_costandardι,
    Module.cotraceSubmoduleCongr_hom_ι]

end TauCeti.StratifiedAlgebras
