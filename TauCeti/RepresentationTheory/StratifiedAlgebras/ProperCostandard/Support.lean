/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Basic
import TauCeti.Algebra.Module.LinearMap.Defs

/-!
# Strict support of proper costandards

For a submodule containing the given simple, test maps out of that submodule
instead of the ambient module. Injectivity permits the passage between the tests.
In particular the quotient by the distinguished image is left orthogonal
to the envelopes outside the strict lower set.

## References

* A. Frisk, [Two-step tilting for standardly stratified algebras](
  https://admjournal.luguniv.edu.ua/index.php/adm/article/view/998),
  Algebra and Discrete Mathematics 3 (2004), no. 3, 38–59, §2.1, p. 40, dual of (wPS3).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LT I] {L E : I → ModuleCat.{v} R}
  (ι : ∀ j, L j ⟶ E j) (i : I)

/-- Maps into an excluded injective are determined on the distinguished submodule. -/
theorem properCostandard_hom_eq_zero {j : I} (hj : ¬j < i) [Injective (E j)]
    (f : properCostandard ι i ⟶ E j) (hf : properCostandardSocle ι i ≫ f = 0) : f = 0 := by
  let g := Injective.factorThru f (properCostandardι ι i)
  have hg : properCostandardι ι i ≫ g = f := Injective.comp_factorThru _ _
  have h : ι i ≫ g = 0 := by
    rw [← properCostandardSocle_ι ι i, Category.assoc, hg, hf]
  exact hg.symm.trans (properCostandardι_comp_eq_zero ι i hj g h)

section

variable {ι i}

/-- Maps into a proper costandard are detected on the marked image if the target
label is not strictly lower. -/
theorem properCostandardSocle_comp_eq_zero_iff {j : I} [Injective (E j)] (hj : ¬j < i)
    (f : properCostandard ι i ⟶ properCostandard ι j) :
    properCostandardSocle ι i ≫ f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Limits.zero_of_comp_mono (properCostandardι ι j)
    exact properCostandard_hom_eq_zero ι i hj _ (by rw [← Category.assoc, h, Limits.zero_comp])
  · rintro rfl
    exact Limits.comp_zero

end

/-- The quotient by the distinguished submodule admits no nonzero maps to the
injectives at labels outside the strict lower set. -/
theorem properCostandard_quotient_hom_eq_zero {j : I} (hj : ¬j < i) [Injective (E j)]
    (f : (properCostandard ι i ⧸ LinearMap.range (properCostandardSocle ι i).hom) →ₗ[R] E j) :
    f = 0 := by
  let p := LinearMap.range (properCostandardSocle ι i).hom
  apply (LinearMap.comp_eq_zero_iff_of_surjective p.mkQ_surjective f).mp
  have h := properCostandard_hom_eq_zero ι i hj (ModuleCat.ofHom (f.comp p.mkQ))
  suffices he : ModuleCat.ofHom (f.comp p.mkQ) = 0 from congrArg ModuleCat.Hom.hom he
  apply h
  apply ModuleCat.hom_ext
  simp [-properCostandardSocle_hom, p, LinearMap.comp_assoc, LinearMap.range_mkQ_comp]

/-- Lift a map when its source has strictly lower support modulo a marked subobject. -/
def properCostandardLiftOfComp {M S : ModuleCat.{v} R} (u : S ⟶ M)
    (hu : ∀ j, ¬j < i → ∀ f : M ⟶ E j, u ≫ f = 0 → f = 0)
    (g : M ⟶ E i) (a : S ⟶ L i) (ha : u ≫ g = a ≫ ι i) : M ⟶ properCostandard ι i :=
  properCostandardLift ι i g fun j hj f hf ↦ hu j hj _ (by
    rw [← Category.assoc, ha, Category.assoc, hf, Limits.comp_zero])

@[reassoc (attr := simp)]
theorem properCostandardLiftOfComp_ι {M S : ModuleCat.{v} R} (u : S ⟶ M)
    (hu : ∀ j, ¬j < i → ∀ f : M ⟶ E j, u ≫ f = 0 → f = 0)
    (g : M ⟶ E i) (a : S ⟶ L i) (ha : u ≫ g = a ≫ ι i) :
    properCostandardLiftOfComp ι i u hu g a ha ≫ properCostandardι ι i = g :=
  properCostandardLift_ι _ _ _ _

/-- Among submodules containing the marked image, the proper costandard is the largest
with strictly lower support modulo that image. -/
theorem le_properCostandardSubmodule_iff
    (hE : ∀ j, ¬j < i → Injective (E j)) (p : Submodule R (E i))
    (hp : LinearMap.range (ι i).hom ≤ p) :
    p ≤ properCostandardSubmodule ι i ↔
      ∀ j, ¬j < i → ∀ f : p →ₗ[R] E j,
        (∀ x : p, x.val ∈ LinearMap.range (ι i).hom → f x = 0) → f = 0 := by
  constructor
  · intro h j hj f hf
    have := hE j hj
    let g : E i ⟶ E j := Injective.factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom p.subtype)
    have hg (x : p) : g.hom x.val = f x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (Injective.comp_factorThru (ModuleCat.ofHom f) (ModuleCat.ofHom p.subtype))) x
    have hu : ι i ≫ g = 0 := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x ↦ ?_
      have hx := LinearMap.mem_range_self (ι i).hom x
      exact (hg ⟨_, hp hx⟩).trans (hf _ hx)
    exact LinearMap.ext fun x ↦ (hg x).symm.trans
      ((mem_properCostandardSubmodule_iff ι i _).mp (h x.property) j hj g hu)
  · intro h x hx
    refine (mem_properCostandardSubmodule_iff ι i x).mpr fun j hj f hf ↦ ?_
    have he : f.hom.comp p.subtype = 0 := by
      apply h j hj
      rintro y ⟨z, hz⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hz]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) z
    exact DFunLike.congr_fun he (⟨x, hx⟩ : p)

end TauCeti.StratifiedAlgebras
