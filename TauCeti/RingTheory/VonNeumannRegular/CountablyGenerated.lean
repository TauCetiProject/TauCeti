/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.VonNeumannRegular

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.VonNeumannRegular.CountablyGenerated

/-!
# Countably generated submodules over a von Neumann regular ring

**Kaplansky's theorem**: over a von Neumann regular ring `A`, a countably generated submodule of a
projective left `A`-module is projective (`Submodule.projective_span_of_countable`). In particular,
countably generated left ideals of `A` are projective, the case `M = A`.

Following the category-first convention, this is deduced from the statement for the one-object
category `SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules
(`TauCeti.ModCat.Submodule.projective_toModCat_iSup_spanSingleton`): under
`TauCeti.moduleCatEquivModCat`, the submodule spanned by `s` corresponds to the submodule generated
by the points of `s`. A module in another universe is first moved, together with `A`, to a common
universe along `ULift`.

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 37.12, Exercise
  (2), p. 320.
* R. S. Pierce, *The global dimension of Boolean rings*, J. Algebra 7 (1967), 91–99, proof of
  Corollary 2.2, p. 92, citing I. Kaplansky, *On the dimension of modules and algebras X*, Nagoya
  Math. J. 13 (1958), 85–88.
-/

public section

universe u w

open CategoryTheory Opposite TauCeti

/-- Kaplansky's theorem when the module lies in the universe of the ring. -/
private theorem Submodule.projective_span_of_countable_of_univ {A : Type u} [Ring A]
    [IsVonNeumannRegularRing A] {M : Type u} [AddCommGroup M] [Module A M]
    [Module.Projective A M] {s : Set M} (hs : s.Countable) :
    Module.Projective A (span A s) := by
  let E := moduleCatEquivModCat.{u} A
  let N := span A s
  let star := op (SingleObj.star Aᵐᵒᵖ)
  have : Countable s := hs.to_subtype
  have : Projective (E.functor.obj (ModuleCat.of A M)) :=
    Module.projective_iff_projective_singleObj.1 inferInstance
  let x (a : s) : (E.functor.obj (ModuleCat.of A M)).obj.obj star := (a : M)
  let T := ⨆ a, ModCat.Submodule.spanSingleton (x a)
  have hT : Projective T.toModCat := ModCat.Submodule.projective_toModCat_iSup_spanSingleton x
  let φ := E.functor.map (ModuleCat.ofHom N.subtype)
  -- `E.functor` keeps the underlying groups and maps, so `φ` sends `n` to `n`.
  have hφ_apply (n : N) : φ.hom.app star n = (n : M) := by
    rw [moduleCatEquivModCat_functor_map_hom_app]
    rfl
  have hφ : ModCat.Submodule.range φ = T := by
    refine le_antisymm (ModCat.Submodule.le_def.2 fun X y hy ↦ ?_)
      (iSup_le fun a ↦ ModCat.Submodule.spanSingleton_le_iff.2
        ((ModCat.Submodule.mem_range φ).2 ⟨⟨a, subset_span a.property⟩, hφ_apply _⟩))
    obtain rfl : X = star := rfl
    obtain ⟨⟨n, hn⟩, rfl⟩ := (ModCat.Submodule.mem_range φ).1 hy
    rw [hφ_apply]
    clear hy
    induction hn using span_induction with
    | mem a ha =>
      exact ModCat.Submodule.le_def.1 (le_iSup (fun a ↦ ModCat.Submodule.spanSingleton (x a))
        ⟨a, ha⟩) _ (ModCat.Submodule.mem_spanSingleton_self _)
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul c m _ h =>
      -- The morphism `op c` of `SingleObj Aᵐᵒᵖ` acts on `M` as `c • -`.
      have hc := T.map_mem (Quiver.Hom.op (X := SingleObj.star Aᵐᵒᵖ)
        (Y := SingleObj.star Aᵐᵒᵖ) (MulOpposite.op c)) h
      rwa [moduleCatEquivModCat_functor_obj_obj_map] at hc
  have : Mono (ModuleCat.ofHom N.subtype) := (ModuleCat.mono_iff_injective _).2 N.injective_subtype
  have : Mono φ := E.functor.map_mono _
  rw [Module.projective_iff_projective_singleObj]
  exact Projective.of_iso (Subobject.isoOfMkEqMk _ _ (ModCat.Submodule.mk_range_ι φ)) (hφ ▸ hT)

/-- **Kaplansky's theorem**: over a von Neumann regular ring, a countably generated submodule of a
projective module is projective. Taking `M = A`, countably generated left ideals are projective. -/
theorem Submodule.projective_span_of_countable {A : Type u} [Ring A] [IsVonNeumannRegularRing A]
    {M : Type w} [AddCommGroup M] [Module A M] [Module.Projective A M] {s : Set M}
    (hs : s.Countable) : Module.Projective A (span A s) := by
  -- Move `A` and `M` to the common universe `max u w`.
  have : IsVonNeumannRegularRing (ULift.{w} A) := ⟨fun a ↦
    have ⟨b, hb⟩ := IsVonNeumannRegularRing.exists_mul_mul_eq_self a.down
    ⟨ULift.up b, ULift.ext hb⟩⟩
  let σ : A ≃+* ULift.{w} A := ULift.ringEquiv.symm
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  let e : M ≃ₛₗ[(σ : A →+* ULift.{w} A)] ULift.{u} M :=
    { Equiv.ulift.symm with
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Projective (ULift.{w} A) (ULift.{u} M) := .of_equiv e
  have := projective_span_of_countable_of_univ (A := ULift.{w} A) (hs.image e)
  have hspan : (span (ULift.{w} A) (e '' s)).map e.symm.toLinearMap = span A s := by
    rw [map_span, ← Set.image_comp]
    simp
  exact .of_equiv ((e.symm.submoduleMap _).trans (LinearEquiv.ofEq _ _ hspan))
