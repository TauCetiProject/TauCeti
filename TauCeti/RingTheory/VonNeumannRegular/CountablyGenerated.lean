/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.VonNeumannRegular

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Ideal
import TauCeti.CategoryTheory.Preadditive.ModCat.VonNeumannRegular.CountablyGenerated
import TauCeti.Algebra.Module.Projective.ULift

/-!
# Countably generated submodules over a von Neumann regular ring

**Kaplansky's theorem**: over a von Neumann regular ring `A`, a countably generated submodule of a
projective left `A`-module is projective (`Submodule.projective_span_of_countable`). In particular,
countably generated left ideals of `A` are projective, the case `M = A`.

Following the category-first convention, this is deduced from the statement for the one-object
category `SingleObj Aᵐᵒᵖ`, whose modules are the left `A`-modules
(`TauCeti.ModCat.Submodule.projective_toModCat_iSup_spanSingleton`): under
`TauCeti.moduleCatEquivModCat`, the submodule spanned by `s` corresponds to the submodule generated
by the points of `s` (`Submodule.range_moduleCatEquivModCat_map_span_subtype`). A module in
another universe is first moved, together with `A`, to a common universe along `ULift`.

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
  have : Countable s := hs.to_subtype
  have : Projective (E.functor.obj (ModuleCat.of A M)) :=
    Module.projective_iff_projective_singleObj.1 inferInstance
  have hT := ModCat.Submodule.projective_toModCat_iSup_spanSingleton
    (P := E.functor.obj (ModuleCat.of A M)) (Y := fun _ : s ↦ SingleObj.star Aᵐᵒᵖ)
    fun a ↦ (a : M)
  let φ := E.functor.map (ModuleCat.ofHom (span A s).subtype)
  have : Mono (ModuleCat.ofHom (span A s).subtype) :=
    (ModuleCat.mono_iff_injective _).2 (span A s).injective_subtype
  have : Mono φ := E.functor.map_mono _
  rw [Module.projective_iff_projective_singleObj]
  exact Projective.of_iso (Subobject.isoOfMkEqMk _ _ (ModCat.Submodule.mk_range_ι φ))
    (range_moduleCatEquivModCat_map_span_subtype (A := A) s ▸ hT)

/-- **Kaplansky's theorem**: over a von Neumann regular ring, a countably generated submodule of a
projective module is projective. Taking `M = A`, countably generated left ideals are projective. -/
theorem Submodule.projective_span_of_countable {A : Type u} [Ring A] [IsVonNeumannRegularRing A]
    {M : Type w} [AddCommGroup M] [Module A M] [Module.Projective A M] {s : Set M}
    (hs : s.Countable) : Module.Projective A (span A s) := by
  -- Move `A` and `M` to the common universe `max u w`.
  let σ : A ≃+* ULift.{w} A := ULift.ringEquiv.symm
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  let e := LinearEquiv.uliftRing A M
  have := Module.Projective.uliftRing A M
  have := projective_span_of_countable_of_univ (A := ULift.{w} A) (hs.image e)
  have hspan : (span (ULift.{w} A) (e '' s)).map e.symm.toLinearMap = span A s := by
    rw [map_span, ← Set.image_comp, LinearEquiv.coe_toLinearMap, show (⇑e.symm ∘ ⇑e) = id from
      funext e.symm_apply_apply, Set.image_id]
  exact .of_equiv ((e.symm.submoduleMap _).trans (LinearEquiv.ofEq _ _ hspan))
