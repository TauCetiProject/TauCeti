/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.AdicCompletion
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Adic completions are derived complete

The completion of a module along a finitely generated ideal is complete, so it is derived complete.
This stays true over a ring `W` mapping to the base ring, for the ideals of `W` that map into the
ideal of the completion.

* `TauCeti.isDerivedComplete_adicCompletion`: the `J`-adic completion of a module is derived
  `J`-complete, for `J` finitely generated.
* `TauCeti.isDerivedComplete_restrictScalars_adicCompletion`: its restriction of scalars along
  `W → S` is derived `I`-complete, for every ideal `I` of `W` with `I S ≤ J`.
-/

public section

universe v u w

namespace TauCeti

/-- The completion of a module along a finitely generated ideal `J` is derived `J`-complete. -/
theorem isDerivedComplete_adicCompletion {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {J : Ideal S} (hJ : J.FG) : IsDerivedComplete J (AdicCompletion J M) :=
  have := AdicCompletion.isAdicComplete hJ (M := M)
  .of_isAdicComplete

/-- Let `S` be a `W`-algebra, `J` a finitely generated ideal of `S` and `I` an ideal of `W` with
`I S ≤ J`. The `J`-adic completion of an `S`-module is derived `I`-complete over `W`. -/
theorem isDerivedComplete_restrictScalars_adicCompletion {W : Type u} {S : Type w} [CommRing W]
    [CommRing S] [Algebra W S] {I : Ideal W} {J : Ideal S} (hJ : J.FG)
    (hIJ : I.map (algebraMap W S) ≤ J) (M : ModuleCat.{v} S) :
    IsDerivedComplete I ((ModuleCat.restrictScalars (algebraMap W S)).obj
      ((ModuleCat.adicCompletion J).obj M)) := by
  let : Module S ((ModuleCat.restrictScalars (algebraMap W S)).obj
      ((ModuleCat.adicCompletion J).obj M)) := inferInstanceAs (Module S (AdicCompletion J M))
  -- `W` acts on the restriction of scalars through `W → S`, by definition.
  have : IsScalarTower W S ((ModuleCat.restrictScalars (algebraMap W S)).obj
      ((ModuleCat.adicCompletion J).obj M)) := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [← isDerivedComplete_map_iff (S := S)]
  -- With the `S`-module structure above, the restriction of scalars is `AdicCompletion J M`.
  exact (isDerivedComplete_adicCompletion hJ (M := M)).of_le hIJ

end TauCeti
