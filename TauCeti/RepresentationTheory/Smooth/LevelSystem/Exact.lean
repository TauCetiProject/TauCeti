/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Invariants

/-!
# Exactness of the passage to infinite level

The functor `F ↦ F_∞ = colim_K F(K)` from level systems to smooth representations is exact: it
preserves colimits because it is a left adjoint, and it preserves injections because the colimit is
filtered. So it induces a functor on derived categories without resolutions.

## Main results

* `TauCeti.LevelSystem.colimitMap_injective`: a levelwise injective map is injective at infinite
  level.
* The functor `TauCeti.LevelSystem.colimitFunctor` is additive, and preserves monomorphisms,
  colimits, finite limits and homology.
-/

public section

open CategoryTheory Limits Opposite

universe t t' w u v

namespace TauCeti

namespace LevelSystem

section Ring

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- If the maps `F(K) → F'(K)` are injective at every level, so is `F_∞ → F'_∞`. -/
theorem colimitMap_injective {F F' : LevelSystem.{w} A G} (η : F ⟶ F')
    (hη : ∀ K : CompactOpenSubgroup G, Function.Injective (η.app (op ⟨K⟩)).hom) :
    Function.Injective (colimitMap η) := by
  cases isEmpty_or_nonempty (CompactOpenSubgroup G)
  · exact Function.injective_of_subsingleton _
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨K, x, rfl⟩ := F.exists_toColimit_eq z
  rw [colimitMap_toColimit, ← map_zero (F'.toColimit K), toColimit_eq_toColimit_iff] at hz
  obtain ⟨N, h, H⟩ := hz
  have hx : F.pull h x = 0 := hη N (by rw [app_res, H, map_zero, map_zero])
  rw [← F.toColimit_pull h, hx, map_zero]

/-- Passage to infinite level is additive. -/
instance : (colimitFunctor.{w} A G).Additive where
  map_add {F F' η η'} := by
    have h : colimitMap (η + η') = colimitMap η + colimitMap η' :=
      colimitRep_hom_ext fun K x ↦ by simp
    ext : 2
    rw [SmoothRep.add_hom, Rep.add_hom, colimitFunctor_map_hom_hom, colimitFunctor_map_hom_hom,
      colimitFunctor_map_hom_hom]
    -- The spaces of intertwining maps in `h` and in the goal agree by the definition of
    -- `colimitFunctor` on objects.
    exact h

/-- Passage to infinite level preserves monomorphisms. -/
instance : (colimitFunctor.{w} A G).PreservesMonomorphisms where
  preserves η _ := by
    rw [SmoothRep.mono_iff_injective, colimitFunctor_map_hom_hom]
    exact colimitMap_injective η fun K ↦ (ModuleCat.mono_iff_injective _).1 <|
      ((evaluation _ _).obj (op (⟨K⟩ : CosetSpaceCat G))).map_mono η

end Ring

section CommRing

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Passage to infinite level preserves colimits, being left adjoint to `V ↦ (K ↦ V^K)`. -/
instance : PreservesColimitsOfSize.{t, t'} (colimitFunctor.{max v w} A G) :=
  (colimitInvariantsAdjunction.{w} A G).leftAdjoint_preservesColimits

/-- Passage to infinite level is exact. -/
instance : (colimitFunctor.{max v w} A G).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- Passage to infinite level preserves finite limits. -/
instance : PreservesFiniteLimits (colimitFunctor.{max v w} A G) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

end CommRing

end LevelSystem

end TauCeti
