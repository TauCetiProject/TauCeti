/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Invariants.CompactOpen
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Invariants

/-!
# Exactness of the passage to infinite level

The functor `F ↦ F_∞ = colim_K F(K)` from level systems to smooth representations is exact: it
preserves colimits because it is a left adjoint, and it preserves injections because the colimit is
filtered. So it induces a functor on derived categories without resolutions.

The canonical maps `F(K) → (F_∞)^K` are also assembled here into a natural transformation of
functors of `F`, compatible with the passage from a level `L` to a smaller level `K`. When `F` has a
trace and the pro-order of `K` is invertible, they are isomorphisms.

## Main definitions

* `TauCeti.LevelSystem.toColimitInvariantsNatTrans A K`: the natural maps `F(K) → (F_∞)^K`.

## Main results

* `TauCeti.LevelSystem.colimitMap_injective`: a levelwise injective map is injective at infinite
  level.
* The functor `TauCeti.LevelSystem.colimitFunctor` is additive, and preserves monomorphisms,
  colimits, finite limits and homology.
* `TauCeti.LevelSystem.Trace.isIso_toColimitInvariantsNatTrans_app`: descent for a level system
  with a trace.
* `TauCeti.LevelSystem.toColimitInvariantsNatTrans_comp_invariantsInclusion`: the pullback maps
  of a level system correspond to the inclusions of invariants.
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
    ext : 2
    refine colimitRep_hom_ext fun K x ↦ ?_
    change colimitMap (η + η') (F.toColimit K x) =
      colimitMap η (F.toColimit K x) + colimitMap η' (F.toColimit K x)
    simp

/-- Passage to infinite level preserves monomorphisms. -/
instance : (colimitFunctor.{w} A G).PreservesMonomorphisms where
  preserves η _ := (SmoothRep.mono_iff_injective _).2 <| colimitMap_injective η fun K ↦
    (ModuleCat.mono_iff_injective _).1 <|
      inferInstanceAs (Mono (((evaluation _ _).obj (op ⟨K⟩)).map η))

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

variable (A) in
/-- The canonical maps `F(K) → (F_∞)^K`, as a natural transformation of functors of the level
system `F`. -/
noncomputable def toColimitInvariantsNatTrans (K : CompactOpenSubgroup G) :
    (evaluation _ (ModuleCat.{max v w} A)).obj (op ⟨K⟩) ⟶
      colimitFunctor.{max v w} A G ⋙ SmoothRep.invariantsFunctor A K.toSubgroup where
  app F := ModuleCat.ofHom (LevelSystem.toColimitInvariants F K)
  naturality F F' η := by
    ext x
    refine Subtype.ext ?_
    refine (LevelSystem.coe_toColimitInvariants F' _).trans
      ((colimitMap_toColimit η x).symm.trans ?_)
    refine .trans ?_ (SmoothRep.coe_invariantsFunctor_map_hom_apply K.toSubgroup
      ((colimitFunctor A G).map η) (LevelSystem.toColimitInvariants F K x)).symm
    exact congrArg (colimitMap η) (LevelSystem.coe_toColimitInvariants F x).symm

/-- If `F` has a trace and the pro-order of `K` is invertible in `A`, the canonical map
`F(K) → (F_∞)^K` is an isomorphism. -/
theorem Trace.isIso_toColimitInvariantsNatTrans_app {F : LevelSystem.{max v w} A G} (T : F.Trace)
    {K : CompactOpenSubgroup G} (hK : HasUnitProOrder A K.toSubgroup) :
    IsIso ((toColimitInvariantsNatTrans.{w} A K).app F) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (T.toColimitInvariants_bijective hK)

/-- The maps `F(K) → (F_∞)^K` turn the pullback maps of `F` into inclusions of invariants. -/
@[reassoc]
theorem toColimitInvariantsNatTrans_comp_invariantsInclusion {K L : CompactOpenSubgroup G}
    (h : K ≤ L) :
    toColimitInvariantsNatTrans.{w} A L ≫
        Functor.whiskerLeft (colimitFunctor A G)
          (SmoothRep.invariantsInclusion A (U := L.toSubgroup) (U' := K.toSubgroup) h) =
      (evaluation _ _).map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) 1
          fun k hk ↦ by simpa using h hk).op ≫
        toColimitInvariantsNatTrans.{w} A K := by
  ext F x
  refine Subtype.ext ?_
  refine (SmoothRep.coe_invariantsInclusion_app_apply A (U := L.toSubgroup) (U' := K.toSubgroup) h
    ((colimitFunctor A G).obj F) (LevelSystem.toColimitInvariants F L x)).trans
      ((LevelSystem.coe_toColimitInvariants F x).trans ?_)
  refine (LevelSystem.toColimit_pull F h x).symm.trans ?_
  rw [LevelSystem.pull, ← LevelSystem.map_homMk_op]
  exact (LevelSystem.coe_toColimitInvariants F _).symm

end CommRing

end LevelSystem

end TauCeti
