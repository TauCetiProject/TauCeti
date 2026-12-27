/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Category.TopCat.GlueData.Double
import TauCeti.Topology.Order.Interval.Basic

/-!
# Paths and arcs in the double of a space along an open subset

Let `D` be the double of a space `X` along an open subset `U`, that is, two copies of `X` glued
along `U` by the identity (`TauCeti.doubleGlueData`). A path of `X` that meets `U` lifts through the
fold map `D → X` to a path of `D` with its ends in any prescribed copies: it changes copies at a
parameter where it lies in `U`. So `D` is path-connected exactly when `X` is and `U` is nonempty.

Arcs behave differently. Let `U` be the complement of a point `x`, so that `D` is `X` with the point
`x` doubled. The two copies of `x` are joined by an arc, that is, by an injective path, exactly when
there is a simple loop in `X` based at `x`. The arc folds to the loop, and the loop lifts to the
arc. A linearly ordered space contains no simple loop, so in the line with two origins no arc joins
the two origins, although a path does. In particular the theorem that a path between distinct points
contains an arc between them, `Path.exists_injective_path_range_subset`, needs its separation
hypothesis.

## Main results

* `TauCeti.exists_path_doubleGlueData`: paths meeting `U` lift to the double, with ends in
  prescribed copies.
* `TauCeti.pathConnectedSpace_doubleGlueData_iff`: the double is path-connected exactly when `X` is
  path-connected and `U` is nonempty.
* `TauCeti.exists_injective_path_doubleGlueData_iff`: the two copies of a doubled point are joined
  by an arc exactly when the point lies on a simple loop.
* `TauCeti.not_injective_path_doubleGlueData`: in a linearly ordered space with a doubled point, no
  arc joins the two copies of the point.
-/

public section

open Function Set Topology TopologicalSpace unitInterval

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {U : Opens X} {x y : X}

/-- A path of `X` that meets `U` lifts through the fold map to a path of the double of `X` along `U`
whose ends lie in any two prescribed copies of `X`. -/
theorem exists_path_doubleGlueData (γ : Path x y) (hγ : (range γ ∩ U).Nonempty)
    (i j : (doubleGlueData X U).J) :
    ∃ δ : Path ((doubleGlueData X U).toGlueData.ι i x) ((doubleGlueData X U).toGlueData.ι j y),
      ∀ t, doubleFold U (δ t) = γ t := by
  obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hγ
  have hι (k : (doubleGlueData X U).J) :
      Continuous fun t : I ↦ (doubleGlueData X U).toGlueData.ι k (γ t) :=
    ((doubleGlueData X U).ι_isOpenEmbedding k).continuous.comp γ.continuous
  -- Follow `γ` in the copy `i` up to a parameter where it lies in `U`, then in the copy `j`.
  refine ⟨⟨⟨fun t ↦ if t ≤ t₀ then (doubleGlueData X U).toGlueData.ι i (γ t) else
    (doubleGlueData X U).toGlueData.ι j (γ t), ?_⟩, ?_, ?_⟩, fun t ↦ ?_⟩
  · refine (hι i).if_le (hι j) continuous_id continuous_const ?_
    rintro _ rfl
    exact doubleGlueData_ι_eq_iff.2 ⟨rfl, Or.inr ht₀⟩
  · simp
  · by_cases h : 1 ≤ t₀
    · obtain rfl : t₀ = 1 := le_antisymm le_one' h
      rw [γ.target] at ht₀
      simp [show y ∈ U from ht₀]
    · simp [h]
  · dsimp
    split_ifs <;> exact doubleFold_ι _ _

/-- **The double is path-connected exactly when the space is path-connected and the gluing locus is
nonempty.** -/
theorem pathConnectedSpace_doubleGlueData_iff :
    PathConnectedSpace (doubleGlueData X U).toGlueData.glued ↔
      PathConnectedSpace X ∧ (U : Set X).Nonempty := by
  constructor
  · intro h
    have hsurj : Surjective (doubleFold U) := fun x ↦
      ⟨(doubleGlueData X U).toGlueData.ι ⟨false⟩ x, doubleFold_ι _ x⟩
    have hX : PathConnectedSpace X := hsurj.pathConnectedSpace (doubleFold U).continuous
    -- The two copies of `X` are open and cover the double, so they meet, at a point of `U`.
    obtain ⟨x⟩ := hX.nonempty
    obtain ⟨_, ⟨y, rfl⟩, z, hz⟩ := nonempty_inter
      ((doubleGlueData X U).ι_isOpenEmbedding ⟨false⟩).isOpen_range
      ((doubleGlueData X U).ι_isOpenEmbedding ⟨true⟩).isOpen_range
      (eq_univ_of_forall fun p ↦ by
        obtain ⟨⟨_ | _⟩, h⟩ := exists_doubleGlueData_ι_doubleFold_eq p
        exacts [Or.inl ⟨_, h⟩, Or.inr ⟨_, h⟩]) ⟨_, x, rfl⟩ ⟨_, x, rfl⟩
    exact ⟨hX, z, (doubleGlueData_ι_eq_iff.1 hz).2.resolve_left
      doubleGlueData_false_ne_true.symm⟩
  · rintro ⟨hX, u, hu⟩
    refine ⟨⟨(doubleGlueData X U).toGlueData.ι ⟨false⟩ u⟩, fun p q ↦ ?_⟩
    obtain ⟨i, hi⟩ := exists_doubleGlueData_ι_doubleFold_eq p
    obtain ⟨j, hj⟩ := exists_doubleGlueData_ι_doubleFold_eq q
    rw [← hi, ← hj]
    -- Lift a path of `X` through the point `u` of `U`.
    let γ := (PathConnectedSpace.somePath (doubleFold U p) u).trans
      (PathConnectedSpace.somePath u (doubleFold U q))
    have hγ : u ∈ range γ := by
      rw [Path.trans_range]
      exact Or.inl ⟨1, Path.target _⟩
    exact ⟨(exists_path_doubleGlueData γ ⟨u, hγ, hu⟩ i j).choose⟩

/-- **The two copies of a doubled point are joined by an arc exactly when the point lies on a simple
loop.** Here the double of `X` is taken along the complement of `x`, so that only `x` is doubled,
and a simple loop is a path from `x` to `x` that is injective on `[0, 1)`. -/
theorem exists_injective_path_doubleGlueData_iff (hU : (U : Set X) = {x}ᶜ)
    {i j : (doubleGlueData X U).J} (hij : i ≠ j) :
    (∃ δ : Path ((doubleGlueData X U).toGlueData.ι i x) ((doubleGlueData X U).toGlueData.ι j x),
        Injective δ) ↔ ∃ γ : Path x x, InjOn γ (Ico 0 1) := by
  have hmem {y : X} : y ∈ U ↔ y ≠ x := by rw [← SetLike.mem_coe, hU, mem_compl_singleton_iff]
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨(δ.map (doubleFold U).continuous).cast (doubleFold_ι i x).symm (doubleFold_ι j x).symm,
      fun s hs t ht hst ↦ hδ ?_⟩
    replace hst : doubleFold U (δ s) = doubleFold U (δ t) := hst
    by_cases h : doubleFold U (δ s) = x
    · -- Before the parameter `1`, the path `δ` takes no value over `x` but its source.
      have key {r : I} (hr : r ∈ Ico 0 1) (hrx : doubleFold U (δ r) = x) :=
        ((doubleFold_eq_iff hij).1 hrx).resolve_right fun hrj ↦
          hr.2.ne (hδ (hrj.trans δ.target.symm))
      rw [key hs h, key ht (hst.symm.trans h)]
    · exact injOn_doubleFold (hmem.2 h) (hmem.2 fun h' ↦ h (hst.trans h')) hst
  · rintro ⟨γ, hγ⟩
    have hx {t : I} (ht : t ∈ Ico (0 : I) 1) (h : γ t = x) : t = 0 :=
      hγ ht ⟨le_rfl, zero_lt_one⟩ (h.trans γ.source.symm)
    obtain ⟨m, hm0, hm1⟩ := exists_between (zero_lt_one (α := I))
    obtain ⟨δ, hδ⟩ := exists_path_doubleGlueData γ
      ⟨γ m, mem_range_self m, hmem.2 fun h ↦ hm0.ne' (hx ⟨hm0.le, hm1⟩ h)⟩ i j
    have hne : δ 0 ≠ δ 1 := by simp [hij, hmem]
    have hend {t : I} (ht : δ t = δ 1) : t = 1 := by
      by_contra h
      have ht0 : t = 0 := hx ⟨nonneg', le_one'.lt_of_ne h⟩ (by rw [← hδ, ht, hδ, γ.target])
      exact hne (ht0 ▸ ht)
    refine ⟨δ, fun s t hst ↦ ?_⟩
    rcases eq_or_ne s 1 with rfl | hs
    · exact (hend hst.symm).symm
    rcases eq_or_ne t 1 with rfl | ht
    · exact hend hst
    exact hγ ⟨nonneg', le_one'.lt_of_ne hs⟩ ⟨nonneg', le_one'.lt_of_ne ht⟩
      (by rw [← hδ, hst, hδ])

/-- **In a linearly ordered space with a doubled point, no arc joins the two copies of the point.**
For the real line this is the line with two origins. -/
theorem not_injective_path_doubleGlueData [LinearOrder X] [OrderClosedTopology X]
    (hU : (U : Set X) = {x}ᶜ) {i j : (doubleGlueData X U).J} (hij : i ≠ j)
    (δ : Path ((doubleGlueData X U).toGlueData.ι i x) ((doubleGlueData X U).toGlueData.ι j x)) :
    ¬ Injective δ := fun hδ ↦
  have ⟨γ, hγ⟩ := (exists_injective_path_doubleGlueData_iff hU hij).1 ⟨δ, hδ⟩
  γ.continuous.continuousOn.apply_ne_apply_of_injOn_Ico zero_lt_one hγ
    (γ.source.trans γ.target.symm)

end TauCeti
