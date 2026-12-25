/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import TauCeti.RepresentationTheory.Species.RankTwo.Index

/-!
# Cyclic displacement of rank-two indecomposables

A sink reflection lowers each positive position by one. The extended bijection
on classes sends the sink to the new source, so its displacement is uniform
modulo the number of classes. Iterating this rule compares positions in
different representation categories without identifying their division rings.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Comma

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))

/-- The position of a class after one extended reflection, including the jump
from the first position to the last. -/
theorem indecomposableIndexEquiv_rightDualIndecomposableEquiv_add_one_modEq
    (x : M.IndecomposableClasses h) :
    let hr := finiteRight_of_finite_indecomposable h hf
    (indecomposableIndexEquiv _ ((finite_indecomposable_rightDual_iff h hr).mpr hf)
      (rightDualIndecomposableEquiv h hr x)).val + 1 ≡
      (indecomposableIndexEquiv h hf x).val [MOD Nat.card (M.IndecomposableClasses h)] := by
  let hr := finiteRight_of_finite_indecomposable h hf
  dsimp only
  by_cases hx : x = toSkeleton ⟨_, indecomposable_atSink⟩
  · subst x
    rw [rightDualIndecomposableEquiv_atSink, indecomposableIndexEquiv_atSink,
      indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source _ _ _ (by
        rw [Adjunction.dimensionVector_commaEquivalence_functor_obj, dimensionVector_atSource]),
      ← Nat.card_congr (rightDualIndecomposableEquiv h hr)]
    exact (dvd_refl _).modEq_zero_nat
  rw [← toSkeleton_fromSkeleton_obj x] at hx ⊢
  let X := (fromSkeleton _).obj x
  have he := (indecomposableIndexEquiv_eq_zero_iff h hf (toSkeleton X)).not.mpr hx
  have := (indecomposableIndexEquiv_pos_iff_epi h hf X.property).mp (Nat.pos_of_ne_zero he)
  have hn : X.obj.dimensionVector ≠ (0, 1) := by
    intro hv
    exact hx ((ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _ _).mpr
      (X.obj.nonempty_iso_atSink_of_dimensionVector_eq hv))
  have hv := mem_indecomposableVectors_iff.mpr ⟨_, X.property, rfl⟩
  have him := image_sinkReflection_indecomposableVectors (M.tensorAdjunction h hr)
    (M.finrank_tensorFunctor_obj h)
  have hd := branchIndex_sinkReflection ((finite_indecomposableVectors hf).sep _)
    (sink_mem_indecomposableVectors _) him (fst_pos_of_ne_sink hv hn)
  rw [rightDualIndecomposableEquiv_toSkeleton_of_epi, indecomposableIndexEquiv_toSkeleton,
    indecomposableIndexEquiv_toSkeleton, Adjunction.dimensionVector_commaSinkReflection_obj _
      _ (M.finrank_tensorFunctor_obj h _)]
  rw [hd]

/-- Position after `k` extended reflections, with the size of the interval
transported back to the original number of classes. -/
noncomputable def reflectionIndexEquiv (k : ℕ) :
    M.IndecomposableClasses h ≃ Fin (Nat.card (M.IndecomposableClasses h)) :=
  let e := rightDualIterateIndecomposableEquiv h hf k
    (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1
  e.trans ((indecomposableIndexEquiv _ (Finite.of_equiv _ e)).trans
    (finCongr (Nat.card_congr e).symm))

/-- Reading the transported position amounts to indexing the reflected class. -/
theorem reflectionIndexEquiv_apply (k : ℕ) (x : M.IndecomposableClasses h) :
    (reflectionIndexEquiv h hf k x).val =
      (indecomposableIndexEquiv _ (Finite.of_equiv _
        (rightDualIterateIndecomposableEquiv h hf k))
        (rightDualIterateIndecomposableEquiv h hf k
          (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1 x)).val :=
  by rfl

/-- At time zero the labelling is the original one. -/
@[simp]
theorem reflectionIndexEquiv_zero :
    reflectionIndexEquiv h hf 0 = indecomposableIndexEquiv h hf := by
  ext x
  rw [reflectionIndexEquiv_apply, rightDualIterateIndecomposableEquiv_zero]
  -- Taking the value removes the finCongr cast. The zeroth dual is definitionally M
  -- and the class equivalence reduces to the identity.
  rfl

/-- Iteration subtracts the number of steps modulo the number of classes. -/
theorem reflectionIndexEquiv_add_modEq (k : ℕ) (x : M.IndecomposableClasses h) :
    (reflectionIndexEquiv h hf k x).val + k ≡ (indecomposableIndexEquiv h hf x).val
      [MOD Nat.card (M.IndecomposableClasses h)] := by
  induction k with
  | zero => rw [reflectionIndexEquiv_zero, Nat.add_zero]
  | succ k ih =>
    have hk := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k
    let e := rightDualIterateIndecomposableEquiv h hf k hk.1
    have hs := indecomposableIndexEquiv_rightDualIndecomposableEquiv_add_one_modEq hk.1
      (Finite.of_equiv _ e) (e x)
    dsimp only at hs
    conv at hs => arg 1; rw [← Nat.card_congr e]
    rw [← Nat.add_assoc, Nat.add_right_comm _ k 1]
    refine Nat.ModEq.trans ?_ ih
    rw [reflectionIndexEquiv_apply, reflectionIndexEquiv_apply,
      rightDualIterateIndecomposableEquiv_succ_apply]
    exact hs.add_right k

/-- Two steps give the same position of a fixed class exactly when their
difference is a multiple of the number of classes. Thus this period of the
positions is exact, even if the dimension multipliers repeat sooner. -/
theorem reflectionIndexEquiv_eq_iff (i j : ℕ) (x : M.IndecomposableClasses h) :
    reflectionIndexEquiv h hf i x = reflectionIndexEquiv h hf j x ↔
      i ≡ j [MOD Nat.card (M.IndecomposableClasses h)] := by
  have he := (reflectionIndexEquiv_add_modEq h hf i x).trans
    (reflectionIndexEquiv_add_modEq h hf j x).symm
  constructor
  · intro hij
    rw [hij] at he
    exact Nat.ModEq.add_left_cancel' _ he
  · intro hij
    exact Fin.ext ((Nat.ModEq.add_right_cancel hij he).eq_of_lt_of_lt
      (Fin.isLt _) (Fin.isLt _))

/-- The labelling returns after one complete pass through the classes. -/
theorem periodic_reflectionIndexEquiv :
    Function.Periodic (reflectionIndexEquiv h hf) (Nat.card (M.IndecomposableClasses h)) := by
  intro i
  apply Equiv.ext
  intro x
  rw [reflectionIndexEquiv_eq_iff, Nat.add_modEq_left_iff]

/-- At which steps the extended bijection visits the sink. -/
theorem reflectionIndexEquiv_eq_zero_iff (k : ℕ) (x : M.IndecomposableClasses h) :
    (reflectionIndexEquiv h hf k x).val = 0 ↔
      k ≡ (indecomposableIndexEquiv h hf x).val [MOD Nat.card (M.IndecomposableClasses h)] := by
  have he := reflectionIndexEquiv_add_modEq h hf k x
  constructor
  · intro hz
    rwa [hz, zero_add] at he
  · intro hk
    have hz := Nat.add_modEq_right_iff.mp (he.trans hk.symm)
    exact Nat.eq_zero_of_dvd_of_lt hz (Fin.isLt _)

/-- Within the first period the unique visit to the sink is at the original index. -/
theorem rightDualIterateIndecomposableEquiv_eq_atSink_iff (k : ℕ)
    (hk : k < Nat.card (M.IndecomposableClasses h)) (x : M.IndecomposableClasses h) :
    rightDualIterateIndecomposableEquiv h hf k
        (finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf k).1 x =
      toSkeleton ⟨_, indecomposable_atSink⟩ ↔ k = (indecomposableIndexEquiv h hf x).val := by
  have he := reflectionIndexEquiv_eq_zero_iff h hf k x
  rw [reflectionIndexEquiv_apply, indecomposableIndexEquiv_eq_zero_iff] at he
  exact he.trans ⟨fun hm ↦ hm.eq_of_lt_of_lt hk (Fin.isLt _), fun e ↦ e ▸ Nat.ModEq.rfl⟩

/-- Until the first visit to the sink, the position decreases without wraparound. -/
theorem reflectionIndexEquiv_add_of_le (k : ℕ) (x : M.IndecomposableClasses h)
    (hk : k ≤ (indecomposableIndexEquiv h hf x).val) :
    (reflectionIndexEquiv h hf k x).val + k = (indecomposableIndexEquiv h hf x).val := by
  have he := reflectionIndexEquiv_add_modEq h hf k x
  have ht := (reflectionIndexEquiv h hf k x).isLt
  exact he.eq_of_abs_lt (by rw [abs_lt]; omega)

end TauCeti.Species.Arrow
