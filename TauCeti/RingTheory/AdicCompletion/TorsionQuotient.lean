/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.AdicCompletion.Map
public import TauCeti.RingTheory.AdicCompletion.Exactness

/-!
# Completion and quotienting by scalar torsion

The comparison from the completion of `M / M[f]` to the quotient of the
completion by its own `f`-torsion is always surjective. Its kernel is the
image of the new torsion under the completed projection. If `f` is regular
on `M`, bijectivity is equivalent to regularity on the completion.
-/

public section

noncomputable section

open Submodule

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
  (f : R)

private lemma ker_map_mkQ_le :
    LinearMap.ker ((map I (torsionBy R M f).mkQ).restrictScalars R) ≤
      LinearMap.ker (torsionBy R (AdicCompletion I M) f).mkQ := by
  rw [ker_mkQ]
  let g := (torsionBy R M f).liftQ (f • LinearMap.id)
    (by intro a ha; exact (mem_torsionBy_iff _ _).mp ha)
  have h := map_comp_map_eq_smul_id I (f := (torsionBy R M f).mkQ) (g := g) (r := f)
    (by ext a; rfl)
  intro a ha
  rw [mem_torsionBy_iff]
  exact (LinearMap.congr_fun h a).symm.trans (by
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp ha, _root_.map_zero])

/-- The canonical comparison from completing after quotienting by `f`-torsion
to quotienting by `f`-torsion after completion. -/
def torsionQuotientComparison :
    AdicCompletion I (M ⧸ torsionBy R M f) →ₗ[R]
      AdicCompletion I M ⧸ torsionBy R (AdicCompletion I M) f :=
  LinearMap.liftOfSurjective (f := (map I (torsionBy R M f).mkQ).restrictScalars R)
    (map_surjective I (mkQ_surjective _)) ⟨_, ker_map_mkQ_le I M f⟩

lemma torsionQuotientComparison_map_mkQ (a : AdicCompletion I M) :
    torsionQuotientComparison I M f (map I (torsionBy R M f).mkQ a) =
      (torsionBy R (AdicCompletion I M) f).mkQ a :=
  LinearMap.equivOfSurjective_apply _ (ker_map_mkQ_le I M f)

lemma torsionQuotientComparison_of_mkQ (a : M) :
    torsionQuotientComparison I M f (of I _ ((torsionBy R M f).mkQ a)) =
      (torsionBy R (AdicCompletion I M) f).mkQ (of I M a) := by
  rw [← map_of, torsionQuotientComparison_map_mkQ]

theorem torsionQuotientComparison_surjective :
    Function.Surjective (torsionQuotientComparison I M f) := by
  intro y
  obtain ⟨a, rfl⟩ := mkQ_surjective _ y
  exact ⟨_, torsionQuotientComparison_map_mkQ I M f a⟩

theorem ker_torsionQuotientComparison :
    LinearMap.ker (torsionQuotientComparison I M f) =
      (torsionBy R (AdicCompletion I M) f).map
        ((map I (torsionBy R M f).mkQ).restrictScalars R) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := map_surjective I (mkQ_surjective (torsionBy R M f)) y
    rw [LinearMap.mem_ker, torsionQuotientComparison_map_mkQ, mkQ_apply,
      Quotient.mk_eq_zero] at hy
    exact ⟨a, hy, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      torsionQuotientComparison_map_mkQ, mkQ_apply, Quotient.mk_eq_zero]
    exact ha

theorem torsionQuotientComparison_bijective_iff (h : IsSMulRegular M f) :
    Function.Bijective (torsionQuotientComparison I M f) ↔
      IsSMulRegular (AdicCompletion I M) f := by
  have he : Function.Bijective (torsionBy R M f).mkQ :=
    ⟨by rw [← LinearMap.ker_eq_bot, ker_mkQ, ← isSMulRegular_iff_torsionBy_eq_bot]; exact h,
      mkQ_surjective _⟩
  rw [← Function.Bijective.of_comp_iff _ (map_bijective I he)]
  simp only [Function.comp_def, torsionQuotientComparison_map_mkQ]
  exact ⟨fun h ↦ (isSMulRegular_iff_torsionBy_eq_bot _ _).mpr
    ((ker_mkQ _).symm.trans (LinearMap.ker_eq_bot.mpr h.1)), fun hr ↦
      ⟨LinearMap.ker_eq_bot.mp ((ker_mkQ _).trans
        ((isSMulRegular_iff_torsionBy_eq_bot _ _).mp hr)), mkQ_surjective _⟩⟩

end AdicCompletion
