/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.Map
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Coefficient Frobenius and Frobenius substitution

On the underlying ring of a free delta algebra, the substitution
`X s n ↦ X (u s) n ^ p + (p : G) * X (u s) (n + 1)` makes sense over any
coefficient map. Its two composition laws give naturality in variables and
coefficients. Over a delta ring the absolute Frobenius lift factors in either
order through the coefficient twist and the substitution over the identity.
-/

public noncomputable section

namespace TauCeti.FreeDeltaAlgebra

open DeltaRing

variable (p : ℕ) {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {S T U : Type*}

local notation "F" => FreeDeltaAlgebra p A S
local notation "G" => FreeDeltaAlgebra p B T

variable (f : A →+* B) (u : S → T)

/-- Substitute the universal Frobenius polynomials over a coefficient map. -/
def frobeniusSubst : F →+* G :=
  eval₂ p ((algebraMap B G).comp f) fun s n ↦ X (u s) n ^ p + (p : G) * X (u s) (n + 1)

@[simp]
theorem frobeniusSubst_X (s : S) (n : ℕ) :
    frobeniusSubst p f u (X s n) = X (u s) n ^ p + (p : G) * X (u s) (n + 1) :=
  eval₂_X _ _ _ _ _

@[simp]
theorem frobeniusSubst_algebraMap (a : A) :
    frobeniusSubst p f u (algebraMap A F a) = algebraMap B G (f a) :=
  eval₂_algebraMap _ _ _ _

theorem frobeniusSubst_comp_map (g : B →+* C) (v : T → U) :
    (frobeniusSubst p g v).comp (map p f u) = frobeniusSubst p (g.comp f) (v ∘ u) := by
  apply ringHom_ext <;> intros <;> simp

theorem map_comp_frobeniusSubst (g : B →+* C) (v : T → U) :
    (map p g v).comp (frobeniusSubst p f u) = frobeniusSubst p (g.comp f) (v ∘ u) := by
  apply ringHom_ext <;> intros <;> simp

theorem frobeniusSubst_naturality :
    (frobeniusSubst p (RingHom.id B) id).comp (map p f u) =
      (map p f u).comp (frobeniusSubst p (RingHom.id A) id) := by
  rw [map_comp_frobeniusSubst, frobeniusSubst_comp_map]
  rfl

variable [Fact p.Prime] [DeltaRing p A]

variable (A S)

/-- Frobenius on the coefficients, fixing all delta variables. -/
def coefficientFrobenius : F →+* F :=
  map p (DeltaRing.frobenius p A) id

@[simp]
theorem coefficientFrobenius_X (s : S) (n : ℕ) :
    coefficientFrobenius p A S (X s n) = X s n :=
  map_X _ _ _ _ _

@[simp]
theorem coefficientFrobenius_algebraMap (a : A) :
    coefficientFrobenius p A S (algebraMap A F a) =
      algebraMap A F (DeltaRing.frobenius p A a) :=
  map_algebraMap _ _ _ _

theorem frobeniusSubst_frobenius :
    frobeniusSubst p (DeltaRing.frobenius p A) id = DeltaRing.frobenius p F := by
  apply ringHom_ext
  · intro a
    rw [frobeniusSubst_algebraMap, isDeltaMap_algebraMap.map_frobenius]
  · intro s n
    rw [frobeniusSubst_X, frobenius_X]
    rfl

/-- Absolute Frobenius factors through the coefficient twist. -/
theorem frobeniusSubst_comp_coefficientFrobenius :
    (frobeniusSubst p (RingHom.id A) id).comp (coefficientFrobenius p A S) =
      DeltaRing.frobenius p F := by
  rw [coefficientFrobenius, frobeniusSubst_comp_map]
  exact frobeniusSubst_frobenius _ _ _

theorem coefficientFrobenius_comp_frobeniusSubst :
    (coefficientFrobenius p A S).comp (frobeniusSubst p (RingHom.id A) id) =
      DeltaRing.frobenius p F := by
  rw [coefficientFrobenius, map_comp_frobeniusSubst]
  exact frobeniusSubst_frobenius _ _ _

/-- Extending the twisted relations gives precisely the absolute Frobenius images. -/
theorem map_twistedRelations (I : Ideal F) :
    (I.map (coefficientFrobenius p A S)).map (frobeniusSubst p (RingHom.id A) (@id S)) =
      I.map (DeltaRing.frobenius p F) := by
  rw [Ideal.map_map, frobeniusSubst_comp_coefficientFrobenius]

theorem isDeltaMap_coefficientFrobenius (hr : IsRegular (p : A)) :
    IsDeltaMap p (coefficientFrobenius p A S) :=
  isDeltaMap_map _ _ ((isDeltaMap_iff_comp_frobenius hr _).mpr rfl)

variable {p A S} [DeltaRing p B]

theorem coefficientFrobenius_naturality (hf : IsDeltaMap p f) :
    (coefficientFrobenius p B T).comp (map p f u) =
      (map p f u).comp (coefficientFrobenius p A S) := by
  apply ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, map_algebraMap, coefficientFrobenius_algebraMap,
      hf.map_frobenius]
  · intro s n
    simp

end TauCeti.FreeDeltaAlgebra
