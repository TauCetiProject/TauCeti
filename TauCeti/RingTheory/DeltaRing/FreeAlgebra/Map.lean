/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.Evaluation

/-!
# Changing coefficients and variables of free delta algebras

The functorial maps can be used on underlying rings, before imposing the
delta compatibility of the coefficient map.
-/

public noncomputable section

namespace TauCeti.FreeDeltaAlgebra

open DeltaRing

variable (p : ℕ) {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {S T U : Type*}

local notation "F" => FreeDeltaAlgebra p A S
local notation "G" => FreeDeltaAlgebra p B T

/-- Simultaneous change of coefficients and renaming of generators. -/
def map (f : A →+* B) (u : S → T) : F →+* G :=
  eval₂ p ((algebraMap B G).comp f) fun s n ↦ X (u s) n

variable (f : A →+* B) (u : S → T)

@[simp]
theorem map_X (s : S) (n : ℕ) : map p f u (X s n) = X (u s) n :=
  eval₂_X _ _ _ _ _

@[simp]
theorem map_algebraMap (a : A) :
    map p f u (algebraMap A F a) = algebraMap B G (f a) :=
  eval₂_algebraMap _ _ _ _

@[simp]
theorem map_id : map p (RingHom.id A) (@id S) = RingHom.id F := by
  apply ringHom_ext <;> intros <;> simp

theorem map_comp (g : B →+* C) (v : T → U) :
    (map p g v).comp (map p f u) = map p (g.comp f) (v ∘ u) := by
  apply ringHom_ext <;> intros <;> simp

theorem eval₂_comp_map (g : B →+* C) (y : T → ℕ → C) :
    (eval₂ p g y).comp (map p f u) = eval₂ p (g.comp f) (y ∘ u) := by
  apply ringHom_ext <;> intros <;> simp

variable (A)

/-- Renaming as an algebra homomorphism over the fixed coefficient ring. -/
def rename (u : S → T) : F →ₐ[A] FreeDeltaAlgebra p A T where
  toRingHom := map p (RingHom.id A) u
  commutes' := map_algebraMap p (RingHom.id A) u

@[simp]
theorem rename_X (s : S) (n : ℕ) : rename p A u (X s n) = X (u s) n :=
  map_X p (RingHom.id A) _ _ _

@[simp]
theorem rename_id : rename p A (@id S) = AlgHom.id A F := by
  apply algHom_ext
  intros
  simp

theorem rename_comp (v : T → U) :
    (rename p A v).comp (rename p A u) = rename p A (v ∘ u) := by
  apply algHom_ext
  intros
  simp

variable {A p} [Fact p.Prime] [DeltaRing p A] [DeltaRing p B]

theorem isDeltaMap_map (hf : IsDeltaMap p f) : IsDeltaMap p (map p f u) := by
  apply (isDeltaMap_eval₂_iff _ _ (isDeltaMap_algebraMap.comp hf)).mpr
  exact fun _ _ ↦ (delta_X _ _).symm

theorem isDeltaMap_rename : IsDeltaMap p (rename p A u).toRingHom :=
  isDeltaMap_map _ _ (isDeltaMap_id _ _)

end TauCeti.FreeDeltaAlgebra
