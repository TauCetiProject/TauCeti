/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Semilinear maps on systems of adic quotients

Given a ring map carrying an ideal into a second ideal, every
semilinear map induces maps on the adic quotients of the two modules.
These maps are compatible with projection to lower orders.
-/

public noncomputable section

open Submodule

namespace LinearMap

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  (f : M →ₛₗ[σ] N) {I : Ideal R} {J : Ideal S} (h : I.map σ ≤ J) (n : ℕ)

include h in
theorem smul_top_le_comap_of_map_le :
    I • (⊤ : Submodule R M) ≤ comap f (J • (⊤ : Submodule S N)) := by
  rw [Submodule.smul_le]
  intro r hr x _
  rw [mem_comap, map_smulₛₗ]
  exact smul_mem_smul (h (Ideal.mem_map_of_mem _ hr)) mem_top

/-- Reduction of a semilinear map modulo the specified ideals. -/
@[expose] def reduceAtPair : M ⧸ (I • ⊤ : Submodule R M) →ₛₗ[σ]
    N ⧸ (J • ⊤ : Submodule S N) :=
  Submodule.mapQ _ _ f (f.smul_top_le_comap_of_map_le h)

@[simp] theorem reduceAtPair_mk (x : M) :
    f.reduceAtPair h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  Submodule.mapQ_apply _ _ _ _

/-- Compatible reductions at the `n`-th powers. -/
@[expose] def reduceAtPower : M ⧸ (I ^ n • ⊤ : Submodule R M) →ₛₗ[σ]
    N ⧸ (J ^ n • ⊤ : Submodule S N) :=
  f.reduceAtPair (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono h n)

@[simp] theorem reduceAtPower_mk (x : M) :
    f.reduceAtPower h n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  f.reduceAtPair_mk _ x

theorem transitionMap_reduceAtPower {m : ℕ} (hmn : m ≤ n)
    (x : M ⧸ (I ^ n • ⊤ : Submodule R M)) :
    AdicCompletion.transitionMap J N hmn (f.reduceAtPower h n x) =
      f.reduceAtPower h m (AdicCompletion.transitionMap I M hmn x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [reduceAtPower_mk]
  exact (f.reduceAtPower_mk h m x).symm

end LinearMap
