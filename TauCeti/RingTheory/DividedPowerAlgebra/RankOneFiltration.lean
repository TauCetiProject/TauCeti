/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOne
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The increasing degree filtration of the rank-one divided power algebra

Its step `n` is spanned by the divided powers of one up to `n`. The filtration
is multiplicative and exhaustive. It lets us test injectivity of algebra maps
out of the rank-one algebra using only independence in finite degrees.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Submodule

variable (S : Type*) [CommRing S]

/-- The first `n+1` terms of the basis of divided powers of one. -/
def degreeLE (n : ℕ) : Submodule S (DividedPowerAlgebra S S) :=
  span S ((fun k ↦ dp S k (1 : S)) '' Set.Iic n)

/-- The divided powers of degree at most `n` belong to the corresponding step. -/
theorem dp_mem_degreeLE {k n : ℕ} (h : k ≤ n) : dp S k (1 : S) ∈ degreeLE S n :=
  subset_span ⟨k, h, rfl⟩

/-- The degree filtration is increasing. -/
theorem monotone_degreeLE : Monotone (degreeLE S) :=
  fun _ _ h ↦ span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

/-- The degree filtration is exhaustive. -/
theorem iSup_degreeLE : ⨆ n, degreeLE S n = ⊤ := by
  rw [← top_le_iff, ← span_range_dp_at_one S]
  refine span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  exact (le_iSup (degreeLE S) n) (dp_mem_degreeLE S le_rfl)

/-- The degree bound is additive on products, also when factorials are not units. -/
theorem degreeLE_mul_le (m n : ℕ) :
    degreeLE S m * degreeLE S n ≤ degreeLE S (m + n) := by
  rw [degreeLE, degreeLE, span_mul_span]
  refine span_le.mpr ?_
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, dp_mul]
  exact nsmul_mem (dp_mem_degreeLE S (Nat.add_le_add hi hj)) _

variable {S} {R : Type*} [CommRing R] [Algebra S R] (f : DividedPowerAlgebra S S →ₐ[S] R)

/-- A finite-step image is the finite span of the images of the corresponding divided powers. -/
theorem map_degreeLE (n : ℕ) :
    Submodule.map f.toLinearMap (degreeLE S n) =
      span S (Set.range fun k : Fin (n + 1) ↦ f (dp S k.val (1 : S))) := by
  rw [degreeLE, Submodule.map_span, Set.image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Nat.le_of_lt_succ i.isLt, rfl⟩

/-- The algebraic image is the union of the step images, before completion. -/
theorem range_eq_iSup_map_degreeLE :
    LinearMap.range f.toLinearMap = ⨆ n, Submodule.map f.toLinearMap (degreeLE S n) := by
  rw [← Submodule.map_iSup, iSup_degreeLE, Submodule.map_top]

/-- Independence can be checked without choosing an upper bound on all the degrees. -/
theorem injective_of_linearIndependent_dp
    (hi : ∀ n : ℕ, LinearIndependent S (fun i : Fin (n + 1) ↦ f (dp S i.val (1 : S)))) :
    Function.Injective f := by
  refine LinearMap.injective_of_linearIndependent (f := f.toLinearMap)
    (span_range_dp_at_one S) ?_
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  let g (i : (s : Set ℕ)) : Fin (s.sup id + 1) :=
    ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  exact (hi _).comp g (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))

end DividedPowerAlgebra
