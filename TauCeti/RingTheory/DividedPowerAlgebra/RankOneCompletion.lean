/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOneFiltration
public import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Completing a divided power map by finite-degree projections

Suppose an injective rank-one divided power map admits additive projections onto
the images of all finite stages. Divisibility by any natural number can be tested
in the target, even when the coefficient action is twisted. If the map surjects
modulo `p` and the target is `p`-adically complete, it presents the target as a
completed divided power algebra.
-/

public noncomputable section

namespace DividedPowerAlgebra

open Ideal AdicCompletion

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
  (f : DividedPowerAlgebra S S →ₐ[S] R) (hi : Function.Injective f)
  (hP : ∀ n, ∃ P : R →+ R, (∀ x, P x ∈ Set.range f) ∧ ∀ x ∈ degreeLE S n, P (f x) = f x)

include hi hP in
/-- The degree projections let us descend an arbitrary natural-number divisor.
Only the projection for a degree bound on `x` is needed. -/
theorem natCast_dvd_iff_of_projections (m : ℕ) (x : DividedPowerAlgebra S S) :
    (m : R) ∣ f x ↔ (m : DividedPowerAlgebra S S) ∣ x := by
  refine ⟨?_, fun h ↦ by simpa only [map_natCast] using map_dvd f h⟩
  rintro ⟨y, hy⟩
  have hx : x ∈ ⨆ n, degreeLE S n := by
    rw [iSup_degreeLE]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ :=
    (Submodule.mem_iSup_of_directed _ (monotone_degreeLE S).directed_le).mp hx
  obtain ⟨P, hPr, hPx⟩ := hP n
  obtain ⟨z, hz⟩ := hPr y
  refine ⟨z, hi ?_⟩
  rw [map_mul, map_natCast, hz, ← hPx x hn, hy, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

variable (p : ℕ) [IsAdicComplete (span {(p : R)}) R]
  (hs : ∀ y : R, ∃ x, (p : R) ∣ y - f x)

local notation "D" => DividedPowerAlgebra S S
local notation "I" => span {(p : D)}

include hi hP hs in
/-- The completion isomorphism is an algebra map extending the original divided power map. -/
theorem exists_completionEquiv_of_degree_projections :
    ∃ e : AdicCompletion I D ≃ₐ[S] R, ∀ x, e (of I D x) = f x := by
  have h₁ : ∀ y : R, ∃ x, f p ∣ y - f x := by
    rw [map_natCast]
    exact hs
  have h₂ (n : ℕ) (x : D) : f p ^ n ∣ f x → (p : D) ^ n ∣ x := by
    rw [map_natCast, ← Nat.cast_pow, ← Nat.cast_pow]
    exact (natCast_dvd_iff_of_projections f hi hP _ x).mp
  have : IsAdicComplete (span {f p}) R := by
    rw [map_natCast]
    infer_instance
  let g := mapEquivOfSpanSingleton f (rfl : I = span {(p : D)}) h₁ h₂
  refine ⟨g.trans ((ofAlgEquiv (span {f p})).restrictScalars S).symm, fun x ↦ ?_⟩
  simp [g]

end DividedPowerAlgebra
