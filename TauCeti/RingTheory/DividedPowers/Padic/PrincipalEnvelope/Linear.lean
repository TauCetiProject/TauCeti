/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Universal
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Linear maps from the principal divided power envelope

When `(p, ξ)` is weakly regular, prescribing the images of the divided powers
determines a linear map to an algebra provided the images satisfy the consecutive
relations. Moreover the divided powers with indices divisible by `p` already span
the envelope, since all intervening factors are units.
-/

public noncomputable section

open RingTheory.Sequence Finset

namespace TauCeti.periodPDEnvelope

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A] {ξ : A}

local notation "D" => periodPDEnvelope p A ξ
local notation "v" => dp p A ξ

private theorem surjective_linearCombination_dp :
    Function.Surjective (Finsupp.linearCombination A (v)) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, span_range_dp]

section Lift

variable (h : IsWeaklyRegular A [(p : A), ξ]) {E : Type*} [CommRing E] [Algebra A E]
  (y : ℕ → E) (hy : ∀ n : ℕ, algebraMap A E ξ * y n = (n + 1) * y (n + 1))

include h hy in
private theorem ker_linearCombination_le :
    LinearMap.ker (Finsupp.linearCombination A (v)) ≤
      LinearMap.ker (Finsupp.linearCombination A y) := by
  intro c hc
  have hN : c.support ⊆ range (c.support.sup id + 1) := fun n hn ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  rw [LinearMap.mem_ker, Finsupp.linearCombination_apply,
    c.sum_of_support_subset hN _ (by simp)] at hc ⊢
  simp only [Algebra.smul_def] at hc ⊢
  exact sum_map_mul_eq_zero h _ y hy hc

/-- Extend a sequence satisfying the consecutive divided power relations to an
`A`-linear map on the envelope. The target may have torsion. -/
def linearLift : D →ₗ[A] E :=
  LinearMap.liftOfSurjective surjective_linearCombination_dp
    ⟨Finsupp.linearCombination A y, ker_linearCombination_le h y hy⟩

@[simp]
theorem linearLift_dp (n : ℕ) : linearLift h y hy ((v) n) = y n := by
  have hn : Finsupp.linearCombination A (v) (Finsupp.single n 1) = (v) n := by simp
  rw [← hn, linearLift, LinearMap.equivOfSurjective_apply]
  simp

end Lift

variable (p A ξ)

/-- The divided powers indexed by multiples of `p` span the principal envelope. -/
theorem span_range_dp_mul :
    Submodule.span A (Set.range fun k : ℕ ↦ (v) (k * p)) = ⊤ := by
  let S := Submodule.span A (Set.range fun k : ℕ ↦ (v) (k * p))
  suffices ∀ n, (v) n ∈ S by
    refine top_unique ?_
    rw [← span_range_dp p A ξ, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact this n
  intro n
  induction n with
  | zero => exact Submodule.subset_span ⟨0, by simp⟩
  | succ n ih =>
    by_cases hn : p ∣ n + 1
    · obtain ⟨k, hk⟩ := hn
      exact Submodule.subset_span ⟨k, by simp only [mul_comm k, ← hk]⟩
    have hu : IsUnit ((n + 1 : ℕ) : A) := by
      simpa only [map_natCast] using
        (_root_.PadicInt.isUnit_natCast_of_coprime (hp.out.coprime_iff_not_dvd.mpr hn)).map
          (algebraMap ℤ_[p] A)
    have hm : ((n + 1 : ℕ) : A) • (v) (n + 1) ∈ S := by
      simpa only [Algebra.smul_def, algebraMap_mul_dp, map_natCast, Nat.cast_add, Nat.cast_one,
        map_add, map_one]
        using S.smul_mem ξ ih
    exact (S.smul_mem_iff_of_isUnit hu).mp hm

end TauCeti.periodPDEnvelope
