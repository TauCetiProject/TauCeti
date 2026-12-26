/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardGradedComplete

/-!
# Density and projections for the divided Frobenius images

When the image of the graded divided Frobenius consists of the first blocks of
a topological basis after reduction, the union of these images is dense. Every
finite stage is also an additive direct summand of the reduction. This allows
one to complete a presentation by a filtered algebra without assuming that the
algebraic union already exhausts the reduction.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal AdicBlock

variable {A B κ ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (p : ℕ) (φ : B →+* B) {d : A}
  (hd : IsRegular (algebraMap A B d)) (c : AdicBasis κ (span {(p : A), d}) B)
  (e : (ℕ × ι) ≃ κ)
  (hγ : ∀ m, Set.range (grDividedFrobenius φ hd m) =
    ↑(step (span {(p : A), d})
      (fun k j ↦ Ideal.Quotient.mk (span {algebraMap A B d}) (c.b (e (k, j)))) m))

local notation "I" => span {(p : A), d}
local notation "D" => algebraMap A B d
local notation "J" => span {D}
local notation "π" => Ideal.Quotient.mk J
local notation "T" => B ⧸ J

include hγ in
/-- Approximation modulo every power of `p` by a single element of some graded piece. -/
theorem exists_grDividedFrobenius_approximation_of_blocks (y : T) (k : ℕ) :
    ∃ n, ∃ x : gr φ J n, (p : T) ^ k ∣ y - grDividedFrobenius φ hd n x := by
  classical
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨s, hs⟩ := (c.eventually_sub_sum_mem b k).exists
  let n := s.sup fun i ↦ (e.symm i).1
  let z := ∑ i ∈ s, c.coord i b • c.b i
  have hz : π z ∈ Set.range (grDividedFrobenius φ hd n) := by
    rw [hγ, SetLike.mem_coe]
    refine (Submodule.mem_iInf _).mpr fun l ↦ Submodule.mem_sup_left ?_
    change (Ideal.Quotient.mkₐ A J) z ∈ _
    dsimp only [z]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(e.symm i).1, Finset.le_sup (f := fun j ↦ (e.symm j).1) hi, (e.symm i).2,
      by simp⟩
  obtain ⟨x, hx⟩ := hz
  refine ⟨n, x, ?_⟩
  rw [hx, ← map_sub, ← mem_span_singleton, ← span_singleton_pow]
  have h := Submodule.smul_top_le_comap_smul_top _ (Ideal.Quotient.mkₐ A J).toLinearMap hs
  rw [Submodule.mem_comap, Ideal.smul_top_eq_map, Ideal.map_pow, map_span_pair_reduction] at h
  exact h

variable [IsAdicComplete (span {(p : A), d}) B]
  [IsHausdorff (span {(p : A), d}) (B ⧸ span {algebraMap A B d})]

include hγ in
/-- Projection onto any graded image, linear over the original coefficient ring. -/
theorem exists_grDividedFrobenius_projection_of_blocks (n : ℕ) :
    ∃ P : T →ₗ[A] T, (∀ y, P y ∈ Set.range (grDividedFrobenius φ hd n)) ∧
      ∀ y ∈ Set.range (grDividedFrobenius φ hd n), P y = y := by
  have hs : {x | ∃ m ≤ n, ∃ j, π (c.b (e (m, j))) = x} =
      (fun i ↦ π (c.b i)) '' {i | (e.symm i).1 ≤ n} := by
    ext x
    constructor
    · rintro ⟨m, hm, j, rfl⟩
      exact ⟨e (m, j), by simpa using hm, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(e.symm i).1, hi, (e.symm i).2, by simp⟩
  rw [hγ, step, hs]
  exact c.exists_projection_reduced (d := d) _

end TauCeti.Prismatic.Nygaard
