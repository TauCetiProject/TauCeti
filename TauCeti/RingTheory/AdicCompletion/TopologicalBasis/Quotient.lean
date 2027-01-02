/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Coefficients

/-!
# Reduction of a topological basis

If the coefficient ring modulo `d` is separated, the closed span of a subset of the
reduced basis consists of the vectors whose remaining coordinates vanish modulo `d`.
When division by `d` on its image is continuous, regularity modulo `d` passes from
the coefficient ring to a complete algebra with a topological basis.
-/

public section

namespace TauCeti.AdicBasis

open Ideal

variable {ι A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {d : A}

private theorem exists_coord_quotient {I : Ideal A} (c : AdicBasis ι I B) (d : A) (i : ι) :
    ∃ f : B ⧸ span {algebraMap A B d} →ₗ[A] A ⧸ span {d},
      ∀ x, f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (c.coord i x) := by
  let π := (Ideal.Quotient.mkₐ A (span {algebraMap A B d})).toLinearMap
  let f := (Ideal.Quotient.mkₐ A (span {d})).toLinearMap.comp (c.coord i)
  have hk : LinearMap.ker π ≤ LinearMap.ker f := by
    intro x hx
    change Ideal.Quotient.mk (span {algebraMap A B d}) x = 0 at hx
    change Ideal.Quotient.mk (span {d}) (c.coord i x) = 0
    obtain ⟨z, rfl⟩ := mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton]
    exact dvd_mul_right _ _
  have hs : Function.Surjective π := Ideal.Quotient.mkₐ_surjective A _
  exact ⟨π.liftOfSurjective hs ⟨f, hk⟩, fun _ ↦ LinearMap.equivOfSurjective_apply hs hk⟩

/-- If the coefficient ring modulo `d` is separated, membership in the closed span
of a subset of a reduced topological basis is detected by the remaining coordinates. -/
theorem mk_mem_closedSpan_iff {I : Ideal A} (c : AdicBasis ι I B)
    [hsep : IsHausdorff I (A ⧸ span {d})] (s : Set ι) (x : B) :
    let π := Ideal.Quotient.mk (span {algebraMap A B d})
    (∀ k : ℕ, π x ∈ Submodule.span A ((fun i ↦ π (c.b i)) '' s) ⊔
      I ^ k • (⊤ : Submodule A (B ⧸ span {algebraMap A B d}))) ↔
      ∀ i ∉ s, d ∣ c.coord i x := by
  intro π
  constructor
  · intro hx i hi
    obtain ⟨f, hf⟩ := c.exists_coord_quotient d i
    rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hf]
    refine hsep.haus _ fun k ↦ SModEq.zero.mpr ?_
    have hle : Submodule.span A ((fun j ↦ π (c.b j)) '' s) ⊔
        I ^ k • (⊤ : Submodule A (B ⧸ span {algebraMap A B d})) ≤
        Submodule.comap f (I ^ k • ⊤) := by
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.smul_top_le_comap_smul_top _ _)
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change f (Ideal.Quotient.mk _ (c.b j)) ∈ _
      rw [hf, c.coord_b_ne (show i ≠ j from fun he ↦ hi (he ▸ hj)), map_zero]
      exact zero_mem _
    exact hle (hx k)
  · intro hx k
    let P := Submodule.span A ((fun i ↦ π (c.b i)) '' s)
    let L := (Ideal.Quotient.mkₐ A (span {algebraMap A B d})).toLinearMap
    change x ∈ Submodule.comap L (P ⊔ I ^ k • ⊤)
    refine c.mem_of_coord ((Submodule.smul_top_le_comap_smul_top _ L).trans
      (Submodule.comap_mono le_sup_right)) fun i ↦ ?_
    rw [Submodule.mem_comap, map_smul]
    apply Submodule.mem_sup_left
    by_cases hi : i ∈ s
    · exact P.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    obtain ⟨a, ha⟩ := hx i hi
    rw [ha, mul_smul, ← map_smul, Algebra.smul_def]
    change π (algebraMap A B d * _) ∈ P
    rw [map_mul, show π (algebraMap A B d) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _), zero_mul]
    exact zero_mem _

/-- Regularity modulo a scalar can be checked over the coefficient ring if division
by that scalar is continuous on its image. -/
theorem isSMulRegular_quotient_of_isSMulRegular {I : Ideal A} (c : AdicBasis ι I B)
    [IsAdicComplete I B] (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, d * a ∈ I ^ l → a ∈ I ^ k)
    {a : A} (ha : IsSMulRegular (A ⧸ span {d}) a) :
    IsSMulRegular (B ⧸ span {algebraMap A B d}) a := by
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hc : ∀ i, d ∣ c.coord i y := by
    intro i
    obtain ⟨f, hf⟩ := c.exists_coord_quotient d i
    rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hf]
    apply ha.right_eq_zero_of_smul
    rw [← map_smul, hx, map_zero]
  obtain ⟨z, hz⟩ := (c.exists_mul_coord_iff hdiv (fun _ ↦ d) (fun _ ↦ dvd_refl _) y).mpr hc
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  refine ⟨z, c.eq_of_forall_coord_eq fun i ↦ ?_⟩
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, hz]

end TauCeti.AdicBasis
