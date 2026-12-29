/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Weights
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# Rank of a gerb representation supported on one orbit

When every weight belongs to the orbit of `x`, `finrank_eq_ncard_orbit_mul_of_weights_subset`
expresses the rank as the orbit size times the dimension at `x`.
For a finite Galois extension, `finrank_eq_finrank_fixedField_mul_of_weights_subset`
identifies the first factor with the degree of the fixed field of the stabilizer.

## References

* P. Scholze, *p-adic geometry, ICM 2018*,
  Construction 9.3, for the context of global isocrystals.
-/

public section

open Module MulAction

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ)

/-- If every weight belongs to the orbit of `x`, the dimension is the size of that orbit
times the dimension of the piece at `x`. -/
theorem finrank_eq_ncard_orbit_mul_of_weights_subset (x : X) :
    letI := MulAction.compHom X ρ
    (∀ y ∈ V.weights, y ∈ orbit (K ≃ₐ[F] K) x) →
      finrank K V.toEquivariant =
        (orbit (K ≃ₐ[F] K) x).ncard * finrank K (V.grading.piece x) := by
  let := MulAction.compHom X ρ
  intro h
  let O := orbit (K ≃ₐ[F] K) x
  calc
    _ = ∑ᶠ y, V.weights.count y := by
      rw [← V.card_weights]
      simpa only [Nat.cast_id] using (Multiset.finsum_count_eq_card (R := ℕ) V.weights).symm
    _ = ∑ᶠ y ∈ O, V.weights.count y := by
      rw [← finsum_mem_univ]
      apply finsum_mem_inter_support_eq'
      exact fun y hy ↦ iff_of_true (Set.mem_univ y) (h y (Multiset.count_ne_zero.mp hy))
    _ = ∑ᶠ _y ∈ O, V.weights.count x := by
      apply finsum_mem_congr rfl
      intro y hy
      obtain ⟨σ, rfl⟩ := mem_orbit_iff.mp hy
      rw [MulAction.compHom_smul_def, Module.End.smul_def]
      exact (congrArg (Multiset.count (ρ σ x)) (V.map_weights σ).symm).trans
        (Multiset.count_map_eq_count' _ _ (ρ.apply_bijective σ).injective x)
    _ = _ := by
      rw [← finsum_set_coe_eq_finsum_mem, TauCeti.finsum_const, Nat.card_coe_set_eq,
        smul_eq_mul, V.count_weights]

/-- Over a finite Galois extension, if every weight is in the orbit of `x`, the dimension
is the degree of the fixed field of its stabilizer times the dimension at `x`. -/
theorem finrank_eq_finrank_fixedField_mul_of_weights_subset [FiniteDimensional F K]
    [IsGalois F K] (x : X) :
    letI := MulAction.compHom X ρ
    (∀ y ∈ V.weights, y ∈ orbit (K ≃ₐ[F] K) x) →
      finrank K V.toEquivariant =
        finrank F (IntermediateField.fixedField (stabilizer (K ≃ₐ[F] K) x)) *
          finrank K (V.grading.piece x) := by
  let := MulAction.compHom X ρ
  intro h
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField, index_stabilizer]
  exact V.finrank_eq_ncard_orbit_mul_of_weights_subset x h

end GroupExtension.GerbRep
