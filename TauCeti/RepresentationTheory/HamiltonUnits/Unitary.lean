/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.HamiltonUnits.SymmetricPower
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.Ring.Subring.Center
import TauCeti.RepresentationTheory.Continuous.Unitary.CentralCharacter
import TauCeti.RepresentationTheory.Continuous.Unitary.CompactModCenter
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.FiniteDimensional
import TauCeti.RepresentationTheory.HamiltonUnits.Classification
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The irreducible unitary representations of the nonzero Hamilton quaternions

The group `ℍˣ` is compact modulo its centre `ℝˣ`, so its strongly continuous irreducible unitary
representations are finite-dimensional. By the classification of the finite-dimensional
representations they are of the form `Symⁿ ⊗ Nrdˢ`. The positive real number `t` acts on
`Symⁿ ⊗ Nrdˢ` by `t ^ (n + 2s)`, so the representation has a unitary model if and only if
`Re (n + 2s) = 0`. So these representations form the unitary dual of `ℍˣ`. They are the local
components at a ramified real place on the quaternion side of the Jacquet–Langlands correspondence.

## Main results

* `TauCeti.compactSpace_hamiltonUnits_quotient_center`: `ℍˣ` is compact modulo its centre.
* `TauCeti.forall_mem_center_hamiltonSymPower_apply_eq_smul_iff`: the centre acts on `Symⁿ ⊗ Nrdˢ`
  by scalars of absolute value one if and only if `Re (n + 2s) = 0`.
* `TauCeti.exists_isUnitary_nonempty_equiv_hamiltonSymPower_iff`: `Symⁿ ⊗ Nrdˢ` has a unitary model
  if and only if `Re (n + 2s) = 0`.
* `TauCeti.exists_nonempty_equiv_hamiltonSymPower_of_isUnitary`: every strongly continuous
  irreducible unitary representation of `ℍˣ` on a Hilbert space is equivalent to some
  `Symⁿ ⊗ Nrdˢ` with `Re (n + 2s) = 0`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §5.
-/

public section

open Quaternion
open scoped TensorProduct

namespace TauCeti

/-- **The group `ℍˣ` is compact modulo its centre.** -/
instance compactSpace_hamiltonUnits_quotient_center :
    CompactSpace (ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ) := by
  have : IsModuleTopology ℝ ℍ[ℝ] := isModuleTopologyOfFiniteDimensional
  let t : ℝˣ := Units.mk0 2⁻¹ (by norm_num)
  have := IsModuleTopology.compactSpace_units_quotient_zpowers ℝ ℍ[ℝ] (t := t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp [t]) (by norm_num [t]))
  have ht : Units.map (algebraMap ℝ ℍ[ℝ]).toMonoidHom t ∈ Subgroup.center ℍ[ℝ]ˣ :=
    (Units.mem_center_iff_mem_range_algebraMap ℝ).2 ⟨t, rfl⟩
  exact Subgroup.compactSpace_quotient_of_le (Subgroup.zpowers_le.2 ht)

/-- **The centre of `ℍˣ` acts on `Symⁿ ⊗ Nrdˢ` by scalars of absolute value one if and only if
`Re (n + 2s) = 0`.** -/
theorem forall_mem_center_hamiltonSymPower_apply_eq_smul_iff {n : ℕ} {s : ℂ} :
    (∀ z ∈ Subgroup.center ℍ[ℝ]ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, hamiltonSymPower n s z v = c • v) ↔
      ((n : ℂ) + 2 * s).re = 0 := by
  have hnorm (t : ℝˣ) := norm_coe_realUnitsCharacter_apply (n + 2 * s) n t
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · have : Nontrivial (Sym[ℂ]^n(Fin 2 → ℂ)) := (isIrreducible_hamiltonSymPower n s).nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : Sym[ℂ]^n(Fin 2 → ℂ))
    -- Evaluate the central character at the real number `2`.
    let t : ℝˣ := Units.mk0 2 two_ne_zero
    obtain ⟨c, hc, hcv⟩ := h (Units.map (algebraMap ℝ ℍ[ℝ]) t)
      ((Units.mem_center_iff_mem_range_algebraMap ℝ).2 ⟨t, rfl⟩)
    have hct : (realUnitsCharacter (n + 2 * s) n t : ℂ) = c :=
      smul_left_injective ℂ hv ((hamiltonSymPower_map_algebraMap_apply n s t v).symm.trans (hcv v))
    have h2 := hnorm t
    rw [hct, hc] at h2
    exact (Real.rpow_right_inj two_pos (by norm_num)).1 (by simpa [t] using h2.symm)
  · obtain ⟨t, ht⟩ := (Units.mem_center_iff_mem_range_algebraMap ℝ).1 hz
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact z.ne_zero (by rw [← ht, map_zero])
    obtain rfl : Units.map (algebraMap ℝ ℍ[ℝ]) (Units.mk0 t ht0) = z := Units.ext ht
    exact ⟨_, by rw [hnorm, h, Real.rpow_zero], hamiltonSymPower_map_algebraMap_apply n s _⟩

/-- **The unitary representations among the `Symⁿ ⊗ Nrdˢ`.** The representation `Symⁿ ⊗ Nrdˢ` of
`ℍˣ` is equivalent to a continuous unitary representation if and only if `Re (n + 2s) = 0`. -/
theorem exists_isUnitary_nonempty_equiv_hamiltonSymPower_iff {n : ℕ} {s : ℂ} :
    (∃ π : ContRepresentation ℂ ℍ[ℝ]ˣ (EuclideanSpace ℂ (Fin (n + 1))), Continuous π ∧
        π.IsUnitary ∧ Nonempty ((hamiltonSymPower n s).Equiv π.toRepresentation)) ↔
      ((n : ℂ) + 2 * s).re = 0 :=
  ((isIrreducible_hamiltonSymPower n s).exists_isUnitary_nonempty_equiv_iff
    (continuous_dual_hamiltonSymPower_apply n s) (SU2.finrank_symPower n)).trans
      forall_mem_center_hamiltonSymPower_apply_eq_smul_iff

/-- **The unitary dual of `ℍˣ`.** Every strongly continuous, topologically irreducible unitary
representation of `ℍˣ` on a complex Hilbert space is equivalent to `Symⁿ ⊗ Nrdˢ` for some `n` and
`s` with `Re (n + 2s) = 0`. They are unique by `TauCeti.nonempty_equiv_hamiltonSymPower_iff`. -/
theorem exists_nonempty_equiv_hamiltonSymPower_of_isUnitary {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {π : ContRepresentation ℂ ℍ[ℝ]ˣ V}
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun q ↦ π q v) :
    ∃ (n : ℕ) (s : ℂ), ((n : ℂ) + 2 * s).re = 0 ∧
      Nonempty ((hamiltonSymPower n s).Equiv π.toRepresentation) := by
  have := hirr.finiteDimensional_of_compactSpace_quotient le_rfl hu hπ
  obtain ⟨n, s, ⟨e⟩⟩ := exists_nonempty_equiv_hamiltonSymPower π (continuous_clm_apply.2 hπ)
    (hirr.isIrreducible_toRepresentation hu hπ)
  exact ⟨n, s, forall_mem_center_hamiltonSymPower_apply_eq_smul_iff.1 fun _ hz ↦
    hirr.exists_norm_eq_one_forall_apply_eq_smul_of_equiv hu e hz, ⟨e⟩⟩

end TauCeti
