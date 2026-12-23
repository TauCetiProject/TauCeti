/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Algebra.Ring.TruncatedBinomial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The pro-`p` Iwahori subgroup is pro-`p`

Let `R` be a local ring with maximal ideal `𝔪` and residue field of characteristic `p`, carrying
the `𝔪`-adic topology, such as the ring of integers of a nonarchimedean local field. The subgroup
`TauCeti.iwahoriOne m R` of `GL_m(R)` consists of the matrices which are upper unitriangular modulo
`𝔪`. This file justifies its name: it is a pro-`p` group (`TauCeti.isProP_iwahoriOne`), because the
`pⁿ`-th powers of each of its elements tend to `1`. Consequently every smooth representation of it
in characteristic `p` has nonzero invariants.

## Main results

* `TauCeti.isProP_iwahoriOne`: the pro-`p` Iwahori subgroup is pro-`p`.
-/

public section

open Filter IsLocalRing Matrix Topology

namespace TauCeti

variable {R : Type*} [CommRing R] {m : Type*} [Fintype m] [LinearOrder m]

/-- If `h` is congruent to `1` modulo `Iⁿ⁺¹` and `p ∈ I`, then `hᵖ` is congruent to `1` modulo
`Iⁿ⁺²`. -/
private theorem pow_mem_ker_map_quotientMk_pow_succ {I : Ideal R} {p : ℕ} (hp : (p : R) ∈ I)
    {n : ℕ} {h : GL m R}
    (hh : h ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (I ^ (n + 1)))).ker) :
    h ^ p ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (I ^ (n + 2)))).ker := by
  rw [GeneralLinearGroup.mem_ker_map_quotientMk_iff] at hh ⊢
  set X : Matrix m m R := (h : Matrix m m R) - 1
  have hX (i j : m) : X i j ∈ I ^ (n + 1) := by simpa [X] using hh i j
  have hX2 (i j : m) : (X ^ 2) i j ∈ I ^ (n + 2) := by
    rw [sq, Matrix.mul_apply]
    refine sum_mem fun l _ ↦ Ideal.pow_le_pow_right (by omega : n + 2 ≤ (n + 1) + (n + 1)) ?_
    rw [pow_add]
    exact Ideal.mul_mem_mul (hX i l) (hX l j)
  have hpow : ((h ^ p : GL m R) : Matrix m m R) = 1 + ((p : Matrix m m R) * X +
      X ^ 2 * ∑ i ∈ Finset.Ico 2 (p + 1), (p.choose i : Matrix m m R) * X ^ (i - 2)) := by
    rw [Units.val_pow_eq_pow_val, ← add_assoc, ← one_add_pow_eq_one_add_mul_add_sq_mul,
      add_sub_cancel]
  intro i j
  rw [hpow, Matrix.add_apply, add_sub_cancel_left, Matrix.add_apply]
  refine add_mem ?_ ?_
  · rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul hp (hX i j)
  · rw [Matrix.mul_apply]
    exact sum_mem fun l _ ↦ Ideal.mul_mem_right _ _ (hX2 i l)

/-- **The pro-`p` Iwahori subgroup is pro-`p`.** Let `R` be a local ring with residue field of
characteristic `p`, carrying the topology of its maximal ideal `𝔪`. Then the group of invertible
matrices over `R` which are upper unitriangular modulo `𝔪` is a pro-`p` group. -/
theorem isProP_iwahoriOne [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (hR : IsAdic (maximalIdeal R)) (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    IsProP p (iwahoriOne m R) := by
  have hp : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  refine isProP_of_tendsto_pow_pow fun g ↦ ?_
  -- Some `p ^ a`-th power of `g` is congruent to `1` modulo `𝔪`, since the upper unitriangular
  -- matrices over the residue field form a `p`-group.
  obtain ⟨a, ha⟩ : ∃ a, (g : GL m R) ^ p ^ a ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (maximalIdeal R ^ (0 + 1)))).ker := by
    have : CharP (R ⧸ maximalIdeal R) p := inferInstanceAs (CharP (ResidueField R) p)
    obtain ⟨a, ha⟩ := isPGroup_map_upperUnitriangularCongruenceSubgroup
      (I := maximalIdeal R) (p := p) (m := m) ⟨_, Subgroup.mem_map_of_mem _ g.property⟩
    refine ⟨a, ?_⟩
    rw [zero_add, pow_one, MonoidHom.mem_ker, map_pow]
    exact congrArg Subtype.val ha
  -- Each further `p`-th power improves the congruence by one power of `𝔪`.
  have hstep (n : ℕ) : (g : GL m R) ^ p ^ (a + n) ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))).ker := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [← add_assoc, pow_succ p, pow_mul]
      exact pow_mem_ker_map_quotientMk_pow_succ hp ih
  rw [tendsto_subtype_rng]
  refine (GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk m
    hR.hasBasis_nhds_zero).tendsto_right_iff.mpr fun n _ ↦ ?_
  filter_upwards [eventually_ge_atTop (a + n)] with N hN
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Subgroup.coe_pow, add_assoc, SetLike.mem_coe, GeneralLinearGroup.mem_ker_map_quotientMk_iff]
  exact fun i j ↦ Ideal.pow_le_pow_right (by omega)
    ((GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp (hstep (n + b)) i j)

/-- The pro-`p` Iwahori subgroup is open for the topology of the maximal ideal. -/
theorem isOpen_iwahoriOne [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (hR : IsAdic (maximalIdeal R)) : IsOpen (iwahoriOne m R : Set (GL m R)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) <| mem_of_superset
    ((GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk m hR.hasBasis_nhds_zero).mem_of_mem
      (i := 1) trivial) fun g hg ↦ ?_
  rw [SetLike.mem_coe, GeneralLinearGroup.mem_ker_map_quotientMk_iff, pow_one] at hg
  rw [SetLike.mem_coe, mem_upperUnitriangularCongruenceSubgroup_iff]
  exact ⟨fun i j hij ↦ by simpa [Matrix.one_apply_ne hij.ne'] using hg i j,
    fun i ↦ by simpa using hg i i⟩

end TauCeti
