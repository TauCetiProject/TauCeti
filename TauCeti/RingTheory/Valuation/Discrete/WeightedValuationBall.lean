/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Weighted valuation balls in a basis

The closed balls of a split norm give the lattices of a chain in the building of `GL(V)`.

## Main results

For a finite basis over a field with a rank-one discrete valuation `v` and real weights,
`Module.Basis.weightedValuationBall` is the ball at a real level.
`Module.Basis.mem_weightedValuationBall` tests membership by the weighted coordinate minimum.
Given a uniformizer, `Module.Basis.weightedValuationBall_eq_span` gives the generators.
`Module.Basis.isFullLattice_weightedValuationBall` makes each ball a full lattice.
`Module.Basis.smul_weightedValuationBall` gives the level shift under multiplication by a field
unit. The balls shrink with the level (`Module.Basis.weightedValuationBall_antitone`) and form
a chain (`Module.Basis.isChain_range_weightedValuationBall`).

## References

* F. Bruhat and J. Tits, *Schémas en groupes et immeubles des groupes classiques sur un corps
  local*, Bull. Soc. Math. France 112 (1984), 259–301, §§1.1, 1.3–1.5.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  §1.1.9.
-/

public section

open scoped Pointwise

namespace Module.Basis

variable {K : Type*} {V : Type*} {ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (b : Basis ι K V)

variable (w : ι → ℝ) (r : ℝ) in
/-- The ceiling exponents scale the basis by units when `π` is nonzero. -/
private theorem zpow_smul_eq_unitsSMul {π : K} (hπ0 : π ≠ 0) :
    (fun i => π ^ ⌈r - w i⌉ • b i) =
      b.unitsSMul (fun i => Units.mk0 π hπ0 ^ ⌈r - w i⌉) := by
  funext i
  rw [Basis.unitsSMul_apply, Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
  [v.IsRankOneDiscrete] [Module v.integer V] [IsScalarTower v.integer K V]
  [Fintype ι] (w : ι → ℝ) (r : ℝ)

/-- The closed ball at level `r` for the minimum of the coordinate valuations shifted by
the weights `w`. Its membership criterion is `mem_weightedValuationBall`. -/
noncomputable def weightedValuationBall : Submodule v.integer V :=
  Submodule.span v.integer {x | (r : WithTop ℝ) ≤ Finset.univ.inf fun i =>
    v.normalizedRealAddVal (b.repr x i) + w i}

/-- At level `r`, the weighted coordinate bound cuts out the span of the basis scaled by the
powers of a uniformizer `π` with exponents `⌈r - w i⌉`. -/
private theorem coe_span_range_zpow_smul_eq_setOf_le_inf {π : K} (hπ : v.IsUniformizer π) :
    (Submodule.span v.integer (Set.range fun i => π ^ ⌈r - w i⌉ • b i) : Set V) =
      {x | (r : WithTop ℝ) ≤ Finset.univ.inf fun i =>
        v.normalizedRealAddVal (b.repr x i) + w i} := by
  rw [b.zpow_smul_eq_unitsSMul w r hπ.ne_zero]
  ext x
  rw [SetLike.mem_coe, Basis.mem_span_iff_repr_mem, Set.mem_ofPred_eq, Finset.le_inf_iff]
  simp only [Finset.mem_univ, true_implies, Basis.repr_unitsSMul, Units.smul_def,
    Units.val_inv_eq_inv_val, smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  refine forall_congr' fun i => ?_
  rw [Algebra.coe_algebraMap_ofSubsemiring, Subtype.range_coe, SetLike.mem_coe,
    v.inv_zpow_ceil_mul_mem_integer_iff_le_normalizedRealAddVal hπ,
    ← WithTop.add_le_add_iff_right (z := (w i : WithTop ℝ)) WithTop.coe_ne_top,
    ← WithTop.coe_add, sub_add_cancel]

/-- For a uniformizer `π` of `v`, the weighted ball is the integral span of the
vectors `π ^ ⌈r - w i⌉ • b i`. -/
theorem weightedValuationBall_eq_span {π : K} (hπ : v.IsUniformizer π) :
    b.weightedValuationBall v w r =
      Submodule.span v.integer (Set.range fun i => π ^ ⌈r - w i⌉ • b i) := by
  rw [weightedValuationBall, ← b.coe_span_range_zpow_smul_eq_setOf_le_inf v w r hπ,
    Submodule.span_eq]

/-- Membership in the weighted ball is the lower bound on the weighted coordinate minimum. -/
@[simp]
theorem mem_weightedValuationBall {x : V} :
    x ∈ b.weightedValuationBall v w r ↔ (r : WithTop ℝ) ≤ Finset.univ.inf fun i =>
      v.normalizedRealAddVal (b.repr x i) + w i := by
  obtain ⟨π, hπ⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
  rw [b.weightedValuationBall_eq_span v w r hπ, ← SetLike.mem_coe,
    b.coe_span_range_zpow_smul_eq_setOf_le_inf v w r hπ, Set.mem_ofPred_eq]

/-- Each weighted ball for a finite basis is a full lattice, including for the empty basis. -/
instance isFullLattice_weightedValuationBall : (b.weightedValuationBall v w r).IsFullLattice K := by
  obtain ⟨π, hπ⟩ := v.exists_isUniformizer_of_isCyclic_of_nontrivial
  rw [b.weightedValuationBall_eq_span v w r hπ, b.zpow_smul_eq_unitsSMul w r hπ.ne_zero]
  infer_instance

/-- Multiplication by a field unit shifts the level by its normalized additive valuation. -/
theorem smul_weightedValuationBall (t : Kˣ) :
    t • b.weightedValuationBall v w r =
      b.weightedValuationBall v w (r + (v.normalizedValuation t).toAdd) := by
  ext x
  obtain ⟨y, rfl⟩ := MulAction.surjective t x
  simp only [Units.smul_def]
  rw [Submodule.smul_mem_pointwise_smul_iff₀ t.ne_zero, mem_weightedValuationBall,
    mem_weightedValuationBall]
  simp only [Finset.le_inf_iff, map_smul, smul_apply, smul_eq_mul, AddValuation.map_mul,
    v.normalizedRealAddVal_of_ne_zero t.ne_zero, v.toAdd_normalizedValuation_apply,
    WithTop.coe_add]
  simp only [add_comm (r : WithTop ℝ), add_assoc, WithTop.add_le_add_iff_left WithTop.coe_ne_top]

/-- The weighted balls shrink as the level increases. -/
theorem weightedValuationBall_antitone : Antitone (fun r => b.weightedValuationBall v w r) :=
  fun _ _ h _ hx => (b.mem_weightedValuationBall v w _).mpr
    ((WithTop.coe_le_coe.mpr h).trans ((b.mem_weightedValuationBall v w _).mp hx))

/-- The weighted balls form a chain under inclusion. -/
theorem isChain_range_weightedValuationBall :
    IsChain (· ≤ ·) (Set.range (fun r => b.weightedValuationBall v w r)) :=
  (b.weightedValuationBall_antitone v w).isChain_range

end Module.Basis
