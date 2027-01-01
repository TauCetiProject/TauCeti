/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Schur
public import TauCeti.RepresentationTheory.GL2.CompactCartan.Orthogonal
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle

/-!
# Compact weight spaces of `(𝔤𝔩₂(ℂ), O(2))`-modules

The compact weight space of weight `ℓ ∈ ℤ` of a `(𝔤𝔩₂(ℂ), O(2))`-module `M` consists of the vectors
on which every rotation `g ∈ SO(2)` acts by `z(g) ^ ℓ`, where `z(g)` is the phase
(`TauCeti.orthogonalPhase`), so that `r_θ` acts by `e^{iℓθ}`. In the compact Cartan basis, `X_c`
raises weights by `2`, `Y_c` lowers them by `2`, and the reflection `A = diag(1, -1)` interchanges
`ℓ` and `-ℓ`. Like `TauCeti.compactWeightSpace` for `GL₂(ℂ)`, it is defined as a joint eigenspace
of the rotations `r_θ`, so the compact weight spaces are independent.

The identity matrix and the Casimir operator commute with `𝔤𝔩₂(ℂ)` and with `O(2)`, so by Schur's
lemma they act on an irreducible admissible module by scalars `μ` and `c`. Write
`c = k (k - 2) / 4`. When moreover `H_c` acts on the weight space of `ℓ` by `ℓ`
(`TauCeti.GKModule.HasCompactWeights`), the products `X_c Y_c` and `Y_c X_c` act on it by the
scalars `(k - ℓ) (k + ℓ - 2) / 4` and `(k + ℓ) (k - ℓ - 2) / 4`, those of the module
`TauCeti.CompactWeightModule k μ`.

## Main definitions

* `TauCeti.GKModule.compactWeightSpace M ℓ`: the compact weight space of weight `ℓ`.
* `TauCeti.GKModule.HasCompactWeights M`: `M` is spanned by its compact weight spaces, and `H_c`
  acts on that of weight `ℓ` by `ℓ`. Compatible modules have this property
  (`TauCeti.GKModule.IsCompatible.hasCompactWeights`).

## Main results

* `TauCeti.GKModule.iSupIndep_compactWeightSpace`: the compact weight spaces are independent.
* `TauCeti.GKModule.IsIrreducible.exists_one_lie_eq_smul`,
  `TauCeti.GKModule.IsIrreducible.exists_gl2Casimir_eq_smul`: the central and Casimir scalars.
* `TauCeti.GKModule.HasCompactWeights.lie_compactCartanX_lie_compactCartanY`,
  `TauCeti.GKModule.HasCompactWeights.lie_compactCartanY_lie_compactCartanX`: the scalars by which
  `X_c Y_c` and `Y_c X_c` act on a compact weight space.
* `HasCompactWeights.exists_compactWeightSpace_ne_bot_and_lie_compactCartanY_eq_zero`, in the
  namespace `TauCeti.GKModule`: a nonzero module with compact weights has a weight `m ≥ 0` with
  `m ≤ 1` or `Y_c = 0` on the weight space of `m`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* W. Casselman, *Representations of SL₂(ℝ)*, lecture notes, §§2, 5–6, pp. 9–11, 17–20.
-/

public section

noncomputable section

open Complex Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

namespace GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] (M : GKModule (orthogonalAd (Fin 2)) V)

/-! ### The compact weight spaces -/

/-- The **compact weight space** of weight `ℓ ∈ ℤ` of a `(𝔤𝔩₂(ℂ), O(2))`-module: the vectors on
which every rotation `r_θ` acts by `e^{iℓθ}`, equivalently every `g ∈ SO(2)` acts by `z(g) ^ ℓ`
(`TauCeti.GKModule.mem_compactWeightSpace_iff`). -/
def compactWeightSpace (ℓ : ℤ) : Submodule ℂ V :=
  ⨅ θ : ℝ, Module.End.eigenspace (M.ρ (orthogonalRotation θ)) (exp (ℓ * θ * I))

variable {M} {ℓ : ℤ} {v : V}

/-- The rotation `r_θ` acts on the compact weight space of weight `ℓ` by `e^{iℓθ}`. -/
theorem ρ_orthogonalRotation_of_mem_compactWeightSpace (hv : v ∈ M.compactWeightSpace ℓ) (θ : ℝ) :
    M.ρ (orthogonalRotation θ) v = exp (ℓ * (θ * I)) • v := by
  rw [← mul_assoc]
  exact Module.End.mem_eigenspace_iff.1 (Submodule.mem_iInf _ |>.1 hv θ)

/-- Membership in a compact weight space: every `g ∈ SO(2)` acts by `z(g) ^ ℓ`. -/
@[simp]
theorem mem_compactWeightSpace_iff :
    v ∈ M.compactWeightSpace ℓ ↔ ∀ g : orthogonalGroup (Fin 2) ℝ,
      (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 → M.ρ g v = orthogonalPhase g ^ ℓ • v := by
  refine ⟨fun hv g hg ↦ ?_, fun hv ↦ Submodule.mem_iInf _ |>.2 fun θ ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := exists_circleRotation_eq hg
    rw [← hz, circleRotation_apply, ρ_orthogonalRotation_of_mem_compactWeightSpace hv,
      exp_intCast_mul, ← Circle.coe_exp, Circle.exp_arg]
  · rw [Module.End.mem_eigenspace_iff, hv _ (det_orthogonalRotation θ),
      orthogonalPhase_orthogonalRotation, ← exp_intCast_mul, mul_assoc]

/-- Membership in a compact weight space through the one-parameter group of rotations: every `r_θ`
acts by `e^{iℓθ}`. -/
theorem mem_compactWeightSpace_iff_forall_orthogonalRotation :
    v ∈ M.compactWeightSpace ℓ ↔
      ∀ θ : ℝ, M.ρ (orthogonalRotation θ) v = exp (ℓ * θ * I) • v := by
  simp only [compactWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

variable (M) in
/-- **The compact weight spaces are independent.** -/
theorem iSupIndep_compactWeightSpace : iSupIndep M.compactWeightSpace :=
  (iSupIndep_iInf_eigenspace fun θ : ℝ ↦ M.ρ (orthogonalRotation θ)).comp
    injective_exp_intCast_mul_mul_I

/-- **The reflection interchanges opposite weights**: `A = diag(1, -1)` maps the compact weight
space of `ℓ` into that of `-ℓ`. -/
theorem ρ_orthogonalDiagonalReflection_mem_compactWeightSpace
    (hv : v ∈ M.compactWeightSpace ℓ) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) v ∈ M.compactWeightSpace (-ℓ) := by
  refine mem_compactWeightSpace_iff.2 fun g hg ↦ ?_
  let A : orthogonalGroup (Fin 2) ℝ := orthogonalDiagonalReflection ℝ 1
  have hA : A * A = 1 := orthogonalDiagonalReflection_mul_self ..
  have hdet : ((A * g * A : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    simp [A, det_mul, hg]
  have hz : orthogonalPhase (A * g * A) = (orthogonalPhase g)⁻¹ := by
    rw [orthogonalPhase_mul, orthogonalPhase_mul]
    simp [A]
  have h : g * A = A * (A * g * A) := by
    rw [← mul_assoc, ← mul_assoc, hA, one_mul]
  rw [← mul_apply_eq_comp, ← map_mul, h, map_mul, mul_apply_eq_comp,
    mem_compactWeightSpace_iff.1 hv _ hdet, hz,
    map_smul, _root_.inv_zpow, ← _root_.zpow_neg]

/-- The reflection `A = diag(1, -1)` acts by an involution. -/
@[simp]
theorem ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection
    (M : GKModule (orthogonalAd (Fin 2)) V) (v : V) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) (M.ρ (orthogonalDiagonalReflection ℝ 1) v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, orthogonalDiagonalReflection_mul_self, map_one,
    one_apply_eq_self]

/-- `X_c` raises compact weights by `2`. -/
theorem lie_compactCartanX_mem_compactWeightSpace (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanX, v⁆ ∈ M.compactWeightSpace (ℓ + 2) := by
  refine mem_compactWeightSpace_iff.2 fun g hg ↦ ?_
  rw [M.map_lie, orthogonalAd_compactCartanX_of_det_eq_one hg,
    mem_compactWeightSpace_iff.1 hv g hg, smul_lie, lie_smul,
    smul_smul, zpow_add₀ (orthogonalPhase_ne_zero g), mul_comm]
  norm_cast

/-- `Y_c` lowers compact weights by `2`. -/
theorem lie_compactCartanY_mem_compactWeightSpace (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanY, v⁆ ∈ M.compactWeightSpace (ℓ - 2) := by
  refine mem_compactWeightSpace_iff.2 fun g hg ↦ ?_
  rw [M.map_lie, orthogonalAd_compactCartanY_of_det_eq_one hg,
    mem_compactWeightSpace_iff.1 hv g hg, smul_lie, lie_smul,
    smul_smul, zpow_sub₀ (orthogonalPhase_ne_zero g), mul_comm, div_eq_mul_inv, inv_pow]
  norm_cast

/-- The reflection `A = diag(1, -1)` exchanges `X_c` and `Y_c`: `A (X_c v) = Y_c (A v)`. -/
theorem ρ_orthogonalDiagonalReflection_lie_compactCartanX
    (M : GKModule (orthogonalAd (Fin 2)) V) (v : V) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) ⁅compactCartanX, v⁆ =
      ⁅compactCartanY, M.ρ (orthogonalDiagonalReflection ℝ 1) v⁆ := by
  rw [M.map_lie, orthogonalAd_orthogonalDiagonalReflection_compactCartanX]

/-- The reflection `A = diag(1, -1)` exchanges `X_c` and `Y_c`: `A (Y_c v) = X_c (A v)`. -/
theorem ρ_orthogonalDiagonalReflection_lie_compactCartanY
    (M : GKModule (orthogonalAd (Fin 2)) V) (v : V) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) ⁅compactCartanY, v⁆ =
      ⁅compactCartanX, M.ρ (orthogonalDiagonalReflection ℝ 1) v⁆ := by
  rw [M.map_lie, orthogonalAd_orthogonalDiagonalReflection_compactCartanY]

/-! ### The central scalar and the Casimir operator -/

/-- `O(2)` commutes with the action of the identity matrix. -/
theorem ρ_one_lie (M : GKModule (orthogonalAd (Fin 2)) V) (g : orthogonalGroup (Fin 2) ℝ) (v : V) :
    M.ρ g ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), M.ρ g v⁆ := by
  rw [M.map_lie, orthogonalAd_one]

/-- `O(2)` commutes with the Casimir operator. -/
theorem ρ_gl2Casimir (M : GKModule (orthogonalAd (Fin 2)) V) (g : orthogonalGroup (Fin 2) ℝ)
    (v : V) : M.ρ g (gl2Casimir V v) = gl2Casimir V (M.ρ g v) := by
  have hrot {r : orthogonalGroup (Fin 2) ℝ} (hr : (r : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (w : V) :
      M.ρ r (gl2Casimir V w) = gl2Casimir V (M.ρ r w) := by
    have hz := orthogonalPhase_ne_zero r
    simp only [gl2Casimir_apply, map_smul, map_add, M.map_lie,
      orthogonalAd_compactCartanH_of_det_eq_one hr, orthogonalAd_compactCartanX_of_det_eq_one hr,
      orthogonalAd_compactCartanY_of_det_eq_one hr, smul_lie, lie_smul, smul_smul]
    simp [hz]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · exact hrot hg v
  obtain ⟨r, hr, rfl⟩ := exists_eq_mul_orthogonalDiagonalReflection hg 1
  rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hrot hr]
  congr 1
  simp only [gl2Casimir_apply, map_smul, map_add, M.map_lie,
    orthogonalAd_orthogonalDiagonalReflection_compactCartanH,
    orthogonalAd_orthogonalDiagonalReflection_compactCartanX,
    orthogonalAd_orthogonalDiagonalReflection_compactCartanY, neg_lie, lie_neg, neg_neg]
  module

/-- **The central scalar**: the identity matrix acts by a scalar on an irreducible admissible
`(𝔤𝔩₂(ℂ), O(2))`-module. -/
theorem IsIrreducible.exists_one_lie_eq_smul (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) :
    ∃ μ : ℂ, ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v :=
  hM.exists_forall_apply_eq_smul hadm
    { LieModule.toEnd ℂ (Matrix (Fin 2) (Fin 2) ℂ) V 1 with
      map_lie' := fun {x v} ↦ by
        simpa using LinearMap.congr_fun (LieModule.commute_toEnd_of_mem_center_left V
          (one_mem_center_matrix ℂ (Fin 2)) x).eq v
      map_ρ := fun g v ↦ (M.ρ_one_lie g v).symm }

/-- **The Casimir scalar**: the Casimir operator acts by a scalar on an irreducible admissible
`(𝔤𝔩₂(ℂ), O(2))`-module. -/
theorem IsIrreducible.exists_gl2Casimir_eq_smul (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) : ∃ c : ℂ, ∀ v : V, gl2Casimir V v = c • v :=
  hM.exists_forall_apply_eq_smul hadm
    { gl2Casimir V with
      map_lie' := fun {x v} ↦ (lie_gl2Casimir x v).symm
      map_ρ := fun g v ↦ (M.ρ_gl2Casimir g v).symm }

/-! ### Modules spanned by compact weight vectors -/

variable (M) in
/-- A `(𝔤𝔩₂(ℂ), O(2))`-module **has compact weights** when it is spanned by its compact weight
spaces, and `H_c` acts on that of weight `ℓ` by `ℓ`. This is what the compatibility of the actions
of `O(2)` and of its Lie algebra says about the weights. -/
structure HasCompactWeights : Prop where
  /-- `H_c` acts on the compact weight space of weight `ℓ` by `ℓ`. -/
  lie_compactCartanH {ℓ : ℤ} {v : V} (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanH, v⁆ = (ℓ : ℂ) • v
  /-- The compact weight spaces span. -/
  iSup_compactWeightSpace_eq_top : ⨆ ℓ, M.compactWeightSpace ℓ = ⊤

namespace HasCompactWeights

variable (h : M.HasCompactWeights)
include h

/-- **Lowering then raising**: when the Casimir operator is `k (k - 2) / 4`, `X_c Y_c` acts on the
compact weight space of weight `ℓ` by `(k - ℓ) (k + ℓ - 2) / 4`. -/
theorem lie_compactCartanX_lie_compactCartanY {k : ℂ}
    (hc : gl2Casimir V v = (k * (k - 2) / 4) • v) (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanX, ⁅compactCartanY, v⁆⁆ = ((k - ℓ) * (k + ℓ - 2) / 4) • v := by
  have hH := h.lie_compactCartanH hv
  have hXY : ⁅compactCartanX, ⁅compactCartanY, v⁆⁆ =
      (ℓ : ℂ) • v + ⁅compactCartanY, ⁅compactCartanX, v⁆⁆ := by
    rw [leibniz_lie, lie_compactCartanX_compactCartanY, hH]
  rw [gl2Casimir_apply, hH, lie_smul, hH, ← sub_eq_iff_eq_add'.2 hXY] at hc
  linear_combination (norm := module) hc

/-- **Raising then lowering**: when the Casimir operator is `k (k - 2) / 4`, `Y_c X_c` acts on the
compact weight space of weight `ℓ` by `(k + ℓ) (k - ℓ - 2) / 4`. -/
theorem lie_compactCartanY_lie_compactCartanX {k : ℂ}
    (hc : gl2Casimir V v = (k * (k - 2) / 4) • v) (hv : v ∈ M.compactWeightSpace ℓ) :
    ⁅compactCartanY, ⁅compactCartanX, v⁆⁆ = ((k + ℓ) * (k - ℓ - 2) / 4) • v := by
  have hXY : ⁅compactCartanX, ⁅compactCartanY, v⁆⁆ =
      (ℓ : ℂ) • v + ⁅compactCartanY, ⁅compactCartanX, v⁆⁆ := by
    rw [leibniz_lie, lie_compactCartanX_compactCartanY, h.lie_compactCartanH hv]
  rw [← sub_eq_iff_eq_add'.2 hXY, h.lie_compactCartanX_lie_compactCartanY hc hv]
  module

/-- **A weight that is at most `1` or killed by `Y_c`.** A nonzero module with compact weights has a
weight `m ≥ 0` such that, if `m ≥ 2`, then `Y_c` kills the vectors of weight `m`. -/
theorem exists_compactWeightSpace_ne_bot_and_lie_compactCartanY_eq_zero [Nontrivial V] :
    ∃ m : ℕ, M.compactWeightSpace m ≠ ⊥ ∧
      (2 ≤ m → ∀ v ∈ M.compactWeightSpace m, ⁅compactCartanY, v⁆ = 0) := by
  classical
  have hex : ∃ m : ℕ, M.compactWeightSpace m ≠ ⊥ := by
    by_contra! hall
    have hall' (ℓ : ℤ) : M.compactWeightSpace ℓ = ⊥ := by
      obtain ⟨n, rfl | rfl⟩ := ℓ.eq_nat_or_neg
      · exact hall n
      · refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
        have := ρ_orthogonalDiagonalReflection_mem_compactWeightSpace hv
        rw [neg_neg, hall, Submodule.mem_bot] at this
        rw [← M.ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection v, this, map_zero]
    have := h.iSup_compactWeightSpace_eq_top
    simp [hall'] at this
  -- The least weight `m ≥ 0` has this property, because `Y_c` lowers weights by `2`.
  refine ⟨Nat.find hex, Nat.find_spec hex, fun hm v hv ↦ ?_⟩
  have := lie_compactCartanY_mem_compactWeightSpace hv
  rwa [show (Nat.find hex : ℤ) - 2 = (Nat.find hex - 2 : ℕ) by omega,
    not_not.1 (Nat.find_min hex (by omega : Nat.find hex - 2 < _)), Submodule.mem_bot] at this

end HasCompactWeights

end GKModule

end TauCeti
