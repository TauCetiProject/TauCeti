/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Algebra.Star.Unitary.Similitude
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Compactness of the isometries of a real algebra with a positive involution

Let `E` be a finite-dimensional real algebra with an `ℝ`-linear involution `star` and a linear
functional `t : E →ₗ[ℝ] ℝ` which is positive, `t (x * star x) > 0` for `x ≠ 0`. This is the shape
of `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian variety `A`, with the Rosati involution and the trace,
and of every real matrix algebra with its transpose and trace.

For every Hausdorff topological vector space topology on `E`, the unitary group of `E` is compact: unitary elements satisfy `t (u * star u) = t 1`, and the positive
definite quadratic form `x ↦ t (x * star x)` has compact sublevel sets. Since a positive similitude
(`TauCeti.positiveSimilitudes`) is a positive real multiple of a unitary element, the group of
positive similitudes of `E` is compact modulo the nonzero real scalars.

## Main results

* `TauCeti.isCompact_setOf_apply_mul_star_le`: the sublevel sets of `x ↦ t (x * star x)` are
  compact.
* `TauCeti.isCompact_unitary_of_forall_pos_mul_star`: the unitary group is compact.
* `TauCeti.compactSpace_positiveSimilitudes_quotient`: the positive similitudes are compact modulo
  the nonzero real scalars.

## References

* M. Kisin, K. Madapusi Pera and S. W. Shin, *Honda–Tate theory for Shimura varieties*,
  Duke Math. J. 171 (2022), §2.1.3 and the proof of Lemma 2.3.13.
-/

public section

variable {E : Type*} [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

namespace TauCeti

section Compact

variable [StarModule ℝ E] [TopologicalSpace E]

/-- The quadratic form `x ↦ t (x * star x)` of a positive functional on a finite-dimensional real
algebra with involution has compact sublevel sets, for every Hausdorff topological vector space
topology on the algebra. -/
theorem isCompact_setOf_apply_mul_star_le [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) (C : ℝ) :
    IsCompact {x : E | t (x * star x) ≤ C} := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  let Q : QuadraticForm ℝ E := t.compQuadraticMap (QuadraticMap.linMulLin LinearMap.id
    { starLinearEquiv ℝ (A := E) with map_smul' := fun r x ↦ by simp })
  have hQ (x : E) : Q x = t (x * star x) := rfl
  have hQ0 (x : E) : 0 ≤ Q x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hQ]
    · exact (hpos x hx).le
  have hQa : Q.Anisotropic := fun x hx ↦ by_contra fun h ↦ (hpos x h).ne' hx
  have hset : {x : E | t (x * star x) ≤ C} = {x | ‖Q x‖ ≤ C} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.norm_of_nonneg (hQ0 x), hQ]
  exact hset ▸ hQa.isCompact_setOf_norm_apply_le C

variable [IsTopologicalAddGroup E] [T2Space E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- **Compactness of the isometry group.** For a positive functional `t` on a finite-dimensional
real algebra with involution, the unitary elements form a compact set, for every Hausdorff
topological vector space topology on the algebra. -/
theorem isCompact_unitary_of_forall_pos_mul_star (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    IsCompact (unitary E : Set E) := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  have := IsModuleTopology.isTopologicalRing ℝ E
  have := FiniteDimensional.continuousStar ℝ E
  refine (isCompact_setOf_apply_mul_star_le hpos (t 1)).of_isClosed_subset isClosed_unitary
    fun u hu ↦ ?_
  simp [Unitary.mul_star_self_of_mem hu]

/-- **The positive similitudes are compact modulo scalars.** For a positive functional `t` on a
finite-dimensional real algebra with involution, the quotient of the group of positive similitudes
by the nonzero real scalars is compact, for every Hausdorff topological vector space topology on the
algebra. -/
theorem compactSpace_positiveSimilitudes_quotient (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    CompactSpace (positiveSimilitudes E ⧸
      (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf (positiveSimilitudes E)) := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  have := IsModuleTopology.isTopologicalRing ℝ E
  have := FiniteDimensional.continuousStar ℝ E
  have : CompactSpace (unitary E) :=
    isCompact_iff_compactSpace.mp (isCompact_unitary_of_forall_pos_mul_star hpos)
  let φ : unitary E → positiveSimilitudes E := fun u ↦ ⟨_, toUnits_mem_positiveSimilitudes u⟩
  have hφ : Continuous φ := Unitary.continuous_toUnits.subtype_mk _
  -- A similitude `f` with multiplier `c` is the unitary element `(√c)⁻¹ • f` times the scalar `√c`.
  have hsurj : Function.Surjective fun u ↦ (QuotientGroup.mk (φ u) : _ ⧸
      (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf (positiveSimilitudes E)) := by
    intro x
    obtain ⟨⟨f, hfmem⟩, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨c, hc, hf⟩ := mem_positiveSimilitudes_iff.mp hfmem
    have hc' : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    let d : ℝˣ := Units.mk0 √c hc'
    let s : positiveSimilitudes E := ⟨_, unitsMap_algebraMap_mem_positiveSimilitudes d⟩
    have hs : s ∈ (Units.map (algebraMap ℝ E).toMonoidHom).range.subgroupOf
        (positiveSimilitudes E) := ⟨d, rfl⟩
    have hfs : (f : E) = (√c)⁻¹ • (f : E) * algebraMap ℝ E √c := by
      rw [smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc',
        one_smul]
    refine ⟨⟨_, f.isUnit.inv_sqrt_smul_mem_unitary hc hf⟩, ?_⟩
    exact (QuotientGroup.mk_mul_of_mem _ hs).symm.trans
      (congrArg _ (Subtype.ext (Units.ext hfs.symm)))
  exact ⟨hsurj.range_eq ▸ isCompact_range (QuotientGroup.continuous_mk.comp hφ)⟩

end Compact

end TauCeti
