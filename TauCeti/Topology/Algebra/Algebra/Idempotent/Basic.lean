/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Compactness of idempotents

In a finite-dimensional real algebra where only zero has square zero, the nonzero
idempotents form a compact set in any vector space topology, and so do all idempotents.
This applies in particular to formally real algebras. In the Hausdorff vector space
topology the set of nonzero idempotents is closed, so a convergent sequence of elements
drawn from Jordan frames in a Euclidean Jordan algebra has a nonzero idempotent as its
limit.
-/

public section

open Metric

namespace TauCeti

variable {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℝ A] [SMulCommClass ℝ A A]
  [IsScalarTower ℝ A A] [Module.Finite ℝ A]

/-- If only zero has square zero in a finite-dimensional real algebra, the nonzero
idempotents form a compact set in any vector space topology. Multiplication need not
be associative or commutative, and no unit is required. -/
theorem isCompact_setOf_isIdempotentElem_and_ne_zero_of_mul_self_eq_zero_imp_eq_zero
    [t : TopologicalSpace A] [ha : ContinuousAdd A] [hs : ContinuousSMul ℝ A]
    (hsq : ∀ x : A, x * x = 0 → x = 0) :
    IsCompact {p : A | IsIdempotentElem p ∧ p ≠ 0} := by
  let : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℝ
  -- Work in the finer topology induced by a coordinate norm.
  apply IsCompact.of_moduleTopology (R := ℝ)
  clear ha hs t
  let e := (Module.finBasis ℝ A).equivFun
  let := NormedAddCommGroup.induced A _ e e.injective
  let := NormedSpace.induced ℝ A _ e
  have : IsModuleTopology ℝ A := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology ℝ A]
  have hcont := (IsModuleTopology.continuous_bilinear_of_finite_left (LinearMap.mul ℝ A)).comp'
    (continuous_id'.prodMk continuous_id')
  simp only [LinearMap.mul_apply'] at hcont
  -- Rescale each unit vector by the reciprocal norm of its square.
  have hne (x : A) (hx : x ∈ sphere (0 : A) 1) : ‖x * x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ ne_of_mem_sphere hx one_ne_zero (hsq x h)
  have him := (isCompact_sphere 0 1).image_of_continuousOn
    ((hcont.norm.continuousOn.inv₀ hne).smul continuousOn_id)
  -- Intersect the image with the closed set of fixed points of squaring.
  refine (congrArg IsCompact ?_).mp (him.inter_left (isClosed_eq hcont continuous_id))
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Pi.smul_apply', Pi.inv_apply,
    id_eq, isIdempotentElem_iff]
  refine and_congr_right fun hp ↦ ⟨?_, fun hp₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact smul_ne_zero (inv_ne_zero (hne x hx)) (ne_of_mem_sphere hx one_ne_zero)
  · -- For x = p / ‖p‖, idempotence gives ‖x * x‖ = ‖p‖⁻¹.
    refine ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
    · simpa only [RCLike.ofReal_real_eq_id, id_eq] using norm_smul_inv_norm (𝕜 := ℝ) hp₀
    · simp [smul_mul_smul_comm, hp, norm_smul, smul_smul, hp₀]

/-- If only zero has square zero in a finite-dimensional real algebra, the idempotents
form a compact set in any vector space topology. -/
theorem isCompact_setOf_isIdempotentElem_of_mul_self_eq_zero_imp_eq_zero
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul ℝ A]
    (hsq : ∀ x : A, x * x = 0 → x = 0) : IsCompact {p : A | IsIdempotentElem p} :=
  -- The set of all idempotents is the set of nonzero idempotents with zero inserted.
  (congrArg IsCompact (Set.insert_sdiff_self_of_mem IsIdempotentElem.zero)).mp
    ((isCompact_setOf_isIdempotentElem_and_ne_zero_of_mul_self_eq_zero_imp_eq_zero hsq).insert 0)

/-- The nonzero idempotents of a finite-dimensional formally real algebra over `ℝ`
form a compact set in any vector space topology. -/
theorem isCompact_setOf_isIdempotentElem_and_ne_zero [IsFormallyReal A]
    [t : TopologicalSpace A] [ha : ContinuousAdd A] [hs : ContinuousSMul ℝ A] :
    IsCompact {p : A | IsIdempotentElem p ∧ p ≠ 0} :=
  isCompact_setOf_isIdempotentElem_and_ne_zero_of_mul_self_eq_zero_imp_eq_zero
    (t := t) (ha := ha) (hs := hs) fun _ ↦ IsFormallyReal.eq_zero_of_mul_self_eq_zero

/-- The idempotents of a finite-dimensional formally real algebra over `ℝ` form a compact
set in any vector space topology. -/
theorem isCompact_setOf_isIdempotentElem [IsFormallyReal A] [TopologicalSpace A]
    [ContinuousAdd A] [ContinuousSMul ℝ A] : IsCompact {p : A | IsIdempotentElem p} :=
  isCompact_setOf_isIdempotentElem_of_mul_self_eq_zero_imp_eq_zero fun _ ↦
    IsFormallyReal.eq_zero_of_mul_self_eq_zero

end TauCeti
