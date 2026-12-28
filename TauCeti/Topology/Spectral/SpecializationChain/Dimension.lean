/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.Spectral.SpecializationChain.Basic

/-!
# Dimension of the simplicial space of specialization chains

On a `T₀` space a nondegenerate simplex of dimension `n` exists exactly when the specialization
order has Krull dimension at least `n`. Its dimension is bounded by the topological Krull
dimension. For quasi-sober spaces the two dimension bounds agree.

Above the topological Krull dimension there are no nondegenerate chains to support
normalized cochains. This is the dimension estimate in the vanishing argument for
spectral spaces. For a finite space, the cardinality bound generalizes the absence of
nondegenerate two-simplices in the Sierpiński space.

## References

* C. Scheiderer, *Quasi-augmented simplicial spaces, with an application to cohomological
  dimension*, J. Pure Appl. Algebra 81 (1992), §2 and §4.
* S. Kelly, S. Saito, G. Tamme, *On pro-cdh descent on derived schemes*, arXiv:2407.04378,
  proof of Lemma 6.6.
-/

public section

open CategoryTheory Order

namespace TauCeti.specializationChainSpace

variable {X : Type*} [TopologicalSpace X] [T0Space X]

/-- A nondegenerate simplex of dimension `n` exists precisely when the specialization
order has Krull dimension at least `n`. -/
theorem nonempty_nonDegenerate_iff {n : ℕ} :
    Nonempty (SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n) ↔
      n ≤ krullDim (Specialization X) := by
  rw [(SSet.nonDegenerateEquivOfIso (forgetIsoNerve X)).nonempty_congr,
    PartialOrder.nonempty_nonDegenerate_nerve_iff, krullDim_orderDual]

/-- The specialization order of a `T₀` space and its chain space have the same strict
dimension bounds. -/
theorem hasDimensionLT_iff_krullDim_lt (d : ℕ) :
    SSet.HasDimensionLT (specializationChainSpace X ⋙ forget TopCat) d ↔
      krullDim (Specialization X) < d := by
  rw [SSet.hasDimensionLT_iff_of_iso (forgetIsoNerve X), PartialOrder.hasDimensionLT_nerve_iff,
    krullDim_orderDual]

attribute [local instance] specializationPreorder

-- The type synonym `Specialization X` carries exactly the specialization preorder on `X`.
private lemma krullDim_specialization_eq (Y : Type*) [TopologicalSpace Y] :
    krullDim (Specialization Y) = krullDim Y := rfl

/-- The dimension of a nondegenerate simplex is at most the topological Krull dimension. -/
theorem dim_le_topologicalKrullDim_of_nonDegenerate {n : ℕ}
    (x : SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n) :
    n ≤ topologicalKrullDim X := by
  have h := nonempty_nonDegenerate_iff.mp ⟨x⟩
  rw [krullDim_specialization_eq] at h
  exact h.trans (krullDim_le_topologicalKrullDim X)

/-- On a quasi-sober `T₀` space the simplicial dimension bound is exactly the
topological Krull dimension bound. -/
theorem hasDimensionLT_iff [QuasiSober X] (d : ℕ) :
    SSet.HasDimensionLT (specializationChainSpace X ⋙ forget TopCat) d ↔
      topologicalKrullDim X < d := by
  rw [hasDimensionLT_iff_krullDim_lt, krullDim_specialization_eq,
    topologicalKrullDim_eq_krullDim_specialization]

/-- On a finite `T₀` space, a nondegenerate simplex of dimension `n` requires at least
`n + 1` points. In particular a two-point space has no nondegenerate two-simplex. -/
theorem succ_le_card_of_nonDegenerate [Fintype X] {n : ℕ}
    (x : SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n) :
    n + 1 ≤ Fintype.card X := by
  let _ : Finite (Specialization X)ᵒᵈ := inferInstanceAs (Finite X)
  have h := (SSet.hasDimensionLT_iff_of_iso (forgetIsoNerve X)
    (Nat.card (Specialization X)ᵒᵈ)).mpr inferInstance
  rw [← Nat.card_eq_fintype_card]
  exact SSet.dim_lt_of_nonDegenerate _ x (Nat.card (Specialization X)ᵒᵈ)

end TauCeti.specializationChainSpace
