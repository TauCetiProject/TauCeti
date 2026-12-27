/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import Mathlib.Topology.WithTopology
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.Spectral.SpecializationChain

/-!
# Dimension of the simplicial space of specialization chains

On a `T₀` space a nondegenerate simplex of degree `n` exists exactly when the specialization
order has a strict chain of length `n`. We use the comparison with the nerve of the opposite
order. This bounds the degree by the topological Krull dimension, with equality of the
dimension bounds for quasi-sober spaces. On a finite space the distinct vertices also
bound the degree by the number of points minus one.

This gives the dimension checks in DiamondEtaleCohomology C8.42.
-/

public section

open CategoryTheory Opposite Simplicial Order

namespace TauCeti.specializationChainSpace

variable {X : Type*} [TopologicalSpace X] [T0Space X]

/-- A nondegenerate simplex of degree `n` exists precisely when the specialization order
has Krull dimension at least `n`. The opposite order records the orientation of the chain. -/
theorem nonempty_nonDegenerate_iff {n : ℕ} :
    Nonempty (SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n) ↔
      n ≤ krullDim (Specialization X) := by
  rw [← krullDim_orderDual, le_krullDim_iff]
  let e := forgetIsoNerve X
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    have h := (SSet.nonDegenerate_iff_of_mono e.hom x).mpr hx
    have hs := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp h
    exact ⟨LTSeries.mk n _ hs, LTSeries.mk_length _ _ _⟩
  · rintro ⟨l, rfl⟩
    let s : (nerve (Specialization X)ᵒᵈ) _⦋l.length⦌ := l.monotone.functor
    have hs : s ∈ (nerve (Specialization X)ᵒᵈ).nonDegenerate l.length :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono s).mpr l.strictMono
    refine ⟨⟨e.inv.app _ s, (SSet.nonDegenerate_iff_of_mono e.hom _).mp ?_⟩⟩
    rw [Iso.inv_hom_id_app_apply]
    exact hs

/-- The degree of any nondegenerate simplex is at most the topological Krull dimension. -/
theorem degree_le_topologicalKrullDim {n : ℕ}
    (x : SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n) :
    n ≤ topologicalKrullDim X :=
  (nonempty_nonDegenerate_iff.mp ⟨x⟩).trans (krullDim_le_topologicalKrullDim X)

attribute [local instance] specializationPreorder in
/-- On a quasi-sober `T₀` space the simplicial dimension bound is exactly the
topological Krull dimension bound. -/
theorem hasDimensionLT_iff [QuasiSober X] (d : ℕ) :
    SSet.HasDimensionLT (specializationChainSpace X ⋙ forget TopCat) d ↔
      topologicalKrullDim X < d := by
  rw [topologicalKrullDim_eq_iSup_height, ← krullDim_eq_iSup_height]
  constructor
  · intro h
    by_contra! hdim
    obtain ⟨x⟩ := nonempty_nonDegenerate_iff.mpr hdim
    exact (lt_irrefl d) (SSet.dim_lt_of_nonDegenerate _ x d)
  · intro h
    constructor
    intro n hn
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have hx' := (SSet.mem_nonDegenerate_iff_notMem_degenerate _ x).mpr hx
    exact h.not_ge ((Nat.cast_le.mpr hn).trans (nonempty_nonDegenerate_iff.mp ⟨⟨x, hx'⟩⟩))

/-- The distinct vertices of a nondegenerate simplex give an injection into the
underlying space. In particular a two-point space has no nondegenerate two-simplex. -/
theorem succ_le_card_of_nonDegenerate [Fintype X] {n : ℕ}
    (x : SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n) :
    n + 1 ≤ Fintype.card X := by
  have h := (mem_nonDegenerate_iff_injective x.val).mp x.property
  have hc := Fintype.card_le_of_injective _ ((WithTopology.ofTopology_injective _).comp h)
  simpa only [Fintype.card_fin] using hc

end TauCeti.specializationChainSpace
