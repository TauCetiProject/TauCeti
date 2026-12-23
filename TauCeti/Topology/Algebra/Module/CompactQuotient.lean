/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Compact quotients of finite-dimensional vector spaces

Let `𝕜` be a complete nontrivially normed field (such as `ℝ`, `ℂ` or `ℚ_[p]`). An additive
subgroup `L` of a finite-dimensional Hausdorff topological vector space `V` over `𝕜` whose quotient
`V ⧸ L` is compact spans `V` over `𝕜`. Otherwise a nonzero linear functional vanishes on the span
of `L`; it is continuous because `V` is finite-dimensional, so it descends to a continuous
surjection `V ⧸ L → 𝕜`, whose range would be compact, and `𝕜` is not.

Over `ℝ` the converse holds too: a subgroup spanning `V` contains the integer lattice of a basis of
`V`, and the quotient by that lattice is already compact. So the quotient by an additive subgroup is
compact if and only if the subgroup spans the space.

## Main results

* `AddSubgroup.span_eq_top_of_compactSpace_quotient`: an additive subgroup with compact quotient
  spans the space.
* `AddSubgroup.compactSpace_quotient_iff_span_eq_top`: in a real space, the quotient by an additive
  subgroup is compact if and only if the subgroup spans the space.

## References

* N. Bourbaki, *General Topology*, Chapters 5–10, Springer (1989), Chapter VII (The additive
  groups `ℝⁿ`), § 1 (Subgroups and quotient groups of `ℝⁿ`).
-/

public section

namespace AddSubgroup

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V]

/-- **An additive subgroup of a finite-dimensional Hausdorff vector space over a complete
nontrivially normed field with compact quotient spans the space.** -/
theorem span_eq_top_of_compactSpace_quotient (L : AddSubgroup V) [CompactSpace (V ⧸ L)] :
    Submodule.span 𝕜 (L : Set V) = ⊤ := by
  -- A functional vanishing on the span descends to the compact quotient, so its range in `𝕜`
  -- is compact; a nonzero functional is surjective, and `𝕜` is not compact.
  by_contra hne
  obtain ⟨f, hf0, hfker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (Ne.lt_top hne) inferInstance
  have hker : L ≤ f.toAddMonoidHom.ker := fun x hx =>
    AddMonoidHom.mem_ker.mpr <| LinearMap.mem_ker.mp <|
      LinearMap.le_ker_iff_map.mpr hfker (Submodule.subset_span hx)
  let φ := QuotientAddGroup.lift L f.toAddMonoidHom hker
  have hφ : Continuous φ :=
    (QuotientAddGroup.isQuotientMap_mk L).continuous_iff.mpr
      (LinearMap.continuous_of_finiteDimensional f)
  have hsurj : Function.Surjective φ := fun r => by
    obtain ⟨X, hX⟩ := LinearMap.surjective hf0 r
    exact ⟨QuotientAddGroup.mk X, by rw [QuotientAddGroup.lift_mk]; exact hX⟩
  exact noncompact_univ 𝕜 (Set.range_eq_univ.mpr hsurj ▸ isCompact_range hφ)

end AddSubgroup

namespace AddSubgroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- The quotient of a finite-dimensional Hausdorff real topological vector space by an additive
subgroup is compact if and only if the subgroup spans the space. -/
theorem compactSpace_quotient_iff_span_eq_top (H : AddSubgroup V) :
    CompactSpace (V ⧸ H) ↔ Submodule.span ℝ (H : Set V) = ⊤ := by
  refine ⟨fun _ ↦ H.span_eq_top_of_compactSpace_quotient, fun h ↦ ?_⟩
  -- In the coordinates of a basis of `V` taken inside `H`, the integer lattice lies in `H`.
  let b := Module.Basis.ofSpan h.ge
  have := FiniteDimensional.fintypeBasisIndex b
  let e := b.equivFunL
  let H' := H.comap e.symm.toLinearEquiv.toLinearMap.toAddMonoidHom
  have hb : (Submodule.span ℤ (Set.range (Pi.basisFun ℝ _))).toAddSubgroup ≤ H' :=
    (Submodule.span_le (p := H'.toIntSubmodule)).2 <| Set.range_subset_iff.2 fun i ↦ by
      have hi : e.symm (Pi.basisFun ℝ _ i) = b i := by
        classical
        rw [Pi.basisFun_apply]
        exact _root_.Basis.equivFun_symm_single b i
      change e.symm (Pi.basisFun ℝ _ i) ∈ H
      rw [hi]
      exact Module.Basis.ofSpan_subset h.ge (Set.mem_range_self i)
  have := compactSpace_quotient_of_le hb
  -- The coordinates induce a continuous surjection from the compact quotient by `H'`.
  let g := QuotientAddGroup.map H' H e.symm.toLinearEquiv.toLinearMap.toAddMonoidHom le_rfl
  have hg : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk H').continuous_iff.2
      (continuous_quotient_mk'.comp e.symm.continuous)
  refine (show Function.Surjective g from fun x ↦ ?_).compactSpace hg
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨(e v : (_ → ℝ) ⧸ H'), by simp [g]⟩

end AddSubgroup
