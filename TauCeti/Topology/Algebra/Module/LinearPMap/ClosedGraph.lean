/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

/-!
# Closed partial linear maps with full domain

A closed partial linear map between Banach spaces whose domain is the whole source
is the entire partial map of a continuous linear map. Equality retains both the
original domain and action, so the result applies to spectral integrals and generators.

## References

* The closed graph theorem in `Mathlib.Analysis.Normed.Operator.Banach`.
-/

public noncomputable section

namespace LinearPMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A closed full-domain partial linear map between Banach spaces equals the entire partial
map of a continuous linear map, with its original domain and action. -/
theorem exists_continuousLinearMap_eq_toPMap_of_domain_eq_top {T : E →ₗ.[𝕜] F}
    (hT : _root_.IsClosed (T.graph : Set (E × F))) (h : T.domain = ⊤) :
    ∃ C : E →L[𝕜] F, T = (C : E →ₗ[𝕜] F).toPMap ⊤ := by
  let L : E →ₗ[𝕜] F := T.toFun.comp (LinearEquiv.ofTop T.domain h).symm.toLinearMap
  have heq : T = L.toPMap ⊤ := by
    apply LinearPMap.ext h
    intro x hx hL
    calc
      T ⟨x, hx⟩ = T.toFun ⟨x, hx⟩ := (LinearPMap.toFun_eq_coe T _).symm
      _ = T.toFun ((LinearEquiv.ofTop T.domain h).symm x) :=
        congrArg T.toFun
          (Subtype.ext (LinearEquiv.coe_ofTop_symm_apply T.domain (h := h) x).symm)
      _ = L x := (LinearMap.comp_apply _ _ _).symm
      _ = (L.toPMap ⊤) ⟨x, hL⟩ := (LinearMap.toPMap_apply L ⊤ ⟨x, hL⟩).symm
  have hgraph : L.graph = T.graph := by
    ext z
    rw [LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    constructor
    · intro hz
      refine ⟨(LinearEquiv.ofTop T.domain h).symm z.1,
        LinearEquiv.coe_ofTop_symm_apply T.domain (h := h) z.1, ?_⟩
      simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearPMap.toFun_eq_coe] using hz.symm
    · rintro ⟨x, hx, hTx⟩
      have hrep : (LinearEquiv.ofTop T.domain h).symm z.1 = x :=
        Subtype.ext ((LinearEquiv.coe_ofTop_symm_apply T.domain (h := h) z.1).trans hx.symm)
      calc
        z.2 = T x := hTx.symm
        _ = L z.1 := by
          simp only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hrep,
            LinearPMap.toFun_eq_coe]
  have hclosed : _root_.IsClosed (L.graph : Set (E × F)) := by
    rw [hgraph]
    exact hT
  refine ⟨ContinuousLinearMap.ofIsClosedGraph hclosed, ?_⟩
  rw [ContinuousLinearMap.coe_ofIsClosedGraph]
  exact heq

end LinearPMap
