/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Domain-aware intertwining of partial linear maps

A continuous linear map `X` intertwines partial operators `A` and `B` when it sends
the domain of `A` into that of `B` and satisfies `X (A x) = B (X x)` there.
Equivalently, applying `X` to both coordinates sends the graph of `A` into the graph
of `B`. The relation composes and is preserved by zero maps, addition, scalar
multiplication and finite sums. It specializes to the usual bounded-operator equation.

Keeping domain transport in the relation is essential for passing intertwining identities
through inverses of unbounded operators. If the two maps are both injective or both
noninjective, the intertwiner also intertwines their graph inverses
(`LinearPMap.Intertwines.inverse`, and for bounded operators
`ContinuousLinearMap.intertwines_inverse_toPMap_top`). The resolvent characterization is
developed in `TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Intertwining`.

## References

K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Sections 1.1 and 2.2.
-/

public section

namespace LinearPMap

variable {𝕜 E F G : Type*} [Ring 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [Module 𝕜 G]

/-- A continuous linear map intertwines two partial operators if it transports their
domains and their actions: `X A ⊆ B X`. -/
structure Intertwines (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F) (X : E →L[𝕜] F) : Prop where
  /-- The intertwiner sends the source operator's domain into the target domain. -/
  mem_domain (x : A.domain) : X x ∈ B.domain
  /-- The actions agree on the source operator's domain. -/
  apply_eq (x : A.domain) : X (A x) = B ⟨X x, mem_domain x⟩

variable {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F} {C : G →ₗ.[𝕜] G}
  {X : E →L[𝕜] F} {Y : F →L[𝕜] G}

/-- Intertwining is equivalent to transporting every point of the source graph to
the target graph by applying the continuous linear map to both coordinates. -/
theorem intertwines_iff_forall_mem_graph :
    A.Intertwines B X ↔ ∀ p ∈ A.graph, (X p.1, X p.2) ∈ B.graph := by
  refine ⟨fun h p hp => ?_, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := A.mem_graph_iff'.mp hp
    exact (B.image_iff (h.mem_domain x)).mp (h.apply_eq x)
  · have hmem (x : A.domain) : X x ∈ B.domain :=
      B.mem_domain_iff.mpr ⟨_, h _ (A.mem_graph x)⟩
    exact ⟨hmem, fun x => (B.image_iff (hmem x)).mpr (h _ (A.mem_graph x))⟩

/-- Intertwining passes to graph inverses when the maps are both injective or both
noninjective. In the latter case the inverses are zero on their respective ranges,
and the intertwiner still sends the first range into the second. -/
theorem Intertwines.inverse (hX : A.Intertwines B X) (hker : A.ker = ⊥ ↔ B.ker = ⊥) :
    A.inverse.Intertwines B.inverse X := by
  rw [intertwines_iff_forall_mem_graph]
  intro p hp
  obtain ⟨y, rfl⟩ := A.inverse.mem_graph_iff'.mp hp
  have hy : (y : E) ∈ A.toFun.range := by rw [← inverse_domain]; exact y.property
  obtain ⟨x, hx⟩ := hy
  have heq : B ⟨_, hX.mem_domain x⟩ = X y :=
    (hX.apply_eq x).symm.trans (congrArg X hx)
  have hmem : X y ∈ B.inverse.domain := by
    rw [inverse_domain, LinearMap.mem_range]
    exact ⟨_, heq⟩
  apply (B.inverse.image_iff hmem).mp
  by_cases hA : A.ker = ⊥
  · rw [inverse_apply_eq hA y.property x.property hx,
      inverse_apply_eq (hker.mp hA) hmem (hX.mem_domain x) heq]
  · rw [inverse_apply_eq_zero_of_ker_ne_bot hA,
      inverse_apply_eq_zero_of_ker_ne_bot (mt hker.mpr hA), _root_.map_zero]

/-- The identity intertwines a partial operator with itself. -/
@[simp] theorem intertwines_id (A : E →ₗ.[𝕜] E) :
    A.Intertwines A (ContinuousLinearMap.id 𝕜 E) where
  mem_domain x := x.property
  apply_eq _ := rfl

/-- Domain-aware intertwiners compose. -/
theorem Intertwines.comp (hAB : A.Intertwines B X)
    (hBC : B.Intertwines C Y) : A.Intertwines C (Y ∘L X) where
  mem_domain x := hBC.mem_domain ⟨X x, hAB.mem_domain x⟩
  apply_eq x := (congrArg Y (hAB.apply_eq x)).trans (hBC.apply_eq ⟨X x, hAB.mem_domain x⟩)

/-- The zero continuous linear map intertwines any two partial operators. -/
@[simp] theorem intertwines_zero (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F) :
    A.Intertwines B (0 : E →L[𝕜] F) := by
  rw [intertwines_iff_forall_mem_graph]
  exact fun _ _ => B.graph.zero_mem

/-- The sum of two intertwiners preserves the original domain and action. -/
theorem Intertwines.add [ContinuousAdd F] {Y : E →L[𝕜] F} (hX : A.Intertwines B X)
    (hY : A.Intertwines B Y) : A.Intertwines B (X + Y) := by
  rw [intertwines_iff_forall_mem_graph] at hX hY ⊢
  exact fun p hp => B.graph.add_mem (hX p hp) (hY p hp)

/-- A scalar multiple of an intertwiner preserves the original domain and action. -/
theorem Intertwines.smul [SMulCommClass 𝕜 𝕜 F] [ContinuousConstSMul 𝕜 F]
    (hX : A.Intertwines B X) (c : 𝕜) : A.Intertwines B (c • X) := by
  rw [intertwines_iff_forall_mem_graph] at hX ⊢
  exact fun p hp => B.graph.smul_mem c (hX p hp)

/-- A finite sum of intertwiners preserves the original domain and action. -/
theorem intertwines_sum [ContinuousAdd F] {ι : Type*} (s : Finset ι)
    (X : ι → E →L[𝕜] F) (hX : ∀ i ∈ s, A.Intertwines B (X i)) :
    A.Intertwines B (∑ i ∈ s, X i) := by
  exact Finset.sum_induction X (A.Intertwines B)
    (fun _ _ hY hZ => hY.add hZ) (intertwines_zero A B) hX

end LinearPMap

variable {𝕜 E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- For bounded everywhere-defined operators, domain-aware intertwining is exactly
the equality of the two continuous linear compositions. -/
@[simp] theorem ContinuousLinearMap.intertwines_toPMap_top_iff
    (S : E →L[𝕜] E) (T : F →L[𝕜] F) (X : E →L[𝕜] F) :
    ((S : E →ₗ[𝕜] E).toPMap ⊤).Intertwines
      ((T : F →ₗ[𝕜] F).toPMap ⊤) X ↔ X ∘L S = T ∘L X := by
  constructor
  · intro h
    ext x
    simpa [LinearMap.toPMap_apply] using h.apply_eq ⟨x, Submodule.mem_top⟩
  · intro h
    refine ⟨fun _ => Submodule.mem_top, fun x => ?_⟩
    rcases x with ⟨x, hx⟩
    simpa [LinearMap.toPMap_apply] using DFunLike.congr_fun h x

/-- **Intertwining inverses of bounded operators.** If `X S = T X` for everywhere-defined bounded
operators that are both injective or both noninjective, then `X` intertwines their graph
inverses. -/
theorem ContinuousLinearMap.intertwines_inverse_toPMap_top {S : E →L[𝕜] E} {T : F →L[𝕜] F}
    {X : E →L[𝕜] F} (h : X ∘L S = T ∘L X)
    (hinj : Function.Injective S ↔ Function.Injective T) :
    ((S : E →ₗ[𝕜] E).toPMap ⊤).inverse.Intertwines ((T : F →ₗ[𝕜] F).toPMap ⊤).inverse X := by
  refine ((intertwines_toPMap_top_iff S T X).2 h).inverse ?_
  rw [LinearMap.toPMap_ker, LinearMap.toPMap_ker, top_inf_eq, top_inf_eq, LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot]
  exact hinj
