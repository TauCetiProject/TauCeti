/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Module.Span

/-!
# Continuous linear maps into compact linearly topologized modules

A compact Hausdorff module `N` with a linear topology and continuous addition and negation is the
inverse limit of its discrete quotients `N ⧸ V` by open submodules. So a continuous linear map into
`N` can be constructed modulo each `V`. This file treats the case where the source has separately
continuous addition and the map is prescribed on a family of topological generators. The maps
modulo the various `V` are compatible because they agree on the generators.

## Main results

* `ContinuousLinearMap.existsUnique_forall_apply_eq_of_forall_isOpen`: prescribed values on
  topological generators extend to a unique continuous linear map into `N` if they extend modulo
  every open submodule of `N`.
-/

public section

/-- Let `N` be a compact Hausdorff module with a linear topology and continuous addition and
negation. Let the elements `s i` generate a dense submodule of `M`, where addition is separately
continuous. Suppose that for every open submodule `V` of `N` some linear map `M → N ⧸ V` with open
kernel sends each `s i` to the class of `c i`. Then there is a unique continuous linear map
`M → N` that sends each `s i` to `c i`. -/
theorem ContinuousLinearMap.existsUnique_forall_apply_eq_of_forall_isOpen {R M N I : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [SeparatelyContinuousAdd M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [IsLinearTopology R N] [CompactSpace N] [T2Space N]
    {s : I → M} (hs : Dense (Submodule.span R (Set.range s) : Set M)) (c : I → N)
    (h : ∀ V : Submodule R N, IsOpen (V : Set N) →
      ∃ φ : M →ₗ[R] N ⧸ V, IsOpen (φ.ker : Set M) ∧ ∀ i, φ (s i) = V.mkQ (c i)) :
    ∃! φ : M →L[R] N, ∀ i, φ (s i) = c i := by
  choose φ hφo hφ using h
  -- The maps modulo the open submodules are compatible, since they agree on the generators.
  have hcompat (V W : {V : Submodule R N // IsOpen (V : Set N)}) (hVW : V.val ≤ W.val) :
      Submodule.factor hVW ∘ₗ φ V.val V.property = φ W.val W.property := by
    -- Open kernels are a statement on the underlying additive homomorphisms.
    exact LinearMap.eq_of_isOpen_ker_of_dense hs
      ((φ V.val V.property).toAddMonoidHom.isOpen_ker_comp_left (hφo _ _)
        (Submodule.factor hVW).toAddMonoidHom) (hφo _ _) fun i ↦ by simp [hφ]
  choose f hf using fun x ↦ (TauCeti.existsUnique_forall_mkQ_eq (fun V ↦ φ V.val V.property x)
    fun V W hVW ↦ LinearMap.congr_fun (hcompat V W hVW) x).exists
  have heq {y z : N} (hyz : ∀ V : Submodule R N, IsOpen (V : Set N) → V.mkQ y = V.mkQ z) :
      y = z :=
    sub_eq_zero.1 <| TauCeti.IsLinearTopology.eq_zero_of_forall_mem_of_isOpen (R := R)
      fun V hV ↦ (Submodule.Quotient.eq V).1 (by simpa only [Submodule.mkQ_apply] using hyz V hV)
  have hfs (i : I) : f (s i) = c i := heq fun V hV ↦ by rw [hf _ ⟨V, hV⟩, hφ V hV i]
  refine ⟨⟨{ toFun := f
             map_add' := fun x y ↦ heq fun V hV ↦ by simp only [map_add, hf _ ⟨V, hV⟩]
             map_smul' := fun r x ↦ heq fun V hV ↦ by
              simp only [map_smul, hf _ ⟨V, hV⟩, RingHom.id_apply] }, ?_⟩,
    hfs, fun ψ hψ ↦ ?_⟩
  · refine (TauCeti.IsLinearTopology.continuous_iff_forall_continuous_mkQ R).2 fun V hV ↦ ?_
    have hcomp : V.mkQ ∘ f = φ V hV := funext fun x ↦ hf x ⟨V, hV⟩
    -- The kernels of `φ V` as a linear map and as an additive homomorphism are the same set.
    have hcont : Continuous (φ V hV) :=
      (φ V hV).toAddMonoidHom.continuous_of_isOpen_ker (hφo V hV)
    rwa [← hcomp] at hcont
  · exact ContinuousLinearMap.ext_on hs <| Set.forall_mem_range.2 fun i ↦ (hψ i).trans (hfs i).symm
