/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic

import TauCeti.LinearAlgebra.Finsupp.Supported
import TauCeti.RingTheory.SimpleModule.CentralAction
import TauCeti.RingTheory.SimpleModule.Isotypic

/-!
# Linearly independent maps out of a simple module

Let `S` be a simple module over an algebra `A` over a field `k`, such that every `A`-linear
endomorphism of `S` is a scalar. If the maps `b i : S →ₗ[A] M` are linearly independent over `k`,
then their ranges are independent copies of `S` in `M`: the map `⨁ᵢ S → M`, `v ↦ ∑ i, b i (v i)`, is
injective. Nothing is asked of the dimensions of `S` and `M`, or of the number of maps.

## Main results

* `Function.Surjective.finsuppLsum_injective_of_linearIndependent`: the injectivity.
-/

public section

namespace TauCeti

/-- If every `A`-endomorphism of the simple module `S` is a scalar, linearly independent maps
`b i : S →ₗ[A] M` have independent ranges: `∑ i, b i (v i) = 0` only for `v = 0`. -/
theorem _root_.Function.Surjective.finsuppLsum_injective_of_linearIndependent
    {ι k A S M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
    [IsSimpleModule A S] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) {b : ι → S →ₗ[A] M}
    (hb : LinearIndependent k b) : Function.Injective (Finsupp.lsum ℕ b) := by
  refine (LinearMap.injective_iff_forall_simple_submodule _).mpr fun m _ ↦ ?_
  by_contra! hm
  -- A simple submodule of the kernel is a copy of `S`, embedded by scalars `c i`.
  obtain ⟨e⟩ := (IsIsotypicOfType.of_isSimpleModule A S).finsupp ι m
  let g : S →ₗ[A] ι →₀ S := m.subtype ∘ₗ e.symm.toLinearMap
  have hg (s : S) : g s = (e.symm s : ι →₀ S) := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
  choose c hc using fun i ↦ hEnd (FunLike.evalLinearMap A (ι →₀ S) i ∘ₗ g)
  have hc' (i : ι) (s : S) : g s i = c i • s := by
    simpa using (LinearMap.congr_fun (hc i) s).symm
  obtain ⟨T, hT⟩ := g.exists_finset_support_subset
  have hzero : ∑ i ∈ T, c i • b i = 0 := by
    ext s
    have h : Finsupp.lsum ℕ b (g s) = 0 := by
      rw [hg]
      exact hm (e.symm s)
    rw [Finsupp.lsum_apply, Finsupp.sum_of_support_subset _ (hT s) _ (by simp)] at h
    simpa [hc', LinearMap.map_smul_of_tower] using h
  have := IsSimpleModule.nontrivial A S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hgs : g s = 0 := Finsupp.ext fun i ↦ by
    by_cases hi : i ∈ T
    · rw [hc', linearIndependent_iff'.mp hb T c hzero i hi, zero_smul, zero_apply]
    · exact Finsupp.notMem_support_iff.mp fun h ↦ hi (hT s h)
  exact hs (e.symm.map_eq_zero_iff.mp (Subtype.ext (by rw [← hg, hgs, Submodule.coe_zero])))

end TauCeti
