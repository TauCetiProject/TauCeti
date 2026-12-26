/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Topology.VectorBundle.Contractible

/-!
# Nowhere zero scalar cocycles over a contractible space are coboundaries

Let `U i` be an open cover of a contractible paracompact R₁ space `B`, and let `g i j` be
continuous nowhere zero functions on `U i ∩ U j` with values in a normed field `𝕜` over `ℝ`, with
`g i j * g j k = g i k` on triple overlaps. Then there are continuous nowhere zero functions `f i`
on `U i` with `f i = g i j * f j` on `U i ∩ U j`
(`TauCeti.exists_continuousOn_eq_mul_of_cocycle`).

The cocycle is that of a line bundle over `B`, built with `VectorBundleCore`, and the `f i` are the
coordinates of a nowhere zero section of it, which exists because the base is contractible
(`TauCeti.exists_continuous_ne_zero_along`).

## Main results

* `TauCeti.exists_continuousOn_eq_mul_of_cocycle`: a continuous nowhere zero scalar cocycle on an
  open cover of a contractible paracompact R₁ space splits.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, Corollary 1.8 (bundles over contractible paracompact
  bases are trivial).
-/

public section

open Bundle Set

namespace TauCeti

/-- **Nowhere zero scalar cocycles over a contractible space split.** Let `U i` be an open cover of
a contractible paracompact R₁ space, and let `g i j` be continuous and nowhere zero on
`U i ∩ U j`, with `g i j * g j k = g i k` on `U i ∩ U j ∩ U k`. Then there are functions `f i`,
continuous and nowhere zero on `U i`, with `f i = g i j * f j` on `U i ∩ U j`. -/
theorem exists_continuousOn_eq_mul_of_cocycle {𝕜 ι B : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [TopologicalSpace B] [R1Space B] [ParacompactSpace B]
    [ContractibleSpace B] {U : ι → Set B} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    {g : ι → ι → B → 𝕜} (hg : ∀ i j, ContinuousOn (g i j) (U i ∩ U j))
    (hg₀ : ∀ i j, ∀ x ∈ U i ∩ U j, g i j x ≠ 0)
    (hcocycle : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x) :
    ∃ f : ι → B → 𝕜, (∀ i, ContinuousOn (f i) (U i)) ∧ (∀ i, ∀ x ∈ U i, f i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, f i x = g i j x * f j x := by
  -- By the Gelfand-Mazur theorem `𝕜` is `ℝ` or `ℂ`, so it is complete.
  have : FiniteDimensional ℝ 𝕜 := (NormedAlgebra.Real.nonempty_algEquiv_or 𝕜).elim
    (fun ⟨e⟩ ↦ .of_injective e.toLinearMap e.injective)
    (fun ⟨e⟩ ↦ .of_injective e.toLinearMap e.injective)
  have : CompleteSpace 𝕜 := FiniteDimensional.completeSpace ℝ 𝕜
  choose a ha using fun x ↦ mem_iUnion.1 (hcov.symm ▸ mem_univ x)
  -- The line bundle with transition functions `g`.
  let Z : VectorBundleCore 𝕜 B 𝕜 ι :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := a
      mem_baseSet_at := ha
      coordChange := fun i j x ↦ g j i x • ContinuousLinearMap.id 𝕜 𝕜
      coordChange_self := fun i x hx v ↦ by
        have h : g i i x = 1 := mul_left_cancel₀ (hg₀ i i x ⟨hx, hx⟩)
          ((hcocycle i i i x ⟨⟨hx, hx⟩, hx⟩).trans (mul_one _).symm)
        simp [h]
      continuousOn_coordChange := fun i j ↦
        ((hg j i).mono (inter_comm _ _).subset).smul continuousOn_const
      coordChange_comp := fun i j k x hx v ↦ by
        simp [← hcocycle k j i x ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩, mul_assoc] }
  have hZ (i j : ι) (x : B) (c : 𝕜) : Z.coordChange i j x c = g j i x * c := by simp [Z]
  have (x : B) : IsTopologicalAddGroup (Z.Fiber x) := inferInstanceAs (IsTopologicalAddGroup 𝕜)
  have (x : B) : ContinuousSMul 𝕜 (Z.Fiber x) := inferInstanceAs (ContinuousSMul 𝕜 𝕜)
  -- The coordinates of a nowhere zero section of it.
  obtain ⟨w, hw, hw₀⟩ := exists_continuous_ne_zero_along (𝕜 := 𝕜) (F := 𝕜) (E := Z.Fiber)
    (continuous_id (X := B))
  let v : B → 𝕜 := fun x ↦ (w x : 𝕜)
  refine ⟨fun i x ↦ g i (a x) x * v x, fun i ↦ ?_,
    fun i x hx ↦ mul_ne_zero (hg₀ i (a x) x ⟨hx, ha x⟩) (hw₀ x), fun i j x hx ↦ ?_⟩
  · refine (continuous_snd.comp_continuousOn ((Z.localTriv i).continuousOn.comp hw.continuousOn
      fun x hx ↦ (Z.mem_localTriv_source i _).2 hx)).congr fun x _ ↦ ?_
    exact ((congrArg Prod.snd (Z.localTriv_apply (i := i) (.mk' 𝕜 x (w x)))).trans
      (hZ (a x) i x (v x))).symm
  · rw [← mul_assoc, hcocycle i j (a x) x ⟨hx, ha x⟩]

end TauCeti
