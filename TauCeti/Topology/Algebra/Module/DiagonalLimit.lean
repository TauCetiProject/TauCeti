/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Topology.Algebra.Module.ConvergenceLocus
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Separation.Basic
import TauCeti.LinearAlgebra.Dual.Interpolation

/-!
# Diagonal limits for rows in a finite dimensional space

Suppose each row and each column of a family of scalar values has a limit.
If the rows lie in a fixed finite dimensional space, the diagonal differs
from the row limits by a function that tends to zero. The proof interpolates
the rows in the subspace of functions that have a limit.

Margulis and Tomanov (1994), §10.5, Step 2, motivate the case of polynomial
tests on a contracting orbit. The result here applies to any such space of rows.
-/

public section

open Filter Topology

/-- In a finite dimensional space of functions, row and column limits control
the diagonal. Both limits use the same filter. -/
theorem Submodule.tendsto_diagonal_sub_of_finiteDimensional
    {ι 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    (V : Submodule 𝕜 (ι → 𝕜)) [FiniteDimensional 𝕜 V]
    {l : Filter ι} {f : ι → ι → 𝕜} {a : ι → 𝕜} (hf : ∀ i, f i ∈ V)
    (hr : ∀ i, Tendsto (f i) l (𝓝 (a i)))
    (hc : ∀ j, ∃ b, Tendsto (fun i ↦ f i j) l (𝓝 b)) :
    Tendsto (fun i ↦ f i i - a i) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  let W := V ⊓ l.convergentSubmodule 𝕜 𝕜
  have : FiniteDimensional 𝕜 W := Submodule.finiteDimensional_of_le inf_le_left
  have hw (i) : f i ∈ W := ⟨hf i, mem_convergentSubmodule.mpr ⟨a i, hr i⟩⟩
  by_cases he : ∃ y, ∃ g : W, g.val y ≠ 0
  · obtain ⟨y, hy⟩ := he
    obtain ⟨k, x, b, _, _, h⟩ := W.exists_interpolation_at hy
    have hrep (m n : ι) : f m n = ∑ i, (b i).val n * f m (x i) :=
      h ⟨_, hw m⟩ n
    have hlim (i) : ∃ z, Tendsto (b i).val l (𝓝 z) :=
      mem_convergentSubmodule.mp (b i).property.2
    choose L hL using hlim
    have ha (m : ι) : Inseparable (a m) (∑ i, L i * f m (x i)) := by
      refine tendsto_nhds_unique_inseparable (hr m) ?_
      exact (tendsto_finsetSum Finset.univ fun i _ ↦ (hL i).mul_const (f m (x i))).congr
        fun n ↦ (hrep m n).symm
    choose t ht using fun i ↦ hc (x i)
    have hz := tendsto_finsetSum Finset.univ fun i _ ↦
      ((hL i).sub_const (L i)).mul (ht i)
    simp only [sub_self, zero_mul, Finset.sum_const_zero] at hz
    refine Tendsto.specializes (g := fun n ↦ f n n - ∑ i, L i * f n (x i)) ?_
      (fun n ↦ (ha n).specializes.map (continuous_const.sub continuous_id))
    refine hz.congr fun n ↦ ?_
    simp only [sub_mul, Finset.sum_sub_distrib, ← hrep]
  push Not at he
  have hz (i j) : f i j = 0 := he j ⟨_, hw i⟩
  have ha (i) : Inseparable (a i) 0 :=
    tendsto_nhds_unique_inseparable (hr i) (tendsto_const_nhds.congr fun j ↦ (hz i j).symm)
  refine Tendsto.specializes (g := fun i ↦ f i i - 0) ?_
    (fun i ↦ (ha i).specializes.map (continuous_const.sub continuous_id))
  simpa only [hz, sub_zero] using (tendsto_const_nhds (x := (0 : 𝕜)) (f := l))
