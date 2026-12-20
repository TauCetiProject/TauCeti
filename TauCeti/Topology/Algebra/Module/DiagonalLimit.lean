/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.LinearAlgebra.Dual.Interpolation

/-!
# Diagonal limits for rows in a finite dimensional space

Suppose each row and each column of a family of scalar values has a limit.
If the rows lie in a fixed finite dimensional space, the diagonal differs
from the row limits by a function that tends to zero. The proof interpolates
the rows in the subspace of functions that have a limit.
-/

public section

open Filter Topology

/-- In a finite dimensional space of functions, row and column limits control
the diagonal. Both limits use the same filter. -/
theorem Submodule.tendsto_diagonal_sub_of_finiteDimensional
    {ι 𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T2Space 𝕜]
    (V : Submodule 𝕜 (ι → 𝕜)) [FiniteDimensional 𝕜 V]
    {l : Filter ι} {f : ι → ι → 𝕜} {a : ι → 𝕜} (hf : ∀ i, f i ∈ V)
    (hr : ∀ i, Tendsto (f i) l (𝓝 (a i)))
    (hc : ∀ j, ∃ b, Tendsto (fun i ↦ f i j) l (𝓝 b)) :
    Tendsto (fun i ↦ f i i - a i) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  let U : Submodule 𝕜 (ι → 𝕜) :=
    { carrier := {g | ∃ z, Tendsto g l (𝓝 z)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := by
        rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c _ ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  let W := V ⊓ U
  have : FiniteDimensional 𝕜 W := Submodule.finiteDimensional_of_le inf_le_left
  have hw (i) : f i ∈ W := ⟨hf i, a i, hr i⟩
  by_cases he : ∃ y, ∃ g : W, g.val y ≠ 0
  · obtain ⟨y, hy⟩ := he
    obtain ⟨k, x, b, _, _, h⟩ := W.exists_interpolation_at hy
    have hrep (m n : ι) : f m n = ∑ i, (b i).val n * f m (x i) :=
      h ⟨_, hw m⟩ n
    have hlim (i) : ∃ z, Tendsto (b i).val l (𝓝 z) := (b i).property.2
    choose L hL using hlim
    have ha (m : ι) : a m = ∑ i, L i * f m (x i) := by
      refine tendsto_nhds_unique (hr m) ?_
      refine (tendsto_finsetSum Finset.univ fun i _ ↦ (hL i).mul_const (f m (x i))).congr' ?_
      exact Eventually.of_forall fun n ↦ (hrep m n).symm
    choose t ht using fun i ↦ hc (x i)
    have hz := tendsto_finsetSum Finset.univ fun i _ ↦
      ((hL i).sub_const (L i)).mul (ht i)
    simp only [sub_self, zero_mul, Finset.sum_const_zero] at hz
    refine hz.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [sub_mul, Finset.sum_sub_distrib, ← hrep, ← ha]
  push Not at he
  have hz (i j) : f i j = 0 := he j ⟨_, hw i⟩
  have ha (i) : a i = 0 := tendsto_nhds_unique (hr i)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ (hz i j).symm))
  simp only [hz, ha, sub_self]
  exact tendsto_const_nhds
