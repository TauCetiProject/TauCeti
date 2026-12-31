/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Bases

/-!
# Fast convergent subsequences of null sequences

Let `zₙ → 0` in a first-countable topological vector space, and let `a k j` be scalars, `k, j ∈ ℕ`,
growing in `j` as fast as one likes. Then there is one subsequence with `a k j • z (φ j) → 0` for
all `k` (`TauCeti.exists_strictMono_forall_tendsto_smul`). For `a k j = c ^ (k * j)` this is a
subsequence converging to `0` faster than all powers of `c ^ (-j)`.

The space need not be locally convex, Hausdorff or complete.

## Main results

* `TauCeti.exists_strictMono_forall_tendsto_smul`: the fast convergent subsequence.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Fast convergent subsequences.** A null sequence `z` in a first-countable space has a
subsequence that stays a null sequence after multiplication by any of countably many sequences
`a k` of scalars. The scalars act by continuous maps that fix `0`, as in a topological vector
space. -/
theorem exists_strictMono_forall_tendsto_smul {R X : Type*} [Zero X] [SMulZeroClass R X]
    [TopologicalSpace X] [FirstCountableTopology X] [ContinuousConstSMul R X] (a : ℕ → ℕ → R)
    {z : ℕ → X} (hz : Tendsto z atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, Tendsto (fun j ↦ a k j • z (φ j)) atTop (𝓝 0) := by
  obtain ⟨U, hU⟩ := (𝓝 (0 : X)).exists_antitone_basis
  obtain ⟨φ, hφ, hφU⟩ := extraction_forall_of_eventually (P := fun j m ↦
      ∀ k ∈ Set.Iic j, a k j • z m ∈ U j) fun j ↦
    (eventually_all_finite (Set.finite_Iic j)).2 fun k _ ↦
      (hz.const_smul (a k j)).eventually_mem (by simpa using hU.mem j)
  refine ⟨φ, hφ, fun k ↦ hU.tendsto_right_iff.2 fun m _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop m] with j hk hm
  exact hU.antitone hm (hφU j k hk)

end TauCeti
