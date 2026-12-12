/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Ascoli
public import Mathlib.Topology.LocallyClosed

/-!
# Arzelà–Ascoli on a locally closed set

`EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn` extracts a locally uniformly
convergent subsequence from an equicontinuous sequence on an open subset of a second-countable
locally compact space. Openness only serves to make the subset locally compact, so the same holds
on every locally closed subset, such as the intersection of a closed half-space with an open set,
where estimates up to the boundary of a half-space provide equicontinuity. A locally closed subset
of a locally compact space is locally compact, and the statement follows from the open case for
the subset itself.
-/

public section

open Filter Set Uniformity

variable {X Y : Type*} [TopologicalSpace X]

/-- **Arzelà–Ascoli on a locally closed set.** On a locally closed subset `U` of a second-countable
locally compact space, for instance the intersection of a closed set with an open set, a sequence
of maps into a uniform space with countably generated uniformity, for instance a pseudometric
space, that is equicontinuous on `U`, with values at each point of `U` in a common compact set,
has a subsequence converging locally uniformly on `U`. -/
theorem EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn_of_isLocallyClosed
    [LocallyCompactSpace X] [SecondCountableTopology X] [UniformSpace Y]
    [(𝓤 Y).IsCountablyGenerated] {u : ℕ → X → Y} {U : Set X}
    (hequi : EquicontinuousOn u U) (hU : IsLocallyClosed U)
    (hQ : ∀ x ∈ U, ∃ Q, IsCompact Q ∧ ∀ n, u n x ∈ Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y,
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  -- The open case on the whole of the subspace `U`, for the restrictions of the `u n`.
  obtain ⟨φ, hφ, g, hconv⟩ :=
    EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn (U := univ)
      (u := fun n (x : U) ↦ u n x) ((equicontinuousOn_univ _).2
        ((equicontinuous_restrict_iff _).2 hequi)) isOpen_univ fun x _ ↦ hQ x x.property
  refine ⟨φ, hφ, Function.extend Subtype.val g (u 0), ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe,
    Function.extend_comp Subtype.val_injective]
  exact tendstoLocallyUniformlyOn_univ.1 hconv
