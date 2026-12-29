/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.FiberBundle.Principal.OrbitExtension
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage

/-!
# Local equivariant maps for characters of compact groups

Let a compact group `G` act continuously on a normal Hausdorff space `M`, and let `χ : G → U(1)` be
a continuous character. Averaging functions on `M` against `χ` gives equivariant maps to `U(1)` near
every orbit on whose stabilizers `χ` is trivial. So `χ` has local equivariant maps
(`TauCeti.HasLocalEquivariantMaps`), and `M ×_χ U(1) → M / G` is a principal `U(1)`-bundle, exactly
when `χ` is trivial on all stabilizers.

## Main results

* `TauCeti.hasLocalEquivariantMaps_iff_stabilizer_le_ker`: a continuous character of a compact group
  has local equivariant maps if and only if it is trivial on every stabilizer.
* `TauCeti.HasLocalEquivariantMaps.pow_of_forall_stabilizer_pow_eq_one`: if `sᵏ = 1` for every
  element `s` of every stabilizer, then the `k`-th power of every continuous character has local
  equivariant maps.

## References

* A. M. Gleason, *Spaces with a compact Lie group of transformations*, Proc. Amer. Math. Soc. 1
  (1950), 35–43 (equivariant functions obtained by averaging).
-/

public section

open MulAction

namespace TauCeti

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [NormalSpace M] [T2Space M] [MulAction G M] [ContinuousSMul G M]
  {χ : G →* Circle}

/-- **A character of a compact group is locally trivialized exactly when it kills the
stabilizers.** For a compact group acting on a normal Hausdorff space, a continuous character `χ`
has local equivariant maps to `U(1)` if and only if it is trivial on every stabilizer. -/
theorem hasLocalEquivariantMaps_iff_stabilizer_le_ker (hχ : Continuous χ) :
    HasLocalEquivariantMaps M χ ↔ ∀ x : M, stabilizer G x ≤ χ.ker := by
  refine ⟨fun h ↦ h.stabilizer_le_ker, fun h ↦ .of_forall_exists fun x ↦ ?_⟩
  -- A function of weight `χ` which does not vanish at `x`, and its phase.
  obtain ⟨F, hF, hFχ, hFx⟩ := (exists_continuous_smul_eq_mul_ne_zero_iff hχ).2 (h x)
  obtain ⟨u, hu, -, huχ⟩ := exists_continuousOn_phase_smul_eq_mul hF hFχ
  exact ⟨{y | F y ≠ 0}, isOpen_ne_fun hF continuous_const, hFx,
    fun g y hy ↦ by simpa [hFχ] using hy, u, hu, huχ⟩

/-- **Powers of characters descend past stabilizers of bounded exponent.** If a compact group acts
on a normal Hausdorff space and `sᵏ = 1` for every element `s` of every stabilizer, then the `k`-th
power of every continuous character has local equivariant maps to `U(1)`. -/
theorem HasLocalEquivariantMaps.pow_of_forall_stabilizer_pow_eq_one (hχ : Continuous χ) {k : ℕ}
    (hk : ∀ x : M, ∀ s ∈ stabilizer G x, s ^ k = 1) : HasLocalEquivariantMaps M (χ ^ k) :=
  (hasLocalEquivariantMaps_iff_stabilizer_le_ker (hχ.pow k)).2 fun x s hs ↦ by
    rw [MonoidHom.mem_ker, pow_apply, ← map_pow, hk x s hs, map_one]

end TauCeti
