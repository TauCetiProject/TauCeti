/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.Topology.Algebra.MulAction

/-!
# Actions descending along a surjective homomorphism

Let `r : G →* H` be a surjective group homomorphism and `M` a `G`-module on which the kernel of `r`
acts trivially. Then `H` acts on `M` by `r g • m = g • m`
(`TauCeti.distribMulActionOfSurjective`, assembled by Mathlib's
`Function.Surjective.distribMulActionLeft`). When `M` is discrete, `H` is a topological group and
`r` is an open map, the descended action is continuous as soon as the action of `G` is
(`TauCeti.continuousSMul_of_isOpenMap`): the stabilizers in `H` are the images of those in `G`.

## Main definitions

* `TauCeti.distribMulActionOfSurjective`: the action of `H` on `M` through a surjection
  `r : G →* H` whose kernel acts trivially.

## Main results

* `TauCeti.smul_distribMulActionOfSurjective`: `r g • m = g • m` for the descended action.
* `TauCeti.continuousSMul_of_isOpenMap`: an action of `H` on a discrete space compatible with a
  continuous action of `G` along a surjective open homomorphism `G →* H` is continuous.
-/

public section

namespace TauCeti

variable {G H M : Type*} [Group G] [Group H]

section Algebraic

variable [AddMonoid M] [DistribMulAction G M] (r : G →* H) (hr : Function.Surjective r)
  (hker : ∀ g : G, r g = 1 → ∀ m : M, g • m = m)

include hker in
/-- Elements of `G` with the same image under `r` act in the same way when the kernel of `r` acts
trivially. -/
theorem smul_eq_smul_of_map_eq {g g' : G} (h : r g = r g') (m : M) : g • m = g' • m := by
  have hk : r (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [← mul_inv_cancel_left g g', mul_smul, hker _ hk]

/-- The action of `H` on `M` through a surjective homomorphism `r : G →* H` whose kernel acts
trivially: `σ` acts as any preimage of `σ` under `r`. -/
noncomputable abbrev distribMulActionOfSurjective : DistribMulAction H M :=
  letI : SMul H M := ⟨fun σ m ↦ Function.surjInv hr σ • m⟩
  hr.distribMulActionLeft r fun g m ↦
    smul_eq_smul_of_map_eq r hker (Function.surjInv_eq hr (r g)) m

/-- The descended action is characterised by `r g • m = g • m`. -/
theorem smul_distribMulActionOfSurjective (g : G) (m : M) :
    letI := distribMulActionOfSurjective r hr hker
    r g • m = g • m :=
  smul_eq_smul_of_map_eq r hker (Function.surjInv_eq hr (r g)) m

end Algebraic

/-- Let `r : G →* H` be a surjective open homomorphism into a topological group, and let `G` and
`H` act on a discrete space `M` with `r g • m = g • m`. If the action of `G` is continuous, so is
the action of `H`. -/
theorem continuousSMul_of_isOpenMap [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] [TopologicalSpace M] [DiscreteTopology M] [MulAction G M]
    [MulAction H M] [ContinuousSMul G M] {r : G →* H} (hr : Function.Surjective r)
    (hro : IsOpenMap r) (hsmul : ∀ (g : G) (m : M), r g • m = g • m) : ContinuousSMul H M := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun m ↦ ?_
  have hpre : r ⁻¹' (MulAction.stabilizer H m : Set H) = MulAction.stabilizer G m := by
    ext g
    simp [MulAction.mem_stabilizer_iff, hsmul]
  rw [← Set.image_preimage_eq (MulAction.stabilizer H m : Set H) hr, hpre]
  exact hro _ (stabilizer_isOpen G m)

end TauCeti
