/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.BalancedProduct.RightTranslation
public import TauCeti.Topology.Algebra.ProperAction.Orbit
import TauCeti.Topology.Algebra.ProperAction.Injectivity

/-!
# Injectivity of the slice map after shrinking, by properness

Let a topological group `G` act properly on a space `M` and let `ι : Z → M` be a `K`-equivariant
map continuous at `z₀`, where the stabilizer of `ι z₀` is contained in `K` and fixes `z₀`.
If the action map `[g, z] ↦ g • ι z` is injective on a neighbourhood of `[1, z₀]`, then it is
injective on the classes represented by `G × V` for some neighbourhood `V` of `z₀`.
This follows from `ProperSMul.exists_isOpen_injOn_smul_of_le_stabilizer` by pulling back the open
neighbourhood it supplies along the map `z ↦ [1, z]`.
## Main results

* `TauCeti.BalancedProduct.exists_mem_nhds_injOn_liftRightTranslation`: injectivity on
  `G ×_K V` for a neighbourhood `V` of `z₀`.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25 and its proof (injectivity after shrinking, by properness).
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti.BalancedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
  {Z : Type*} [MulAction K Z] [TopologicalSpace Z] [ContinuousConstSMul K Z]
  {M : Type*} [MulAction G M] [TopologicalSpace M] [ProperSMul G M]
  {ι : Z →ₑ[((↑) : K → G)] M}

/-- **The slice map is injective after shrinking the slice.** Let `G` act properly on `M` and let
`ι : Z → M` be `K`-equivariant and continuous at `z₀`. Suppose the stabilizer of `ι z₀` is contained
in `K` and fixes `z₀`, and the slice map is injective near `[1, z₀]`. Then it is injective on the
classes `[g, z]` with `z` in some neighbourhood of `z₀`. -/
theorem exists_mem_nhds_injOn_liftRightTranslation {z₀ : Z}
    (hz₀ : ∀ k : K, (k : G) ∈ MulAction.stabilizer G (ι z₀) → k • z₀ = z₀)
    (hK : MulAction.stabilizer G (ι z₀) ≤ K) (hι : ContinuousAt ι z₀)
    {U : Set (BalancedProduct K K.RightTranslation Z)}
    (hU : U ∈ 𝓝 (mk K (K.toRightTranslation 1) z₀)) (hinj : InjOn (liftRightTranslation ι) U) :
    ∃ V ∈ 𝓝 z₀, InjOn (liftRightTranslation ι)
      {y | ∃ g, ∃ z ∈ V, y = mk K (K.toRightTranslation g) z} := by
  have hρ := isOpenQuotientMap_mk_toRightTranslation (K := K) (Z := Z)
  have hcont : ContinuousAt (liftRightTranslation ι) (mk K (K.toRightTranslation 1) z₀) := by
    apply (hρ.continuousAt_comp_iff (x := (1, z₀))).mp
    have hrep : ContinuousAt (fun p : G × Z ↦ p.1 • ι p.2) (1, z₀) :=
      continuousAt_fst.fun_smul (hι.comp continuousAt_snd)
    have hcomp : liftRightTranslation ι ∘ (fun p : G × Z ↦ mk K (K.toRightTranslation p.1) p.2) =
        (fun p : G × Z ↦ p.1 • ι p.2) :=
      funext fun p ↦ liftRightTranslation_mk ι p.1 p.2
    rw [hcomp]
    exact hrep
  have hstab : MulAction.stabilizer G (liftRightTranslation ι (mk K (K.toRightTranslation 1) z₀)) ≤
      MulAction.stabilizer G (mk K (K.toRightTranslation 1) z₀) := by
    rw [liftRightTranslation_mk_one, stabilizer_mk_toRightTranslation_one]
    intro g hg
    let k : K := ⟨g, hK hg⟩
    exact Subgroup.mem_map.mpr ⟨k, MulAction.mem_stabilizer_iff.mpr (hz₀ k hg), rfl⟩
  obtain ⟨W, hW, hzW, -, hinjW⟩ := ProperSMul.exists_isOpen_injOn_smul_of_le_stabilizer
    hcont (liftRightTranslation_smul ι) hstab hU hinj
  have hsection : Continuous (mk K (K.toRightTranslation 1) : Z → _) :=
    hρ.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨_, hsection.continuousAt.preimage_mem_nhds (hW.mem_nhds hzW), hinjW.mono ?_⟩
  rintro _ ⟨g, z, hz, rfl⟩
  refine mem_smul.mpr ⟨g, mem_univ _, mk K (K.toRightTranslation 1) z, hz, ?_⟩
  rw [smul_mk_toRightTranslation, mul_one]

end TauCeti.BalancedProduct
