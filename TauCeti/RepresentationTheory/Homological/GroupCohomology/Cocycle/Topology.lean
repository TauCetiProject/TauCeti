/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.GroupTheory.GroupAction.Norm
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Separation.Basic

/-!
# Continuity of `1`-cocycles and their zero loci

For a `1`-cocycle `f : G → M` in the sense of Mathlib's unbundled `groupCohomology.IsCocycle₁`,
`groupCohomology.zeroLocus` is the subgroup `{g | f g = 0}` of `G`. This file records its
topological properties, and that continuity of a `1`-cocycle is decided at the identity:

* `groupCohomology.isClosed_zeroLocus`: the zero locus of a continuous `1`-cocycle with values
  in a `T1` space is closed.
* `groupCohomology.IsCocycle₁.topologicalClosure_le_zeroLocus`: a continuous `1`-cocycle with
  values in a `T1` space that vanishes on a subgroup vanishes on its closure.
* `groupCohomology.eq_zero_of_eqOn_zero_of_topologicalClosure_closure_eq_top`: a continuous
  `1`-cocycle with values in a `T1` space that vanishes on a set whose generated subgroup is
  dense vanishes everywhere.
* `groupCohomology.IsCocycle₁.finite_range_of_continuous`: a continuous `1`-cocycle with values in
  a discrete space takes finitely many values if every open subgroup of `G` has finite index.
* `groupCohomology.IsCocycle₁.continuous_of_continuousAt_one`: a `1`-cocycle that is continuous at
  `1` is continuous.
* `TauCeti.continuous_groupNormHom`: the norm of a finite normal subgroup is continuous when the
  ambient group acts by continuous maps.
-/

public section

namespace groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [MulAction G M] [TopologicalSpace G]
  [TopologicalSpace M] [T1Space M]

/-- The zero locus of a continuous `1`-cocycle with values in a `T1` space is closed. -/
theorem isClosed_zeroLocus {f : G → M} (hf : IsCocycle₁ f) (hc : Continuous f) :
    IsClosed (zeroLocus hf : Set G) := by
  rw [coe_zeroLocus]
  exact isClosed_singleton.preimage hc

/-- The zero locus of a continuous `1`-cocycle with values in a `T1` space contains the closure
of every subgroup that it contains. -/
theorem IsCocycle₁.topologicalClosure_le_zeroLocus [IsTopologicalGroup G] {f : G → M}
    (hf : IsCocycle₁ f) (hc : Continuous f) {H : Subgroup G} (hH : H ≤ zeroLocus hf) :
    H.topologicalClosure ≤ zeroLocus hf :=
  Subgroup.topologicalClosure_minimal _ hH (isClosed_zeroLocus hf hc)

/-- **A continuous `1`-cocycle vanishing on a topological generating set vanishes.** A continuous
`1`-cocycle with values in a `T1` space that vanishes on a set `s` whose generated subgroup is
dense vanishes everywhere. -/
theorem eq_zero_of_eqOn_zero_of_topologicalClosure_closure_eq_top [IsTopologicalGroup G]
    {f : G → M} (hf : IsCocycle₁ f) (hc : Continuous f) {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) (h : Set.EqOn f 0 s) : f = 0 := by
  have hle : (Subgroup.closure s).topologicalClosure ≤ zeroLocus hf :=
    hf.topologicalClosure_le_zeroLocus hc
      ((Subgroup.closure_le _).2 fun g hg ↦ (mem_zeroLocus hf).2 (h hg))
  funext g
  exact (mem_zeroLocus hf).1 (hle (hs ▸ Subgroup.mem_top g))

omit [T1Space M] in
/-- If every open subgroup of `G` has finite index, then a continuous `1`-cocycle of `G` with values
in a discrete space takes finitely many values: it is constant on the left cosets of its zero locus,
which is an open subgroup. -/
theorem IsCocycle₁.finite_range_of_continuous [DiscreteTopology M] {f : G → M} (hf : IsCocycle₁ f)
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → U.FiniteIndex) (hc : Continuous f) :
    (Set.range f).Finite := by
  have := hG (zeroLocus hf) (coe_zeroLocus hf ▸ (isOpen_discrete {0}).preimage hc)
  refine (Set.finite_range fun q : G ⧸ zeroLocus hf ↦ f q.out).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (zeroLocus hf) g
  have h₀ : f h = 0 := (mem_zeroLocus hf).1 h.property
  exact ⟨g, by simp only [hh, hf g h, h₀, smul_zero_of_isCocycle₁ hf, zero_add]⟩

section Continuity

variable {G M : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup M] [SMul G M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul G M]

/-- **A `1`-cocycle continuous at `1` is continuous.** This is the cocycle analogue of
`continuous_of_continuousAt_one` for monoid homomorphisms; the action of `G` need only be by
continuous maps, with no joint continuity. -/
theorem IsCocycle₁.continuous_of_continuousAt_one {f : G → M} (hf : IsCocycle₁ f)
    (h₁ : ContinuousAt f 1) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  -- near `g` the cocycle identity reads `f (g * x) = g • f x + f g`
  have hg : ContinuousAt (fun x ↦ f (g * x)) 1 :=
    ((h₁.const_smul g).add continuousAt_const).congr
      (Filter.Eventually.of_forall fun x ↦ (hf g x).symm)
  simpa [Function.comp_def] using
    hg.comp_of_eq (continuous_const_mul g⁻¹).continuousAt (inv_mul_cancel g)

end Continuity

end groupCohomology

namespace TauCeti

/-- The norm of a finite normal subgroup `N` of `G` is continuous on a module on which every
element of `G` acts continuously. -/
theorem continuous_groupNormHom {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Fintype N]
    (M : Type*) [AddCommMonoid M] [DistribMulAction G M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul G M] : Continuous (groupNormHom N M) :=
  (continuous_finsetSum Finset.univ fun n _ ↦ continuous_const_smul ((n : N) : G)).congr
    fun m ↦ by simp only [groupNormHom_apply, groupNorm_apply, Subgroup.smul_def]

end TauCeti
