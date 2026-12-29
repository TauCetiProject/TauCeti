/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicalShortExact
public import TauCeti.Topology.Algebra.Group.Generation.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Analysis.Normed.Module.UnitBallLattice
import TauCeti.GroupTheory.Divisible.FiniteCotype
import TauCeti.NumberTheory.Padics.DiscreteQuotient
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
import TauCeti.RepresentationTheory.Homological.ContCohomology.PadicDivisible
import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicallyFinitelyGenerated
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# `H¹` of the quotient of a `p`-adic representation by a lattice

Let a topological group `G` act continuously on a finite-dimensional vector space `V` over a finite
extension of `ℚ_p`, let `T ⊆ V` be a `G`-stable lattice, and let `W = V / T`, a discrete
`G`-module isomorphic to `(ℚ_p/ℤ_p)ʳ` as a group. This file compares the rational cohomology
`H¹(G, V)` with `H¹(G, W)`: the image of `H¹(G, V) → H¹(G, W)` is the maximal divisible subgroup of
`H¹(G, W)`, and it has finite index if `G` is topologically finitely generated.

The image is divisible, because `H¹(G, V)` is a `ℚ_p`-vector space. It is the kernel of the
connecting map to `H²(G, T)`, which has no nonzero divisible subgroup because `T` is compact, so it
contains every divisible subgroup. If `G` is topologically finitely generated, `H¹(G, W)` is a
`p`-group with finite `p`-torsion, so its quotient by the maximal divisible subgroup is finite.

The map `H¹(G, V) → H¹(G, W)` need not be surjective: for `G = ℤ/p` acting trivially on
`T = ℤ_p`, its source is `0` and its target has order `p`. Topological finite generation cannot be
dropped from the finiteness statement: for the product `G` of infinitely many copies of `ℤ/p` and
the same coefficients, the source is `0` and the target is infinite.

Neither the dimension of `V` nor the ring of scalars enters the argument, only that `W` is a
discrete quotient of a Hausdorff topological `ℚ_p`-module by a compact subgroup, so the results are
first proved in that form.

## Main results

* `TauCeti.ContCohomology.range_explicitCoeff1_eq_maxDivisible_of_isCompact_ker`,
  `TauCeti.ContCohomology.finite_quotient_range_explicitCoeff1_of_isCompact_ker`: the comparison for
  a discrete quotient of a topological `ℚ_p`-module by a compact subgroup.
* `TauCeti.ContCohomology.range_explicitCoeff1_mkQ_eq_maxDivisible`,
  `TauCeti.ContCohomology.finite_quotient_range_explicitCoeff1_mkQ`: the comparison for the quotient
  by a full lattice over the ring of integers of a finite extension of `ℚ_p`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147 (2000), Appendix B, Proposition 2.4,
  and Appendix C, proof of Corollary 2.2.
-/

public section

open TauCeti.AddCommGroup

namespace TauCeti.ContCohomology

section CompactKernel

variable (p : ℕ) [Fact p.Prime] {G : Type*} [TopologicalSpace G]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
  [Module ℚ_[p] V] [ContinuousSMul ℚ_[p] V]
  {W : Type*} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]

include p in
/-- **Rational and discrete `H¹`.** Let `q : V → W` be a continuous equivariant surjection of a
Hausdorff topological `ℚ_p`-module `V` onto a discrete `G`-module `W`, with compact kernel. Then the
image of `H¹(G, V) → H¹(G, W)` is the maximal divisible subgroup of `H¹(G, W)`. -/
theorem range_explicitCoeff1_eq_maxDivisible_of_isCompact_ker [Monoid G] [ContinuousMul G]
    [DistribMulAction G V] [ContinuousSMul G V] [DistribMulAction G W] [ContinuousSMul G W]
    (q : V →+[G] W) (hq : Continuous q) (hqs : Function.Surjective q)
    (hker : IsCompact ((q : V →+ W).ker : Set V)) :
    (explicitCoeff1 G V q hq).range = maxDivisible (H1 G W) := by
  let : Module ℤ_[p] V := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] V := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] V
  have : CompactSpace (q : V →+ W).ker := isCompact_iff_compactSpace.1 hker
  -- The kernel is closed, so it is a `ℤ_p`-submodule of `V`.
  let T : Submodule ℤ_[p] V := { (q : V →+ W).ker with
    smul_mem' := fun c _ hx ↦
      (ClosedAddSubgroup.mk (q : V →+ W).ker hker.isClosed).padicInt_smul_mem p hx c }
  let : Module ℤ_[p] (q : V →+ W).ker := inferInstanceAs (Module ℤ_[p] T)
  have : ContinuousSMul ℤ_[p] (q : V →+ W).ker := inferInstanceAs (ContinuousSMul ℤ_[p] T)
  -- `H¹(G, V)` is a `ℚ_p`-vector space, so it is divisible.
  have : SMulCommClass G ℚ_[p] V := ⟨smul_comm_padic⟩
  have : IsDivisibleBy (H1 G V) ℕ := ⟨fun x n hn ↦ ⟨(n : ℚ_[p])⁻¹ • x, by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]⟩⟩
  simpa using (TopologicalShortExact.ofDiscreteQuotient q hq
    hqs).range_explicitCoeff1_proj_eq_maxDivisible p

include p in
/-- **Rational `H¹` has finite index in discrete `H¹`.** Let `G` be a topologically finitely
generated group and let `q : V → W` be a continuous equivariant surjection of a Hausdorff
topological `ℚ_p`-module `V` onto a discrete `G`-module `W`, with compact kernel. Then the cokernel
of `H¹(G, V) → H¹(G, W)` is finite. -/
theorem finite_quotient_range_explicitCoeff1_of_isCompact_ker [Group G] [IsTopologicalGroup G]
    (hG : IsTopologicallyFinitelyGenerated G)
    [DistribMulAction G V] [ContinuousSMul G V] [DistribMulAction G W] [ContinuousSMul G W]
    (q : V →+[G] W) (hq : Continuous q) (hqs : Function.Surjective q)
    (hker : IsCompact ((q : V →+ W).ker : Set V)) :
    Finite (H1 G W ⧸ (explicitCoeff1 G V q hq).range) := by
  rw [range_explicitCoeff1_eq_maxDivisible_of_isCompact_ker p q hq hqs hker]
  let : Module ℤ_[p] V := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] V := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] V
  have hW : IsAddPGroup p W := (q : V →+ W).isAddPGroup_of_continuous_of_surjective p hq hqs
  have := (q : V →+ W).finite_torsionBy_of_isCompact_ker p hq hqs hker
  have := hG.finite_torsionBy_H1 hW
  exact (hG.isAddPGroup_H1 hW).finite_quotient_maxDivisible

end CompactKernel

section Lattice

variable (p : ℕ) [Fact p.Prime] {Φ : Type*} [NormedField Φ] [NormedAlgebra ℚ_[p] Φ]
  [FiniteDimensional ℚ_[p] Φ] {O : Subring Φ} (hO : ∀ x : Φ, x ∈ O ↔ ‖x‖ ≤ 1)
  {G : Type*} [TopologicalSpace G]
  {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
  [Module Φ V] [ContinuousSMul Φ V] {L : Submodule O V} (hfg : L.FG)
  (hspan : Submodule.span Φ (L : Set V) = ⊤)

include p hO hfg

omit [T2Space V] in
/-- The kernel of the projection modulo a finitely generated `O`-submodule is compact. -/
private theorem isCompact_ker_of_coe_eq_mkQ {q : V →+ V ⧸ L} (hq : ⇑q = L.mkQ) :
    IsCompact (q.ker : Set V) := by
  have hker : (q.ker : Set V) = L := by
    ext v
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hq]
    exact Submodule.Quotient.mk_eq_zero L
  have : ProperSpace Φ := FiniteDimensional.proper ℚ_[p] Φ
  exact hker ▸ hfg.isCompact_of_forall_mem_iff_norm_le_one hO

include hspan

/-- The quotient of `V` by a full `O`-lattice is discrete. -/
private theorem discreteTopology_quotient_of_span_eq_top : DiscreteTopology (V ⧸ L) := by
  have : FiniteDimensional Φ V := by
    obtain ⟨s, rfl⟩ := hfg
    exact ⟨⟨s, by rw [← hspan, Submodule.span_span_of_tower]⟩⟩
  have : ProperSpace Φ := FiniteDimensional.proper ℚ_[p] Φ
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  let : NontriviallyNormedField Φ :=
    { ‹NormedField Φ› with non_trivial := ⟨algebraMap ℚ_[p] Φ x, by rwa [norm_algebraMap']⟩ }
  exact Submodule.Quotient.discreteTopology_of_isOpen L
    (Submodule.isOpen_of_span_eq_top_of_forall_mem_iff_norm_le_one hspan hO)

/-- **Rational `H¹` and `H¹` modulo a lattice.** Let `Φ` be a finite extension of `ℚ_p` with ring of
integers `O`, let `V` be a Hausdorff topological `Φ`-vector space with a continuous action of `G`,
and let `L` be a finitely generated `O`-submodule spanning `V`, with a continuous action of `G` on
`V / L` for which `V → V / L` is equivariant. Then the image of `H¹(G, V) → H¹(G, V / L)` is the
maximal divisible subgroup of `H¹(G, V / L)`. -/
theorem range_explicitCoeff1_mkQ_eq_maxDivisible [Monoid G] [ContinuousMul G]
    [DistribMulAction G V] [ContinuousSMul G V] [DistribMulAction G (V ⧸ L)]
    [ContinuousSMul G (V ⧸ L)] (hq : ∀ (g : G) (v : V), L.mkQ (g • v) = g • L.mkQ v) :
    (explicitCoeff1 G V { L.mkQ.toAddMonoidHom with map_smul' := hq } L.continuous_mkQ).range =
      maxDivisible (H1 G (V ⧸ L)) := by
  have := discreteTopology_quotient_of_span_eq_top p hO hfg hspan
  let : Module ℚ_[p] V := Module.compHom V (algebraMap ℚ_[p] Φ)
  have : ContinuousSMul ℚ_[p] V := MulAction.continuousSMul_compHom (continuous_algebraMap ℚ_[p] Φ)
  exact range_explicitCoeff1_eq_maxDivisible_of_isCompact_ker p _ _ L.mkQ_surjective
    (isCompact_ker_of_coe_eq_mkQ p hO hfg rfl)

/-- **Rational `H¹` has finite index in `H¹` modulo a lattice.** Let `Φ` be a finite extension of
`ℚ_p` with ring of integers `O`, let `V` be a Hausdorff topological `Φ`-vector space with a
continuous action of a topologically finitely generated group `G`, and let `L` be a finitely
generated `O`-submodule spanning `V`, with a continuous action of `G` on `V / L` for which
`V → V / L` is equivariant. Then the cokernel of `H¹(G, V) → H¹(G, V / L)` is finite. -/
theorem finite_quotient_range_explicitCoeff1_mkQ [Group G] [IsTopologicalGroup G]
    (hG : IsTopologicallyFinitelyGenerated G)
    [DistribMulAction G V] [ContinuousSMul G V] [DistribMulAction G (V ⧸ L)]
    [ContinuousSMul G (V ⧸ L)] (hq : ∀ (g : G) (v : V), L.mkQ (g • v) = g • L.mkQ v) :
    Finite (H1 G (V ⧸ L) ⧸ (explicitCoeff1 G V
      { L.mkQ.toAddMonoidHom with map_smul' := hq } L.continuous_mkQ).range) := by
  have := discreteTopology_quotient_of_span_eq_top p hO hfg hspan
  let : Module ℚ_[p] V := Module.compHom V (algebraMap ℚ_[p] Φ)
  have : ContinuousSMul ℚ_[p] V := MulAction.continuousSMul_compHom (continuous_algebraMap ℚ_[p] Φ)
  exact finite_quotient_range_explicitCoeff1_of_isCompact_ker p hG _ _ L.mkQ_surjective
    (isCompact_ker_of_coe_eq_mkQ p hO hfg rfl)

end Lattice

end TauCeti.ContCohomology
