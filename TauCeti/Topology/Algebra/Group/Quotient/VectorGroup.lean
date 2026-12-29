/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Maps.Strict.Group
public import TauCeti.Topology.Algebra.Group.Quotient.RealTorus
import TauCeti.Algebra.Module.ZLattice.Cylinder
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.Algebra.Group.Splitting
import TauCeti.Topology.Circle.AddCircle

/-!
# Abelian groups locally isomorphic to a vector group

A strict homomorphism from a finite-dimensional real vector space with discrete kernel
identifies its range with a product of a vector group and a torus. The rank of the kernel
counts the circle factors, and the remaining dimensions give the vector factor.

If a commutative topological group has a discrete subgroup with quotient `ℝ^p × 𝕋^q`, the
lifted vector cover has open divisible image. Splitting off this image gives a decomposition
of the group as `ℝ^a × 𝕋^b × Δ` with `Δ` discrete and `a + b = p + q`. This applies to the dual
of a locally compact Hausdorff abelian group with a discrete free subgroup of finite rank
and compact quotient.

## References

* N. Bourbaki, *General Topology*, Chapter VII, § 1, no. 5 (quotients of real vector groups).
* T. Tao, *Hilbert's Fifth Problem and Related Topics*, 2012 draft, Exercise 1.4.27(ii).
-/

public section

open Module Topology

/-- The range of a strict homomorphism from a finite-dimensional real vector group with
discrete kernel is a product of a vector group and a torus of the same total dimension. -/
theorem MonoidHom.exists_continuousMulEquiv_range_of_isStrictMap_of_discrete
    {E G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G]
    (f : Multiplicative E →* G) (hf : IsStrictMap f) [DiscreteTopology f.ker] :
    ∃ a b : ℕ, a + b = finrank ℝ E ∧
      Nonempty (f.range ≃ₜ* Multiplicative (Fin a → ℝ) × (Fin b → Circle)) := by
  let L := f.ker.toAddSubgroup'
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology f.ker)
  let b := finrank ℤ L.toIntSubmodule
  let a := finrank ℝ E - b
  obtain ⟨B, hB⟩ := L.exists_basis_span_range_comp_inl_eq
  refine ⟨a, b, ?_, ⟨?_⟩⟩
  · rw [finrank_eq_nat_card_basis B, Nat.card_sum, Nat.card_fin, Nat.card_fin]
    exact Nat.add_comm a b
  -- The additive and multiplicative quotients have the same coset relation and topology.
  let e : Multiplicative E ⧸ f.ker ≃ₜ*
      Multiplicative (UnitAddTorus (Fin b) × (Fin a → ℝ)) :=
    (B.quotientCylinderEquiv hB.symm).toMultiplicative
  let t : Multiplicative (UnitAddTorus (Fin b)) ≃ₜ* (Fin b → Circle) :=
    TauCeti.unitAddTorusEquivPiCircle.toMultiplicative.trans
      (TauCeti.ContinuousMulEquiv.multiplicativeAdditive _)
  exact (ContinuousMulEquiv.quotientKerEquivRange hf).symm.trans <| e.trans <|
    (TauCeti.ContinuousMulEquiv.prodMultiplicative _ _).trans <|
      (ContinuousMulEquiv.mk' (Homeomorph.prodComm _ _) fun _ _ ↦ rfl).trans <|
        (ContinuousMulEquiv.refl _).prodCongr t

/-- **Groups locally isomorphic to a vector group.** If the quotient of a commutative
topological group by a discrete subgroup is a product of a real vector group and a torus,
the group itself is a product of a real vector group, a torus and a discrete subgroup.
The sum of the vector and torus dimensions is unchanged. -/
theorem Subgroup.exists_continuousMulEquiv_of_discrete_of_quotient
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (D : Subgroup G) [DiscreteTopology D] (p q : ℕ)
    (e : G ⧸ D ≃ₜ* Multiplicative (Fin p → ℝ) × (Fin q → Circle)) :
    ∃ (a b : ℕ) (Δ : Subgroup G), a + b = p + q ∧ DiscreteTopology Δ ∧
      Nonempty (G ≃ₜ* Multiplicative (Fin a → ℝ) × (Fin b → Circle) × Δ) := by
  obtain ⟨F, hF, -, -⟩ := D.exists_lift_circleExp p q e
  let f := F.toMonoidHom
  have : DiscreteTopology f.ker := f.discreteTopology_ker_of_isLocalHomeomorph hF
  obtain ⟨a, b, hab, ⟨u⟩⟩ := f.exists_continuousMulEquiv_range_of_isStrictMap_of_discrete
    (hF.isOpenMap.isStrictMap F.continuous)
  have hopen : IsOpen (f.range : Set G) := hF.isOpenMap.isOpen_range
  -- Divisibility passes to the image of the vector group.
  have : IsRootableBy f.range ℕ :=
    f.rangeRestrict_surjective.isRootableBy _ (map_pow f.rangeRestrict)
  obtain ⟨s, -, -⟩ := f.range.exists_continuousMulEquiv_prod_of_isOpen_of_divisible hopen
    fun x _ hn ↦ IsRootableBy.exists_root x hn
  -- Realize the discrete quotient as the image of the second factor in G.
  have : DiscreteTopology (G ⧸ f.range) := QuotientGroup.discreteTopology hopen
  let i := s.symm.toContinuousMonoidHom.comp (ContinuousMonoidHom.inr f.range (G ⧸ f.range))
  have hi : IsEmbedding i := s.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight 1)
  let v := i.equivRangeOfIsEmbedding hi
  refine ⟨a, b, i.range, ?_, v.toHomeomorph.discreteTopology, ⟨?_⟩⟩
  · simpa [Module.finrank_prod] using hab
  exact s.trans <| (u.prodCongr v).trans <|
    ContinuousMulEquiv.mk' (Homeomorph.prodAssoc _ _ _) fun _ _ ↦ rfl
