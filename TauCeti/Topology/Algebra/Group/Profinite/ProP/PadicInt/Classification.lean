/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Duality
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Product
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Rank
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.GroupTheory.Divisible.Padic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
import TauCeti.Topology.Algebra.PontryaginDual.Padic
import TauCeti.Topology.Algebra.PontryaginDual.Profinite

/-!
# Torsion-free profinite abelian pro-p groups

The Pontryagin dual of a torsion-free profinite abelian pro-p group is divisible and
p-primary. The classification `IsAddPGroup.exists_nonempty_addEquiv_padicQuotientPrimarySum`
therefore writes the dual as a direct sum of Prüfer groups. Product duality and
`TauCeti.padicIntPiDualEquiv` identify this sum with the dual of a product of p-adic integers,
so profinite biduality gives the product decomposition in arbitrary rank.

Closed subgroups of these products inherit the classification. The embedding bound on
coordinate ranks controls the number of factors, with equality for open subgroups.

## References

* Jonathan A. Kiehlmann, *Classifications of countably based abelian profinite groups*,
  [arXiv:1101.3005v3](https://arxiv.org/abs/1101.3005v3), Corollary 1.2, p. 4.
-/

public section

open Multiplicative

universe u

namespace TauCeti

open PontryaginDual

variable {p : ℕ} [Fact p.Prime]

/-- **Arbitrary-rank structure theorem.** Every torsion-free profinite abelian pro-`p`
group is topologically isomorphic to a product of copies of the additive group of
`ℤ_[p]`. The index type can be taken in the universe of the group. -/
theorem IsProP.exists_continuousMulEquiv_pi_padicInt_of_isMulTorsionFree {G : Type u}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [IsMulTorsionFree G] (hG : IsProP p G) :
    ∃ ι : Type u, Nonempty (G ≃ₜ* Multiplicative (ι → ℤ_[p])) := by
  have hA := isAddPGroup_additive_iff.mpr hG.isPGroup_pontryaginDual
  obtain ⟨ι, ⟨e⟩⟩ := hA.exists_nonempty_addEquiv_padicQuotientPrimarySum
    (IsRootableBy.surjective_pow (PontryaginDual G) ℕ (Fact.out : p.Prime).ne_zero)
  let d : PontryaginDual G ≃ₜ* PontryaginDual (Multiplicative (ι → ℤ_[p])) :=
    { (e.trans (padicIntPiDualEquiv p ι).symm).toMultiplicative with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨ι, ⟨evalEquivOfProfinite.trans
    (d.symm.pontryaginDual.trans evalEquivOfProfinite.symm)⟩⟩

end TauCeti

open TauCeti

variable {p : ℕ} [Fact p.Prime] {ι : Type u}

namespace Subgroup

/-- Every closed subgroup of a product of p-adic integers is itself such a product,
with at most as many coordinates and an index type in the original universe. -/
theorem exists_continuousMulEquiv_pi_padicInt_of_isClosed
    (H : Subgroup (Multiplicative (ι → ℤ_[p])))
    (hH : IsClosed (H : Set (Multiplicative (ι → ℤ_[p])))) :
    ∃ κ : Type u, Cardinal.mk κ ≤ Cardinal.mk ι ∧
      Nonempty (H ≃ₜ* Multiplicative (κ → ℤ_[p])) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hG := (isProP_multiplicative_pi_padicInt p ι).subgroup H
  obtain ⟨κ, ⟨e⟩⟩ := hG.exists_continuousMulEquiv_pi_padicInt_of_isMulTorsionFree
  let f := (TauCeti.ContinuousMonoidHom.subgroupSubtype H).comp e.symm.toContinuousMonoidHom
  have hf : Function.Injective f := H.subtype_injective.comp e.symm.injective
  exact ⟨κ, by simpa using f.lift_cardinalMk_le_of_injective_padicIntPi hf, ⟨e⟩⟩

/-- An open subgroup of a product of p-adic integers is a product of the same rank.
It contains a uniform power subgroup, itself a copy of the ambient product. -/
theorem nonempty_continuousMulEquiv_pi_padicInt_of_isOpen
    (H : Subgroup (Multiplicative (ι → ℤ_[p])))
    (hH : IsOpen (H : Set (Multiplicative (ι → ℤ_[p])))) :
    Nonempty (H ≃ₜ* Multiplicative (ι → ℤ_[p])) := by
  obtain ⟨κ, hκι, ⟨e⟩⟩ := H.exists_continuousMulEquiv_pi_padicInt_of_isClosed
    (H.isClosed_of_isOpen hH)
  obtain ⟨s, n, hn⟩ := exists_padicIntPiCongruenceSubgroup_le p ι ⟨H, hH⟩
  have hle : padicIntPiPowSubgroup p ι n ≤ H :=
    (padicIntPiPowSubgroup_le_padicIntPiCongruenceSubgroup p ι n s).trans hn
  let f := e.toContinuousMonoidHom.comp ((TauCeti.ContinuousMonoidHom.subgroupInclusion hle).comp
    (padicIntPiPowEquiv p ι n).toContinuousMonoidHom)
  have hf : Function.Injective f :=
    e.injective.comp ((Subgroup.inclusion_injective hle).comp (padicIntPiPowEquiv p ι n).injective)
  have hικ : Cardinal.mk ι ≤ Cardinal.mk κ := by
    simpa using f.lift_cardinalMk_le_of_injective_padicIntPi hf
  obtain ⟨σ⟩ := Cardinal.eq.mp (le_antisymm hκι hικ)
  let eσ := ContinuousLinearEquiv.piCongrLeft ℤ_[p] (fun _ ↦ ℤ_[p]) σ
  exact ⟨e.trans eσ.toContinuousAddEquiv.toMultiplicative⟩

end Subgroup
