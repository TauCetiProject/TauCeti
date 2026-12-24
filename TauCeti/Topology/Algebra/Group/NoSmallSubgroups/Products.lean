/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Small subgroups of products and vector groups

`TauCeti.hasNoSmallSubgroups_pi_iff` extends the binary product criterion
`TauCeti.hasNoSmallSubgroups_prod_iff` to indexed products. Each factor must have no small
subgroups, and only finitely many factors may be nontrivial.

For products with vector groups, `TauCeti.hasNoSmallSubgroups_multiplicative_iff` transfers
the additive property to multiplicative notation. In particular,
`TauCeti.hasNoSmallSubgroups_multiplicative_of_normedSpace` supplies the real normed space case.

See T. Tao, *Hilbert's Fifth Problem and Related Topics*, 2012 draft, §1.5.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- A product has no small subgroups exactly when each factor has none and only finitely
many factors are nontrivial. -/
@[to_additive hasNoSmallAddSubgroups_pi_iff
  /-- A product has no small additive subgroups exactly when each factor has none and only
finitely many factors are nontrivial. -/]
theorem hasNoSmallSubgroups_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] :
    HasNoSmallSubgroups (∀ i, A i) ↔
      (∀ i, HasNoSmallSubgroups (A i)) ∧ {i | Nontrivial (A i)}.Finite := by
  classical
  constructor
  · intro h
    refine ⟨fun i ↦ h.of_injective (MonoidHom.mulSingle A i)
      (continuous_mulSingle i).continuousAt (Pi.mulSingle_injective i), ?_⟩
    obtain ⟨U, hU, hpow⟩ := hasNoSmallSubgroups_iff_forall_zpow_mem.mp h
    rw [nhds_pi] at hU
    obtain ⟨s, hs, V, hV, hsub⟩ := Filter.mem_pi.mp hU
    refine hs.subset fun i (hi : Nontrivial (A i)) ↦ ?_
    by_contra his
    obtain ⟨x, hx⟩ := exists_ne (1 : A i)
    apply hx
    apply Pi.mulSingle_eq_one_iff.mp
    refine hpow (Pi.mulSingle i x) fun n ↦ hsub fun j hj ↦ ?_
    have hji : j ≠ i := ne_of_mem_of_not_mem hj his
    simpa [Pi.mulSingle_eq_of_ne hji] using mem_of_mem_nhds (hV j)
  · rintro ⟨h, hfin⟩
    choose U hU hpow using fun i ↦ hasNoSmallSubgroups_iff_forall_zpow_mem.mp (h i)
    refine hasNoSmallSubgroups_iff_forall_zpow_mem.mpr
      ⟨{i | Nontrivial (A i)}.pi U, set_pi_mem_nhds hfin (fun i _ ↦ hU i), fun x hx ↦ ?_⟩
    funext i
    rcases subsingleton_or_nontrivial (A i) with hsub | hi
    · exact Subsingleton.elim _ _
    · exact hpow i (x i) fun n ↦ by simpa using hx n i hi

/-- Passing from additive to multiplicative notation preserves the no small subgroups
property. -/
@[simp]
theorem hasNoSmallSubgroups_multiplicative_iff {A : Type*} [AddGroup A] [TopologicalSpace A] :
    HasNoSmallSubgroups (Multiplicative A) ↔ HasNoSmallAddSubgroups A := by
  rw [hasNoSmallSubgroups_iff_forall_zpow_mem, hasNoSmallSubgroups_iff_forall_zsmul_mem]
  constructor
  · rintro ⟨U, hU, hpow⟩
    refine ⟨Multiplicative.ofAdd ⁻¹' U, continuous_ofAdd.continuousAt.preimage_mem_nhds
      (by simpa using hU), fun x hx ↦ ofAdd_eq_one.mp (hpow _ fun n ↦ ?_)⟩
    simpa only [mem_preimage, ofAdd_zsmul] using hx n
  · rintro ⟨U, hU, hsmul⟩
    refine ⟨Multiplicative.toAdd ⁻¹' U, continuous_toAdd.continuousAt.preimage_mem_nhds
      (by simpa using hU), fun x hx ↦ toAdd_eq_zero.mp (hsmul _ fun n ↦ ?_)⟩
    simpa only [mem_preimage, toAdd_zpow] using hx n

/-- A real normed vector group has no small subgroups in any dimension. -/
theorem hasNoSmallSubgroups_multiplicative_of_normedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : HasNoSmallSubgroups (Multiplicative E) := by
  have : NormSMulClass ℤ E :=
    ⟨fun n x ↦ by simpa only [Int.norm_cast_real] using norm_zsmul ℝ n x⟩
  exact hasNoSmallSubgroups_multiplicative_iff.mpr
    (hasNoSmallAddSubgroups_of_normedAddCommGroup E)

end TauCeti
