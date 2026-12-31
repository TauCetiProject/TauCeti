/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.Algebra.Order.Ring.NNRat
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# The modulus of an automorphism of a locally pro-`p` group

Let `N` be a locally profinite group with a compact open pro-`p` subgroup `U`, for instance a closed
subgroup of `GL_n(F)` for a nonarchimedean local field `F` of residue characteristic `p`. The
modulus of a continuous automorphism `φ` of `N` is the quotient of the indices of `φ(U) ∩ U` in
`φ(U)` and in `U`. Both are powers of `p`, so the modulus is an integral power of `p`.

## Main results

* `TauCeti.ContinuousAut.exists_modulus_apply_eq_zpow_of_isProP`: the modulus of a continuous
  automorphism of a locally pro-`p` group is a power of `p`.
* `Subgroup.exists_conjModulus_apply_eq_zpow_of_isProP`: the same for the conjugation modulus.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open TauCeti Topology

variable {p : ℕ} [Fact p.Prime]

/-- If a locally profinite group `N` has a compact open pro-`p` subgroup, then the modulus of every
continuous automorphism of `N` is an integral power of `p`. -/
theorem TauCeti.ContinuousAut.exists_modulus_apply_eq_zpow_of_isProP {N : Type*} [Group N]
    [TopologicalSpace N] [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N] (φ : ContinuousAut N)
    {U : Subgroup N} (ho : IsOpen (U : Set N)) (hc : IsCompact (U : Set N)) (hU : IsProP p U) :
    ∃ k : ℤ, modulus N φ = (p : ℚ≥0) ^ k := by
  obtain ⟨m, hm⟩ := (hU.of_equiv (φ.subgroupMap U)).exists_relIndex_eq_pow
    (hc.image φ.continuous) ho
  obtain ⟨n, hn⟩ := hU.exists_relIndex_eq_pow (H := U.map φ.toMonoidHom) hc
    (φ.toHomeomorph.isOpenMap _ ho)
  refine ⟨m - n, (modulus_apply_eq_indexRatio φ ho hc).trans ?_⟩
  rw [Subgroup.indexRatio_def, zpow_sub₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
    zpow_natCast, zpow_natCast, ← Nat.cast_pow, ← Nat.cast_pow]
  exact congrArg₂ (fun a b : ℕ ↦ (a : ℚ≥0) / b) hm hn

/-- If a locally profinite subgroup `N` of `G` has a compact open pro-`p` subgroup `U`, then the
conjugation modulus `mod_N` takes values in the integral powers of `p`. -/
theorem Subgroup.exists_conjModulus_apply_eq_zpow_of_isProP {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {N : Subgroup G} [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N] (m : normalizer (N : Set G)) {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) (hU : IsProP p U) :
    ∃ k : ℤ, N.conjModulus m = (p : ℚ≥0) ^ k := by
  have hc' : IsCompact (U.subgroupOf N : Set N) := by
    rwa [IsInducing.subtypeVal.isCompact_iff, ← coe_subtype, ← coe_map,
      map_subgroupOf_eq_of_le hUN]
  rw [conjModulus_apply]
  exact ContinuousAut.exists_modulus_apply_eq_zpow_of_isProP _ ho hc'
    ((isProP_subgroupOf_iff hUN).mpr hU)
