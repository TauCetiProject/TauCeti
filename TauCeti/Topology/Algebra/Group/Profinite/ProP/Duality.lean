/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual.Profinite
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

/-!
# Pontryagin duals of pro-p groups

Every continuous circle character of a compact nonarchimedean pro-p group has
p-power order, since it factors through a finite quotient by its open kernel.
-/

public section

namespace TauCeti

/-- The Pontryagin dual of a compact nonarchimedean pro-p group is p-primary. -/
theorem IsProP.isPGroup_pontryaginDual {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [CompactSpace G] (hG : IsProP p G) :
    IsPGroup p (PontryaginDual G) := by
  intro χ
  let N : OpenNormalSubgroup G := ⟨⟨χ.ker, χ.isOpen_ker_of_nonarchimedean⟩, inferInstance⟩
  have hfinite : Finite (G ⧸ N.toSubgroup) :=
    N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, hn⟩ := hG.exists_forall_pow_pow_eq_one N
  refine ⟨n, PontryaginDual.ext fun x ↦ ?_⟩
  have hx := hn (x : G ⧸ N.toSubgroup)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hx
  -- Membership in the chosen open normal subgroup is membership in the character kernel.
  have hx' : χ (x ^ p ^ n) = 1 := hx
  simpa only [PontryaginDual.one_apply, map_pow, pow_apply] using hx'

end TauCeti
