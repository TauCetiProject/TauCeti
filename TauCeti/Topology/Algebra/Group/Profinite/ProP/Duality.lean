/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Pontryagin duals of pro-p groups

Every continuous circle character of a compact nonarchimedean pro-p group is killed by
a power of p (and has p-power order when p is prime). Its kernel is open by
`PontryaginDual.isOpen_ker_of_nonarchimedean`, and
`IsProP.exists_forall_pow_pow_eq_one` applies to the finite quotient.
-/

public section

namespace TauCeti

/-- The Pontryagin dual of a compact nonarchimedean pro-p group is p-primary. -/
theorem IsProP.isPGroup_pontryaginDual {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [CompactSpace G] (hG : IsProP p G) :
    IsPGroup p (PontryaginDual G) := by
  intro χ
  let N : OpenNormalSubgroup G := ⟨⟨χ.ker,
    ContinuousMonoidHom.isOpen_ker_of_nonarchimedean χ Circle.hasNoSmallSubgroups⟩, inferInstance⟩
  have hfinite : Finite (G ⧸ N.toSubgroup) :=
    N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  obtain ⟨n, hn⟩ := hG.exists_forall_pow_pow_eq_one N
  refine ⟨n, PontryaginDual.ext fun x ↦ ?_⟩
  have hx := hn (x : G ⧸ N.toSubgroup)
  simp only [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, N] at hx
  have hx' : χ (x ^ p ^ n) = 1 := MonoidHom.mem_ker.mp hx
  simpa only [PontryaginDual.one_apply, map_pow, pow_apply] using hx'

end TauCeti
