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
import TauCeti.GroupTheory.Exponent
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Pontryagin duals of pro-p groups

Every continuous circle character of a compact nonarchimedean pro-p group is killed by
a power of p. For prime p this gives the p-primary torsion hypothesis for classifying
the discrete dual of a compact abelian pro-p group.
-/

public section

namespace TauCeti

/-- Each character of a compact nonarchimedean pro-p group is killed by some power of p. -/
theorem IsProP.isPGroup_pontryaginDual {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [CompactSpace G] (hG : IsProP p G) :
    IsPGroup p (PontryaginDual G) := by
  intro χ
  have hopen := χ.isOpen_ker_of_nonarchimedean Circle.hasNoSmallSubgroups
  have : Finite χ.toMonoidHom.range := by
    rw [← SetLike.coe_sort_coe, MonoidHom.coe_range]
    exact (χ.toMonoidHom.finite_range_of_isOpen_ker hopen).to_subtype
  obtain ⟨n, hn⟩ := (hG.isPGroup_range χ.toMonoidHom hopen).exists_exponent_dvd_pow
  rw [MonoidHom.exponent_range_eq_orderOf] at hn
  refine ⟨n, PontryaginDual.ext fun x ↦ ?_⟩
  rw [pow_apply, PontryaginDual.one_apply]
  have hx := DFunLike.congr_fun (orderOf_dvd_iff_pow_eq_one.mp hn) x
  rw [pow_apply, one_apply] at hx
  exact hx

end TauCeti
