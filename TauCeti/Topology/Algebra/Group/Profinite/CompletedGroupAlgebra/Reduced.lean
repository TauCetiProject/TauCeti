/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Reduced

/-!
# Reduced completed group algebras

The completed group algebra `R[[Γ]] = lim_U R[Γ ⧸ U]` is an inverse limit of group algebras of
finite-level quotients, and an element of it is zero once all of its projections are. A nilpotent
element has nilpotent projections, so `R[[Γ]]` is reduced as soon as every level `R[Γ ⧸ U]` is
(`TauCeti.completedGroupAlgebra.isReduced_of_isReduced_monoidAlgebra`).

The group algebra of a commutative group over a domain of characteristic zero is reduced
(`MonoidAlgebra.isReduced_iff_forall_pow_eq_one_imp_eq_one`). So for a commutative topological
group `Γ` and a domain `O` of characteristic zero, such as `ℤ_p` or the ring of integers of a
finite extension of `ℚ_p`, the completed group algebra `O[[Γ]]` is reduced
(`TauCeti.completedGroupAlgebra.instIsReduced`). This holds whatever the torsion
of `Γ`: for a profinite abelian group `Γ` with nontrivial finite torsion subgroup `Δ`, `O[[Γ]]` is
not a domain, but it has no nonzero nilpotents. It fails in positive characteristic, where
`𝔽_p[ℤ/p] ≅ 𝔽_p[T] ⧸ (T ^ p)` is not reduced, and for noncommutative finite groups, whose group
algebras over `ℚ` contain matrix algebras.

## Main results

* `TauCeti.completedGroupAlgebra.isReduced_of_isReduced_monoidAlgebra`: `R[[Γ]]` is reduced when
  every `R[Γ ⧸ U]` is.
* `TauCeti.completedGroupAlgebra.instIsReduced`: `O[[Γ]]` is reduced for a
  commutative `Γ` and a domain `O` of characteristic zero.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, §2.1.1, p. 3.
-/

public section

namespace TauCeti.completedGroupAlgebra

variable (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- **A completed group algebra is reduced when its finite levels are.** If every group algebra
`R[Γ ⧸ U]` of an open normal quotient is reduced, then so is `R[[Γ]]`. -/
theorem isReduced_of_isReduced_monoidAlgebra
    (h : ∀ U : OpenNormalSubgroup Γ, IsReduced (MonoidAlgebra R (Γ ⧸ U.toSubgroup))) :
    IsReduced (completedGroupAlgebra R Γ) where
  eq_zero x := by
    rintro ⟨n, hn⟩
    refine ext fun U ↦ ?_
    rw [map_zero]
    exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, hn, map_zero]⟩

open scoped IsMulCommutative in
/-- **The completed group algebra of a commutative group over a domain of characteristic zero is
reduced.** -/
instance instIsReduced [IsDomain R] [CharZero R] [IsMulCommutative Γ] :
    IsReduced (completedGroupAlgebra R Γ) :=
  isReduced_of_isReduced_monoidAlgebra R fun U ↦ by
    let _ : CommGroup (Γ ⧸ U.toSubgroup) :=
      { (inferInstance : Group (Γ ⧸ U.toSubgroup)) with
        mul_comm := fun x y ↦ by
          induction x using QuotientGroup.induction_on with | H x =>
          induction y using QuotientGroup.induction_on with | H y =>
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm x y] }
    exact (MonoidAlgebra.isReduced_iff_forall_pow_eq_one_imp_eq_one R _ 1).mpr fun g hg ↦ by
      rwa [pow_one] at hg

end TauCeti.completedGroupAlgebra
