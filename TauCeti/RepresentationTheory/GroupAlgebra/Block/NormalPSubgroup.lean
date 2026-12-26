/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.Defs
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.Center
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.NormalPSubgroup
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Groups with a single block

Let `R` be a local ring in which the prime `p` is not a unit, for instance a field of
characteristic `p` or a complete discrete valuation ring with such a residue field, `G` a finite
group and `Q` a normal `p`-subgroup of `G` whose centralizer is a `p`-group; this holds if
`C_G(Q) ≤ Q`, for instance for `Q₈ ≤ SL(2, 3)` at `p = 2`. Then `R[G]` has the single block `1`.
For `G` itself a `p`-group, see `TauCeti.isBlockIdempotent_iff_eq_one_of_isPGroup`.

Suppose first that `R` is a field `k`. The Brauer projection `Br_Q` maps a central idempotent `e` of
`k[G]` to an idempotent of the group algebra of the `p`-group `C_G(Q)`, a local ring, so `Br_Q(e)`
is `0` or `1`. Since `Br_Q` does not kill a nonzero central idempotent
(`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`), `e` is `0` in the first case, and
`1 - e` is `0` in the second.

In general, let `k` be the residue field of `R`. The kernel of the reduction `R[G] → k[G]` lies in
the Jacobson radical (`TauCeti.MonoidAlgebra.ker_mapRingHom_le_jacobson`), so it contains no nonzero
idempotent. The reduction of a central idempotent `e` of `R[G]` is `0` or `1`, so `e` or `1 - e`
is `0`.

## Main results

* `TauCeti.eq_zero_or_eq_one_of_isPGroup_centralizer`: `0` and `1` are the only central idempotents
  of `R[G]`.
* `TauCeti.isBlockIdempotent_one_of_isPGroup_centralizer`,
  `TauCeti.isBlockIdempotent_iff_eq_one_of_isPGroup_centralizer`: `1` is the only block idempotent
  of `R[G]`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Corollary 12.5.8, p. 248, for the
  single block over a field, and Corollary 12.3.4, pp. 236–237, for the step that `Br_Q` does not
  kill a nonzero central idempotent.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Problem 4.7, p. 27, for the case `C_G(Q) ≤ Q`.
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {Q : Subgroup G} [Q.Normal]

/-- The case of a field of `TauCeti.eq_zero_or_eq_one_of_isPGroup_centralizer`. -/
private theorem eq_zero_or_eq_one_of_isPGroup_centralizer_of_charP {k : Type*} [Field k] [CharP k p]
    (hQ : IsPGroup p Q) (hC : IsPGroup p (Subgroup.centralizer (Q : Set G)))
    {e : Subalgebra.center k (MonoidAlgebra k G)} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmem (x : Subalgebra.center k (MonoidAlgebra k G)) : (x : MonoidAlgebra k G) ∈
      conjInvariants k Q := center_le_conjInvariants Q x.property
  have hval {x : Subalgebra.center k (MonoidAlgebra k G)} (hx : IsIdempotentElem x) :
      IsIdempotentElem (x : MonoidAlgebra k G) := hx.map (Subalgebra.center k _).val
  -- `Br_Q` does not kill a nonzero central idempotent
  have hzero {x : Subalgebra.center k (MonoidAlgebra k G)} (hx : IsIdempotentElem x)
      (h : brauerProjection Q (x : MonoidAlgebra k G) = 0) : x = 0 := by
    by_contra hne
    exact brauerProjection_ne_zero_of_isPGroup_of_normal hQ (hmem x) (hval hx)
      (fun h0 ↦ hne (Subtype.ext h0)) h
  have hp : ¬IsUnit (p : k) := by simp
  have := (MonoidAlgebra.isLocalRing_iff_isPGroup hp).2 hC
  have hBr : IsIdempotentElem (brauerProjection Q (e : MonoidAlgebra k G)) := by
    rw [IsIdempotentElem, ← brauerProjection_mul hQ (hmem e) (hmem e), (hval he).eq]
  refine (isPrimitiveIdempotent_one.eq_zero_or_eq hBr (one_mul _) (mul_one _)).imp (hzero he)
    fun h ↦ ?_
  refine (sub_eq_zero.1 (hzero he.one_sub ?_)).symm
  rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, map_sub, brauerProjection_one, h, sub_self]

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Let `Q` be a normal `p`-subgroup of a finite group `G` whose centralizer is a `p`-group, and `R`
a local ring in which `p` is not a unit. The only central idempotents of `R[G]` are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_isPGroup_centralizer (hp : ¬IsUnit (p : R)) (hQ : IsPGroup p Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G)))
    {e : Subalgebra.center R (MonoidAlgebra R G)} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have := (IsLocalRing.charP_residueField_iff (R := R) Fact.out).2
    ((IsLocalRing.mem_maximalIdeal _).2 hp)
  -- reduction to the residue field does not kill a nonzero central idempotent
  have hzero {x : Subalgebra.center R (MonoidAlgebra R G)} (hx : IsIdempotentElem x)
      (h : MonoidAlgebra.centerMapRingHom G (IsLocalRing.residue R) x = 0) : x = 0 := by
    refine Subtype.ext ((hx.map (Subalgebra.center R _).val).eq_zero_of_mem_jacobson
      (MonoidAlgebra.ker_mapRingHom_le_jacobson (φ := IsLocalRing.residue R) ?_ ?_))
    · rw [IsLocalRing.ker_residue, IsLocalRing.ringJacobson_eq_maximalIdeal]
    · simpa using congrArg Subtype.val h
  refine (eq_zero_or_eq_one_of_isPGroup_centralizer_of_charP hQ hC
    (he.map (MonoidAlgebra.centerMapRingHom G (IsLocalRing.residue R)))).imp (hzero he) fun h ↦ ?_
  exact (sub_eq_zero.1 (hzero he.one_sub (by rw [map_sub, map_one, h, sub_self]))).symm

/-- **A group with a normal `p`-subgroup whose centralizer is a `p`-group has the single block
`1`** over a local ring in which `p` is not a unit. -/
theorem isBlockIdempotent_one_of_isPGroup_centralizer (hp : ¬IsUnit (p : R)) (hQ : IsPGroup p Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G))) :
    IsBlockIdempotent (1 : Subalgebra.center R (MonoidAlgebra R G)) :=
  isPrimitiveIdempotent_of_eq_zero_or_eq .one one_ne_zero fun _ hf _ _ ↦
    eq_zero_or_eq_one_of_isPGroup_centralizer hp hQ hC hf

/-- **`1` is the only block idempotent** of `R[G]`, for `R` a local ring in which `p` is not a unit
and `G` a finite group with a normal `p`-subgroup whose centralizer is a `p`-group. -/
theorem isBlockIdempotent_iff_eq_one_of_isPGroup_centralizer (hp : ¬IsUnit (p : R))
    (hQ : IsPGroup p Q) (hC : IsPGroup p (Subgroup.centralizer (Q : Set G)))
    {b : Subalgebra.center R (MonoidAlgebra R G)} : IsBlockIdempotent b ↔ b = 1 :=
  ⟨fun hb ↦ (eq_zero_or_eq_one_of_isPGroup_centralizer hp hQ hC hb.isIdempotentElem).resolve_left
    hb.ne_zero, fun h ↦ h ▸ isBlockIdempotent_one_of_isPGroup_centralizer hp hQ hC⟩

end TauCeti
