/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.NormalPSubgroup
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Groups with a single block

Let `k` be a field of characteristic `p`, `G` a finite group and `Q` a normal `p`-subgroup of `G`
whose centralizer is a `p`-group; this holds if `C_G(Q) ≤ Q`, for instance for `Q₈ ≤ SL(2, 3)` at
`p = 2`. Then `k[G]` has the single block `1`.

The Brauer projection `Br_Q` maps a central idempotent `e` of `k[G]` to an idempotent of the group
algebra of the `p`-group `C_G(Q)`, a local ring, so `Br_Q(e)` is `0` or `1`. Since `Br_Q` does not
kill a nonzero central idempotent (`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`), `e`
is `0` in the first case, and `1 - e` is `0` in the second.

## Main results

* `TauCeti.eq_zero_or_eq_one_of_isPGroup_centralizer`: `0` and `1` are the only central idempotents
  of `k[G]`.
* `TauCeti.isBlockIdempotent_one_of_isPGroup_centralizer`,
  `TauCeti.isBlockIdempotent_iff_eq_one_of_isPGroup_centralizer`: `1` is the only block idempotent
  of `k[G]`.
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Q : Subgroup G} [Q.Normal]

/-- Let `Q` be a normal `p`-subgroup of a finite group `G` whose centralizer is a `p`-group, and `k`
a field of characteristic `p`. The only central idempotents of `k[G]` are `0` and `1`. -/
theorem eq_zero_or_eq_one_of_isPGroup_centralizer (hQ : IsPGroup p Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G)))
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

/-- **A group with a normal `p`-subgroup whose centralizer is a `p`-group has the single block
`1`** in characteristic `p`. -/
theorem isBlockIdempotent_one_of_isPGroup_centralizer (hQ : IsPGroup p Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G))) :
    IsBlockIdempotent (1 : Subalgebra.center k (MonoidAlgebra k G)) :=
  isPrimitiveIdempotent_of_eq_zero_or_eq .one one_ne_zero fun _ hf _ _ ↦
    eq_zero_or_eq_one_of_isPGroup_centralizer hQ hC hf

/-- **`1` is the only block idempotent** of `k[G]`, for `k` a field of characteristic `p` and `G` a
finite group with a normal `p`-subgroup whose centralizer is a `p`-group. -/
theorem isBlockIdempotent_iff_eq_one_of_isPGroup_centralizer (hQ : IsPGroup p Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G)))
    {b : Subalgebra.center k (MonoidAlgebra k G)} : IsBlockIdempotent b ↔ b = 1 :=
  ⟨fun hb ↦ (eq_zero_or_eq_one_of_isPGroup_centralizer hQ hC hb.isIdempotentElem).resolve_left
    hb.ne_zero, fun h ↦ h ▸ isBlockIdempotent_one_of_isPGroup_centralizer hQ hC⟩

end TauCeti
