/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Pair.Maximal
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup

/-!
# Brauer pairs whose centralizer is a `p`-group

Let `Q` be a `p`-subgroup of `G` whose centralizer `C_G(Q)` is a finite `p`-group, for instance a
self-centralizing `p`-subgroup. Then `1` is the only block idempotent of `R[C_G(Q)]`, for `R` a
local ring in which `p` is not a unit, so `(Q, 1)` is the only Brauer pair over `Q`. If `Q` is
moreover a defect group of a block `B`, then `(Q, 1)` is a maximal `B`-Brauer pair.

## Main definitions

* `TauCeti.BrauerPair.ofIsPGroupCentralizer`: the Brauer pair `(Q, 1)`.

## Main results

* `TauCeti.BrauerPair.eq_ofIsPGroupCentralizer`: it is the only Brauer pair over `Q`.
* `TauCeti.BrauerPair.maximal_ofIsPGroupCentralizer`: it is a maximal `B`-Brauer pair when `Q` is a
  defect group of `B`.
-/

public section

namespace TauCeti

namespace BrauerPair

section LocalRing

variable {R G : Type*} [CommRing R] [IsLocalRing R] [Group G] {p : ℕ} [Fact p.Prime]
  {Q : Subgroup G} [Finite (Subgroup.centralizer (Q : Set G))]

/-- The Brauer pair `(Q, 1)`, for a `p`-subgroup `Q` whose centralizer is a finite `p`-group. -/
noncomputable def ofIsPGroupCentralizer (hp : ¬IsUnit (p : R)) (hQ : IsPGroup p Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G))) : BrauerPair R G p where
  subgroup := Q
  isPGroup := hQ
  block := 1
  isBlockIdempotent := isBlockIdempotent_one_of_isPGroup hp hC

variable {hp : ¬IsUnit (p : R)} {hQ : IsPGroup p Q}
  {hC : IsPGroup p (Subgroup.centralizer (Q : Set G))}

@[simp]
theorem subgroup_ofIsPGroupCentralizer : (ofIsPGroupCentralizer hp hQ hC).subgroup = Q := (rfl)

@[simp]
theorem idempotent_ofIsPGroupCentralizer : (ofIsPGroupCentralizer hp hQ hC).idempotent = 1 :=
  (idempotent_def _).trans (map_one _)

variable (hp hQ hC) in
/-- `(Q, 1)` is the only Brauer pair over `Q` when `C_G(Q)` is a finite `p`-group. -/
theorem eq_ofIsPGroupCentralizer {P : BrauerPair R G p} (hP : P.subgroup = Q) :
    P = ofIsPGroupCentralizer hp hQ hC := by
  obtain ⟨Q', hQ', f, hf⟩ := P
  obtain rfl : Q' = Q := hP
  obtain rfl := (isBlockIdempotent_iff_eq_one_of_isPGroup hp hC).1 hf
  rfl

end LocalRing

/-- `(Q, 1)` is a maximal `B`-Brauer pair when `Q` is a defect group of `B` and `C_G(Q)` is a
`p`-group. -/
theorem maximal_ofIsPGroupCentralizer {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] [CharP k p] {Q : Subgroup G}
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup k p (b : MonoidAlgebra k G) Q) (hp : ¬IsUnit (p : k))
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G))) :
    Maximal (ofBlock p hb ≤ ·) (ofIsPGroupCentralizer hp hD.isPGroup hC) := by
  obtain ⟨P, hP, hPQ⟩ := (exists_maximal_subgroup_eq_iff hb).2 hD
  rwa [← eq_ofIsPGroupCentralizer hp hD.isPGroup hC hPQ]

end BrauerPair

end TauCeti
