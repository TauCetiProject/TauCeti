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
local ring in which `p` is not a unit, so `(Q, 1)` is the only Brauer pair over `Q`.

Now let `G` be finite and `R` a commutative Artinian local ring of characteristic `p`. If `Q` is
moreover a defect group of a block `B` of `R[G]`, then `(Q, 1)` is a maximal `B`-Brauer pair, and
the only one if `Q` is normal in `G`.

## Main definitions

* `TauCeti.BrauerPair.ofIsPGroupCentralizer`: the Brauer pair `(Q, 1)`.

## Main results

* `TauCeti.BrauerPair.eq_ofIsPGroupCentralizer`: it is the only Brauer pair over `Q`.
* `TauCeti.BrauerPair.maximal_ofIsPGroupCentralizer`: it is a maximal `B`-Brauer pair when `Q` is a
  defect group of `B`.
* `TauCeti.BrauerPair.maximal_iff_eq_ofIsPGroupCentralizer`: it is the only one when `Q` is
  moreover normal in `G`.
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

section Artinian

variable {R G : Type*} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Group G] [Finite G] {p : ℕ}
  [Fact p.Prime] [CharP R p] {Q : Subgroup G} {b : Subalgebra.center R (MonoidAlgebra R G)}

/-- For a finite group `G` and a commutative Artinian local ring `R` of characteristic `p`, `(Q, 1)`
is a maximal `B`-Brauer pair when `Q` is a defect group of `B` and `C_G(Q)` is a `p`-group. -/
theorem maximal_ofIsPGroupCentralizer (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup R p (b : MonoidAlgebra R G) Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G))) :
    Maximal (ofBlock p hb ≤ ·) (ofIsPGroupCentralizer
      (by rw [CharP.cast_eq_zero]; exact not_isUnit_zero) hD.isPGroup hC) := by
  obtain ⟨P, hP, hPQ⟩ := (exists_maximal_subgroup_eq_iff hb).2 hD
  rwa [← eq_ofIsPGroupCentralizer _ hD.isPGroup hC hPQ]

/-- For a finite group `G` and a commutative Artinian local ring `R` of characteristic `p`: if a
normal subgroup `Q` is a defect group of `B` and `C_G(Q)` is a `p`-group, then `(Q, 1)` is the only
maximal `B`-Brauer pair. -/
theorem maximal_iff_eq_ofIsPGroupCentralizer [Q.Normal] (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup R p (b : MonoidAlgebra R G) Q)
    (hC : IsPGroup p (Subgroup.centralizer (Q : Set G))) {P : BrauerPair R G p} :
    Maximal (ofBlock p hb ≤ ·) P ↔ P = ofIsPGroupCentralizer
      (by rw [CharP.cast_eq_zero]; exact not_isUnit_zero) hD.isPGroup hC := by
  refine ⟨fun hP => eq_ofIsPGroupCentralizer _ _ _ ?_, ?_⟩
  · -- `Q` is normal, so it is the only defect group of `B`.
    obtain ⟨g, hg⟩ := hb.isDefectGroup_conj hD ((maximal_iff_isDefectGroup hb hP.prop).1 hP)
    rw [hg, Subgroup.Normal.conj_smul_eq_self]
  · rintro rfl
    exact maximal_ofIsPGroupCentralizer hb hD hC

end Artinian

end BrauerPair

end TauCeti
