/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.FirstMain
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Reduction

/-!
# Brauer's first main theorem over `O`

Let `O` be a commutative ring, Henselian along the kernel of a surjection `π : O → k` onto a field
of characteristic `p`, for instance a complete discrete valuation ring with residue field `k`.
Reduction is a bijection from the blocks of `O[G]` onto those of `k[G]`
(`TauCeti.bijOn_centerMapRingHom_isBlockIdempotent`), and the defect groups of a block of `O[G]`
are those of its reduction (Webb, §12.3, p. 235; for their description by relative traces over
`O`, `TauCeti.isDefectGroup_conjInvariantsMap_iff_minimal`). So reduction restricts to a
bijection between the blocks with defect group `D` (`TauCeti.blockReductionEquiv`).

Composed with Brauer's first main theorem over `k` (`TauCeti.brauerCorrespondence`), this gives
the theorem over `O`: when `k` splits `N_G(D)`, the blocks of
`O[G]` with defect group `D` correspond to the blocks of `O[N_G(D)]` with defect group `D`, the
Brauer correspondent of a block `B` of `O[G]` being the block of `O[N_G(D)]` lifting the Brauer
correspondent of the reduction of `B` (`TauCeti.brauerCorrespondenceLift`). Its inverse is block
induction of the reductions (`TauCeti.brauerCorrespondenceLift_symm_apply_eq_iff`).

## Main definitions

* `TauCeti.brauerCorrespondenceLift`: the Brauer correspondence over `O`.

## Main results

* `TauCeti.coe_centerMapRingHom_brauerCorrespondenceLift_apply`: the reduction of the Brauer
  correspondent over `O` of `B` is `Br_D` of the reduction of `B`.
* `TauCeti.brauerCorrespondenceLift_apply_eq_iff`: the Brauer correspondent over `O` of `B` is the
  unique block of `O[N_G(D)]` with defect group `D` whose reduction induces the reduction of `B`.
* `TauCeti.brauerCorrespondenceLift_symm_apply_eq_iff`: its inverse sends `b` to the unique block
  of `O[G]` with defect group `D` whose reduction is induced by the reduction of `b`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §12.3, p. 235, and Theorem 12.6.4,
  p. 250.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidAlgebra

variable {O k G : Type*} [CommRing O] [Field k] [Group G] [Finite G] (I : Ideal O)
  [HenselianRing O I] {π : O →+* k} (p : ℕ) (D : Subgroup G) [Fact p.Prime] [CharP k p]
  (hk : ∀ V : FDRep k (Subgroup.normalizer (D : Set G)), Simple V →
    Module.finrank k (V ⟶ V) = 1)

/-- **Brauer's first main theorem over `O`** (over `k`, Webb, Theorem 12.6.4, p. 250). Let `O`
be Henselian along the kernel `I` of a surjection `π : O → k` onto a field of characteristic `p`
splitting `N_G(D)`. The blocks of `O[G]` with defect group `D` correspond to the blocks of
`O[N_G(D)]` with defect group `D`: the Brauer correspondent of `B` is the block of `O[N_G(D)]`
lifting the Brauer correspondent `Br_D(π(e_B))` of the reduction of `B`. -/
def brauerCorrespondenceLift (hπ : Function.Surjective π) (hker : RingHom.ker π = I) :
    {B : Subalgebra.center O (MonoidAlgebra O G) // IsBlockIdempotent B ∧
        IsDefectGroup k p (centerMapRingHom G π B : MonoidAlgebra k G) D} ≃
      {b : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (centerMapRingHom _ π b :
          MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
          (D.subgroupOf (Subgroup.normalizer (D : Set G)))} :=
  (blockReductionEquiv I p D hπ hker).trans <| (brauerCorrespondence k p D hk).trans
    (blockReductionEquiv I p (D.subgroupOf (Subgroup.normalizer (D : Set G))) hπ hker).symm

/-- The reduction of the Brauer correspondent over `O` is the Brauer correspondence over `k` of
the reduction. -/
@[simp]
theorem centerMapRingHom_brauerCorrespondenceLift_apply (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    (B : {B : Subalgebra.center O (MonoidAlgebra O G) // IsBlockIdempotent B ∧
        IsDefectGroup k p (centerMapRingHom G π B : MonoidAlgebra k G) D}) :
    centerMapRingHom _ π (brauerCorrespondenceLift I p D hk hπ hker B).val =
      (brauerCorrespondence k p D hk (blockReductionEquiv I p D hπ hker B)).val :=
  centerMapRingHom_blockReductionEquiv_symm_apply I p _ hπ hker _

/-- **The Brauer correspondent over `O` reduces to `Br_D` of the reduction**: for a block `B` of
`O[G]` with defect group `D`, the reduction of `e_b`, `b` the Brauer correspondent of `B`, is
`Br_D(π(e_B))`, read in `k[N_G(D)]`. -/
theorem coe_centerMapRingHom_brauerCorrespondenceLift_apply (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    (B : {B : Subalgebra.center O (MonoidAlgebra O G) // IsBlockIdempotent B ∧
        IsDefectGroup k p (centerMapRingHom G π B : MonoidAlgebra k G) D}) :
    (centerMapRingHom _ π (brauerCorrespondenceLift I p D hk hπ hker B).val :
        MonoidAlgebra k (Subgroup.normalizer (D : Set G))) =
      brauerCorrespondent (Subgroup.centralizer_le_normalizer (D : Set G))
        (centerMapRingHom G π B : MonoidAlgebra k G) := by
  rw [centerMapRingHom_brauerCorrespondenceLift_apply, coe_brauerCorrespondence_apply,
    coe_blockReductionEquiv_apply]

/-- **The Brauer correspondent over `O` is characterized by block induction of the reductions**:
it is the unique block `b` of `O[N_G(D)]` with defect group `D` such that the reduction of `b`
induces the reduction of `B`. -/
theorem brauerCorrespondenceLift_apply_eq_iff (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    {B : {B : Subalgebra.center O (MonoidAlgebra O G) // IsBlockIdempotent B ∧
        IsDefectGroup k p (centerMapRingHom G π B : MonoidAlgebra k G) D}}
    {b : {b : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (centerMapRingHom _ π b :
          MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
          (D.subgroupOf (Subgroup.normalizer (D : Set G)))}} :
    brauerCorrespondenceLift I p D hk hπ hker B = b ↔
      IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
        (Subgroup.normalizer (D : Set G)).subtype_injective (centerMapRingHom _ π b.val)
        (centerMapRingHom G π B.val) := by
  rw [brauerCorrespondenceLift, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq,
    brauerCorrespondence_apply_eq_iff, coe_blockReductionEquiv_apply, coe_blockReductionEquiv_apply]

/-- The reduction of the Brauer correspondent over `O` of `B` induces the reduction of `B`. -/
theorem isInducedBlock_brauerCorrespondenceLift_apply (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    (B : {B : Subalgebra.center O (MonoidAlgebra O G) // IsBlockIdempotent B ∧
        IsDefectGroup k p (centerMapRingHom G π B : MonoidAlgebra k G) D}) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective
      (centerMapRingHom _ π (brauerCorrespondenceLift I p D hk hπ hker B).val)
      (centerMapRingHom G π B.val) :=
  (brauerCorrespondenceLift_apply_eq_iff I p D hk hπ hker).1 rfl

/-- **The inverse of the Brauer correspondence over `O` is block induction of the reductions**:
`(brauerCorrespondenceLift I p D hk hπ hker).symm b` is the unique block `B` of `O[G]` with
defect group `D` such that the reduction of `b` induces the reduction of `B`. -/
theorem brauerCorrespondenceLift_symm_apply_eq_iff (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    {B : {B : Subalgebra.center O (MonoidAlgebra O G) // IsBlockIdempotent B ∧
        IsDefectGroup k p (centerMapRingHom G π B : MonoidAlgebra k G) D}}
    {b : {b : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (centerMapRingHom _ π b :
          MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
          (D.subgroupOf (Subgroup.normalizer (D : Set G)))}} :
    (brauerCorrespondenceLift I p D hk hπ hker).symm b = B ↔
      IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
        (Subgroup.normalizer (D : Set G)).subtype_injective (centerMapRingHom _ π b.val)
        (centerMapRingHom G π B.val) := by
  rw [Equiv.symm_apply_eq, eq_comm, brauerCorrespondenceLift_apply_eq_iff]

/-- The reduction of `b` induces the reduction of its inverse image under the Brauer
correspondence over `O`. -/
@[simp]
theorem isInducedBlock_brauerCorrespondenceLift_symm_apply (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    (b : {b : Subalgebra.center O (MonoidAlgebra O (Subgroup.normalizer (D : Set G))) //
        IsBlockIdempotent b ∧ IsDefectGroup k p (centerMapRingHom _ π b :
          MonoidAlgebra k (Subgroup.normalizer (D : Set G)))
          (D.subgroupOf (Subgroup.normalizer (D : Set G)))}) :
    IsInducedBlock k (Subgroup.normalizer (D : Set G)).subtype
      (Subgroup.normalizer (D : Set G)).subtype_injective (centerMapRingHom _ π b.val)
      (centerMapRingHom G π ((brauerCorrespondenceLift I p D hk hπ hker).symm b).val) :=
  (brauerCorrespondenceLift_symm_apply_eq_iff I p D hk hπ hker).1 rfl

end TauCeti
