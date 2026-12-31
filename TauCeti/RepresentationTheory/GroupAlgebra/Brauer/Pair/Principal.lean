/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Pair.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Kernel
import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Pair.Maximal
import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Principal

/-!
# The Brauer pairs of the principal block

Let `k` be a field of characteristic `p` and `G` a finite group. For a `p`-subgroup `Q` of `G`, the
**principal Brauer pair** over `Q` is `(Q, b₀)`, with `b₀` the principal block of `k[C_G(Q)]`
(`TauCeti.BrauerPair.principal`). The Brauer pairs of the principal block `B₀` of `k[G]` are exactly
the principal Brauer pairs (`TauCeti.BrauerPair.ofBlock_principalBlockIdempotent_le_iff`), one over
each `p`-subgroup. By the inclusion criterion for `B₀`-Brauer pairs this says that the Brauer
homomorphism carries the principal block to the principal block:
`Br_Q(e_{B₀(G)}) = e_{B₀(C_G(Q))}` (`TauCeti.brauerProjection_principalBlockIdempotent`).

A Brauer pair `(Q, f)` is principal exactly when `f` has nonzero augmentation. As the Brauer
homomorphism preserves augmentations, a pair contained in a principal pair is principal. A maximal
`B₀`-Brauer pair is conjugate to the principal pair over a Sylow `p`-subgroup, a defect group of
`B₀`, so it is principal, and so is every `B₀`-Brauer pair, being contained in a maximal one.

## Main definitions

* `TauCeti.BrauerPair.principal k hQ`: the principal Brauer pair over the `p`-subgroup `Q`.

## Main results

* `TauCeti.BrauerPair.eq_principal_iff`: a Brauer pair `(Q, f)` is principal exactly when the
  augmentation of `f` is nonzero.
* `TauCeti.BrauerPair.ofBlock_principalBlockIdempotent_le_iff`: the `B₀`-Brauer pairs are the
  principal Brauer pairs.
* `TauCeti.BrauerPair.principal_le_principal_iff`: `(Q, b₀) ≤ (P, b₀)` exactly when `Q ≤ P`.
* `TauCeti.BrauerPair.eq_principal_of_le`, `TauCeti.BrauerPair.le_principal_iff`: the Brauer pairs
  contained in `(P, b₀)` are the principal pairs over the subgroups of `P`.
* `TauCeti.brauerProjection_principalBlockIdempotent`: `Br_P(e_{B₀(G)}) = e_{B₀(C_G(P))}`.

## References

* D. A. Craven, *Fusion systems*, lecture notes, 2008, Definition 2.10 and Theorems 2.11 and 2.12,
  pp. 24–25, for the maximal Brauer pairs of a block.
-/

public section

namespace TauCeti

open MonoidAlgebra
open scoped Pointwise

namespace BrauerPair

section Principal

variable {k G : Type*} [Field k] [Group G] {p : ℕ}

section Defs

variable {Q : Subgroup G} [Finite (Subgroup.centralizer (Q : Set G))]

variable (k) in
/-- The **principal Brauer pair** `(Q, b₀)` over a `p`-subgroup `Q` of `G`: its block is the
principal block `b₀` of `k[C_G(Q)]`. -/
noncomputable def principal (hQ : IsPGroup p Q) : BrauerPair k G p where
  subgroup := Q
  isPGroup := hQ
  block := principalBlockIdempotent k (Subgroup.centralizer (Q : Set G))
  isBlockIdempotent := isBlockIdempotent_principalBlockIdempotent k _

@[simp]
theorem subgroup_principal (hQ : IsPGroup p Q) : (principal k hQ).subgroup = Q := (rfl)

/-- The centralizer of the first component of the principal Brauer pair over `Q` is `C_G(Q)`, hence
finite. This lets `block_principal` speak of the principal block of its group algebra. -/
instance finite_centralizer_subgroup_principal (hQ : IsPGroup p Q) :
    Finite (Subgroup.centralizer ((principal k hQ).subgroup : Set G)) := by
  rwa [subgroup_principal]

/-- The block of the principal Brauer pair over `Q` is the principal block idempotent of
`k[C_G(Q)]`. The group on the right is written with the first component of the pair, which is `Q` by
`subgroup_principal`, as that is the group algebra in which the block of the pair lives. -/
@[simp]
theorem block_principal (hQ : IsPGroup p Q) : (principal k hQ).block =
    principalBlockIdempotent k (Subgroup.centralizer ((principal k hQ).subgroup : Set G)) :=
  (rfl)

/-- The block of the principal Brauer pair over `Q`, read in `k[G]`, is the principal block
idempotent of `k[C_G(Q)]`. -/
theorem idempotent_principal (hQ : IsPGroup p Q) : (principal k hQ).idempotent =
    mapDomainRingHom k (Subgroup.centralizer (Q : Set G)).subtype
      (principalBlockIdempotent k (Subgroup.centralizer (Q : Set G)) : MonoidAlgebra k _) :=
  -- The `subgroup` and `block` fields hold by definition of `principal`.
  idempotent_def (principal k hQ)

/-- The block of the principal Brauer pair has augmentation `1`. -/
@[simp]
theorem augmentation_idempotent_principal (hQ : IsPGroup p Q) :
    augmentation k G (principal k hQ).idempotent = 1 := by
  rw [idempotent_principal, ← RingHom.comp_apply, augmentation_comp_mapDomainRingHom,
    augmentation_principalBlockIdempotent]

/-- **Recognition of principal Brauer pairs.** A Brauer pair `(Q', f)` is the principal one over `Q`
exactly when `Q' = Q` and the augmentation of `f` is nonzero. -/
theorem eq_principal_iff {A : BrauerPair k G p} {hQ : IsPGroup p Q} :
    A = principal k hQ ↔ A.subgroup = Q ∧ augmentation k G A.idempotent ≠ 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, h⟩
    rw [augmentation_idempotent, ← centerAugmentation_apply] at h
    refine BrauerPair.ext (subgroup_principal _).symm ?_
    rw [idempotent_def, idempotent_principal,
      A.isBlockIdempotent.eq_principalBlockIdempotent_iff.2 h]

end Defs

variable [Finite G] {P Q : Subgroup G}

/-- Conjugates of principal Brauer pairs are principal. -/
@[simp]
theorem smul_principal (g : G) (hQ : IsPGroup p Q) :
    g • principal k hQ = principal k (Q := MulAut.conj g • Q) (hQ.map _) :=
  eq_principal_iff.2 (by simp)

/-- The principal Brauer pair over the trivial subgroup is the pair `(1, e_{B₀})` of the principal
block `B₀` of `k[G]`. -/
theorem ofBlock_principalBlockIdempotent :
    ofBlock p (isBlockIdempotent_principalBlockIdempotent k G) =
      principal k (Q := ⊥) .of_bot :=
  eq_principal_iff.2 (by simp)

variable [Fact p.Prime] [CharP k p]

/-- A Brauer pair contained in a principal Brauer pair is principal. -/
theorem eq_principal_of_le {A : BrauerPair k G p} {hP : IsPGroup p P}
    (h : A ≤ principal k hP) : A = principal k A.isPGroup := by
  have key {A B : BrauerPair k G p} (h : A.NormalLE B) (hB : augmentation k G B.idempotent ≠ 0) :
      augmentation k G A.idempotent ≠ 0 := fun h0 => hB <| by
    rw [augmentation_idempotent B, ← h.brauerProjection_mul_block, map_mul,
      augmentation_brauerProjection B.isPGroup h.mem_conjInvariants, h0, zero_mul]
  refine eq_principal_iff.2 ⟨rfl, ?_⟩
  rw [le_def] at h
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact key h (by simp)
  | head h _ ih => exact key h ih

/-- **The Brauer pairs of the principal block** `B₀` of `k[G]` are the principal Brauer pairs:
`(1, e_{B₀}) ≤ (Q, f)` exactly when `f` is the principal block of `k[C_G(Q)]`. -/
theorem ofBlock_principalBlockIdempotent_le_iff {A : BrauerPair k G p} :
    ofBlock p (isBlockIdempotent_principalBlockIdempotent k G) ≤ A ↔
      A = principal k A.isPGroup := by
  -- `Br_Q(e_{B₀}) b₀` has augmentation `1`.
  have hle {Q : Subgroup G} (hQ : IsPGroup p Q) :
      ofBlock p (isBlockIdempotent_principalBlockIdempotent k G) ≤ principal k hQ := by
    refine (ofBlock_le_iff_ne_zero _).2 fun h => one_ne_zero (α := k) ?_
    have := congrArg (augmentation k (Subgroup.centralizer
      ((principal k hQ).subgroup : Set G))) h
    rwa [map_mul, augmentation_brauerProjection (principal k hQ).isPGroup
      (center_le_conjInvariants _ (principalBlockIdempotent k G).property),
      augmentation_principalBlockIdempotent, one_mul, ← augmentation_idempotent,
      augmentation_idempotent_principal, map_zero] at this
  refine ⟨fun h => ?_, fun h => h ▸ hle A.isPGroup⟩
  -- `A` lies in a maximal pair, a conjugate of the principal pair over a Sylow `p`-subgroup.
  obtain ⟨B, hAB, hB⟩ := exists_le_maximal h
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  have hS := (maximal_iff_isDefectGroup _ (hle S.isPGroup)).2 <| by
    rw [subgroup_principal]
    exact isDefectGroup_principalBlockIdempotent_iff.2 ⟨S, rfl⟩
  obtain ⟨g, rfl⟩ := exists_eq_smul_of_maximal hS hB
  rw [smul_principal] at hAB
  exact eq_principal_of_le hAB

/-- **Containment of principal Brauer pairs** is containment of their first components. -/
@[simp]
theorem principal_le_principal_iff {hQ : IsPGroup p Q} {hP : IsPGroup p P} :
    principal k hQ ≤ principal k hP ↔ Q ≤ P := by
  refine ⟨fun h => by simpa using subgroup_mono h, fun h => ?_⟩
  obtain ⟨A, ⟨rfl, hA⟩, -⟩ := (principal k hP).existsUnique_le (by simpa using h)
  exact eq_principal_of_le hA ▸ hA

/-- The Brauer pairs contained in the principal pair over `P` are the principal pairs over the
subgroups of `P`. -/
theorem le_principal_iff {A : BrauerPair k G p} {hP : IsPGroup p P} :
    A ≤ principal k hP ↔ A = principal k A.isPGroup ∧ A.subgroup ≤ P :=
  ⟨fun h => ⟨eq_principal_of_le h, by simpa using subgroup_mono h⟩,
    fun ⟨h, hle⟩ => h.le.trans (principal_le_principal_iff.2 hle)⟩

end Principal

end BrauerPair

/-- **The Brauer homomorphism carries the principal block to the principal block.** For a
`p`-subgroup `P` of a finite group `G` and a field `k` of characteristic `p`,
`Br_P(e_{B₀(G)}) = e_{B₀(C_G(P))}`. -/
theorem brauerProjection_principalBlockIdempotent {k G : Type*} [Field k] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP k p] {P : Subgroup G} (hP : IsPGroup p P) :
    brauerProjection P (principalBlockIdempotent k G : MonoidAlgebra k G) =
      principalBlockIdempotent k (Subgroup.centralizer (P : Set G)) := by
  -- Otherwise the difference, `Br_P` of `e_{B₀(G)} - b₀`, is not killed by some block `f`.
  have hb₀ : brauerProjection P (BrauerPair.principal k hP).idempotent =
      principalBlockIdempotent k (Subgroup.centralizer (P : Set G)) := by
    simp [BrauerPair.idempotent_principal]
  rw [← hb₀, ← sub_eq_zero, ← map_sub]
  by_contra hne
  obtain ⟨A, rfl, hA⟩ := BrauerPair.exists_brauerProjection_mul_block_ne_zero hP hne
  refine hA ?_
  rw [map_sub, sub_mul, sub_eq_zero]
  by_cases h : A = BrauerPair.principal k hP
  · -- `f = b₀`: both products are `b₀`.
    rw [(BrauerPair.ofBlock_le_iff _).1 (BrauerPair.ofBlock_principalBlockIdempotent_le_iff.2 h),
      ← h, BrauerPair.brauerProjection_idempotent, A.isBlockIdempotent.isIdempotentElem_val.eq]
  · -- `f ≠ b₀`: both products are `0`.
    rw [BrauerPair.brauerProjection_idempotent_mul_block_eq_zero
      (BrauerPair.subgroup_principal hP) (Ne.symm h)]
    exact not_not.1 fun h0 => h <| BrauerPair.ofBlock_principalBlockIdempotent_le_iff.1 <|
      (BrauerPair.ofBlock_le_iff_ne_zero _).2 h0

end TauCeti
