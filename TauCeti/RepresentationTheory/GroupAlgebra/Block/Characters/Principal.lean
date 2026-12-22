/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.CenterMap
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift

/-!
# The trivial character and the principal block

Let `O` be a commutative ring, `K` a field of characteristic zero that is an `O`-algebra, and `G` a
group. An element `b` of `O[G]` acts on the trivial representation as its augmentation `ε(b)`, so
the trivial character belongs to `b` (`TauCeti.blockCharacters`) exactly when `ε(b)` is `1` in `K`.

Let `O` be a Henselian local domain with residue field `k`, for instance a complete discrete
valuation ring, and let `K` contain `O`. The blocks of `O[G]` correspond to those of `k[G]` by
reduction, and the trivial character belongs to the block of `O[G]` whose reduction is the
principal block `B₀(G)` of `k[G]`, and to no other.

## Main results

* `TauCeti.one_mem_blockCharacters_iff`: the trivial character belongs to `b` exactly when `b` has
  augmentation `1` in `K`.
* `TauCeti.IsBlockIdempotent.one_mem_blockCharacters_iff_centerMapRingHom_eq`: the trivial
  character belongs to a block of `O[G]` exactly when that block reduces to the principal block of
  `k[G]`.
* `TauCeti.existsUnique_isBlockIdempotent_centerMapRingHom_eq_principalBlockIdempotent`: exactly one
  block of `O[G]` reduces to the principal block of `k[G]`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.2, p. 14.
-/

public section

open MonoidAlgebra IsLocalRing
open scoped MonoidAlgebra

namespace TauCeti

/-- **The trivial character and the augmentation.** The trivial character belongs to `b ∈ O[G]`
exactly when the augmentation of `b` is `1` in `K`. -/
theorem one_mem_blockCharacters_iff {O G K : Type*} [CommSemiring O] [Group G] [Field K]
    [CharZero K] [Algebra O K] {b : O[G]} :
    (fun _ ↦ 1 : G → K) ∈ blockCharacters K b ↔ algebraMap O K (augmentation O G b) = 1 := by
  have h : (Representation.trivial K G K).character = fun _ ↦ 1 := by
    ext g; rw [Representation.char_trivial, Module.finrank_self, Nat.cast_one]
  rw [← h, character_mem_blockCharacters_iff, Representation.asAlgebraHom_trivial,
    augmentation_mapRingHom]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_smul]⟩
  simpa [Algebra.smul_def] using LinearMap.congr_fun h 1

section Local

variable {O G : Type*} [CommRing O] [IsLocalRing O] [HenselianRing O (maximalIdeal O)] [Group G]
  [Finite G]

variable (O G) in
/-- **The principal block over a Henselian local ring.** Exactly one block idempotent of `O[G]`
reduces to the principal block idempotent of `k[G]`, for `k` the residue field of `O`. -/
theorem existsUnique_isBlockIdempotent_centerMapRingHom_eq_principalBlockIdempotent :
    ∃! b : Subalgebra.center O O[G], IsBlockIdempotent b ∧
      centerMapRingHom G (residue O) b = principalBlockIdempotent (ResidueField O) G := by
  have h := bijOn_centerMapRingHom_isBlockIdempotent (G := G) _ residue_surjective
    (ker_residue (R := O))
  obtain ⟨b, hb, hbk⟩ := h.surjOn (isBlockIdempotent_principalBlockIdempotent (ResidueField O) G)
  exact ⟨b, ⟨hb, hbk⟩, fun b' hb' ↦ h.injOn hb'.1 hb (hb'.2.trans hbk.symm)⟩

/-- **The trivial character characterizes the principal block.** Let `O` be a Henselian local domain
with residue field `k`, contained in a field `K` of characteristic zero. The trivial character
belongs to a block of `O[G]` exactly when the block reduces to the principal block of `k[G]`. -/
theorem IsBlockIdempotent.one_mem_blockCharacters_iff_centerMapRingHom_eq {K : Type*} [Field K]
    [CharZero K] [Algebra O K] [FaithfulSMul O K] {b : Subalgebra.center O O[G]}
    (hb : IsBlockIdempotent b) :
    (fun _ ↦ 1 : G → K) ∈ blockCharacters K (b : O[G]) ↔
      centerMapRingHom G (residue O) b = principalBlockIdempotent (ResidueField O) G := by
  have hinj := FaithfulSMul.algebraMap_injective O K
  have := hinj.isDomain
  have hbk : IsBlockIdempotent (centerMapRingHom G (residue O) b) :=
    (bijOn_centerMapRingHom_isBlockIdempotent _ residue_surjective ker_residue).mapsTo hb
  rw [one_mem_blockCharacters_iff, map_eq_one_iff _ hinj, hbk.eq_principalBlockIdempotent_iff,
    centerAugmentation_apply, coe_centerMapRingHom, augmentation_mapRingHom]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have h01 := centerAugmentation_eq_zero_or_one hb.isIdempotentElem
  rw [centerAugmentation_apply] at h01
  exact h01.resolve_left fun h0 ↦ h (by simp [h0])

end Local

end TauCeti
