/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.SimpleModules
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Reduction
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Block.CharacterSum
import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.DefectZero.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.Orthogonality
import TauCeti.RepresentationTheory.Irreducible.CentralIdempotent
import TauCeti.RepresentationTheory.Lattice

/-!
# Ordinary characters of blocks of defect zero

Let `O` be a local ring with residue field `k` of characteristic `p`, embedded in a field `K` of
characteristic `0`, and `G` a finite group. A block idempotent `b` of `O[G]` contains the character
`χ` of an absolutely irreducible representation over `K` when `b` acts on it nontrivially, hence as
the identity. If `O` is Henselian, the reduction of `b` in `k[G]` is a block, and it has defect
group `1` exactly when `|G|_p ∣ χ(1)`; then `χ` is the only ordinary character of the block, and the
reduction of a lattice affording `χ` is its only irreducible representation over `k` (Webb, Theorem
9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). Here `|G|_p`, the `p`-part of `|G|`, is
`ordProj[p] (Nat.card G)`.

The representation is given first by a `G`-stable `O`-lattice `L`, a representation `ρ` on a finite
free `O`-module with `K ⊗_O L` absolutely irreducible. If `|G|_p ∣ χ(1)`, then `c = χ(1) / |G|`
lies in `O`, and so does the idempotent `e_χ = c ∑_g χ(g⁻¹) g` of `χ`. The orthogonality relations
of the matrix coefficients of `ρ` hold over `O` with the constant `c`, hence after every scalar
extension, and they give everything:

* `e_χ` acts on `L` as the identity, and `x e_χ = c ∑_g tr(ρ(g⁻¹) ρ(x)) g` for `x ∈ O[G]`, so a
  central idempotent `f` with `f e_χ = f`, which acts on `L` as `0` or `1`, is `0` or `e_χ`. So
  `e_χ` is a block idempotent, equal to `b`.
* `e_χ = Tr_1^G(a)` for `a = c² ∑_g ρ(g⁻¹)ᵢᵢ g`, so the reduction of `b` has defect group `1`.
* For every field `F` over `O`, the matrix coefficients of `F ⊗_O L` span all matrices, so
  `F ⊗_O L` is absolutely irreducible, and an irreducible representation of `F[G]` on which `e_χ`
  is not zero receives a nonzero map from it. This holds for `F = K` and for `F = k`.

Conversely, if the reduction of `b` has defect group `1`, then `b = Tr_1^G(a)` with `a ∈ O[G]`, so
`1 = ∑_g ρ(g) ρ(a) ρ(g)⁻¹` on `L`, and comparing traces `χ(1) = |G| tr(ρ(a))` with
`tr(ρ(a)) ∈ O`, that is `|G|_p ∣ χ(1)`.

For a principal ideal domain `O` with fraction field `K` every representation over `K` has a stable
lattice, which gives the statements for representations over `K`.

## Main results

* `Representation.exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank` and
  `Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`: for a lattice of rank
  divisible by the `p`-part of `|G|`, with absolutely irreducible generic fibre, the orthogonality
  relations hold over the local ring, and every extension of scalars to a field is absolutely
  irreducible.

The following are in the namespace `TauCeti.IsBlockIdempotent`. The theorems about a lattice,
which assume `K ⊗_O L` absolutely irreducible, name this hypothesis
`_of_isAbsolutelyIrreducible_baseChange`, and those about a representation over `K` name it
`_of_isAbsolutelyIrreducible`.

* The criterion for a lattice is
  `isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible_baseChange`
  with the two directions
  `isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`
  and
  `ordProj_dvd_finrank_of_isAbsolutelyIrreducible_baseChange_of_isDefectGroup_centerMapRingHom_bot`;
  the first does not need `O` Henselian.
* `card_smul_eq_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`: the block idempotent
  is `e_χ`, stated without division as `|G| b = χ(1) ∑_g χ(g⁻¹) g`.
* `nonempty_equiv_baseChange_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`: over
  every field `F` with an `O`-algebra structure, `F ⊗_O L` is the only irreducible representation in
  the block. It is absolutely irreducible by
  `Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`.
* `blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`:
  the same for the set `TauCeti.blockSimpleClasses F b` of the simple modules of the block over `F`,
  whose only element is the class of `F ⊗_O L`. For `F = k` this is `IBr(B) = {χ⁰}`.
* For representations over the fraction field `K`, the criterion and `Irr(B) = {χ}` are
  `isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible`,
  `nonempty_equiv_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot` and
  `blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot`
  (the last for the set of simple modules). The versions that start from `|G|_p ∣ χ(1)`,
  `isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank`,
  `nonempty_equiv_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank` and
  `blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank`, do not need
  `O` Henselian.
* For the set `TauCeti.blockCharacters K b` of characters, `Irr(B) = {χ}` is
  `blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot`,
  and `blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank` when
  `|G|_p ∣ χ(1)`, for `O` not necessarily Henselian.
* `isDefectGroup_centerMapRingHom_bot_iff_exists_ordProj_dvd_of_scalarSchur`: if `K` splits `G`, a
  block has defect group `1` exactly when it contains an ordinary character `χ` with `|G|_p ∣ χ(1)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Theorem 9.6.1, p. 161.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze (2024),
  Corollary 2.9, p. 15.
-/

public section

open Module MonoidAlgebra
open TauCeti.Representation (characterSum characterSumCenter characterSumCenter_coe)

namespace Representation

/-! ### Orthogonality over a local ring -/

section DefectZero

variable {O G L : Type*} [CommRing O] [IsLocalRing O] [Group G] [AddCommGroup L] [Module O L]
  {ρ : Representation O G L} (K : Type*) [Field K] [CharZero K] [Algebra O K] [FaithfulSMul O K]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]

include K in
/-- **Orthogonality over a local ring for a character of defect zero.** Let `O` be a local ring with
residue field of characteristic `p`, embedded in a field `K` of characteristic `0`, and `ρ` a
representation of `G` on a free `O`-module `L` of rank `n` with `K ⊗_O L` absolutely irreducible. If
the `p`-part of `|G|` divides `n`, then `n / |G|` is an element `c` of `O`, and the matrix
coefficients of `ρ` satisfy the orthogonality relations over `O` with constant `c`. -/
theorem exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank [Fintype G] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (β : Basis ι O L) (hρ : (baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧ ρ.IsMatrixCoefficientOrthogonal β c := by
  have : Module.Free O L := .of_basis β
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := (FaithfulSMul.algebraMap_injective O K).isDomain
  have : CharZero O := (algebraMap O K).charZero
  obtain ⟨c, hc⟩ :=
    (IsLocalRing.natCast_dvd_natCast_iff_ordProj_dvd (R := O) p Nat.card_pos.ne').2 h
  refine ⟨c, by rw [hc, mul_comm], .of_baseChange (FaithfulSMul.algebraMap_injective O K) ?_⟩
  have hc' : algebraMap O K c = finrank O L / Nat.card G := by
    rw [eq_div_iff hG, mul_comm]
    simpa using (congrArg (algebraMap O K) hc).symm
  have := hρ.isMatrixCoefficientOrthogonal (Algebra.TensorProduct.basis K β) hG
  rwa [finrank_baseChange, ← hc'] at this

/-- **Every scalar extension of a lattice of defect zero is absolutely irreducible.** Let `O` be a
local ring with residue field of characteristic `p`, embedded in a field `K` of characteristic `0`.
If `K ⊗_O L` is absolutely irreducible, of dimension divisible by the `p`-part of `|G|`, then so is
`F ⊗_O L` for every field `F` with an `O`-algebra structure, in particular for the residue field of
`O`. -/
theorem isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank [Finite G] [Module.Free O L]
    [Module.Finite O L] (hρ : (baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) (F : Type*) [Field F] [Algebra O F] :
    (baseChange F ρ).IsAbsolutelyIrreducible := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr⟩ :=
    exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank K (finBasis O L) hρ h
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, by simpa using hρ.finrank_pos⟩⟩
  exact (hr.baseChange F).isAbsolutelyIrreducible

end DefectZero

end Representation

namespace TauCeti

/-! ### Defect zero through a lattice -/

section Main

open _root_.IsLocalRing CategoryTheory

variable {O G L : Type*} [CommRing O] [IsLocalRing O] [Group G] [AddCommGroup L]
  [Module O L] [Module.Free O L] [Module.Finite O L] {ρ : Representation O G L} (K : Type*)
  [Field K] [CharZero K] [Algebra O K] [FaithfulSMul O K] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p]

namespace IsBlockIdempotent

variable {b : Subalgebra.center O (MonoidAlgebra O G)}

private theorem exists_isMatrixCoefficientOrthogonal_and_eq [Fintype G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧
      ρ.IsMatrixCoefficientOrthogonal (finBasis O L) c ∧
      b = c • characterSumCenter ρ := by
  obtain ⟨c, hc, hr⟩ :=
    Representation.exists_isMatrixCoefficientOrthogonal_of_ordProj_dvd_finrank K (finBasis O L) hρ h
  have := (FaithfulSMul.algebraMap_injective O K).isDomain
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, by simpa using hρ.finrank_pos⟩⟩
  refine ⟨c, hc, hr, hb.eq_of_commute_of_mul_ne_zero
    hr.isBlockIdempotent_smul_characterSumCenter (Commute.all _ _) fun h0 ↦ hbρ ?_⟩
  have h1 : ρ.asAlgebraHom (b * (c • characterSumCenter ρ) : Subalgebra.center O _) =
      ρ.asAlgebraHom (0 : Subalgebra.center O (MonoidAlgebra O G)) := by rw [h0]
  rwa [Subalgebra.coe_mul, map_mul, Subalgebra.coe_smul, characterSumCenter_coe,
    hr.asAlgebraHom_smul_characterSum, mul_one, ZeroMemClass.coe_zero, map_zero] at h1

/-- **The block idempotent of a character of defect zero.** Let `χ` be the character of an
absolutely irreducible representation with an `O`-form on which the block idempotent `b` of `O[G]`
acts nontrivially. If `|G|_p ∣ χ(1)`, then `b = (χ(1) / |G|) ∑ g, χ(g⁻¹) g`, stated without
division. -/
theorem card_smul_eq_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank [Fintype G]
    (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    Nat.card G • (b : MonoidAlgebra O G) = finrank O L • characterSum ρ := by
  obtain ⟨c, hc, -, hbc⟩ := hb.exists_isMatrixCoefficientOrthogonal_and_eq K hρ hbρ h
  rw [hbc, Subalgebra.coe_smul, characterSumCenter_coe, ← Nat.cast_smul_eq_nsmul O,
    ← Nat.cast_smul_eq_nsmul O, smul_smul, mul_comm, hc]

/-- **Characters of degree divisible by `|G|_p` lie in blocks of defect zero.** Let `χ` be the
character of an absolutely irreducible representation with an `O`-form on which the block
idempotent `b` of `O[G]` acts nontrivially. If `|G|_p ∣ χ(1)`, then the reduction of `b` has defect
group `1` (Webb, Theorem 9.6.1, p. 161). -/
theorem
    isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank
    [Finite G]
    (hb : IsBlockIdempotent b) (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr, hbc⟩ := hb.exists_isMatrixCoefficientOrthogonal_and_eq K hρ hbρ h
  have hbc' : centerMapRingHom G (residue O) b = algebraMap O (ResidueField O) c •
      characterSumCenter (Representation.baseChange (ResidueField O) ρ) := by
    rw [← IsLocalRing.ResidueField.algebraMap_eq, hbc, centerMapRingHom_smul,
      ρ.centerMapRingHom_characterSumCenter]
  have hpos : 0 < finrank O L := by simpa using hρ.finrank_pos
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, hpos⟩⟩
  have hr' := hr.baseChange (ResidueField O)
  have hblock := hr'.isBlockIdempotent_smul_characterSumCenter
  rw [hbc', hblock.isDefectGroup_bot_iff, Subalgebra.coe_smul, characterSumCenter_coe]
  exact ⟨_, hr'.sum_conjRepresentation_eq_smul_characterSum ⟨0, hpos⟩⟩

/-- **Characters of blocks of defect zero have degree divisible by `|G|_p`.** Let `O` be a
Henselian local ring and `b` a block idempotent of `O[G]` whose reduction has defect group `1`. If
`b` acts nontrivially on an `O`-form of an absolutely irreducible representation of character `χ`,
then `|G|_p ∣ χ(1)`. -/
theorem
    ordProj_dvd_finrank_of_isAbsolutelyIrreducible_baseChange_of_isDefectGroup_centerMapRingHom_bot
    [Finite G]
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    ordProj[p] (Nat.card G) ∣ finrank O L := by
  let _ := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := (hb.isDefectGroup_centerMapRingHom_bot_iff (maximalIdeal O) residue_surjective
    ker_residue).1 hD
  have hone : ρ.asAlgebraHom b = 1 :=
    (Representation.asAlgebraHom_eq_zero_or_eq_one_of_isAbsolutelyIrreducible_baseChange K hρ
      hb.isIdempotentElem_val b.property).resolve_left hbρ
  have hsum : ∑ g, ρ g * ρ.asAlgebraHom a * ρ g⁻¹ = 1 := by
    rw [← hone, ← ha, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [conjRepresentation_apply_eq_mul, map_mul, map_mul, Representation.asAlgebraHom_of,
      Representation.asAlgebraHom_of]
  have key := hρ.finrank_smul_sum_conj ((ρ.asAlgebraHom a).baseChange K)
  have hsum' : ∑ g, Representation.baseChange K ρ g *
      (ρ.asAlgebraHom a).baseChange K *
        Representation.baseChange K ρ g⁻¹ = 1 := by
    have h' := congrArg (LinearMap.baseChangeHom O K L L) hsum
    rw [map_sum] at h'
    simpa only [LinearMap.baseChangeHom_apply, LinearMap.baseChange_mul, LinearMap.baseChange_one,
      Representation.baseChange_apply] using h'
  have := hρ.isIrreducible.nontrivial
  rw [hsum', finrank_baseChange, LinearMap.trace_baseChange] at key
  have hK := smul_left_injective K (M := End K (TensorProduct O K L)) one_ne_zero key
  have := (FaithfulSMul.algebraMap_injective O K).isDomain
  have : CharZero O := (algebraMap O K).charZero
  refine (natCast_dvd_natCast_iff_ordProj_dvd (R := O) p Nat.card_pos.ne').1
    ⟨LinearMap.trace O L (ρ.asAlgebraHom a), FaithfulSMul.algebraMap_injective O K ?_⟩
  rw [map_mul, map_natCast, map_natCast]
  exact hK

/-- **Defect zero is read off from character degrees**, for a representation given by a lattice.
Let `O` be a Henselian local ring with residue field of characteristic `p`, and `χ` the character
of an absolutely irreducible representation with an `O`-form on which the block idempotent `b` of
`O[G]` acts nontrivially. The reduction of `b` has defect group `1` exactly when `|G|_p ∣ χ(1)`
(Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem
    isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible_baseChange
    [Finite G]
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ordProj[p] (Nat.card G) ∣ finrank O L :=
  ⟨ordProj_dvd_finrank_of_isAbsolutelyIrreducible_baseChange_of_isDefectGroup_centerMapRingHom_bot
      K hb hρ hbρ,
    isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank
      K hb hρ hbρ⟩

/-- **A block of defect zero has one irreducible representation.** If the block idempotent `b` of
`O[G]` acts nontrivially on `L`, with `K ⊗_O L` absolutely irreducible of dimension divisible by
`|G|_p`, then for every field `F` with an `O`-algebra structure, every irreducible representation
of `G` over `F` on which `b` acts nontrivially is equivalent to `F ⊗_O L` (Webb, Theorem 9.6.1,
p. 161). See
`blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank` for
the set of the simple modules of the block. -/
theorem nonempty_equiv_baseChange_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank
    [Finite G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L)
    {F W : Type*} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {σ : Representation F G W} (hσ : σ.IsIrreducible)
    (hbσ : σ.asAlgebraHom (centerMapRingHom G (algebraMap O F) b) ≠ 0) :
    Nonempty (σ.Equiv (Representation.baseChange F ρ)) := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, -, hbc⟩ := hb.exists_isMatrixCoefficientOrthogonal_and_eq K hρ hbρ h
  refine ((Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank K hρ h
    F).isIrreducible.nonempty_equiv_of_asAlgebraHom_characterSum_ne_zero hσ fun h0 ↦ hbσ ?_).map
      (·.symm)
  rw [hbc, centerMapRingHom_smul, ρ.centerMapRingHom_characterSumCenter, Subalgebra.coe_smul,
    characterSumCenter_coe, map_smul, h0, smul_zero]

/-- **`IBr(B) = {χ⁰}` for a block of defect zero.** If the block idempotent `b` of `O[G]` acts
nontrivially on `L`, with `K ⊗_O L` absolutely irreducible of dimension divisible by `|G|_p`, then
for every field `F` with an `O`-algebra structure, the class of `F ⊗_O L` is the only element of the
set `TauCeti.blockSimpleClasses F b` of the simple modules of the block over `F`. Here `F ⊗_O L` is
given as a simple object `X` of `FDRep F G`. For `F` the residue field of `O` the set is `IBr(B)`,
also of the reduction of `b` by `TauCeti.blockSimpleClasses_centerMapRingHom` (Webb, Theorem 9.6.1,
p. 161). -/
theorem
    blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank
    [Finite G]
    (hb : IsBlockIdempotent b) (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L)
    {F : Type*} [Field F] [Algebra O F] {X : FDRep F G} [Simple X]
    (E : Representation.Equiv X.ρ (Representation.baseChange F ρ)) :
    blockSimpleClasses F (b : MonoidAlgebra O G) = {SimpleFDRepClasses.mk X} := by
  ext c
  induction c using SimpleFDRepClasses.ind with
  | h Y hY =>
    rw [Set.mem_singleton_iff, SimpleFDRepClasses.mk_eq_mk_iff]
    refine ⟨fun hbY ↦ ?_, fun ⟨i⟩ ↦ ?_⟩
    · obtain ⟨E'⟩ :=
        nonempty_equiv_baseChange_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank K hb
          hρ hbρ h
        (FDRep.isIrreducible_of_simple Y) (asAlgebraHom_ne_zero_of_mk_mem_blockSimpleClasses hbY)
      exact ⟨(E'.trans E.symm).toLinearEquiv.toFDRepIso fun g x ↦
        (E'.trans E.symm).toIntertwiningMap.isIntertwining _ _ g x⟩
    · let E' := (FDRep.isoToEquiv i).trans E
      rw [mk_mem_blockSimpleClasses_iff,
        ← map_eq_one_iff _ (E'.toLinearEquiv.conjAlgEquiv F).injective,
        E'.conjAlgEquiv_asAlgebraHom]
      exact Representation.asAlgebraHom_baseChange_mapRingHom_eq_one K hρ hb.isIdempotentElem_val
        b.property hbρ F

end IsBlockIdempotent

end Main

/-! ### Ordinary characters -/

section Ordinary

open _root_.IsLocalRing CategoryTheory

variable {O K G V : Type*} [CommRing O] [IsLocalRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] {χ : Representation K G V} {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p]

namespace IsBlockIdempotent

variable {b : Subalgebra.center O (MonoidAlgebra O G)}

omit [CharZero K] in
/-- An absolutely irreducible representation over `K` on which `b` acts nontrivially is the base
change of a representation over `O` of the same rank, on which `b` acts nontrivially. -/
private theorem exists_lattice (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    ∃ (n : ℕ) (ρ : Representation O G (Fin n → O)),
      Nonempty ((Representation.baseChange K ρ).Equiv χ) ∧
        (Representation.baseChange K ρ).IsAbsolutelyIrreducible ∧ ρ.asAlgebraHom b ≠ 0 ∧
          finrank O (Fin n → O) = finrank K V := by
  have := hχ.finiteDimensional
  obtain ⟨n, ρ, ⟨E⟩⟩ := χ.exists_nonempty_equiv_baseChange O
  rw [coe_centerMapRingHom] at hbχ
  exact ⟨n, ρ, ⟨E⟩, E.isAbsolutelyIrreducible_iff.2 hχ, E.asAlgebraHom_ne_zero_of_baseChange hbχ,
    by rw [← E.toLinearEquiv.finrank_eq, finrank_baseChange]⟩

/-- **Characters of degree divisible by `|G|_p` lie in blocks of defect zero.** Let `O` be a local
principal ideal domain with residue field of characteristic `p` and fraction field `K` of
characteristic `0`, and `χ` an absolutely irreducible representation over `K` on which the block
idempotent `b` of `O[G]` acts nontrivially. If `|G|_p ∣ χ(1)`, then the reduction of `b` has defect
group `1` (Webb, Theorem 9.6.1, p. 161). -/
theorem isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank
    (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (h : ordProj[p] (Nat.card G) ∣ finrank K V) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ := by
  obtain ⟨n, ρ, -, hρ, hbρ, hn⟩ := exists_lattice hχ hbχ
  exact
    isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank
      K hb hρ hbρ (hn ▸ h)

/-- **Defect zero is read off from character degrees.** Let `O` be a Henselian local principal
ideal domain with residue field of characteristic `p` and fraction field `K` of characteristic `0`,
for instance a complete discrete valuation ring, and `χ` an absolutely irreducible representation
over `K` on which the block idempotent `b` of `O[G]` acts nontrivially. The reduction of `b` has
defect group `1` exactly when `|G|_p ∣ χ(1)` (Webb, Theorem 9.6.1, p. 161; Martínez,
Corollary 2.9, p. 15). -/
theorem isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b)
    (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ordProj[p] (Nat.card G) ∣ finrank K V := by
  refine ⟨fun hD ↦ ?_,
    hb.isDefectGroup_centerMapRingHom_bot_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank hχ hbχ⟩
  obtain ⟨n, ρ, -, hρ, hbρ, hn⟩ := exists_lattice hχ hbχ
  exact hn ▸
    ordProj_dvd_finrank_of_isAbsolutelyIrreducible_baseChange_of_isDefectGroup_centerMapRingHom_bot
      K hb hρ hbρ hD

/-- **A character of degree divisible by `|G|_p` is alone in its block.** Let `O` be a local
principal ideal domain with residue field of characteristic `p` and fraction field `K` of
characteristic `0`. If the block idempotent `b` of `O[G]` acts nontrivially on the absolutely
irreducible representation `χ` over `K`, and `|G|_p ∣ χ(1)`, then every irreducible representation
over `K` on which `b` acts nontrivially is equivalent to `χ` (Webb, Theorem 9.6.1, p. 161). -/
theorem nonempty_equiv_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank (hb : IsBlockIdempotent b)
    (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (h : ordProj[p] (Nat.card G) ∣ finrank K V)
    {W : Type*} [AddCommGroup W] [Module K W] {ψ : Representation K G W} (hψ : ψ.IsIrreducible)
    (hbψ : ψ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    Nonempty (ψ.Equiv χ) := by
  obtain ⟨n, ρ, ⟨E⟩, hρ, hbρ, hn⟩ := exists_lattice hχ hbχ
  exact (nonempty_equiv_baseChange_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank K hb
    hρ hbρ (hn ▸ h) hψ hbψ).map (·.trans E)

/-- **`Irr(B) = {χ}` for a block of defect zero.** Let `O` be a Henselian local principal ideal
domain. If the reduction of the block idempotent `b` of `O[G]` has defect group `1` and `b` acts
nontrivially on the absolutely irreducible representation `χ` over `K`, then every irreducible
representation over `K` on which `b` acts nontrivially is equivalent to `χ` (Webb, Theorem 9.6.1,
p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem nonempty_equiv_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥)
    {W : Type*} [AddCommGroup W] [Module K W] {ψ : Representation K G W} (hψ : ψ.IsIrreducible)
    (hbψ : ψ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    Nonempty (ψ.Equiv χ) :=
  hb.nonempty_equiv_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank hχ hbχ
    ((hb.isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      hχ hbχ).1 hD) hψ hbψ

/-- **A character of degree divisible by `|G|_p` is alone in its block**, for the set
`TauCeti.blockSimpleClasses K b` of the simple modules of the block over `K`. Let `O` be a local
principal ideal domain with residue field of characteristic `p` and fraction field `K` of
characteristic `0`. If the absolutely irreducible representation `X` over `K` lies in the block of
the idempotent `b` of `O[G]`, and `|G|_p ∣ dim X`, then the class of `X` is the only element of the
set (Webb, Theorem 9.6.1, p. 161). -/
theorem blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank
    (hb : IsBlockIdempotent b) {X : FDRep K G} [Simple X]
    (hX : Representation.IsAbsolutelyIrreducible X.ρ)
    (hbX : SimpleFDRepClasses.mk X ∈ blockSimpleClasses K (b : MonoidAlgebra O G))
    (h : ordProj[p] (Nat.card G) ∣ finrank K X) :
    blockSimpleClasses K (b : MonoidAlgebra O G) = {SimpleFDRepClasses.mk X} := by
  obtain ⟨n, ρ, ⟨E⟩, hρ, hbρ, hn⟩ := exists_lattice hX
    (asAlgebraHom_ne_zero_of_mk_mem_blockSimpleClasses hbX)
  exact blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank
    K hb hρ hbρ (hn ▸ h) E.symm

/-- **`Irr(B) = {χ}` for a block of defect zero**, for the set `TauCeti.blockSimpleClasses K b` of
the simple modules of the block over `K`. Let `O` be a Henselian local principal ideal domain. If
the reduction of the block idempotent `b` of `O[G]` has defect group `1` and the absolutely
irreducible representation `X` over `K` lies in the block, then the class of `X` is the only element
of the set (Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem
    blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b) {X : FDRep K G} [Simple X]
    (hX : Representation.IsAbsolutelyIrreducible X.ρ)
    (hbX : SimpleFDRepClasses.mk X ∈ blockSimpleClasses K (b : MonoidAlgebra O G))
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    blockSimpleClasses K (b : MonoidAlgebra O G) = {SimpleFDRepClasses.mk X} :=
  hb.blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank hX hbX
    ((hb.isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      hX (asAlgebraHom_ne_zero_of_mk_mem_blockSimpleClasses hbX)).1 hD)

/-- **A character of degree divisible by `|G|_p` is alone in its block**, for the set
`TauCeti.blockCharacters K b` of the characters of the block. Let `O` be a local principal ideal
domain with residue field of characteristic `p` and fraction field `K` of characteristic `0`. If the
block idempotent `b` of `O[G]` acts nontrivially on the absolutely irreducible representation `χ`
over `K`, and `|G|_p ∣ χ(1)`, then the character of `χ` is the only element of the set (Webb,
Theorem 9.6.1, p. 161). -/
theorem blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank
    (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (h : ordProj[p] (Nat.card G) ∣ finrank K V) :
    blockCharacters K (b : MonoidAlgebra O G) = {χ.character} := by
  have := hχ.finiteDimensional
  have := hχ.isIrreducible
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ?_)
  · intro θ hθ
    obtain ⟨n, ψ, hψ, rfl, hbψ⟩ := mem_blockCharacters_iff.1 hθ
    have := hψ.nontrivial
    rw [← coe_centerMapRingHom] at hbψ
    obtain ⟨E⟩ := hb.nonempty_equiv_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank hχ hbχ h hψ
      (hbψ.trans_ne one_ne_zero)
    exact Representation.char_iso E
  · rw [character_mem_blockCharacters_iff, ← coe_centerMapRingHom]
    exact (hχ.isIrreducible.asAlgebraHom_eq_zero_or_eq_one (centerMapRingHom G _ b).property
      ((hb.isIdempotentElem.map _).map (Subalgebra.val _))).resolve_left hbχ

/-- **`Irr(B) = {χ}` for a block of defect zero**, for the set `TauCeti.blockCharacters K b` of the
characters of the block. Let `O` be a Henselian local principal ideal domain. If the reduction of
the block idempotent `b` of `O[G]` has defect group `1` and `b` acts nontrivially on the absolutely
irreducible representation `χ` over `K`, then the character of `χ` is the only element of the set
(Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem
    blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    blockCharacters K (b : MonoidAlgebra O G) = {χ.character} :=
  hb.blockCharacters_eq_singleton_of_isAbsolutelyIrreducible_of_ordProj_dvd_finrank hχ hbχ
    ((hb.isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      hχ hbχ).1 hD)

/-- **Blocks of defect zero contain a character of degree divisible by `|G|_p`.** Let `O` be a
Henselian local principal ideal domain with residue field `k` of characteristic `p`, whose fraction
field `K`, of characteristic `0`, splits `G`. A block of `O[G]` has defect group `1` exactly when it
contains an ordinary irreducible character `χ` with `|G|_p ∣ χ(1)`, that is when the set
`TauCeti.blockSimpleClasses K b` of its simple modules over `K` contains the class of an `X` with
`|G|_p ∣ dim X` (Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). By
`blockSimpleClasses_eq_singleton_of_isAbsolutelyIrreducible_of_isDefectGroup_centerMapRingHom_bot`
that class is then the only one in the set. -/
theorem isDefectGroup_centerMapRingHom_bot_iff_exists_ordProj_dvd_of_scalarSchur
    [HenselianRing O (maximalIdeal O)]
    (hK : ∀ V : FDRep K G, Simple V → finrank K (V ⟶ V) = 1) (hb : IsBlockIdempotent b) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ∃ (X : FDRep K G) (_ : Simple X),
          SimpleFDRepClasses.mk X ∈ blockSimpleClasses K (b : MonoidAlgebra O G) ∧
            ordProj[p] (Nat.card G) ∣ finrank K X := by
  have key (X : FDRep K G) [Simple X]
      (hbX : SimpleFDRepClasses.mk X ∈ blockSimpleClasses K (b : MonoidAlgebra O G)) :=
    hb.isDefectGroup_centerMapRingHom_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      (p := p) ((FDRep.isIrreducible_of_simple X).isAbsolutelyIrreducible_of_scalarSchur hK)
      (asAlgebraHom_ne_zero_of_mk_mem_blockSimpleClasses hbX)
  refine ⟨fun hD ↦ ?_, fun ⟨X, _, hbX, h⟩ ↦ (key X hbX).2 h⟩
  have h0 : centerMapRingHom G (algebraMap O K) b ≠ 0 := fun h0 ↦
    hb.ne_zero (Subtype.ext (mapRingHom_injective (IsFractionRing.injective O K)
      (by simpa using congrArg Subtype.val h0)))
  obtain ⟨c, hc⟩ := blockSimpleClasses_nonempty (hb.isIdempotentElem.map _) h0
  rw [blockSimpleClasses_centerMapRingHom] at hc
  induction c using SimpleFDRepClasses.ind with
  | h X hX => exact ⟨X, hX, hc, (key X hc).1 hD⟩

end IsBlockIdempotent

end Ordinary

end TauCeti
