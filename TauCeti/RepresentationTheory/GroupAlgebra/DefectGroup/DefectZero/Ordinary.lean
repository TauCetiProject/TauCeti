/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Reduction
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.DefectZero.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.Orthogonality
import TauCeti.RepresentationTheory.Lattice
import TauCeti.RepresentationTheory.OfModule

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

* `TauCeti.IsBlockIdempotent.isDefectGroup_bot_iff_ordProj_dvd_finrank`: the criterion for a
  lattice, with the two directions
  `TauCeti.IsBlockIdempotent.isDefectGroup_bot_of_ordProj_dvd_finrank` and
  `TauCeti.IsBlockIdempotent.ordProj_dvd_finrank_of_isDefectGroup_bot`; the first does not need
  `O` Henselian.
* `TauCeti.IsBlockIdempotent.card_smul_eq_of_ordProj_dvd_finrank`: the block idempotent is `e_χ`,
  stated without division as `|G| b = χ(1) ∑_g χ(g⁻¹) g`.
* `Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`,
  `TauCeti.IsBlockIdempotent.nonempty_equiv_baseChange_of_ordProj_dvd_finrank`: over every field
  `F` with an `O`-algebra structure, `F ⊗_O L` is absolutely irreducible and the only irreducible
  representation in the block; `b` acts on it as the identity by
  `TauCeti.IsBlockIdempotent.asAlgebraHom_baseChange_eq_one`. For `F = k` these say that the
  irreducible representations of the block over `k` are those equivalent to `k ⊗_O L`, that is
  `IBr(B) = {χ⁰}`.
* `TauCeti.IsBlockIdempotent.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible`,
  `TauCeti.IsBlockIdempotent.nonempty_equiv_of_isDefectGroup_bot`: the criterion and
  `Irr(B) = {χ}` for representations over the fraction field `K`. The versions that start from
  `|G|_p ∣ χ(1)`,
  `TauCeti.IsBlockIdempotent.isDefectGroup_bot_of_ordProj_dvd_finrank_of_isAbsolutelyIrreducible`
  and `TauCeti.IsBlockIdempotent.nonempty_equiv_of_ordProj_dvd_finrank`, do not need `O` Henselian.
* `TauCeti.IsBlockIdempotent.isDefectGroup_bot_iff_exists_ordProj_dvd_of_scalarSchur`: if `K` splits
  `G`, a block has defect group `1` exactly when it contains an ordinary character `χ` with
  `|G|_p ∣ χ(1)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Theorem 9.6.1, p. 161.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze (2024),
  Corollary 2.9, p. 15.
-/

public section

open Module MonoidAlgebra
open LinearMap (toMatrix)
open TauCeti.Representation (characterSum characterSumCenter characterSumCenter_coe
  characterSum_coeff asAlgebraHom_characterSum)

namespace TauCeti

/-! ### The block idempotent of a character of defect zero -/

section Relations

variable {R G L : Type*} [CommRing R] [Group G] [Fintype G] [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : Basis ι R L} {c : R} {ρ : Representation R G L}

/-- `c ∑ g, χ(g⁻¹) g` is a relative trace from the trivial subgroup. -/
private theorem sum_conjRepresentation_eq_smul_characterSum
    (h : ρ.IsMatrixCoeffOrthogonal β c) (i : ι) :
    ∑ x, conjRepresentation R G x (∑ g, single g (c * (c * toMatrix β β (ρ g⁻¹) i i))) =
      c • characterSum ρ := by
  have key (g : G) : c * ∑ x, toMatrix β β (ρ (x⁻¹ * g * x)⁻¹) i i =
      LinearMap.trace R L (ρ g⁻¹) := by
    have hx (x : G) : toMatrix β β (ρ (x⁻¹ * g * x)⁻¹) i i =
        ∑ j, ∑ l, toMatrix β β (ρ g⁻¹) j l *
          (toMatrix β β (ρ x⁻¹) i j * toMatrix β β (ρ x) l i) := by
      have hρ : ρ (x⁻¹ * g * x)⁻¹ = ρ x⁻¹ * (ρ g⁻¹ * ρ x) := by
        rw [← map_mul ρ, ← map_mul ρ]
        exact congrArg ρ (by group)
      rw [hρ, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
    simp_rw [hx]
    rw [Finset.sum_comm, Finset.mul_sum, LinearMap.trace_eq_matrix_trace R β, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← Finset.mul_sum, mul_left_comm, h.mul_sum_toMatrix_mul i j j i]
      simp
    · intro l _ hl
      rw [← Finset.mul_sum, mul_left_comm, h.mul_sum_toMatrix_mul i j l i]
      simp [hl.symm]
    · simp
  have hcoeff (f : G → R) (g : G) : (∑ g, single g (f g) : MonoidAlgebra R G).coeff g = f g := by
    classical
    simp [coeff_sum, Finsupp.single_apply]
  ext g
  rw [coeff_smul_apply, characterSum_coeff, Representation.character, ← key g, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, coeff_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_conjRepresentation, hcoeff]

/-- **Primitivity of the idempotent of a character of defect zero**: `c ∑ g, χ(g⁻¹) g` is a block
idempotent when the matrix coefficients satisfy the orthogonality relations with constant `c`, over
a domain. -/
private theorem isBlockIdempotent_smul_characterSumCenter [IsDomain R] [Nonempty ι]
    (h : ρ.IsMatrixCoeffOrthogonal β c) :
    IsBlockIdempotent (c • characterSumCenter ρ) := by
  have hcoe : ((c • characterSumCenter ρ : Subalgebra.center R (MonoidAlgebra R G)) :
      MonoidAlgebra R G) = c • characterSum ρ := by
    rw [Subalgebra.coe_smul, characterSumCenter_coe]
  have : Module.Free R L := .of_basis β
  have : Nontrivial L := β.repr.toEquiv.nontrivial
  -- an element acting as the scalar `a` multiplies `c ∑ g, χ(g⁻¹) g` by `a`
  have hmul (f : Subalgebra.center R (MonoidAlgebra R G)) {a : R}
      (ha : ρ.asAlgebraHom f = a • 1) :
      f * (c • characterSumCenter ρ) = a • (c • characterSumCenter ρ) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hcoe, Subalgebra.coe_smul, hcoe, mul_smul_comm, smul_comm a c]
    congr 1
    ext g
    rw [ρ.mul_characterSum_coeff, ha, mul_smul_comm, mul_one, map_smul, coeff_smul_apply,
      characterSum_coeff, Representation.character]
  have hact := h.asAlgebraHom_smul_characterSum
  rw [← hcoe] at hact
  refine isPrimitiveIdempotent_of_eq_zero_or_eq ?_ (fun h0 ↦ ?_) fun f hf _ hfe ↦ ?_
  · rw [IsIdempotentElem, hmul _ (hact.trans (one_smul R _).symm), one_smul]
  · rw [h0, ZeroMemClass.coe_zero, map_zero] at hact
    exact one_ne_zero hact.symm
  · rw [← hfe]
    rcases Representation.asAlgebraHom_eq_zero_or_one_of_span_range_eq_top h.span_range_eq_top
      (hf.map (Subalgebra.val _)) f.property with h0 | h1
    · exact .inl ((hmul f (h0.trans (zero_smul R _).symm)).trans (zero_smul R _))
    · exact .inr ((hmul f (h1.trans (one_smul R _).symm)).trans (one_smul R _))

end Relations

/-! ### Defect zero through a lattice -/

section Main

open _root_.IsLocalRing

variable {O G L : Type*} [CommRing O] [IsLocalRing O] [Group G] [AddCommGroup L]
  [Module O L] [Module.Free O L] [Module.Finite O L] {ρ : Representation O G L} (K : Type*)
  [Field K] [CharZero K] [Algebra O K] [FaithfulSMul O K] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p]

include K in
/-- If `|G|_p ∣ χ(1)`, the orthogonality relations hold over `O` with the constant `χ(1) / |G|`. -/
private theorem exists_isMatrixCoeffOrthogonal [Fintype G]
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧
      ρ.IsMatrixCoeffOrthogonal (finBasis O L) c := by
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := (FaithfulSMul.algebraMap_injective O K).isDomain
  have : CharZero O := (algebraMap O K).charZero
  obtain ⟨c, hc⟩ := (exists_mul_natCast_eq_iff_ordProj_dvd (R := O) p Nat.card_pos.ne').2 h
  refine ⟨c, hc, ⟨fun i j l m ↦ FaithfulSMul.algebraMap_injective O K (mul_right_cancel₀ hG ?_)⟩⟩
  have hc' : algebraMap O K c * Nat.card G = finrank O L := by
    simpa using congrArg (algebraMap O K) hc
  have key := hρ.finrank_mul_sum_toMatrix_mul (Algebra.TensorProduct.basis K (finBasis O L)) i j l m
  rw [finrank_baseChange, ← hc'] at key
  simp only [Representation.baseChange_apply, LinearMap.toMatrix_baseChange, Matrix.map_apply,
    ← map_mul, ← map_sum] at key
  rw [map_mul, mul_right_comm, key]
  split_ifs <;> simp

namespace IsBlockIdempotent

variable {b : Subalgebra.center O (MonoidAlgebra O G)}

private theorem exists_isMatrixCoeffOrthogonal_and_eq [Fintype G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧
      ρ.IsMatrixCoeffOrthogonal (finBasis O L) c ∧
      b = c • characterSumCenter ρ := by
  obtain ⟨c, hc, hr⟩ := exists_isMatrixCoeffOrthogonal K hρ h
  have := (FaithfulSMul.algebraMap_injective O K).isDomain
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, by simpa using hρ.finrank_pos⟩⟩
  refine ⟨c, hc, hr, hb.eq_of_commute_of_mul_ne_zero
    (isBlockIdempotent_smul_characterSumCenter hr) (Commute.all _ _) fun h0 ↦ hbρ ?_⟩
  have h1 : ρ.asAlgebraHom (b * (c • characterSumCenter ρ) : Subalgebra.center O _) =
      ρ.asAlgebraHom (0 : Subalgebra.center O (MonoidAlgebra O G)) := by rw [h0]
  rwa [Subalgebra.coe_mul, map_mul, Subalgebra.coe_smul, characterSumCenter_coe,
    hr.asAlgebraHom_smul_characterSum, mul_one, ZeroMemClass.coe_zero, map_zero] at h1

omit [IsLocalRing O] [Module.Finite O L] [CharZero K] in
/-- A block idempotent acting nontrivially on a lattice `L` with `K ⊗_O L` absolutely irreducible
acts as the identity on every scalar extension of `L`. -/
theorem asAlgebraHom_baseChange_eq_one (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible) (hbρ : ρ.asAlgebraHom b ≠ 0)
    (A : Type*) [CommRing A] [Algebra O A] :
    (Representation.baseChange A ρ).asAlgebraHom (centerMapRingHom G (algebraMap O A) b) = 1 := by
  have hone : ρ.asAlgebraHom b = 1 := (Representation.asAlgebraHom_eq_zero_or_one_of_mem_center K hρ
    hb.isIdempotentElem_val b.property).resolve_left hbρ
  rw [coe_centerMapRingHom]
  refine (ρ.asAlgebraHom_baseChange_mapAlgHom (A := A) b).trans ?_
  rw [hone, Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]

/-- **The block idempotent of a character of defect zero.** Let `χ` be the character of an
absolutely irreducible representation with an `O`-form on which the block idempotent `b` of `O[G]`
acts nontrivially. If `|G|_p ∣ χ(1)`, then `b = (χ(1) / |G|) ∑ g, χ(g⁻¹) g`, stated without
division. -/
theorem card_smul_eq_of_ordProj_dvd_finrank [Fintype G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    Nat.card G • (b : MonoidAlgebra O G) =
      ∑ g, single g (finrank O L * LinearMap.trace O L (ρ g⁻¹)) := by
  obtain ⟨c, hc, -, hbc⟩ := hb.exists_isMatrixCoeffOrthogonal_and_eq K hρ hbρ h
  rw [hbc, Subalgebra.coe_smul, characterSumCenter_coe,
    TauCeti.Representation.characterSum_eq_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [smul_single, smul_single, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm _ c, hc,
    Representation.character]

/-- **Characters of degree divisible by `|G|_p` lie in blocks of defect zero.** Let `χ` be the
character of an absolutely irreducible representation with an `O`-form on which the block
idempotent `b` of `O[G]` acts nontrivially. If `|G|_p ∣ χ(1)`, then the reduction of `b` has defect
group `1` (Webb, Theorem 9.6.1, p. 161). -/
theorem isDefectGroup_bot_of_ordProj_dvd_finrank [Finite G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr, hbc⟩ := hb.exists_isMatrixCoeffOrthogonal_and_eq K hρ hbρ h
  have hbc' : centerMapRingHom G (residue O) b = algebraMap O (ResidueField O) c •
      characterSumCenter (Representation.baseChange (ResidueField O) ρ) := by
    rw [hbc, centerMapRingHom_smul, IsLocalRing.ResidueField.algebraMap_eq]
    refine congrArg (residue O c • ·) (Subtype.ext ?_)
    rw [coe_centerMapRingHom, characterSumCenter_coe, characterSumCenter_coe,
      ← ρ.mapRingHom_characterSum, IsLocalRing.ResidueField.algebraMap_eq]
  have hpos : 0 < finrank O L := by simpa using hρ.finrank_pos
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, hpos⟩⟩
  have hr' := hr.baseChange (ResidueField O)
  have hblock := isBlockIdempotent_smul_characterSumCenter hr'
  rw [hbc', hblock.isDefectGroup_bot_iff, Subalgebra.coe_smul, characterSumCenter_coe]
  exact ⟨_, sum_conjRepresentation_eq_smul_characterSum hr' ⟨0, hpos⟩⟩

/-- If the reduction of a block `b` of `O[G]` has defect group `1`, then `b = Tr_1^G(a)` for some
`a ∈ O[G]`. -/
private theorem exists_sum_conjRepresentation_eq [Fintype G] [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    ∃ a : MonoidAlgebra O G, ∑ g : G, conjRepresentation O G g a = b := by
  have hblock := (isBlockIdempotent_centerMapRingHom_iff (maximalIdeal O) residue_surjective
    ker_residue hb.isIdempotentElem).2 hb
  let z : conjInvariants O (⊤ : Subgroup G) := ⟨b, center_le_conjInvariants ⊤ b.property⟩
  have hzb : conjInvariantsMap (residue O) ⊤ z =
      ⟨centerMapRingHom G (residue O) b, center_le_conjInvariants ⊤ (Subtype.property _)⟩ :=
    Subtype.ext (by rw [coe_conjInvariantsMap, coe_centerMapRingHom])
  have hz : z ∈ relTraceIdeal O (le_top : (⊥ : Subgroup G) ≤ ⊤) :=
    ((isDefectGroup_conjInvariantsMap_iff_minimal residue_surjective
      (by rw [ker_residue, ringJacobson_eq_maximalIdeal])
      hb.isPrimitiveIdempotent_conjInvariants.isIdempotentElem
      (hzb ▸ hblock.isPrimitiveIdempotent_conjInvariants)).1 (hzb ▸ hD)).prop
  obtain ⟨a, ha⟩ := (mem_relTraceIdeal_iff le_top).1 hz
  exact ⟨a, (coe_relTrace_bot_top a).symm.trans (congrArg Subtype.val ha)⟩

/-- **Characters of blocks of defect zero have degree divisible by `|G|_p`.** Let `O` be a
Henselian local ring and `b` a block idempotent of `O[G]` whose reduction has defect group `1`. If
`b` acts nontrivially on an `O`-form of an absolutely irreducible representation of character `χ`,
then `|G|_p ∣ χ(1)`. -/
theorem ordProj_dvd_finrank_of_isDefectGroup_bot [Finite G] [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b) (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    ordProj[p] (Nat.card G) ∣ finrank O L := by
  let _ := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := hb.exists_sum_conjRepresentation_eq hD
  have hone : ρ.asAlgebraHom b = 1 :=
    (Representation.asAlgebraHom_eq_zero_or_one_of_mem_center K hρ hb.isIdempotentElem_val
      b.property).resolve_left hbρ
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
  refine (exists_mul_natCast_eq_iff_ordProj_dvd (R := O) p Nat.card_pos.ne').1
    ⟨LinearMap.trace O L (ρ.asAlgebraHom a),
      FaithfulSMul.algebraMap_injective O K ?_⟩
  rw [map_mul, map_natCast, map_natCast, mul_comm]
  exact hK.symm

/-- **Defect zero is read off from character degrees**, for a representation given by a lattice.
Let `O` be a Henselian local ring with residue field of characteristic `p`, and `χ` the character
of an absolutely irreducible representation with an `O`-form on which the block idempotent `b` of
`O[G]` acts nontrivially. The reduction of `b` has defect group `1` exactly when `|G|_p ∣ χ(1)`
(Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem isDefectGroup_bot_iff_ordProj_dvd_finrank [Finite G] [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b) (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ordProj[p] (Nat.card G) ∣ finrank O L :=
  ⟨hb.ordProj_dvd_finrank_of_isDefectGroup_bot K hρ hbρ,
    hb.isDefectGroup_bot_of_ordProj_dvd_finrank K hρ hbρ⟩

/-- **Every scalar extension of a lattice of defect zero is absolutely irreducible.** If
`K ⊗_O L` is absolutely irreducible, of dimension divisible by `|G|_p`, then so is `F ⊗_O L` for
every field `F` with an `O`-algebra structure, in particular for the residue field of `O`. -/
theorem _root_.Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank [Finite G]
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) (F : Type*) [Field F] [Algebra O F] :
    (Representation.baseChange F ρ).IsAbsolutelyIrreducible := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr⟩ := exists_isMatrixCoeffOrthogonal K hρ h
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, by simpa using hρ.finrank_pos⟩⟩
  exact (hr.baseChange F).isAbsolutelyIrreducible

/-- **A block of defect zero has one irreducible representation.** If the block idempotent `b` of
`O[G]` acts nontrivially on `L`, with `K ⊗_O L` absolutely irreducible of dimension divisible by
`|G|_p`, then for every field `F` with an `O`-algebra structure, every irreducible representation
of `G` over `F` on which `b` acts nontrivially is equivalent to `F ⊗_O L`. As `b` acts on `F ⊗_O L`
as the identity (`TauCeti.IsBlockIdempotent.asAlgebraHom_baseChange_eq_one`), this is
`IBr(B) = {χ⁰}` for the residue field of `O` (Webb, Theorem 9.6.1, p. 161). -/
theorem nonempty_equiv_baseChange_of_ordProj_dvd_finrank [Finite G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L)
    {F W : Type*} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {σ : Representation F G W} (hσ : σ.IsIrreducible)
    (hbσ : σ.asAlgebraHom (centerMapRingHom G (algebraMap O F) b) ≠ 0) :
    Nonempty (σ.Equiv (Representation.baseChange F ρ)) := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, -, hbc⟩ := hb.exists_isMatrixCoeffOrthogonal_and_eq K hρ hbρ h
  refine ((Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank K hρ h
    F).isIrreducible.nonempty_equiv_of_asAlgebraHom_characterSum_ne_zero hσ fun h0 ↦ hbσ ?_).map
      (·.symm)
  rw [coe_centerMapRingHom, hbc, Subalgebra.coe_smul, characterSumCenter_coe, mapRingHom_smul,
    ρ.mapRingHom_characterSum, map_smul, h0, smul_zero]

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
theorem isDefectGroup_bot_of_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
    (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (h : ordProj[p] (Nat.card G) ∣ finrank K V) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ := by
  obtain ⟨n, ρ, -, hρ, hbρ, hn⟩ := exists_lattice hχ hbχ
  exact hb.isDefectGroup_bot_of_ordProj_dvd_finrank K hρ hbρ (hn ▸ h)

/-- **Defect zero is read off from character degrees.** Let `O` be a Henselian local principal
ideal domain with residue field of characteristic `p` and fraction field `K` of characteristic `0`,
for instance a complete discrete valuation ring, and `χ` an absolutely irreducible representation
over `K` on which the block idempotent `b` of `O[G]` acts nontrivially. The reduction of `b` has
defect group `1` exactly when `|G|_p ∣ χ(1)` (Webb, Theorem 9.6.1, p. 161; Martínez,
Corollary 2.9, p. 15). -/
theorem isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b)
    (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ordProj[p] (Nat.card G) ∣ finrank K V := by
  refine ⟨fun hD ↦ ?_, hb.isDefectGroup_bot_of_ordProj_dvd_finrank_of_isAbsolutelyIrreducible hχ
    hbχ⟩
  obtain ⟨n, ρ, -, hρ, hbρ, hn⟩ := exists_lattice hχ hbχ
  exact hn ▸ hb.ordProj_dvd_finrank_of_isDefectGroup_bot K hρ hbρ hD

/-- **A character of degree divisible by `|G|_p` is alone in its block.** Let `O` be a local
principal ideal domain with residue field of characteristic `p` and fraction field `K` of
characteristic `0`. If the block idempotent `b` of `O[G]` acts nontrivially on the absolutely
irreducible representation `χ` over `K`, and `|G|_p ∣ χ(1)`, then every irreducible representation
over `K` on which `b` acts nontrivially is equivalent to `χ` (Webb, Theorem 9.6.1, p. 161). -/
theorem nonempty_equiv_of_ordProj_dvd_finrank (hb : IsBlockIdempotent b)
    (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (h : ordProj[p] (Nat.card G) ∣ finrank K V)
    {W : Type*} [AddCommGroup W] [Module K W] {ψ : Representation K G W} (hψ : ψ.IsIrreducible)
    (hbψ : ψ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    Nonempty (ψ.Equiv χ) := by
  obtain ⟨n, ρ, ⟨E⟩, hρ, hbρ, hn⟩ := exists_lattice hχ hbχ
  exact (hb.nonempty_equiv_baseChange_of_ordProj_dvd_finrank K hρ hbρ (hn ▸ h) hψ hbψ).map
    (·.trans E)

/-- **`Irr(B) = {χ}` for a block of defect zero.** Let `O` be a Henselian local principal ideal
domain. If the reduction of the block idempotent `b` of `O[G]` has defect group `1` and `b` acts
nontrivially on the absolutely irreducible representation `χ` over `K`, then every irreducible
representation over `K` on which `b` acts nontrivially is equivalent to `χ` (Webb, Theorem 9.6.1,
p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem nonempty_equiv_of_isDefectGroup_bot [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥)
    {W : Type*} [AddCommGroup W] [Module K W] {ψ : Representation K G W} (hψ : ψ.IsIrreducible)
    (hbψ : ψ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    Nonempty (ψ.Equiv χ) :=
  hb.nonempty_equiv_of_ordProj_dvd_finrank hχ hbχ
    ((hb.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible hχ hbχ).1 hD) hψ hbψ

/-- **Blocks of defect zero contain a character of degree divisible by `|G|_p`.** Let `O` be a
Henselian local principal ideal domain with residue field `k` of characteristic `p`, whose fraction
field `K`, of characteristic `0`, splits `G`. A block of `O[G]` has defect group `1` exactly when it
contains an ordinary irreducible character `χ` with `|G|_p ∣ χ(1)` (Webb, Theorem 9.6.1, p. 161;
Martínez, Corollary 2.9, p. 15). By `TauCeti.IsBlockIdempotent.nonempty_equiv_of_isDefectGroup_bot`
that character is then the only one in the block. -/
theorem isDefectGroup_bot_iff_exists_ordProj_dvd_of_scalarSchur [HenselianRing O (maximalIdeal O)]
    (hK : ∀ V : FDRep K G, Simple V → finrank K (V ⟶ V) = 1) (hb : IsBlockIdempotent b) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ∃ (n : ℕ) (χ : Representation K G (Fin n → K)), χ.IsIrreducible ∧
          χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0 ∧
            ordProj[p] (Nat.card G) ∣ n := by
  constructor
  · intro hD
    obtain ⟨n, χ, hχ, hbχ⟩ := Representation.exists_isIrreducible_asAlgebraHom_ne_zero
      (hb.isIdempotentElem.map (centerMapRingHom G (algebraMap O K)) |>.map (Subalgebra.val _))
      (by
        intro h0
        refine hb.ne_zero (Subtype.ext (mapRingHom_injective
          (IsFractionRing.injective O K) ?_))
        simpa using h0)
    refine ⟨n, χ, hχ, hbχ, ?_⟩
    simpa using (hb.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      (hχ.isAbsolutelyIrreducible_of_scalarSchur hK) hbχ).1 hD
  · rintro ⟨n, χ, hχ, hbχ, h⟩
    exact (hb.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      (hχ.isAbsolutelyIrreducible_of_scalarSchur hK) hbχ).2 (by simpa using h)

end IsBlockIdempotent

end Ordinary

end TauCeti
