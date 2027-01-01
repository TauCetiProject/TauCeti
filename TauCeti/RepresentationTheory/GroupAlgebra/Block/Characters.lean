/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.IndecomposableModule
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule.Indecomposable
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Annihilator
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Split
import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RepresentationTheory.GroupAlgebra.Block.SimpleModules
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence
import TauCeti.RepresentationTheory.Irreducible.CentralIdempotent
import TauCeti.RepresentationTheory.Semisimple

/-!
# The ordinary characters of a block

Let `O` be a commutative ring, `K` a field that is an `O`-algebra and `G` a group. For an element
`b` of the group algebra `O[G]`, `TauCeti.blockCharacters K b` is the set of characters `G → K` of
the irreducible representations of `G` on coordinate spaces `Fin n → K` on which the image of `b`
in `K[G]` acts as the identity. In a `p`-modular system `(K, O, k)`, where `O` is a complete
discrete valuation ring with fraction field `K` of characteristic zero, and for a block idempotent
`e_B` of `O[G]`, this is the set `Irr(B)` of the irreducible `K`-valued characters of the block `B`.

A central idempotent acts on an irreducible representation as `0` or as `1`, so for a central
idempotent `b` and `K` of characteristic zero an irreducible character `χ` lies in
`blockCharacters K b` exactly when `χ(b) = ∑_g b_g χ(g)` is nonzero, and exactly when `b e_χ = e_χ`,
where `e_χ = χ(1) |G|⁻¹ ∑_g χ(g⁻¹) g` is `TauCeti.Representation.classFunctionIdempotent`. When `K`
splits `G`, the image of `b` in `K[G]` is the sum of the `e_χ` over `χ ∈ blockCharacters K b`.

When `K` has characteristic zero, `O` embeds in `K` and `G` is finite, the sets `Irr(B)`, for `B`
running over the blocks of `O[G]`, are nonempty and partition the irreducible `K`-valued characters
of `G`. Neither the partition nor the criterion `χ(b) ≠ 0` needs `K` to split `G`; the formula
`e_B = ∑_{χ ∈ Irr(B)} e_χ` does. Over `ℚ₂` the group `C₃ = ⟨r⟩` has
the irreducible character `χ = (2, -1, -1)`, and `e_χ = (2/3) (2 - r - r²)` is twice the block
idempotent `(2 - r - r²)/3` of `ℤ₂[C₃]`.

## Main definitions

* `TauCeti.blockCharacters K b`: the characters of the irreducible representations of `G` over `K`
  on which `b ∈ O[G]` acts as the identity.

## Main results

* `TauCeti.character_mem_blockCharacters_iff`: membership of the character of an irreducible
  representation on any finite-dimensional space.
* `TauCeti.character_mem_blockCharacters_iff_of_isAbsolutelyIrreducible`: membership of the
  character of an absolutely irreducible representation in any characteristic.
* `TauCeti.asAlgebraHom_ne_zero_of_character_mem_blockCharacters`: a central element does not act as
  zero on the representations whose characters belong to it.
* `TauCeti.mem_blockCharacters_iff_sum_ne_zero`, `TauCeti.mem_blockCharacters_iff_mul_eq`: for a
  central idempotent `b`, an irreducible character `χ` lies in `blockCharacters K b` exactly when
  `χ(b) ≠ 0`, exactly when `b e_χ = e_χ`.
* `TauCeti.mapRingHom_eq_finsum_classFunctionIdempotent`: over a splitting field, `b` is the sum of
  the `e_χ` over `χ ∈ blockCharacters K b`.
* `TauCeti.algebraMap_coeff_eq_finsum_blockCharacters`: over a splitting field, the image in `K` of
  the coefficient of `b` at `g` is `|G|⁻¹ ∑ χ(1) χ(g⁻¹)`, over the same `χ`.
* `TauCeti.blockCharacters_mul`, `TauCeti.blockCharacters_one_sub`: products of central idempotents
  correspond to intersections, and `1 - b` to the complement among the irreducible characters.
* `TauCeti.blockCharacters_partition`: when `K` has characteristic zero and `O` embeds in `K`, the
  sets of characters of the blocks of `O[G]` are nonempty and partition the irreducible characters.
* `TauCeti.IsIndecomposableModule.character_mem_blockCharacters_iff`: `Irr(B)` is the fibre over `B`
  of the map sending an irreducible character to its block.
* `TauCeti.mem_blockCharacters_domCongr_iff`: transport along an isomorphism of groups.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, Definition 2.1, p. 9, and
  Theorems 2.11 and 2.12, p. 15.
-/

public section

open MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

/-! ### The characters of an element of the group algebra -/

section Defs

variable {O G : Type*} [CommSemiring O] [Group G] (K : Type*) [Field K] [Algebra O K]

/-- The **ordinary characters of a block**: for `b ∈ O[G]`, the characters of the irreducible
representations of `G` over `K`, on coordinate spaces `Fin n → K`, on which the image of `b` in
`K[G]` acts as the identity. For a block idempotent `e_B` of `O[G]` over a `p`-modular system
`(K, O, k)` this is the set `Irr(B)`. -/
def blockCharacters (b : O[G]) : Set (G → K) :=
  {χ | ∃ (n : ℕ) (ρ : Representation K G (Fin n → K)), ρ.IsIrreducible ∧ ρ.character = χ ∧
    ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1}

variable {K} {b : O[G]} {χ : G → K}

theorem mem_blockCharacters_iff : χ ∈ blockCharacters K b ↔
    ∃ (n : ℕ) (ρ : Representation K G (Fin n → K)), ρ.IsIrreducible ∧ ρ.character = χ ∧
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 :=
  Iff.rfl

variable (K b) in
/-- The characters of a block are irreducible characters. -/
theorem blockCharacters_subset_irreducibleCharacters :
    blockCharacters K b ⊆ irreducibleCharacters K G :=
  fun _ ⟨n, ρ, hρ, hχ, _⟩ ↦ mem_irreducibleCharacters_iff.mpr ⟨n, ρ, hρ, hχ⟩

/-- If `K[G]` is semisimple, for instance for a finite group `G` and `K` of characteristic zero,
then an element `b` of `O[G]` has only finitely many characters. -/
theorem finite_blockCharacters [IsSemisimpleRing K[G]] : (blockCharacters K b).Finite :=
  (irreducibleCharacters K G).toFinite.subset (blockCharacters_subset_irreducibleCharacters K b)

variable (O G K) in
/-- Every irreducible character belongs to `1`. -/
@[simp]
theorem blockCharacters_one : blockCharacters K (1 : O[G]) = irreducibleCharacters K G := by
  ext χ
  simp [mem_blockCharacters_iff, mem_irreducibleCharacters_iff]

variable (O G K) in
/-- No irreducible character belongs to `0`. -/
@[simp]
theorem blockCharacters_zero : blockCharacters K (0 : O[G]) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun χ ⟨n, ρ, hρ, _, h⟩ ↦ ?_
  have := hρ.nontrivial
  simp at h

private theorem character_mem_blockCharacters_iff_of_character_rigidity
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) [ρ.IsIrreducible]
    (hEquiv : ∀ {n : ℕ} (σ : Representation K G (Fin n → K)) [σ.IsIrreducible],
      σ.character = ρ.character → Nonempty (σ.Equiv ρ)) :
    ρ.character ∈ blockCharacters K b ↔
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
  rw [mem_blockCharacters_iff]
  have key {n : ℕ} (σ : Representation K G (Fin n → K)) [σ.IsIrreducible]
      (h : σ.character = ρ.character) :
      σ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ↔
        ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
    obtain ⟨φ⟩ := hEquiv σ h
    rw [← φ.conjAlgEquiv_asAlgebraHom, map_eq_one_iff _ (φ.toLinearEquiv.conjAlgEquiv K).injective]
  refine ⟨fun ⟨n, σ, hσ, h, hb⟩ ↦ (key σ h).mp hb, fun hb ↦ ?_⟩
  obtain ⟨n, σ, hσ, h⟩ := mem_irreducibleCharacters_iff.mp (character_mem_irreducibleCharacters ρ)
  exact ⟨n, σ, hσ, h, (key σ h).mpr hb⟩

/-- **Membership does not depend on the representation.** In characteristic zero, the character of
an irreducible representation `ρ` on any finite-dimensional space belongs to `b` exactly when `b`
acts on `ρ` as the identity. -/
theorem character_mem_blockCharacters_iff [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) [ρ.IsIrreducible] :
    ρ.character ∈ blockCharacters K b ↔
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 :=
  character_mem_blockCharacters_iff_of_character_rigidity ρ
    fun σ _ h ↦ Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation σ ρ h

/-- Over a field of any characteristic, the character of an absolutely irreducible representation
`ρ` belongs to `b` exactly when `b` acts on `ρ` as the identity. -/
theorem character_mem_blockCharacters_iff_of_isAbsolutelyIrreducible
    {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
    (hρ : ρ.IsAbsolutelyIrreducible) :
    ρ.character ∈ blockCharacters K b ↔
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
  have := hρ.isIrreducible
  have := hρ.finiteDimensional
  exact character_mem_blockCharacters_iff_of_character_rigidity ρ fun σ _ h ↦
    (Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible hρ
      (σ := σ) h.symm).map (·.symm)

/-- A central element of `O[G]` does not act as zero on a representation whose character belongs to
it, since it acts there as the identity. -/
theorem asAlgebraHom_ne_zero_of_character_mem_blockCharacters [CharZero K]
    {b : Subalgebra.center O O[G]} {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ρ : Representation K G V} [hρ : ρ.IsIrreducible]
    (h : ρ.character ∈ blockCharacters K (b : O[G])) :
    ρ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0 := by
  have := hρ.nontrivial
  rw [coe_centerMapRingHom, (character_mem_blockCharacters_iff ρ).mp h]
  exact one_ne_zero

/-- **Transport along an isomorphism of groups.** The characters of the image of `b` along
`σ : G ≃* G'` are the functions on `G'` whose pullback along `σ` is a character of `b`. -/
@[simp]
theorem mem_blockCharacters_domCongr_iff {G' : Type*} [Group G'] (σ : G ≃* G') {χ : G' → K} :
    χ ∈ blockCharacters K (domCongr O O σ b) ↔ χ ∘ σ ∈ blockCharacters K b := by
  constructor
  · rintro ⟨n, ρ, hρ, rfl, hb⟩
    refine ⟨n, ρ.comp σ.toMonoidHom, ?_, rfl, ?_⟩
    · exact (MonoidHom.isIrreducible_comp_surjective_iff σ.toMonoidHom σ.surjective ρ).mpr hρ
    · rwa [mapRingHom_domCongr, Representation.asAlgebraHom_domCongr] at hb
  · rintro ⟨n, ρ, hρ, hχ, hb⟩
    refine ⟨n, ρ.comp σ.symm.toMonoidHom, ?_, ?_, ?_⟩
    · exact (MonoidHom.isIrreducible_comp_surjective_iff σ.symm.toMonoidHom
        σ.symm.surjective ρ).mpr hρ
    · ext g
      simpa [Representation.character_comp] using congrFun hχ (σ.symm g)
    · rw [mapRingHom_domCongr, Representation.asAlgebraHom_domCongr]
      have hcomp : (ρ.comp σ.symm.toMonoidHom).comp σ.toMonoidHom = ρ :=
        MonoidHom.ext fun g ↦ congrArg ρ (σ.symm_apply_apply g)
      rwa [hcomp]

end Defs

/-! ### Central idempotents -/

section Idempotent

variable {O G : Type*} [CommSemiring O] [Group G] {K : Type*} [Field K] [Algebra O K]
  {b : Subalgebra.center O O[G]} {χ : G → K}

/-- The image in `K[G]` of a central idempotent of `O[G]` acts on an irreducible representation as
`0` or as `1`. -/
private theorem asAlgebraHom_mapRingHom_eq_zero_or_eq_one (hb : IsIdempotentElem b) {V : Type*}
    [AddCommGroup V] [Module K V] {ρ : Representation K G V} (hρ : ρ.IsIrreducible) :
    ρ.asAlgebraHom (mapRingHom G (algebraMap O K) (b : O[G])) = 0 ∨
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) (b : O[G])) = 1 :=
  hρ.asAlgebraHom_eq_zero_or_eq_one (mapRingHom_mem_center G (algebraMap O K) b.property)
    ((hb.map (Subalgebra.center O O[G]).val).map (mapRingHom G (algebraMap O K)))

variable [CharZero K]

/-- For a central idempotent `b`, the character of an irreducible representation `ρ` belongs to `b`
exactly when `b` acts on `ρ` with nonzero trace. -/
theorem character_mem_blockCharacters_iff_trace_ne_zero (hb : IsIdempotentElem b) {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
    [hρ : ρ.IsIrreducible] :
    ρ.character ∈ blockCharacters K (b : O[G]) ↔
      LinearMap.trace K V (ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b)) ≠ 0 := by
  rw [character_mem_blockCharacters_iff]
  rcases asAlgebraHom_mapRingHom_eq_zero_or_eq_one hb hρ with h | h
  · have := hρ.nontrivial
    simp [h]
  · simp [h, hρ.natCast_finrank_ne_zero]

/-- **The characters of a product of central idempotents** are those that belong to both. -/
theorem blockCharacters_mul {b' : Subalgebra.center O O[G]} (hb : IsIdempotentElem b)
    (hb' : IsIdempotentElem b') :
    blockCharacters K ((b : O[G]) * (b' : O[G])) =
      blockCharacters K (b : O[G]) ∩ blockCharacters K (b' : O[G]) := by
  ext χ
  by_cases hχ : χ ∈ irreducibleCharacters K G
  · obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    have := hρ.nontrivial
    rw [Set.mem_inter_iff, character_mem_blockCharacters_iff, character_mem_blockCharacters_iff,
      character_mem_blockCharacters_iff, map_mul, map_mul]
    rcases asAlgebraHom_mapRingHom_eq_zero_or_eq_one hb hρ with h | h <;>
      rcases asAlgebraHom_mapRingHom_eq_zero_or_eq_one hb' hρ with h' | h' <;> simp [h, h']
  · exact iff_of_false (fun h ↦ hχ (blockCharacters_subset_irreducibleCharacters K _ h))
      fun h ↦ hχ (blockCharacters_subset_irreducibleCharacters K _ h.1)

/-- **The characters of the complementary idempotent** `1 - b` are the irreducible characters that
do not belong to `b`. -/
theorem blockCharacters_one_sub {O : Type*} [CommRing O] [Algebra O K]
    {b : Subalgebra.center O O[G]} (hb : IsIdempotentElem b) :
    blockCharacters K (1 - (b : O[G])) =
      irreducibleCharacters K G \ blockCharacters K (b : O[G]) := by
  ext χ
  by_cases hχ : χ ∈ irreducibleCharacters K G
  · obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    have := hρ.nontrivial
    rw [Set.mem_sdiff, character_mem_blockCharacters_iff, character_mem_blockCharacters_iff,
      map_sub, map_sub, map_one, map_one]
    rcases asAlgebraHom_mapRingHom_eq_zero_or_eq_one hb hρ with h | h <;> simp [h, hχ]
  · exact iff_of_false (fun h ↦ hχ (blockCharacters_subset_irreducibleCharacters K _ h))
      fun h ↦ hχ h.1

variable [Fintype G]

/-- **The characters of a central idempotent are detected by their value on it.** For a central
idempotent `b` of `O[G]`, an irreducible character `χ` belongs to `b` exactly when
`χ(b) = ∑_g b_g χ(g)` is nonzero. -/
theorem mem_blockCharacters_iff_sum_ne_zero (hb : IsIdempotentElem b)
    (hχ : χ ∈ irreducibleCharacters K G) :
    χ ∈ blockCharacters K (b : O[G]) ↔
      ∑ g, algebraMap O K ((b : O[G]).coeff g) * χ g ≠ 0 := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  rw [character_mem_blockCharacters_iff_trace_ne_zero hb]
  have := ρ.trace_mul_asAlgebraHom_eq_sum (mapRingHom G (algebraMap O K) b) 1
  simp only [map_one, one_mul] at this
  simp [this]

/-- **The characters of a central idempotent are detected by their idempotents.** For a central
idempotent `b` of `O[G]`, an irreducible character `χ` belongs to `b` exactly when `b e_χ = e_χ`,
where `e_χ = χ(1) |G|⁻¹ ∑_g χ(g⁻¹) g`. The field `K` need not split `G`, in which case `e_χ` need
not be idempotent. -/
theorem mem_blockCharacters_iff_mul_eq (hb : IsIdempotentElem b) {f : ClassFunction K G}
    (hf : (f : G → K) ∈ irreducibleCharacters K G) :
    (f : G → K) ∈ blockCharacters K (b : O[G]) ↔
      mapRingHom G (algebraMap O K) b * Representation.classFunctionIdempotent f =
        Representation.classFunctionIdempotent f := by
  obtain ⟨n, ρ, hρ, hχ⟩ := mem_irreducibleCharacters_iff.mp hf
  obtain rfl : ClassFunction.ofCharacter ρ = f := Subtype.ext (by ext g; simp [← hχ])
  rw [← hχ, character_mem_blockCharacters_iff, ρ.classFunctionIdempotent_ofCharacter]
  refine ⟨fun h ↦ ?_, fun h ↦
    (asAlgebraHom_mapRingHom_eq_zero_or_eq_one hb hρ).resolve_left fun h0 ↦ ?_⟩
  · rw [← sub_eq_zero, ← sub_one_mul]
    exact ρ.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero (by simp [h])
  · -- If `b` acts as `0`, then `e_χ = b e_χ = 0`, although its coefficient at `1` is `χ(1)² / |G|`.
    rw [ρ.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero h0] at h
    have hcoeff : (Representation.primitiveCentralIdempotent ρ).coeff 1 = 0 := by rw [← h]; simp
    rw [Representation.primitiveCentralIdempotent_coeff, inv_one, Representation.char_one]
      at hcoeff
    have hcard : (Nat.card G : K)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact mul_ne_zero (mul_ne_zero hcard hρ.natCast_finrank_ne_zero) hρ.natCast_finrank_ne_zero
      hcoeff

end Idempotent

/-! ### The decomposition over a splitting field -/

section Split

open CategoryTheory

variable {O : Type*} {G : Type*} {K : Type*} [CommSemiring O] [Group G] [Field K]
  [Algebra O K]

/-- **A central idempotent is the sum of the idempotents of its characters.** Let `K` be a field of
characteristic zero that splits `G`: every simple finite-dimensional representation of `G` over `K`
has a one-dimensional endomorphism space. The image in `K[G]` of a central idempotent `b` of `O[G]`
is `∑ e_χ` over `χ ∈ blockCharacters K b`, where `e_χ = χ(1) |G|⁻¹ ∑_g χ(g⁻¹) g`. For a block
idempotent this is `e_B = ∑_{χ ∈ Irr(B)} e_χ`. The formula fails when `K` does not split `G`: see
the module docstring. -/
theorem mapRingHom_eq_finsum_classFunctionIdempotent [CharZero K] [Fintype G]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
    {b : Subalgebra.center O O[G]} (hb : IsIdempotentElem b) :
    mapRingHom G (algebraMap O K) b =
      ∑ᶠ (f : ClassFunction K G) (_ : (f : G → K) ∈ blockCharacters K (b : O[G])),
        Representation.classFunctionIdempotent f := by
  classical
  have : Invertible (Nat.card G : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hfin : {f : ClassFunction K G | (f : G → K) ∈ blockCharacters K (b : O[G])}.Finite :=
    finite_blockCharacters.preimage Subtype.val_injective.injOn
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := hfin.toFinset) fun _ ↦
    by simp [hfin.mem_toFinset]]
  -- Compare the actions on an irreducible representation `σ`: `e_χ` acts as `1` if `χ` is the
  -- character of `σ`, and as `0` otherwise.
  refine eq_of_forall_asAlgebraHom_eq fun n σ hσ ↦ ?_
  have hact (f : ClassFunction K G) (hf : (f : G → K) ∈ blockCharacters K (b : O[G])) :
      σ.asAlgebraHom (Representation.classFunctionIdempotent f) =
        if f = ClassFunction.ofCharacter σ then 1 else 0 := by
    obtain ⟨m, ρ, hρ, hχ, -⟩ := hf
    obtain rfl : ClassFunction.ofCharacter ρ = f := Subtype.ext (by ext g; simp [← hχ])
    rw [ρ.classFunctionIdempotent_ofCharacter,
      Representation.asAlgebraHom_primitiveCentralIdempotent_of_isAbsolutelyIrreducible
        (hρ.isAbsolutelyIrreducible_of_scalarSchur hK)
        (hσ.isAbsolutelyIrreducible_of_scalarSchur hK)]
    refine if_congr ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · ext g
      simp [Representation.char_iso φ]
    · refine Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ σ ?_
      ext g
      simpa using congrArg (fun f : ClassFunction K G ↦ (f : G → K) g) h
  rw [map_sum, Finset.sum_congr rfl fun f hf ↦ hact f (hfin.mem_toFinset.mp hf),
    Finset.sum_ite_eq']
  have hmem : ((ClassFunction.ofCharacter σ : ClassFunction K G) : G → K) = σ.character := by
    ext g; simp
  simp only [hfin.mem_toFinset, Set.mem_ofPred_eq, hmem, character_mem_blockCharacters_iff]
  split_ifs with h
  · exact h
  · exact (asAlgebraHom_mapRingHom_eq_zero_or_eq_one hb hσ).resolve_right h

/-- **The coefficients of a central idempotent.** Let `K` be a field of characteristic zero that
splits `G`. The image in `K` of the coefficient at `g` of a central idempotent `b` of `O[G]` is
`|G|⁻¹ ∑ χ(1) χ(g⁻¹)`, summed over the characters `χ` of `b`. -/
theorem algebraMap_coeff_eq_finsum_blockCharacters [CharZero K] [Finite G]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
    {b : Subalgebra.center O O[G]} (hb : IsIdempotentElem b) (g : G) :
    algebraMap O K ((b : O[G]).coeff g) =
      (Nat.card G : K)⁻¹ * ∑ᶠ χ ∈ blockCharacters K (b : O[G]), χ 1 * χ g⁻¹ := by
  let _ := Fintype.ofFinite G
  -- the characters of `b` are the underlying functions of a finite set `s` of class functions
  let s : Set (ClassFunction K G) := Subtype.val ⁻¹' blockCharacters K (b : O[G])
  have hfin : s.Finite := finite_blockCharacters.preimage Subtype.val_injective.injOn
  have himg : Subtype.val '' s = blockCharacters K (b : O[G]) :=
    (Subtype.image_preimage_val _ _).trans <| Set.inter_eq_right.2 fun χ hχ ↦ by
      obtain ⟨n, ρ, -, rfl, -⟩ := mem_blockCharacters_iff.1 hχ
      exact ClassFunction.mem_iff.2 ρ.char_conj
  have h := congrArg (fun z : K[G] ↦ z.coeff g) (mapRingHom_eq_finsum_classFunctionIdempotent hK hb)
  simp only [coeff_mapRingHom, ← Set.mem_preimage (s := blockCharacters K (b : O[G]))] at h
  rw [← himg, finsum_mem_image Subtype.val_injective.injOn,
    finsum_mem_eq_finite_toFinset_sum _ hfin, h, finsum_mem_eq_finite_toFinset_sum _ hfin,
    coeff_sum, Finset.mul_sum]
  simp [mul_assoc]

end Split

/-! ### The partition of the irreducible characters by the blocks -/

section Partition

variable {O G : Type*} [CommRing O] [Group G] {K : Type*} [Field K] [Algebra O K]
  {b b' : Subalgebra.center O O[G]}

section Nonempty

variable [Finite G]

/-- **A central idempotent has a character exactly when it is nonzero over `K`**: it then acts as
the identity on some irreducible representation over `K`. -/
theorem blockCharacters_nonempty_iff (hb : IsIdempotentElem b) :
    (blockCharacters K (b : O[G])).Nonempty ↔ mapRingHom G (algebraMap O K) b ≠ 0 := by
  refine ⟨fun ⟨_, n, ρ, hρ, _, h⟩ h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have := hρ.nontrivial
    simp [h0] at h
  · -- The image of `b` in `K[G]` acts as the identity on some simple representation `X`, which we
    -- move onto a coordinate space.
    obtain ⟨c, hc⟩ := blockSimpleClasses_nonempty (hb.map (centerMapRingHom G (algebraMap O K)))
      fun h ↦ h0 (by simpa using congrArg Subtype.val h)
    rw [blockSimpleClasses_centerMapRingHom] at hc
    induction c using SimpleFDRepClasses.ind with
    | h X hX =>
      rw [mk_mem_blockSimpleClasses_iff] at hc
      let φ := Representation.transportEquiv X.ρ (Module.finBasis K X).equivFun
      exact ⟨_, _, _, φ.isIrreducible (FDRep.isIrreducible_of_simple X), rfl, by
        rw [← φ.conjAlgEquiv_asAlgebraHom, hc, map_one]⟩

variable (K) in
/-- **Every block has an ordinary character.** If `O` embeds in `K`, every nonzero central
idempotent of `O[G]`, in particular every block idempotent, has a character over `K`. -/
theorem blockCharacters_nonempty [FaithfulSMul O K] (hb : IsIdempotentElem b) (h0 : b ≠ 0) :
    (blockCharacters K (b : O[G])).Nonempty :=
  (blockCharacters_nonempty_iff hb).mpr <|
    (map_ne_zero_iff _ (mapRingHom_injective (FaithfulSMul.algebraMap_injective O K))).mpr
      (by simpa using h0)

end Nonempty

variable [CharZero K]

/-- **Distinct blocks have no character in common.** -/
theorem IsBlockIdempotent.disjoint_blockCharacters (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (hne : b ≠ b') :
    Disjoint (blockCharacters K (b : O[G])) (blockCharacters K (b' : O[G])) := by
  refine Set.disjoint_left.mpr fun χ hχ hχ' ↦ hne ?_
  obtain ⟨n, ρ, hρ, rfl, h⟩ := hχ
  rw [character_mem_blockCharacters_iff] at hχ'
  refine hb.eq_of_commute_of_mul_ne_zero hb' (Commute.all _ _) fun h0 ↦ ?_
  -- `b b' = 0` acts on `ρ` as the identity.
  have h1 := congrArg (fun z : Subalgebra.center O O[G] ↦
    ρ.asAlgebraHom (mapRingHom G (algebraMap O K) z)) h0
  have := hρ.nontrivial
  simp [h, hχ'] at h1

variable [Finite G] [FaithfulSMul O K]

/-- **Every irreducible character lies in exactly one block.** Let `O` be a commutative ring that
embeds in a field `K` of characteristic zero, and `χ` the character of an irreducible representation
of `G` over `K`. Exactly one block idempotent `e_B` of `O[G]` has `χ ∈ blockCharacters K e_B`. -/
theorem existsUnique_isBlockIdempotent_mem_blockCharacters {χ : G → K}
    (hχ : χ ∈ irreducibleCharacters K G) :
    ∃! b : Subalgebra.center O O[G], IsBlockIdempotent b ∧ χ ∈ blockCharacters K (b : O[G]) := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  have : IsDomain O := (FaithfulSMul.algebraMap_injective O K).isDomain (algebraMap O K)
  simpa only [character_mem_blockCharacters_iff,
    Representation.asAlgebraHom_eq_one_iff_forall_smul_eq_self] using
    hρ.isIndecomposableModule_asModule.existsUnique_isBlockIdempotent_forall_smul_eq_self O

variable (O G K) in
/-- **The ordinary characters of the blocks partition the irreducible characters.** Let `O` be a
commutative ring that embeds in a field `K` of characteristic zero, for instance a complete discrete
valuation ring with fraction field `K`. For every block idempotent `e_B` of `O[G]` the set
`blockCharacters K e_B` is nonempty, and every irreducible character of `G` over `K` lies in
`blockCharacters K e_B` for exactly one `e_B`. The field `K` need not split `G`. -/
theorem blockCharacters_partition :
    (∀ b : Subalgebra.center O O[G], IsBlockIdempotent b →
        (blockCharacters K (b : O[G])).Nonempty) ∧
      ∀ χ ∈ irreducibleCharacters K G,
        ∃! b : Subalgebra.center O O[G], IsBlockIdempotent b ∧ χ ∈ blockCharacters K (b : O[G]) :=
  ⟨fun _ hb ↦ blockCharacters_nonempty K hb.isIdempotentElem hb.ne_zero,
    fun _ hχ ↦ existsUnique_isBlockIdempotent_mem_blockCharacters hχ⟩

/-- **`Irr(B)` is the fibre over `B`** of the map sending an irreducible character to the block of a
representation affording it. -/
theorem IsIndecomposableModule.character_mem_blockCharacters_iff {O G K V : Type*} [CommRing O]
    [IsDomain O] [Group G] [Finite G] [Field K] [CharZero K] [Algebra O K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ρ : Representation K G V} [ρ.IsIrreducible]
    (hρ : IsIndecomposableModule K[G] ρ.asModule)
    {b : {b : Subalgebra.center O O[G] // IsBlockIdempotent b}} :
    ρ.character ∈ blockCharacters K (b.val : O[G]) ↔ hρ.block O = b := by
  rw [TauCeti.character_mem_blockCharacters_iff, block_eq_iff_asAlgebraHom_eq_one]

end Partition

end TauCeti
