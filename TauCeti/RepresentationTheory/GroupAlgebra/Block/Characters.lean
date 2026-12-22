/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Annihilator
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Split
import TauCeti.RepresentationTheory.GroupAlgebra.Split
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

When `O` embeds in `K` and `G` is finite, the sets `Irr(B)`, for `B` running over the blocks of
`O[G]`, are nonempty and partition the irreducible `K`-valued characters of `G`. Neither the
partition nor the criterion `χ(b) ≠ 0` needs `K` to split `G`; the formula
`e_B = ∑_{χ ∈ Irr(B)} e_χ` does. Over `ℚ₂` the group `C₃ = ⟨r⟩` has
the irreducible character `χ = (2, -1, -1)`, and `e_χ = (2/3) (2 - r - r²)` is twice the block
idempotent `(2 - r - r²)/3` of `ℤ₂[C₃]`.

## Main definitions

* `TauCeti.blockCharacters K b`: the characters of the irreducible representations of `G` over `K`
  on which `b ∈ O[G]` acts as the identity.

## Main results

* `TauCeti.character_mem_blockCharacters_iff`: membership of the character of an irreducible
  representation on any finite-dimensional space.
* `TauCeti.mem_blockCharacters_iff_sum_ne_zero`, `TauCeti.mem_blockCharacters_iff_mul_eq`: for a
  central idempotent `b`, an irreducible character `χ` lies in `blockCharacters K b` exactly when
  `χ(b) ≠ 0`, exactly when `b e_χ = e_χ`.
* `TauCeti.mapRingHom_eq_finsum_classFunctionIdempotent`: over a splitting field, `b` is the sum of
  the `e_χ` over `χ ∈ blockCharacters K b`.
* `TauCeti.blockCharacters_partition`: when `O` embeds in `K`, the sets of characters of the
  blocks of `O[G]` are nonempty and partition the irreducible characters.
* `TauCeti.mem_blockCharacters_domCongr_iff`: transport along an isomorphism of groups.

## References

* A. Martínez, *Modular representation theory of finite groups*, Definition 2.1, p. 9, and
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

/-- **Membership does not depend on the representation.** In characteristic zero, the character of
an irreducible representation `ρ` on any finite-dimensional space belongs to `b` exactly when `b`
acts on `ρ` as the identity. -/
theorem character_mem_blockCharacters_iff [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) [ρ.IsIrreducible] :
    ρ.character ∈ blockCharacters K b ↔
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
  have key {n : ℕ} (σ : Representation K G (Fin n → K)) [σ.IsIrreducible]
      (h : σ.character = ρ.character) :
      σ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ↔
        ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
    obtain ⟨φ⟩ := Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation σ ρ h
    rw [← φ.conjAlgEquiv_asAlgebraHom, map_eq_one_iff _ (φ.toLinearEquiv.conjAlgEquiv K).injective]
  refine ⟨fun ⟨n, σ, hσ, h, hb⟩ ↦ (key σ h).mp hb, fun hb ↦ ?_⟩
  obtain ⟨n, σ, hσ, h⟩ := mem_irreducibleCharacters_iff.mp (character_mem_irreducibleCharacters ρ)
  exact ⟨n, σ, hσ, h, (key σ h).mpr hb⟩

/-- **Transport along an isomorphism of groups.** The characters of the image of `b` along
`σ : G ≃* G'` are the functions on `G'` whose pullback along `σ` is a character of `b`. -/
@[simp]
theorem mem_blockCharacters_domCongr_iff {G' : Type*} [Group G'] (σ : G ≃* G') {χ : G' → K} :
    χ ∈ blockCharacters K (domCongr O O σ b) ↔ χ ∘ σ ∈ blockCharacters K b := by
  have hmap (τ : G ≃* G') (b : O[G]) : mapRingHom G' (algebraMap O K) (domCongr O O τ b) =
      domCongr K K τ (mapRingHom G (algebraMap O K) b) := by
    ext g
    simp
  constructor
  · rintro ⟨n, ρ, hρ, rfl, hb⟩
    refine ⟨n, ρ.comp σ.toMonoidHom, ?_, rfl, ?_⟩
    · exact (MonoidHom.isIrreducible_comp_surjective_iff σ.toMonoidHom σ.surjective ρ).mpr hρ
    · rwa [hmap, Representation.asAlgebraHom_domCongr] at hb
  · rintro ⟨n, ρ, hρ, hχ, hb⟩
    refine ⟨n, ρ.comp σ.symm.toMonoidHom, ?_, ?_, ?_⟩
    · exact (MonoidHom.isIrreducible_comp_surjective_iff σ.symm.toMonoidHom
        σ.symm.surjective ρ).mpr hρ
    · ext g
      simpa [Representation.character] using congrFun hχ (σ.symm g)
    · rw [hmap, Representation.asAlgebraHom_domCongr]
      convert hb
      ext g
      simp

end Defs

/-! ### Central idempotents -/

section Idempotent

variable {O G : Type*} [CommSemiring O] [Group G] {K : Type*} [Field K] [Algebra O K] [CharZero K]
  {b : Subalgebra.center O O[G]} {χ : G → K}

/-- For a central idempotent `b`, the character of an irreducible representation `ρ` belongs to `b`
exactly when `b` acts on `ρ` with nonzero trace. -/
theorem character_mem_blockCharacters_iff_trace_ne_zero (hb : IsIdempotentElem b) {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
    [hρ : ρ.IsIrreducible] :
    ρ.character ∈ blockCharacters K (b : O[G]) ↔
      LinearMap.trace K V (ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b)) ≠ 0 := by
  rw [character_mem_blockCharacters_iff]
  rcases hρ.asAlgebraHom_eq_zero_or_eq_one
    (mapRingHom_mem_center G (algebraMap O K) b.property)
    ((hb.map (Subalgebra.center O O[G]).val).map (mapRingHom G (algebraMap O K))) with h | h
  · have := hρ.nontrivial
    have h' : ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 0 := h
    simp [h']
  · have h' : ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := h
    simp [h', hρ.natCast_finrank_ne_zero]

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
  have hc : mapRingHom G (algebraMap O K) b ∈ Set.center K[G] :=
    mapRingHom_mem_center G (algebraMap O K) b.property
  have hi : IsIdempotentElem (mapRingHom G (algebraMap O K) (b : O[G])) :=
    (hb.map (Subalgebra.center O O[G]).val).map (mapRingHom G (algebraMap O K))
  obtain ⟨n, ρ, hρ, hχ⟩ := mem_irreducibleCharacters_iff.mp hf
  obtain rfl : ClassFunction.ofCharacter ρ = f := Subtype.ext (by ext g; simp [← hχ])
  rw [← hχ, character_mem_blockCharacters_iff, ρ.classFunctionIdempotent_ofCharacter]
  refine ⟨fun h ↦ ?_, fun h ↦ (hρ.asAlgebraHom_eq_zero_or_eq_one hc hi).resolve_left fun h0 ↦ ?_⟩
  · rw [← sub_eq_zero, ← sub_one_mul]
    exact ρ.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero (by simp [h])
  · -- If `b` acts as `0`, then `e_χ = b e_χ = 0`, although its coefficient at `1` is `χ(1)² / |G|`.
    rw [ρ.mul_primitiveCentralIdempotent_eq_zero_of_asAlgebraHom_eq_zero h0] at h
    have := congrArg (fun x : K[G] ↦ x.coeff 1) h
    exact hρ.natCast_finrank_ne_zero (by simpa using this)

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
  -- The irreducible characters are linearly independent functions on `G`, hence finitely many.
  have hIrr : (irreducibleCharacters K G).Finite := by
    choose n ρ hρ hχ using fun χ : irreducibleCharacters K G ↦
      mem_irreducibleCharacters_iff.mp χ.property
    have h := Representation.linearIndependent_character_of_isAbsolutelyIrreducible ρ
      (fun χ ↦ (hρ χ).isAbsolutelyIrreducible_of_scalarSchur hK) fun χ ψ hne ↦
        ⟨fun φ ↦ hne (Subtype.ext (by rw [← hχ, ← hχ, Representation.char_iso φ]))⟩
    have := h.finite
    exact Set.toFinite _
  have hfin : {f : ClassFunction K G | (f : G → K) ∈ blockCharacters K (b : O[G])}.Finite :=
    (hIrr.subset
      (blockCharacters_subset_irreducibleCharacters K _)).preimage Subtype.val_injective.injOn
  change _ = ∑ᶠ f ∈ {f : ClassFunction K G | (f : G → K) ∈ blockCharacters K (b : O[G])}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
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
  · exact (hσ.asAlgebraHom_eq_zero_or_eq_one (mapRingHom_mem_center G (algebraMap O K) b.property)
      ((hb.map (Subalgebra.center O O[G]).val).map (mapRingHom G (algebraMap O K)))).resolve_right h

end Split

/-! ### The partition of the irreducible characters by the blocks -/

section Partition

variable {O G : Type*} [CommRing O] [Group G] {K : Type*} [Field K] [Algebra O K] [CharZero K]
  {b b' : Subalgebra.center O O[G]}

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

variable [Finite G]

/-- **A central idempotent has a character exactly when it is nonzero over `K`**: it then acts as
the identity on some irreducible representation over `K`. -/
theorem blockCharacters_nonempty_iff (hb : IsIdempotentElem b) :
    (blockCharacters K (b : O[G])).Nonempty ↔ mapRingHom G (algebraMap O K) b ≠ 0 := by
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine ⟨fun ⟨_, n, ρ, hρ, _, h⟩ h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have := hρ.nontrivial
    simp [h0] at h
  · by_contra hempty
    refine h0 (eq_of_forall_asAlgebraHom_eq fun n ρ hρ ↦ ?_)
    rw [map_zero]
    exact (hρ.asAlgebraHom_eq_zero_or_eq_one (mapRingHom_mem_center G (algebraMap O K) b.property)
      ((hb.map (Subalgebra.center O O[G]).val).map
        (mapRingHom G (algebraMap O K)))).resolve_right
          fun h ↦ hempty ⟨ρ.character, n, ρ, hρ, rfl, h⟩

variable [FaithfulSMul O K]

variable (K) in
/-- **Every block has an ordinary character.** If `O` embeds in `K`, every nonzero central
idempotent of `O[G]`, in particular every block idempotent, has a character over `K`. -/
theorem blockCharacters_nonempty (hb : IsIdempotentElem b) (h0 : b ≠ 0) :
    (blockCharacters K (b : O[G])).Nonempty :=
  (blockCharacters_nonempty_iff hb).mpr <|
    (map_ne_zero_iff _ (mapRingHom_injective (FaithfulSMul.algebraMap_injective O K))).mpr
      (by simpa using h0)

/-- Let `A` be a commutative ring that embeds in an Artinian commutative ring `B`, and `φ` a ring
homomorphism from `A` to a nontrivial ring that sends every idempotent to `0` or `1`. Then `φ` sends
some primitive idempotent of `A` to `1`. -/
private theorem exists_isPrimitiveIdempotent_map_eq_one {A B E : Type*} [CommRing A] [CommRing B]
    [IsArtinianRing B] [Ring E] [Nontrivial E] {F : A →+* B} (hF : Function.Injective F)
    (φ : A →+* E) (h01 : ∀ a, IsIdempotentElem a → φ a = 0 ∨ φ a = 1) :
    ∃ e, IsPrimitiveIdempotent e ∧ φ e = 1 := by
  -- Among the idempotents sent to `1`, take `e` generating a minimal ideal of `B`.
  obtain ⟨_, ⟨e, ⟨he, he1⟩, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    ((fun b ↦ Ideal.span {F b}) '' {b | IsIdempotentElem b ∧ φ b = 1})
    ⟨_, 1, ⟨.one, map_one _⟩, rfl⟩
  have key (f : A) (hf : IsIdempotentElem f) (hef : e * f = f) (hf1 : φ f = 1) : f = e := by
    have hle : Ideal.span {F f} ≤ Ideal.span {F e} :=
      Ideal.span_singleton_le_span_singleton.mpr ⟨F f, by rw [← map_mul, hef]⟩
    obtain ⟨x, hx⟩ := Ideal.span_singleton_le_span_singleton.mp
      (le_of_eq (eq_of_le_of_not_lt hle (hmin _ ⟨f, ⟨hf, hf1⟩, rfl⟩)).symm)
    refine hF ?_
    calc F f = F f * F e := by rw [← map_mul, mul_comm, hef]
      _ = F e := by rw [hx, ← mul_assoc, ← map_mul, hf.eq]
  refine ⟨e, isPrimitiveIdempotent_of_eq_zero_or_eq he
    (fun h0 ↦ zero_ne_one ((map_zero φ).symm.trans (h0 ▸ he1))) fun f hf hef _ ↦ ?_, he1⟩
  rcases h01 f hf with hf0 | hf1
  · -- `f` is sent to `0`, so `e - f` is sent to `1`, and is `e` by minimality.
    left
    have := key (e - f)
      (by rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, he.eq, hf.eq, hef, mul_comm f e, hef,
        sub_self, sub_zero])
      (by rw [mul_sub, he.eq, hef]) (by rw [map_sub, he1, hf0, sub_zero])
    simpa using this
  · exact Or.inr (key f hf hef hf1)

/-- **Every irreducible character lies in exactly one block.** Let `O` be a commutative ring that
embeds in `K` and `χ` the character of an irreducible representation of `G` over `K`. Exactly one
block idempotent `e_B` of `O[G]` has `χ ∈ blockCharacters K e_B`. -/
theorem existsUnique_isBlockIdempotent_mem_blockCharacters {χ : G → K}
    (hχ : χ ∈ irreducibleCharacters K G) :
    ∃! b : Subalgebra.center O O[G], IsBlockIdempotent b ∧ χ ∈ blockCharacters K (b : O[G]) := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  have := hρ.nontrivial
  let F : Subalgebra.center O O[G] →+* Subalgebra.center K K[G] :=
    centerMapRingHom G (algebraMap O K)
  have hF : Function.Injective F :=
    centerMapRingHom_injective G (FaithfulSMul.algebraMap_injective O K)
  let act : Subalgebra.center O O[G] →+* Module.End K (Fin n → K) :=
    (ρ.asAlgebraHom : K[G] →+* _).comp ((Subalgebra.center K K[G]).val.toRingHom.comp F)
  have hmem (b : Subalgebra.center O O[G]) :
      ρ.character ∈ blockCharacters K (b : O[G]) ↔ act b = 1 := by
    rw [character_mem_blockCharacters_iff]
    simp [act, F]
  have h01 (b : Subalgebra.center O O[G]) (hb : IsIdempotentElem b) : act b = 0 ∨ act b = 1 :=
    hρ.asAlgebraHom_eq_zero_or_eq_one (F b).property
      ((hb.map F).map (Subalgebra.center K K[G]).val)
  have := isArtinianRing_center_monoidAlgebra (R := K) (G := G)
  obtain ⟨e, hep, he1⟩ := exists_isPrimitiveIdempotent_map_eq_one hF act h01
  exact ⟨e, ⟨hep, (hmem e).mpr he1⟩, fun b hb ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hb.1.disjoint_blockCharacters (K := K) hep hne) hb.2 ((hmem e).mpr he1)⟩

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

end Partition

end TauCeti
