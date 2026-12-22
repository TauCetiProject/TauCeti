/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.Henselian
public import TauCeti.NumberTheory.NumberField.PlaceBelow
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.CenterMap
public import TauCeti.RepresentationTheory.CharacterTable.SameBlock
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RepresentationTheory.CharacterTable.BaseChange
import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter.Congruence
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Principal
import TauCeti.RepresentationTheory.GroupAlgebra.Split.BaseChange

/-!
# The blocks of complex irreducible characters

Let `G` be a finite group. This file proves that the block congruence `TauCeti.SameBlock M` of
complex irreducible characters, for a maximal ideal `M` of the algebraic integers, is the partition
of the irreducible characters by the blocks of `O[G]`, for a `p`-modular system `(K, O, k)`.

First let `O` be an integrally closed Henselian local domain with maximal ideal `m`, whose field of
fractions `K` has characteristic zero and is a splitting field for `G`: every simple `K[G]`-module
has a one-dimensional endomorphism space. Two irreducible characters `χ` and `ψ` over `K` belong to
one block of `O[G]` exactly when their central characters agree modulo `m`
(`TauCeti.exists_isBlockIdempotent_mem_blockCharacters_iff`).

To compare with complex characters, let `F ⊆ ℂ` be a number field that is a splitting field for `G`,
for instance `ℚ(ζ_e)` for `e` the exponent of `G`
(`TauCeti.finrank_end_eq_one_of_isPrimitiveRoot`). Every irreducible character of `G` over
`ℂ` or over an extension `K` of `F` has its values in `F`, so the two kinds of characters are
identified through `F`. For `b ∈ O[G]`, `TauCeti.complexBlockCharacters F K b` is the set of complex
characters that this identification makes of `TauCeti.blockCharacters K b`: for a block idempotent
`e_B` it is the set `Irr(B)` of complex irreducible characters of the block `B`.

Let `M` be a maximal ideal of the algebraic integers and `v` the finite place of `F` below `M`
(`TauCeti.placeBelow F M`), and take for `K` and `O` the completion `F_v` and its valuation ring.
The values of the central characters are algebraic integers of `F`, and such an integer lies in `M`
exactly when it lies in the maximal ideal of `O`. So the classes of `SameBlock M` on the irreducible
complex characters are the sets `Irr(B)`, for `B` running over the blocks of `O[G]`, and the class
of the trivial character is `Irr(B₀(G))`. Every finite place `v` of `F` lies below some `M`
(`TauCeti.exists_isMaximal_placeBelow_eq`), so every place is covered.

## Main definitions

* `TauCeti.complexBlockCharacters F K b`: the complex irreducible characters that belong to
  `b ∈ O[G]`, compared with characters over `K` through a common subfield `F`.

## Main results

* `TauCeti.exists_isBlockIdempotent_mem_blockCharacters_iff`: two irreducible characters over `K`
  belong to one block exactly when their central characters agree modulo the maximal ideal of `O`.
* `TauCeti.existsUnique_isBlockIdempotent_mem_complexBlockCharacters`: every irreducible complex
  character belongs to exactly one block.
* `TauCeti.sameBlock_iff_exists_mem_complexBlockCharacters`: two irreducible complex characters are
  in the relation `SameBlock M` exactly when they belong to one block at the place below `M`.
* `TauCeti.setOf_sameBlock_eq_complexBlockCharacters`: the class of a character of the block `B` is
  `Irr(B)`; `TauCeti.setOf_sameBlock_one_eq_complexBlockCharacters`: the class of the trivial
  character is `Irr(B₀(G))`.
* `TauCeti.image_setOf_sameBlock_eq_image_complexBlockCharacters`: the classes of `SameBlock M` are
  the sets `Irr(B)`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.6, p. 15.
-/

public section

open CategoryTheory MonoidAlgebra IsLocalRing NumberField
open scoped MonoidAlgebra

namespace TauCeti

/-! ### Blocks and central characters over a splitting field -/

section Congruence

variable {O G K : Type*} [CommRing O] [IsIntegrallyClosed O] [IsLocalRing O]
  [HenselianRing O (maximalIdeal O)] [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  [Group G] [Finite G] {χ ψ : G → K}

/-- **Blocks of irreducible characters and central characters.** Let `O` be an integrally closed
Henselian local domain with maximal ideal `m`, whose field of fractions `K` has characteristic zero
and is a splitting field for `G`. Two irreducible characters `χ` and `ψ` of `G` over `K` belong to
one block of `O[G]` exactly when `|C| (χ(g)/χ(1) - ψ(g)/ψ(1))` lies in `m` for every `g ∈ G`, with
`C` the conjugacy class of `g`. -/
theorem exists_isBlockIdempotent_mem_blockCharacters_iff
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
    (hχ : χ ∈ irreducibleCharacters K G)
    (hψ : ψ ∈ irreducibleCharacters K G) :
    (∃ b : Subalgebra.center O O[G], IsBlockIdempotent b ∧
        χ ∈ blockCharacters K (b : O[G]) ∧ ψ ∈ blockCharacters K (b : O[G])) ↔
      ∀ g : G, ∃ m ∈ maximalIdeal O, algebraMap O K m =
        (Nat.card (ConjClasses.mk g).carrier : K) * (χ g / χ 1 - ψ g / ψ 1) := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  obtain ⟨_, σ, hσ, rfl⟩ := mem_irreducibleCharacters_iff.mp hψ
  simp only [character_mem_blockCharacters_iff]
  exact exists_blockIdempotent_iff_centralCharacter_congr_of_scalarSchur hK ρ σ hρ hσ

end Congruence

/-! ### The complex characters of a block -/

section Defs

variable {O G : Type*} [CommSemiring O] [Group G] (F K : Type*) [Field F] [Algebra F ℂ] [Field K]
  [Algebra F K] [Algebra O K]

/-- **The complex irreducible characters of a block.** Let `F` be a common subfield of `ℂ` and of
`K`. For `b ∈ O[G]`, the functions `G → ℂ` with values in `F` which, read in `K`, belong to
`TauCeti.blockCharacters K b`. When `F` is a splitting field for `G` and `e_B` is a block idempotent
of `O[G]`, this is the set `Irr(B)` of complex irreducible characters. -/
def complexBlockCharacters (b : O[G]) : Set (G → ℂ) :=
  (fun f : G → F ↦ algebraMap F ℂ ∘ f) '' {f | algebraMap F K ∘ f ∈ blockCharacters K b}

variable {F K} {b : O[G]}

theorem mem_complexBlockCharacters_iff {χ : G → ℂ} : χ ∈ complexBlockCharacters F K b ↔
    ∃ f : G → F, algebraMap F K ∘ f ∈ blockCharacters K b ∧ algebraMap F ℂ ∘ f = χ :=
  Iff.rfl

/-- An `F`-valued function, read in `ℂ`, is a complex character of `b` exactly when, read in `K`, it
is a character of `b` over `K`. -/
@[simp]
theorem algebraMap_comp_mem_complexBlockCharacters_iff {f : G → F} :
    algebraMap F ℂ ∘ f ∈ complexBlockCharacters F K b ↔
      algebraMap F K ∘ f ∈ blockCharacters K b :=
  (algebraMap F ℂ).injective.comp_left.mem_set_image

/-- The trivial character is a complex character of `b` exactly when it is a character of `b` over
`K`. -/
theorem one_mem_complexBlockCharacters_iff :
    (fun _ ↦ 1 : G → ℂ) ∈ complexBlockCharacters F K b ↔
      (fun _ ↦ 1 : G → K) ∈ blockCharacters K b := by
  simpa [Function.comp_def] using
    algebraMap_comp_mem_complexBlockCharacters_iff (K := K) (b := b) (f := fun _ : G ↦ (1 : F))

end Defs

section Partition

variable {G F K : Type*} [Group G] [Finite G] [Field F] [Algebra F ℂ] [Field K]
  [Algebra F K]

/-- The complex characters of `b` are irreducible, when `F` is a splitting field for `G`. -/
theorem complexBlockCharacters_subset_irreducibleCharacters {O : Type*} [CommSemiring O]
    [Algebra O K]
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1) (b : O[G]) :
    complexBlockCharacters F K b ⊆ irreducibleCharacters ℂ G := by
  rintro _ ⟨f, hf, rfl⟩
  exact (algebraMap_comp_mem_irreducibleCharacters_iff ℂ hF).mpr <|
    (algebraMap_comp_mem_irreducibleCharacters_iff K hF).mp <|
      blockCharacters_subset_irreducibleCharacters K b hf

variable {O : Type*} [CommRing O] [Algebra O K] [FaithfulSMul O K]

/-- **Every block has a complex irreducible character**, when `F` is a splitting field for
`G` and `O` embeds in `K`. -/
theorem complexBlockCharacters_nonempty
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1)
    {b : Subalgebra.center O O[G]} (hb : IsIdempotentElem b) (h0 : b ≠ 0) :
    (complexBlockCharacters F K (b : O[G])).Nonempty := by
  obtain ⟨χ, hχ⟩ := blockCharacters_nonempty K hb h0
  obtain ⟨f, -, rfl⟩ := (bijOn_algebraMap_comp_irreducibleCharacters K hF).surjOn
    (blockCharacters_subset_irreducibleCharacters K _ hχ)
  exact ⟨_, f, hχ, rfl⟩

/-- **Every complex irreducible character lies in exactly one block.** Let `F` be a common subfield
of `ℂ` and of `K` that is a splitting field for `G`, and let `O` embed in `K`. Every irreducible
complex character of `G` belongs to exactly one block of `O[G]`. -/
theorem existsUnique_isBlockIdempotent_mem_complexBlockCharacters
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1)
    {χ : G → ℂ} (hχ : χ ∈ irreducibleCharacters ℂ G) :
    ∃! b : Subalgebra.center O O[G],
      IsBlockIdempotent b ∧ χ ∈ complexBlockCharacters F K (b : O[G]) := by
  obtain ⟨f, hf, rfl⟩ := (bijOn_algebraMap_comp_irreducibleCharacters ℂ hF).surjOn hχ
  have : CharZero F := (algebraMap F ℂ).charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  simpa using existsUnique_isBlockIdempotent_mem_blockCharacters (O := O)
    ((algebraMap_comp_mem_irreducibleCharacters_iff K hF).mpr hf)

end Partition

/-! ### The block congruence at the place below a maximal ideal -/

section SameBlock

variable {G : Type*} [Group G] [Finite G] {F : Type*} [Field F] [NumberField F] [Algebra F ℂ]
  {M : Ideal (integralClosure ℤ ℂ)} [M.IsMaximal] {χ ψ : G → ℂ}

/-- The completion of `F` at the place below `M`. -/
local notation "Fᵥ" => IsDedekindDomain.HeightOneSpectrum.adicCompletion F (placeBelow F M)

/-- The valuation ring of the completion of `F` at the place below `M`. -/
local notation "Oᵥ" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F (placeBelow F M)

/-- An element of `F` that is an algebraic integer lies in `M` exactly when it lies in the maximal
ideal of the valuation ring of the completion of `F` at the place below `M`. -/
private theorem exists_mem_eq_iff_exists_mem_maximalIdeal_eq {x : F} (hx : IsIntegral ℤ x) :
    (∃ y ∈ M, (y : ℂ) = algebraMap F ℂ x) ↔
      ∃ y ∈ maximalIdeal Oᵥ, algebraMap Oᵥ Fᵥ y = algebraMap F Fᵥ x := by
  obtain ⟨x, rfl⟩ : ∃ x' : 𝓞 F, algebraMap (𝓞 F) F x' = x := ⟨⟨x, hx⟩, rfl⟩
  let y : integralClosure ℤ ℂ := ⟨algebraMap F ℂ x, (RingOfIntegers.isIntegral_coe x).map
    (IsScalarTower.toAlgHom ℤ F ℂ)⟩
  have hM : (∃ y ∈ M, (y : ℂ) = algebraMap F ℂ x) ↔ y ∈ M :=
    ⟨fun ⟨z, hz, h⟩ ↦ by rwa [show y = z from Subtype.ext h.symm], fun h ↦ ⟨y, h, rfl⟩⟩
  have hO : algebraMap Oᵥ Fᵥ (algebraMap (𝓞 F) Oᵥ x) = algebraMap F Fᵥ x :=
    ((placeBelow F M).algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers x).symm
  have hm : (∃ y ∈ maximalIdeal Oᵥ, algebraMap Oᵥ Fᵥ y = algebraMap F Fᵥ x) ↔
      algebraMap (𝓞 F) Oᵥ x ∈ maximalIdeal Oᵥ :=
    ⟨fun ⟨z, hz, h⟩ ↦ by rwa [FaithfulSMul.algebraMap_injective Oᵥ Fᵥ (hO.trans h.symm)],
      fun h ↦ ⟨_, h, hO⟩⟩
  rw [hM, hm, ← mem_asIdeal_placeBelow_iff (x := x) rfl,
    ← (placeBelow F M).under_maximalIdeal_adicCompletionIntegers (K := F)]
  exact Ideal.mem_comap

/-- **The block congruence is the partition by blocks.** Let `M` be a maximal ideal of the algebraic
integers, `F ⊆ ℂ` a number field that is a splitting field for `G`, and `O` the valuation ring of
the completion of `F` at the place below `M`. Two irreducible complex characters of `G` are in the
relation `SameBlock M` exactly when they belong to one block of `O[G]`. -/
theorem sameBlock_iff_exists_mem_complexBlockCharacters
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1)
    (hχ : χ ∈ irreducibleCharacters ℂ G)
    (hψ : ψ ∈ irreducibleCharacters ℂ G) :
    SameBlock M χ ψ ↔ ∃ b : Subalgebra.center Oᵥ Oᵥ[G], IsBlockIdempotent b ∧
      χ ∈ complexBlockCharacters F Fᵥ (b : Oᵥ[G]) ∧
        ψ ∈ complexBlockCharacters F Fᵥ (b : Oᵥ[G]) := by
  classical
  have := Fintype.ofFinite G
  have hbij := bijOn_algebraMap_comp_irreducibleCharacters (G := G) ℂ hF
  obtain ⟨f, hf, rfl⟩ := hbij.surjOn hχ
  obtain ⟨f', hf', rfl⟩ := hbij.surjOn hψ
  have hFv := (algebraMap F Fᵥ).injective
  have : CharZero Fᵥ := charZero_of_injective_algebraMap hFv
  simp only [algebraMap_comp_mem_complexBlockCharacters_iff]
  rw [exists_isBlockIdempotent_mem_blockCharacters_iff (scalarSchur_of_algebra hF Fᵥ)
    ((algebraMap_comp_mem_irreducibleCharacters_iff _ hF).mpr hf)
    ((algebraMap_comp_mem_irreducibleCharacters_iff _ hF).mpr hf'), sameBlock_iff]
  refine forall_congr' fun g ↦ ?_
  -- The differences of central character values are algebraic integers of `F`.
  have hint : IsIntegral ℤ ((Nat.card (ConjClasses.mk g).carrier : F) *
      (f g / f 1 - f' g / f' 1)) := by
    obtain ⟨_, ρ, hρ, hρχ⟩ := mem_irreducibleCharacters_iff.mp hχ
    obtain ⟨_, σ, hσ, hσψ⟩ := mem_irreducibleCharacters_iff.mp hψ
    rw [← isIntegral_algebraMap_iff (B := ℂ)]
    have h := (Representation.isIntegral_centralCharacter_classSumCenter ρ (ConjClasses.mk g)).sub
      (Representation.isIntegral_centralCharacter_classSumCenter σ (ConjClasses.mk g))
    rw [Representation.centralCharacter_classSumCenter ρ rfl
        (apply_one_ne_zero_of_mem_irreducibleCharacters <|
          mem_irreducibleCharacters_iff.mpr ⟨_, ρ, hρ, rfl⟩),
      Representation.centralCharacter_classSumCenter σ rfl
        (apply_one_ne_zero_of_mem_irreducibleCharacters <|
          mem_irreducibleCharacters_iff.mpr ⟨_, σ, hσ, rfl⟩), hρχ, hσψ] at h
    simpa [mul_sub, mul_div_assoc] using h
  simpa using exists_mem_eq_iff_exists_mem_maximalIdeal_eq (M := M) hint

/-- **The class of a character of `B` is `Irr(B)`.** If the irreducible complex character `ψ`
belongs to the block of `O[G]` with idempotent `b`, for `O` the valuation ring of the completion of
`F` at the place below `M`, the irreducible characters in the relation `SameBlock M` with `ψ` are
the complex characters of the block. -/
theorem setOf_sameBlock_eq_complexBlockCharacters
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1)
    {b : Subalgebra.center Oᵥ Oᵥ[G]} (hb : IsBlockIdempotent b)
    (hψ : ψ ∈ complexBlockCharacters F Fᵥ (b : Oᵥ[G])) :
    {χ ∈ irreducibleCharacters ℂ G | SameBlock M χ ψ} =
      complexBlockCharacters F Fᵥ (b : Oᵥ[G]) := by
  have hsub := complexBlockCharacters_subset_irreducibleCharacters (K := Fᵥ) hF (b : Oᵥ[G])
  ext χ
  refine ⟨fun ⟨hχ, h⟩ ↦ ?_, fun hχ ↦ ⟨hsub hχ,
    (sameBlock_iff_exists_mem_complexBlockCharacters hF (hsub hχ) (hsub hψ)).mpr
      ⟨b, hb, hχ, hψ⟩⟩⟩
  obtain ⟨b', hb', hχ', hψ'⟩ :=
    (sameBlock_iff_exists_mem_complexBlockCharacters hF hχ (hsub hψ)).mp h
  rwa [(existsUnique_isBlockIdempotent_mem_complexBlockCharacters hF (hsub hψ)).unique
    ⟨hb, hψ⟩ ⟨hb', hψ'⟩]

/-- **The class of the trivial character is `Irr(B₀(G))`**: the irreducible complex characters in
the relation `SameBlock M` with the trivial character are those of the block of `O[G]` that reduces
to the principal block of `k[G]`, for `O` the valuation ring of the completion of `F` at the place
below `M` and `k` its residue field. -/
theorem setOf_sameBlock_one_eq_complexBlockCharacters
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1)
    {b : Subalgebra.center Oᵥ Oᵥ[G]} (hb : IsBlockIdempotent b)
    (hb₀ : centerMapRingHom G (residue Oᵥ) b = principalBlockIdempotent (ResidueField Oᵥ) G) :
    {χ ∈ irreducibleCharacters ℂ G | SameBlock M χ fun _ ↦ 1} =
      complexBlockCharacters F Fᵥ (b : Oᵥ[G]) :=
  have : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap F Fᵥ).injective
  setOf_sameBlock_eq_complexBlockCharacters hF hb <|
    one_mem_complexBlockCharacters_iff.mpr <|
      hb.one_mem_blockCharacters_iff_centerMapRingHom_eq.mpr hb₀

/-- **The classes of the block congruence are the sets `Irr(B)`.** The classes of `SameBlock M` on
the irreducible complex characters of `G` are the sets of complex characters of the blocks of
`O[G]`, for `O` the valuation ring of the completion of `F` at the place below `M`. -/
theorem image_setOf_sameBlock_eq_image_complexBlockCharacters
    (hF : ∀ V : FDRep F G, Simple V → Module.finrank F (V ⟶ V) = 1) :
    (fun ψ ↦ {χ ∈ irreducibleCharacters ℂ G | SameBlock M χ ψ}) '' irreducibleCharacters ℂ G =
      (fun b : Subalgebra.center Oᵥ Oᵥ[G] ↦ complexBlockCharacters F Fᵥ (b : Oᵥ[G])) ''
        {b | IsBlockIdempotent b} := by
  ext S
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨b, ⟨hb, hψb⟩, -⟩ := existsUnique_isBlockIdempotent_mem_complexBlockCharacters
      (O := Oᵥ) (K := Fᵥ) hF hψ
    exact ⟨b, hb, (setOf_sameBlock_eq_complexBlockCharacters hF hb hψb).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨ψ, hψ⟩ := complexBlockCharacters_nonempty (F := F) (K := Fᵥ) hF
      hb.isIdempotentElem hb.ne_zero
    exact ⟨ψ, complexBlockCharacters_subset_irreducibleCharacters hF _ hψ,
      setOf_sameBlock_eq_complexBlockCharacters hF hb hψ⟩

end SameBlock

end TauCeti
