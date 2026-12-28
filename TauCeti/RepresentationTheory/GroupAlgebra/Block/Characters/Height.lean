/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.RepresentationTheory.CharacterTable.Degree.Valuation
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.CharacterTable.BaseChange
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Principal
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.ScalarExtension
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup

/-!
# Heights and defects of the characters of a block

Let `(K, O, k)` be a `p`-modular system, `G` a finite group with `|G|_p = p ^ a`, `B` a block of
`O[G]` whose reduction `e_B ∈ k[G]` has defect `d`, and `χ` an ordinary character of `B`. The
**height** of `χ` is `h(χ) = ν(χ(1)) - (a - d)` and its **defect** is `d(χ) = a - ν(χ(1))`, where
`ν(n)` is the exponent of `p` in `n` (Martínez, §3.2, p. 18). The exponent `ν(χ(1))` is
`TauCeti.degreeValuation p χ`. The characters of height zero form the set `Irr₀(B)`.

The subtractions are those of `ℕ`. The first, `a - d`, never truncates, as `d ≤ a`
(`TauCeti.blockDefect_le`). For absolutely irreducible characters `ν(χ(1)) ≤ a`
(`Representation.IsAbsolutelyIrreducible.degreeValuation_character_le`,
`TauCeti.degreeValuation_le_of_mem_irreducibleCharacters`), so `a - ν(χ(1))` does not
truncate either. That `ν(χ(1)) - (a - d)` does not truncate is the divisibility
`p ^ (a - d) ∣ χ(1)` in Brauer's theorem on heights, which this file neither proves nor uses.

The definitions make sense for every function `χ : G → K` and every element `e` of a group algebra
`k[G]`. For general `e` the height is computed from the defect group chosen in
`TauCeti.blockDefect`. For a primitive idempotent of `k[G]^G`, in particular for a block idempotent,
with `k` an Artinian ring of characteristic `p`, it does not depend on that choice: for every defect
group `D`, `h(χ) = ν(χ(1)) - (ν |G| - ν |D|)` (`TauCeti.characterHeight_eq`,
`TauCeti.IsBlockIdempotent.characterHeight_eq`).

## Main definitions

* `TauCeti.characterHeight p e χ`: the height `ν(χ(1)) - (a - d)`, with `d` the defect of `e`.
* `TauCeti.characterDefect p χ`: the defect `a - ν(χ(1))`.
* `TauCeti.heightZeroCharacters K p π b`: the set `Irr₀(B)` of the characters of `b ∈ O[G]` of
  height zero, the defect being that of the reduction of `b` along `π : O →+* k`.

## Main results

* `TauCeti.characterHeight_eq`, `TauCeti.IsBlockIdempotent.characterHeight_eq`: the height in
  terms of any defect group, for a primitive idempotent of `k[G]^G` and for a block idempotent.
* `TauCeti.characterHeight_eq_zero_iff`: `h(χ) = 0` exactly when `ν(χ(1)) ≤ a - d`.
* `TauCeti.characterHeight_eq_zero_of_apply_one_eq_one`: `h(χ) = 0` if `χ(1) = 1`.
* `TauCeti.characterHeight_le_blockDefect`: `h(χ) ≤ d`, if `ν(χ(1)) ≤ a`.
* `TauCeti.characterDefect_add_degreeValuation`: `d(χ) + ν(χ(1)) = a`, if `ν(χ(1)) ≤ a`;
  `TauCeti.characterDefect_eq_zero_iff`: `d(χ) = 0` exactly when `a ≤ ν(χ(1))`.
* `TauCeti.characterHeight_domCongr`, `TauCeti.IsBlockIdempotent.characterHeight_domCongr`,
  `TauCeti.IsBlockIdempotent.mem_heightZeroCharacters_domCongr_iff`,
  `TauCeti.IsBlockIdempotent.ncard_heightZeroCharacters_domCongr`: invariance under isomorphisms
  of groups.
* `TauCeti.characterHeight_mapRingHom`, `TauCeti.characterHeight_ringHom_comp`: invariance under
  extension of the two coefficient fields.
* `TauCeti.heightZeroCharacters_eq_blockCharacters_of_blockDefect_eq_zero`,
  `TauCeti.heightZeroCharacters_eq_blockCharacters_of_isMulCommutative`: over a splitting field
  `Irr₀(B) = Irr(B)` for a block of defect zero and for a block of a commutative group.
* `TauCeti.characterHeight_principalBlockIdempotent`,
  `TauCeti.IsBlockIdempotent.characterHeight_of_isPGroup`: in the principal block, and in the block
  of a `p`-group, `h(χ) = ν(χ(1))`;
  `TauCeti.IsBlockIdempotent.characterHeight_character_eq_zero_iff_of_isPGroup`: in the latter,
  the absolutely irreducible characters of height zero are the linear ones.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  <https://www.uv.es/jomimar8/pdfs/course%20notes.pdf>, §3.2, p. 18.
-/

public section

open CategoryTheory MonoidAlgebra

namespace TauCeti

/-! ### Heights and defects -/

section Height

variable {k G K : Type*} [CommSemiring k] [Group G] [AddMonoidWithOne K]

/-- The **height** `h(χ) = ν(χ(1)) - (a - d)` of `χ : G → K` in the block with idempotent
`e ∈ k[G]`, where `|G|_p = p ^ a` and `d` is the defect of `e` (Martínez, §3.2, p. 18). The
subtraction is that of `ℕ`. It does not truncate when `p ^ (a - d)` divides `χ(1)`, which
is the divisibility half of Brauer's theorem on heights. -/
noncomputable def characterHeight (p : ℕ) (e : MonoidAlgebra k G) (χ : G → K) : ℕ :=
  degreeValuation p χ - ((Nat.card G).factorization p - blockDefect p e)

/-- The defining formula of `TauCeti.characterHeight`. -/
theorem characterHeight_def (p : ℕ) (e : MonoidAlgebra k G) (χ : G → K) :
    characterHeight p e χ =
      degreeValuation p χ - ((Nat.card G).factorization p - blockDefect p e) := by
  rw [characterHeight]

/-- The **defect** `d(χ) = a - ν(χ(1))` of `χ : G → K`, where `|G|_p = p ^ a` (Martínez, §3.2,
p. 18). The subtraction does not truncate when `χ(1)` divides `|G|`. -/
noncomputable def characterDefect (p : ℕ) (χ : G → K) : ℕ :=
  (Nat.card G).factorization p - degreeValuation p χ

/-- The defining formula of `TauCeti.characterDefect`. -/
theorem characterDefect_def (p : ℕ) (χ : G → K) :
    characterDefect p χ = (Nat.card G).factorization p - degreeValuation p χ := by
  rw [characterDefect]

variable {p : ℕ} {e : MonoidAlgebra k G} {χ : G → K}

/-- The defect of a character is zero exactly when `a ≤ ν(χ(1))`, where `|G|_p = p ^ a`. -/
theorem characterDefect_eq_zero_iff :
    characterDefect p χ = 0 ↔ (Nat.card G).factorization p ≤ degreeValuation p χ := by
  rw [characterDefect_def, Nat.sub_eq_zero_iff_le]

/-- **`d(χ) + ν(χ(1)) = a`**, where `|G|_p = p ^ a`, for a character with `ν(χ(1)) ≤ a`. -/
theorem characterDefect_add_degreeValuation
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) :
    characterDefect p χ + degreeValuation p χ = (Nat.card G).factorization p := by
  rw [characterDefect_def, Nat.sub_add_cancel hχ]

/-- The trivial character has defect `a`, where `|G|_p = p ^ a`. -/
@[simp]
theorem characterDefect_const_one [CharZero K] (p : ℕ) :
    characterDefect p (fun _ : G ↦ (1 : K)) = (Nat.card G).factorization p := by
  rw [characterDefect_def, degreeValuation_const_one, Nat.sub_zero]

/-- A linear character has defect `a`, where `|G|_p = p ^ a`. -/
@[simp]
theorem characterDefect_linear {K : Type*} [Semiring K] [CharZero K] (p : ℕ) (χ : G →* Kˣ) :
    characterDefect p (fun g ↦ (χ g : K)) = (Nat.card G).factorization p := by
  rw [characterDefect_def, degreeValuation_linear, Nat.sub_zero]

/-- In a block of full defect `a`, the height is the exponent of `p` in the degree. -/
theorem characterHeight_of_blockDefect_eq (he : blockDefect p e = (Nat.card G).factorization p) :
    characterHeight p e χ = degreeValuation p χ := by
  rw [characterHeight_def, he, Nat.sub_self, Nat.sub_zero]

/-- **Heights for `e = 1`**: the element `1` of `k[G]`, `G` finite, has full defect, so the height
of `χ` is the exponent of `p` in `χ(1)`. -/
@[simp]
theorem characterHeight_one [Nontrivial k] [Finite G] (p : ℕ) (χ : G → K) :
    characterHeight p (1 : MonoidAlgebra k G) χ = degreeValuation p χ :=
  characterHeight_of_blockDefect_eq (blockDefect_one k G p)

/-- The height is zero exactly when `ν(χ(1)) ≤ a - d`. -/
theorem characterHeight_eq_zero_iff : characterHeight p e χ = 0 ↔
    degreeValuation p χ ≤ (Nat.card G).factorization p - blockDefect p e := by
  rw [characterHeight_def, Nat.sub_eq_zero_iff_le]

/-- A character of degree `1` has height `0` in every block. -/
theorem characterHeight_eq_zero_of_apply_one_eq_one [CharZero K] (h : χ 1 = 1) :
    characterHeight p e χ = 0 := by
  simp [characterHeight_def, degreeValuation_eq (n := 1) (by simpa using h)]

/-- The trivial character has height `0` in every block. -/
@[simp]
theorem characterHeight_const_one [CharZero K] (p : ℕ) (e : MonoidAlgebra k G) :
    characterHeight p e (fun _ : G ↦ (1 : K)) = 0 :=
  characterHeight_eq_zero_of_apply_one_eq_one rfl

/-- A linear character has height `0` in every block. -/
@[simp]
theorem characterHeight_linear {K : Type*} [Semiring K] [CharZero K] (p : ℕ)
    (e : MonoidAlgebra k G) (χ : G →* Kˣ) : characterHeight p e (fun g ↦ (χ g : K)) = 0 :=
  characterHeight_eq_zero_of_apply_one_eq_one (by simp)

/-- **Defect zero.** In a block of defect zero every character whose degree has `ν(χ(1)) ≤ a` has
height zero. -/
theorem characterHeight_eq_zero_of_blockDefect_eq_zero (he : blockDefect p e = 0)
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) : characterHeight p e χ = 0 := by
  rwa [characterHeight_eq_zero_iff, he, Nat.sub_zero]

/-- **The height is at most the defect of the block**, for a character with `ν(χ(1)) ≤ a`. -/
theorem characterHeight_le_blockDefect
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) :
    characterHeight p e χ ≤ blockDefect p e := by
  rw [characterHeight_def]
  lia

end Height

/-! ### Invariance -/

section Invariance

variable {G K : Type*} [Group G]

/-- The defect of a character is invariant under isomorphisms of groups. -/
@[simp]
theorem characterDefect_comp [AddMonoidWithOne K] {G' : Type*} [Group G'] (p : ℕ) (χ : G → K)
    (σ : G' ≃* G) :
    characterDefect p (χ ∘ σ) = characterDefect p χ := by
  rw [characterDefect_def, characterDefect_def, degreeValuation_comp, Nat.card_congr σ.toEquiv]

/-- The defect of a character does not change when its values are moved by a homomorphism of
the coefficients, for instance of fields. -/
@[simp]
theorem characterDefect_ringHom_comp {L : Type*} [DivisionRing K] [Semiring L] [Nontrivial L]
    (f : K →+* L) (p : ℕ) (χ : G → K) :
    characterDefect p (f ∘ χ) = characterDefect p χ := by
  rw [characterDefect_def, characterDefect_def, degreeValuation_ringHom_comp]

/-- The height of a character does not change when its values are moved by a homomorphism of
the coefficients, for instance of fields. -/
@[simp]
theorem characterHeight_ringHom_comp {k : Type*} [CommSemiring k] {L : Type*} [DivisionRing K]
    [Semiring L] [Nontrivial L] (f : K →+* L) (p : ℕ) (e : MonoidAlgebra k G) (χ : G → K) :
    characterHeight p e (f ∘ χ) = characterHeight p e χ := by
  rw [characterHeight_def, characterHeight_def, degreeValuation_ringHom_comp]

/-- **Heights are invariant under extension of the residue field**: for injective `f : k →+* k'`,
the heights for `e ∈ k[G]` and for its image in `k'[G]` agree. -/
theorem characterHeight_mapRingHom [AddMonoidWithOne K] {k k' : Type*} [CommSemiring k]
    [CommSemiring k'] {f : k →+* k'} (hf : Function.Injective f) (p : ℕ)
    (e : MonoidAlgebra k G) (χ : G → K) :
    characterHeight p (mapRingHom G f e) χ = characterHeight p e χ := by
  rw [characterHeight_def, characterHeight_def, blockDefect_mapRingHom hf]

end Invariance

/-! ### Characters of height zero -/

section HeightZero

variable {O k G : Type*} [CommSemiring O] [CommSemiring k] [Group G] (K : Type*) [Field K]
  [Algebra O K]

/-- The **characters of height zero** `Irr₀(B)` of a block: the characters of `b ∈ O[G]` over `K`
whose height is zero, with respect to the defect of the reduction of `b` along `π : O →+* k`
(Martínez, §3.2, p. 18). -/
def heightZeroCharacters (p : ℕ) (π : O →+* k) (b : MonoidAlgebra O G) : Set (G → K) :=
  {χ | χ ∈ blockCharacters K b ∧ characterHeight p (mapRingHom G π b) χ = 0}

variable {K} {p : ℕ} {π : O →+* k} {b : MonoidAlgebra O G} {χ : G → K}

theorem mem_heightZeroCharacters_iff : χ ∈ heightZeroCharacters K p π b ↔
    χ ∈ blockCharacters K b ∧ characterHeight p (mapRingHom G π b) χ = 0 :=
  Iff.rfl

variable (K p π b) in
/-- The characters of height zero of a block are characters of the block. -/
theorem heightZeroCharacters_subset_blockCharacters :
    heightZeroCharacters K p π b ⊆ blockCharacters K b :=
  fun _ hχ ↦ hχ.1

variable (K p π b) in
/-- **`Irr₀(B)` is invariant under extension of the residue field.** -/
theorem heightZeroCharacters_ringHom_comp {k' : Type*} [CommSemiring k'] {f : k →+* k'}
    (hf : Function.Injective f) :
    heightZeroCharacters K p (f.comp π) b = heightZeroCharacters K p π b := by
  ext χ
  rw [mem_heightZeroCharacters_iff, mem_heightZeroCharacters_iff,
    ← characterHeight_mapRingHom hf p (mapRingHom G π b) χ, mapRingHom_comp, RingHom.comp_apply]

/-- **Defect zero.** When `K` splits `G`, every character of a block of defect zero has height
zero: `Irr₀(B) = Irr(B)`. -/
theorem heightZeroCharacters_eq_blockCharacters_of_blockDefect_eq_zero [CharZero K] [Finite G]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
    (hb : blockDefect p (mapRingHom G π b) = 0) :
    heightZeroCharacters K p π b = blockCharacters K b :=
  (heightZeroCharacters_subset_blockCharacters K p π b).antisymm fun _ hχ ↦
    mem_heightZeroCharacters_iff.2 ⟨hχ, characterHeight_eq_zero_of_blockDefect_eq_zero hb <|
      degreeValuation_le_of_mem_irreducibleCharacters hK p
        (blockCharacters_subset_irreducibleCharacters K b hχ)⟩

/-- **Commutative groups.** When `K` splits the finite commutative group `G`, all its irreducible
characters are linear, so have height zero: `Irr₀(B) = Irr(B)` for every block `B`. -/
theorem heightZeroCharacters_eq_blockCharacters_of_isMulCommutative [CharZero K] [Finite G]
    [IsMulCommutative G] (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) :
    heightZeroCharacters K p π b = blockCharacters K b := by
  refine (heightZeroCharacters_subset_blockCharacters K p π b).antisymm fun χ hχ ↦
    mem_heightZeroCharacters_iff.2 ⟨hχ, characterHeight_eq_zero_of_apply_one_eq_one ?_⟩
  have h : algebraMap K (AlgebraicClosure K) (χ 1) = 1 :=
    apply_one_eq_one_of_mem_irreducibleCharacters_of_isMulCommutative <|
      (algebraMap_comp_mem_irreducibleCharacters_iff (AlgebraicClosure K) hK).2
        (blockCharacters_subset_irreducibleCharacters K b hχ)
  exact (algebraMap K (AlgebraicClosure K)).injective (h.trans (map_one _).symm)

end HeightZero

/-! ### Heights for primitive idempotents and in a block -/

section Primitive

variable {k G K : Type*} [CommRing k] [IsArtinianRing k] [Group G] [Finite G]
  [AddMonoidWithOne K] {p : ℕ} [CharP k p] {e : conjInvariants k (⊤ : Subgroup G)}

/-- **The height does not depend on the defect group.** For every defect group `D` of a primitive
idempotent `e` of `k[G]^G`, with `k` an Artinian ring of characteristic `p`, and every `χ : G → K`,
the height of `χ` is `ν(χ(1)) - (ν |G| - ν |D|)`. -/
theorem characterHeight_eq (he : IsPrimitiveIdempotent e) {D : Subgroup G}
    (hD : IsDefectGroup k p (e : MonoidAlgebra k G) D) (χ : G → K) :
    characterHeight p (e : MonoidAlgebra k G) χ =
      degreeValuation p χ - ((Nat.card G).factorization p - (Nat.card D).factorization p) := by
  by_cases hp : p.Prime
  swap
  · simp only [characterHeight_def, degreeValuation_of_not_prime hp, Nat.zero_sub]
  have := Fact.mk hp
  rw [characterHeight_def, card_eq_pow_blockDefect he hD, Nat.factorization_pow_self hp]

/-- **Heights are invariant under isomorphisms of groups.** For a primitive idempotent `e` of
`k[G]^G`, with `k` an Artinian ring of characteristic `p`, and `σ : G ≃* G'`, the height of `χ` in
the image of `e` along `σ` is the height of `χ ∘ σ` in `e`. -/
@[simp]
theorem characterHeight_domCongr {G' : Type*} [Group G'] (he : IsPrimitiveIdempotent e)
    (σ : G ≃* G') (χ : G' → K) :
    characterHeight p (MonoidAlgebra.domCongr k k σ (e : MonoidAlgebra k G)) χ =
      characterHeight p (e : MonoidAlgebra k G) (χ ∘ σ) := by
  rw [characterHeight_def, characterHeight_def, blockDefect_domCongr he, degreeValuation_comp,
    Nat.card_congr σ.toEquiv]

end Primitive

namespace IsBlockIdempotent

variable {k G K : Type*} [CommRing k] [IsArtinianRing k] [Group G] [Finite G] {p : ℕ}
  [CharP k p] {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- **The height does not depend on the defect group.** For every defect group `D` of a block
idempotent `b` of `k[G]` and every `χ : G → K`, the height of `χ` is
`ν(χ(1)) - (ν |G| - ν |D|)`. -/
theorem characterHeight_eq [AddMonoidWithOne K] (hb : IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k G) D) (χ : G → K) :
    characterHeight p (b : MonoidAlgebra k G) χ =
      degreeValuation p χ - ((Nat.card G).factorization p - (Nat.card D).factorization p) :=
  TauCeti.characterHeight_eq hb.isPrimitiveIdempotent_conjInvariants hD χ

/-- **Heights are invariant under isomorphisms of groups.** For `σ : G ≃* G'`, the height of `χ`
in the image of `b` along `σ` is the height of `χ ∘ σ` in `b`. For `σ` the conjugation by an element
of a group in which `G` is normal, heights are invariant under conjugation of characters. -/
@[simp]
theorem characterHeight_domCongr [AddMonoidWithOne K] {G' : Type*} [Group G']
    (hb : IsBlockIdempotent b) (σ : G ≃* G') (χ : G' → K) :
    characterHeight p (MonoidAlgebra.domCongr k k σ (b : MonoidAlgebra k G)) χ =
      characterHeight p (b : MonoidAlgebra k G) (χ ∘ σ) :=
  TauCeti.characterHeight_domCongr hb.isPrimitiveIdempotent_conjInvariants σ χ

/-- **`Irr₀(B)` is invariant under isomorphisms of groups.** The characters of height zero of the
image of `b ∈ O[G]` along `σ : G ≃* G'` are the functions on `G'` whose pullback along `σ` is a
character of height zero of `b`. -/
@[simp]
theorem mem_heightZeroCharacters_domCongr_iff [Field K] {O G' : Type*} [CommSemiring O]
    [Algebra O K] [Group G'] {π : O →+* k} {b : Subalgebra.center O (MonoidAlgebra O G)}
    (hb : IsBlockIdempotent (centerMapRingHom G π b)) (σ : G ≃* G') {χ : G' → K} :
    χ ∈ heightZeroCharacters K p π (MonoidAlgebra.domCongr O O σ (b : MonoidAlgebra O G)) ↔
      χ ∘ σ ∈ heightZeroCharacters K p π (b : MonoidAlgebra O G) := by
  rw [mem_heightZeroCharacters_iff, mem_heightZeroCharacters_iff, mem_blockCharacters_domCongr_iff,
    mapRingHom_domCongr, ← coe_centerMapRingHom, hb.characterHeight_domCongr]

/-- **`|Irr₀(B)|` is invariant under isomorphisms of groups.** For `σ : G ≃* G'`, the block
idempotent `b ∈ O[G]` and its image along `σ` have the same number of characters of height zero. -/
theorem ncard_heightZeroCharacters_domCongr [Field K] {O G' : Type*} [CommSemiring O]
    [Algebra O K] [Group G'] {π : O →+* k} {b : Subalgebra.center O (MonoidAlgebra O G)}
    (hb : IsBlockIdempotent (centerMapRingHom G π b)) (σ : G ≃* G') :
    (heightZeroCharacters K p π (MonoidAlgebra.domCongr O O σ (b : MonoidAlgebra O G))).ncard =
      (heightZeroCharacters K p π (b : MonoidAlgebra O G)).ncard := by
  -- `χ ↦ χ ∘ σ` is a bijection between the characters of height zero
  refine Set.ncard_congr (fun χ _ ↦ χ ∘ σ)
    (fun χ hχ ↦ (hb.mem_heightZeroCharacters_domCongr_iff σ).1 hχ)
    (fun χ ψ _ _ h ↦ σ.surjective.injective_comp_right h) fun χ hχ ↦ ⟨χ ∘ σ.symm, ?_, by ext; simp⟩
  refine (hb.mem_heightZeroCharacters_domCongr_iff σ).2 ?_
  rwa [show (χ ∘ σ.symm) ∘ σ = χ by ext; simp]

end IsBlockIdempotent

/-! ### Principal blocks and `p`-groups -/

section FullDefect

variable {k G K : Type*} [Group G] [Finite G] {p : ℕ}

/-- **Heights in the principal block**: the height of `χ` is the exponent of `p` in `χ(1)`. -/
@[simp]
theorem characterHeight_principalBlockIdempotent [Field k] [CharP k p] [AddMonoidWithOne K]
    (χ : G → K) :
    characterHeight p (principalBlockIdempotent k G : MonoidAlgebra k G) χ = degreeValuation p χ :=
  characterHeight_of_blockDefect_eq blockDefect_principalBlockIdempotent

variable [CommRing k] [IsLocalRing k] {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- **Heights in a `p`-group.** For the single block of a finite `p`-group over a local ring in
which `p` is not a unit, the height of `χ` is the exponent of `p` in `χ(1)`. -/
theorem IsBlockIdempotent.characterHeight_of_isPGroup [AddMonoidWithOne K]
    (hb : IsBlockIdempotent b) (hp : ¬IsUnit (p : k)) (hG : IsPGroup p G) (χ : G → K) :
    characterHeight p (b : MonoidAlgebra k G) χ = degreeValuation p χ := by
  by_cases hprime : p.Prime
  swap
  · rw [characterHeight_def, degreeValuation_of_not_prime hprime, Nat.zero_sub]
  have := Fact.mk hprime
  rw [(isBlockIdempotent_iff_eq_one_of_isPGroup hp hG).1 hb, OneMemClass.coe_one,
    characterHeight_one]

/-- **Height zero in a `p`-group.** For the single block of a finite `p`-group over a local ring in
which `p` is not a unit, an absolutely irreducible character has height zero exactly when it is
linear. -/
theorem IsBlockIdempotent.characterHeight_character_eq_zero_iff_of_isPGroup [Field K] [CharZero K]
    [hprime : Fact p.Prime] (hb : IsBlockIdempotent b) (hp : ¬IsUnit (p : k)) (hG : IsPGroup p G)
    {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
    (hρ : ρ.IsAbsolutelyIrreducible) :
    characterHeight p (b : MonoidAlgebra k G) ρ.character = 0 ↔ Module.finrank K V = 1 := by
  rw [hb.characterHeight_of_isPGroup hp hG, degreeValuation_character]
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hprime.out).1 (hn ▸ hρ.finrank_dvd_card)
  rw [hm, Nat.factorization_pow_self hprime.out, Nat.pow_eq_one]
  simp [hprime.out.ne_one]

end FullDefect

end TauCeti
