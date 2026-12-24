/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.CharacterTable.Degree.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.Principal
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Defect.ScalarExtension
import TauCeti.RepresentationTheory.GroupAlgebra.Block.PGroup

/-!
# Heights and defects of the characters of a block

Let `(K, O, k)` be a `p`-modular system, `G` a finite group with `|G|_p = p ^ a`, `B` a block of
`O[G]` whose reduction `e_B ∈ k[G]` has defect `d`, and `χ` an ordinary character of `B`. The
**height** of `χ` is `h(χ) = ν(χ(1)) - (a - d)` and its **defect** is `d(χ) = a - ν(χ(1))`, where
`ν(n)` is the exponent of `p` in `n` (Martínez, §3.2, p. 18). The characters of height zero form
the set `Irr₀(B)`.

The subtractions are those of `ℕ`. The first, `a - d`, never truncates, as `d ≤ a`
(`TauCeti.blockDefect_le`). For absolutely irreducible characters `ν(χ(1)) ≤ a`
(`Representation.IsAbsolutelyIrreducible.degreeValuation_character_le`), so `a - ν(χ(1))` does not
truncate either. That `ν(χ(1)) - (a - d)` does not truncate is the divisibility
`p ^ (a - d) ∣ χ(1)` in Brauer's theorem on heights, which this file does not prove. The results
that need it take `a - d ≤ ν(χ(1))` as a hypothesis.

The definitions make sense for every function `χ : G → K` and every element `e` of a group algebra
`k[G]`. They do not refer to a choice of defect group: for a block idempotent `e` and any of its
defect groups `D`, `h(χ) = ν(χ(1)) - (ν |G| - ν |D|)`
(`TauCeti.IsBlockIdempotent.characterHeight_eq`).

## Main definitions

* `TauCeti.degreeValuation p χ`: the exponent `ν(χ(1))` of `p` in the degree of `χ`.
* `TauCeti.characterHeight p e χ`: the height `ν(χ(1)) - (a - d)`, with `d` the defect of `e`.
* `TauCeti.characterDefect p χ`: the defect `a - ν(χ(1))`.
* `TauCeti.heightZeroCharacters K p π b`: the set `Irr₀(B)` of the characters of `b ∈ O[G]` of
  height zero, the defect being that of the reduction of `b` along `π : O →+* k`.

## Main results

* `TauCeti.IsBlockIdempotent.characterHeight_eq`: the height in terms of any defect group.
* `TauCeti.characterHeight_add_characterDefect`: `h(χ) + d(χ) = d`, if `a - d ≤ ν(χ(1)) ≤ a`.
* `TauCeti.characterHeight_eq_zero_iff`, `TauCeti.characterHeight_eq_zero_iff_characterDefect_eq`:
  under the same hypotheses, `h(χ) = 0` exactly when `ν(χ(1)) = a - d`, and exactly when
  `d(χ) = d`.
* `TauCeti.characterHeight_le_blockDefect`: `h(χ) ≤ d`.
* `TauCeti.IsBlockIdempotent.characterHeight_domCongr`,
  `TauCeti.IsBlockIdempotent.mem_heightZeroCharacters_domCongr_iff`: invariance under isomorphisms
  of groups.
* `TauCeti.characterHeight_mapRingHom`, `TauCeti.characterHeight_ringHom_comp`: invariance under
  extension of the two coefficient fields.
* `TauCeti.characterHeight_principalBlockIdempotent`,
  `TauCeti.IsBlockIdempotent.characterHeight_of_isPGroup`: in the principal block, and in the block
  of a `p`-group, `h(χ) = ν(χ(1))`.

## References

* A. Martínez, *Modular representation theory of finite groups*, §3.2, p. 18.
-/

public section

namespace TauCeti

open MonoidAlgebra

/-! ### The exponent of `p` in a degree -/

section DegreeValuation

variable {G K : Type*} [Group G] [Field K]

/-- The **exponent of `p` in the degree** of `χ : G → K`: for `K` of characteristic zero and
`χ(1) = n` a natural number, as for every character `χ`, it is the exponent `ν(n)` of `p` in `n`
(`TauCeti.degreeValuation_eq`). It is a junk value when `χ(1)` is not a natural number. -/
noncomputable def degreeValuation (p : ℕ) (χ : G → K) : ℕ :=
  (Function.invFun (Nat.cast : ℕ → K) (χ 1)).factorization p

/-- The defining formula of `TauCeti.degreeValuation`. -/
theorem degreeValuation_def (p : ℕ) (χ : G → K) :
    degreeValuation p χ = (Function.invFun (Nat.cast : ℕ → K) (χ 1)).factorization p := by
  rw [degreeValuation]

/-- The exponent of `p` in the degree only depends on the value at `1`, so it is unchanged under
composition with a homomorphism of groups. -/
@[simp]
theorem degreeValuation_comp {G' F : Type*} [Group G'] [FunLike F G' G] [OneHomClass F G' G]
    (p : ℕ) (χ : G → K) (f : F) : degreeValuation p (χ ∘ f) = degreeValuation p χ := by
  simp [degreeValuation_def]

/-- The exponent of `p` in the degree does not change when the values of `χ` are read in a larger
field, or are moved by an automorphism of the field. -/
@[simp]
theorem degreeValuation_ringHom_comp {L : Type*} [Field L] (f : K →+* L) (p : ℕ) (χ : G → K) :
    degreeValuation p (f ∘ χ) = degreeValuation p χ := by
  -- `f (χ 1)` is the image of `n : ℕ` exactly when `χ 1` is, so both sides choose the same `n`.
  simp only [degreeValuation_def, Function.comp_apply, Function.invFun, ← map_natCast f,
    f.injective.eq_iff]

variable [CharZero K]

/-- If `χ(1) = n`, then `degreeValuation p χ` is the exponent of `p` in `n`. -/
theorem degreeValuation_eq {p : ℕ} {χ : G → K} {n : ℕ} (h : χ 1 = n) :
    degreeValuation p χ = n.factorization p := by
  rw [degreeValuation_def, h, Function.leftInverse_invFun Nat.cast_injective n]

/-- The exponent of `p` in the degree of the character of a representation `V` is the exponent of
`p` in `dim V`. -/
@[simp]
theorem degreeValuation_character {V : Type*} [AddCommGroup V] [Module K V] (p : ℕ)
    (ρ : Representation K G V) :
    degreeValuation p ρ.character = (Module.finrank K V).factorization p :=
  degreeValuation_eq ρ.char_one

/-- **The exponent of `p` in the degree of an absolutely irreducible character is at most that in
`|G|`**, since the degree divides `|G|`. -/
theorem _root_.Representation.IsAbsolutelyIrreducible.degreeValuation_character_le [Finite G]
    {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K G V}
    (hρ : ρ.IsAbsolutelyIrreducible) (p : ℕ) :
    degreeValuation p ρ.character ≤ (Nat.card G).factorization p := by
  rw [degreeValuation_character]
  exact (Nat.factorization_le_iff_dvd hρ.finrank_pos.ne' Nat.card_pos.ne').2 hρ.finrank_dvd_card p

end DegreeValuation

/-! ### Heights and defects -/

section Height

variable {k G K : Type*} [CommSemiring k] [Group G] [Field K]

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

/-- In a block of full defect `a`, the height is the exponent of `p` in the degree. -/
theorem characterHeight_of_blockDefect_eq (he : blockDefect p e = (Nat.card G).factorization p) :
    characterHeight p e χ = degreeValuation p χ := by
  rw [characterHeight_def, he, Nat.sub_self, Nat.sub_zero]

/-- **Defect zero.** In a block of defect zero every character whose degree has `ν(χ(1)) ≤ a` has
height zero. -/
theorem characterHeight_eq_zero_of_blockDefect_eq_zero (he : blockDefect p e = 0)
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) : characterHeight p e χ = 0 := by
  rw [characterHeight_def, he, Nat.sub_zero, Nat.sub_eq_zero_of_le hχ]

/-- **Height zero.** If `p ^ (a - d)` divides `χ(1)`, that is `a - d ≤ ν(χ(1))`, then
`h(χ) = 0` exactly when `ν(χ(1)) = a - d`. -/
theorem characterHeight_eq_zero_iff
    (h : (Nat.card G).factorization p - blockDefect p e ≤ degreeValuation p χ) :
    characterHeight p e χ = 0 ↔
      degreeValuation p χ = (Nat.card G).factorization p - blockDefect p e := by
  rw [characterHeight_def]
  lia

variable [Finite G] [Fact p.Prime]

/-- **The height is at most the defect of the block**, for a character with `ν(χ(1)) ≤ a`. -/
theorem characterHeight_le_blockDefect
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) :
    characterHeight p e χ ≤ blockDefect p e := by
  have := blockDefect_le (p := p) e
  rw [characterHeight_def]
  lia

/-- **Height plus defect.** If `a - d ≤ ν(χ(1)) ≤ a`, then `h(χ) + d(χ) = d`. The first inequality
is the divisibility half of Brauer's theorem on heights and the second holds when `χ(1)` divides
`|G|`. -/
theorem characterHeight_add_characterDefect
    (h : (Nat.card G).factorization p - blockDefect p e ≤ degreeValuation p χ)
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) :
    characterHeight p e χ + characterDefect p χ = blockDefect p e := by
  have := blockDefect_le (p := p) e
  rw [characterHeight_def, characterDefect_def]
  lia

/-- **Height zero through the defect of the character.** If `a - d ≤ ν(χ(1)) ≤ a`, then `h(χ) = 0`
exactly when the defect `d(χ)` of `χ` is the defect `d` of the block. -/
theorem characterHeight_eq_zero_iff_characterDefect_eq
    (h : (Nat.card G).factorization p - blockDefect p e ≤ degreeValuation p χ)
    (hχ : degreeValuation p χ ≤ (Nat.card G).factorization p) :
    characterHeight p e χ = 0 ↔ characterDefect p χ = blockDefect p e := by
  have := characterHeight_add_characterDefect h hχ
  lia

end Height

/-! ### Invariance -/

section Invariance

variable {G K : Type*} [Group G] [Field K]

/-- The defect of a character is invariant under isomorphisms of groups. -/
@[simp]
theorem characterDefect_comp {G' : Type*} [Group G'] (p : ℕ) (χ : G → K) (σ : G' ≃* G) :
    characterDefect p (χ ∘ σ) = characterDefect p χ := by
  rw [characterDefect_def, characterDefect_def, degreeValuation_comp, Nat.card_congr σ.toEquiv]

/-- The defect of a character does not change when its values are moved by a homomorphism of
fields. -/
@[simp]
theorem characterDefect_ringHom_comp {L : Type*} [Field L] (f : K →+* L) (p : ℕ) (χ : G → K) :
    characterDefect p (f ∘ χ) = characterDefect p χ := by
  rw [characterDefect_def, characterDefect_def, degreeValuation_ringHom_comp]

/-- The height of a character does not change when its values are moved by a homomorphism of
fields. -/
@[simp]
theorem characterHeight_ringHom_comp {k : Type*} [CommSemiring k] {L : Type*} [Field L]
    (f : K →+* L) (p : ℕ) (e : MonoidAlgebra k G) (χ : G → K) :
    characterHeight p e (f ∘ χ) = characterHeight p e χ := by
  rw [characterHeight_def, characterHeight_def, degreeValuation_ringHom_comp]

/-- **Heights are invariant under extension of the residue field**: for injective `f : k →+* k'`,
the heights for `e ∈ k[G]` and for its image in `k'[G]` agree. -/
theorem characterHeight_mapRingHom {k k' : Type*} [CommSemiring k] [CommSemiring k'] {f : k →+* k'}
    (hf : Function.Injective f) (p : ℕ) (e : MonoidAlgebra k G) (χ : G → K) :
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

end HeightZero

/-! ### Heights in a block -/

namespace IsBlockIdempotent

variable {k G K : Type*} [CommRing k] [IsArtinianRing k] [Group G] [Finite G] [Field K] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] {b : Subalgebra.center k (MonoidAlgebra k G)}

/-- **The height does not depend on the defect group.** For every defect group `D` of a block
idempotent `b` of `k[G]` and every `χ` with `χ(1) = n`, the height of `χ` is
`ν(n) - (ν |G| - ν |D|)`. -/
theorem characterHeight_eq [CharZero K] (hb : IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup k p (b : MonoidAlgebra k G) D) {χ : G → K} {n : ℕ} (hn : χ 1 = n) :
    characterHeight p (b : MonoidAlgebra k G) χ =
      padicValNat p n - (padicValNat p (Nat.card G) - padicValNat p (Nat.card D)) := by
  rw [characterHeight_def, degreeValuation_eq hn, hb.card_eq_pow_blockDefect hD,
    padicValNat.prime_pow, Nat.factorization_def _ hp.out, Nat.factorization_def _ hp.out]

/-- **Heights are invariant under isomorphisms of groups.** For `σ : G ≃* G'`, the height of `χ`
in the image of `b` along `σ` is the height of `χ ∘ σ` in `b`. For `σ` the conjugation by an element
of a group in which `G` is normal, heights are invariant under conjugation of characters. -/
@[simp]
theorem characterHeight_domCongr {G' : Type*} [Group G'] (hb : IsBlockIdempotent b) (σ : G ≃* G')
    (χ : G' → K) :
    characterHeight p (domCongr k k σ (b : MonoidAlgebra k G)) χ =
      characterHeight p (b : MonoidAlgebra k G) (χ ∘ σ) := by
  rw [characterHeight_def, characterHeight_def, hb.blockDefect_domCongr, degreeValuation_comp,
    Nat.card_congr σ.toEquiv]

/-- **`Irr₀(B)` is invariant under isomorphisms of groups.** The characters of height zero of the
image of `b ∈ O[G]` along `σ : G ≃* G'` are the functions on `G'` whose pullback along `σ` is a
character of height zero of `b`. -/
theorem mem_heightZeroCharacters_domCongr_iff {O G' : Type*} [CommSemiring O] [Algebra O K]
    [Group G'] {π : O →+* k} {b : Subalgebra.center O (MonoidAlgebra O G)}
    (hb : IsBlockIdempotent (centerMapRingHom G π b)) (σ : G ≃* G') {χ : G' → K} :
    χ ∈ heightZeroCharacters K p π (domCongr O O σ (b : MonoidAlgebra O G)) ↔
      χ ∘ σ ∈ heightZeroCharacters K p π (b : MonoidAlgebra O G) := by
  rw [mem_heightZeroCharacters_iff, mem_heightZeroCharacters_iff, mem_blockCharacters_domCongr_iff,
    mapRingHom_domCongr, ← coe_centerMapRingHom, hb.characterHeight_domCongr]

end IsBlockIdempotent

/-! ### Principal blocks and `p`-groups -/

section FullDefect

variable {k G K : Type*} [Field k] [Group G] [Finite G] [Field K] {p : ℕ} [hp : Fact p.Prime]
  [CharP k p]

/-- **Heights in the principal block**: the height of `χ` is the exponent of `p` in `χ(1)`. -/
@[simp]
theorem characterHeight_principalBlockIdempotent (χ : G → K) :
    characterHeight p (principalBlockIdempotent k G : MonoidAlgebra k G) χ = degreeValuation p χ :=
  characterHeight_of_blockDefect_eq blockDefect_principalBlockIdempotent

/-- **Heights in a `p`-group.** For the single block of a finite `p`-group, the height of `χ` is
the exponent of `p` in `χ(1)`. -/
theorem IsBlockIdempotent.characterHeight_of_isPGroup
    {b : Subalgebra.center k (MonoidAlgebra k G)} (hb : IsBlockIdempotent b) (hG : IsPGroup p G)
    (χ : G → K) : characterHeight p (b : MonoidAlgebra k G) χ = degreeValuation p χ := by
  rw [(isBlockIdempotent_iff_eq_one_of_isPGroup (p := p) (by simp) hG).1 hb]
  exact characterHeight_of_blockDefect_eq (blockDefect_one k G p)

end FullDefect

end TauCeti
