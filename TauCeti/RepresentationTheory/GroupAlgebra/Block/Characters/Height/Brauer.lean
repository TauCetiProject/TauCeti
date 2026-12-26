/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Height
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift

/-!
# Heights and defects of characters after Brauer's theorem on heights

Let `O` be a Henselian local ring with residue field `k` of characteristic `p`, contained in a field
`K` of characteristic zero, and let `B` be a block of `O[G]`, `G` a finite group with
`|G|_p = p ^ a`, whose reduction in `k[G]` has defect `d`. Write `ν` for the exponent of `p`, and
`h(χ) = ν(χ(1)) - (a - d)` and `d(χ) = a - ν(χ(1))` for the height and the defect of `χ ∈ Irr(B)`
(`TauCeti.characterHeight`, `TauCeti.characterDefect`), with the subtractions of `ℕ`.

By Brauer's theorem on heights `p ^ (a - d)` divides `χ(1)`, so the height does not truncate. If
moreover `K` splits `G`, then `χ(1)` divides `|G|`, so `d(χ)` does not truncate either, and

* `h(χ) + d(χ) = d`;
* `h(χ) = 0` exactly when `d(χ) = d`, exactly when `ν(χ(1)) = a - d`;
* some `χ ∈ Irr(B)` has height zero, so `d` is the largest of the defects `d(χ)`, `χ ∈ Irr(B)`.

The bound `d(χ) ≤ d` does not need `K` to split `G`. The existence of a character of height zero
does: the block `(2 - r - r²)/3` of `ℤ₂[C₃]`, for `C₃ = ⟨r⟩`, has defect `0`, and its only character
over `ℚ₂` has degree `2`, so has height `1`.

## Main results

* `TauCeti.IsBlockIdempotent.sub_blockDefect_le_degreeValuation`,
  `TauCeti.IsBlockIdempotent.characterHeight_add_eq_degreeValuation`: `a - d ≤ ν(χ(1))` and
  `h(χ) + (a - d) = ν(χ(1))`.
* `TauCeti.IsBlockIdempotent.characterHeight_add_characterDefect`: `h(χ) + d(χ) = d`.
* `TauCeti.IsBlockIdempotent.characterHeight_eq_zero_iff_degreeValuation_eq`,
  `TauCeti.IsBlockIdempotent.characterHeight_eq_zero_iff_characterDefect_eq`: the
  characterizations of height zero.
* `TauCeti.IsBlockIdempotent.heightZeroCharacters_nonempty`: `Irr₀(B)` is not empty.
* `TauCeti.IsBlockIdempotent.isGreatest_characterDefect_image_blockCharacters`: the defect of a
  block is the largest defect of its characters.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  <https://www.uv.es/jomimar8/pdfs/course%20notes.pdf>, Theorem 3.4 and §3.2, p. 18.
* W. F. Reynolds, *Blocks and normal subgroups of finite groups*, Nagoya Math. J. 22 (1963), 15–32,
  Introduction, p. 16.
-/

public section

open CategoryTheory IsLocalRing MonoidAlgebra

namespace TauCeti.IsBlockIdempotent

variable {O K G : Type*} [CommRing O] [IsLocalRing O] [HenselianRing O (maximalIdeal O)] [Field K]
  [CharZero K] [Algebra O K] [FaithfulSMul O K] [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p] {b : Subalgebra.center O (MonoidAlgebra O G)} {χ : G → K}

/-- A block of `O[G]` has a defect group `D`, of order `p ^ d`, and the exponent of `p` in `|G : D|`
is `a - d`. -/
private theorem exists_isDefectGroup_factorization_index (hb : IsBlockIdempotent b) :
    ∃ D : Subgroup G,
      IsDefectGroup (ResidueField O) p
        (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) D ∧
      D.index.factorization p = (Nat.card G).factorization p -
        blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) := by
  have hbk : IsBlockIdempotent (centerMapRingHom G (residue O) b) :=
    (isBlockIdempotent_centerMapRingHom_iff (maximalIdeal O) residue_surjective ker_residue
      hb.isIdempotentElem).2 hb
  obtain ⟨D, hD⟩ := hbk.exists_isDefectGroup p
  refine ⟨D, hD, ?_⟩
  rw [← D.card_mul_index, Nat.factorization_mul Nat.card_pos.ne'
    Subgroup.FiniteIndex.index_ne_zero, add_apply, hbk.card_eq_pow_blockDefect hD,
    Nat.factorization_pow_self Fact.out, coe_centerMapRingHom, Nat.add_sub_cancel_left]

/-! ### Characters over any field -/

/-- **Brauer's theorem on heights, divisibility**: `a - d ≤ ν(χ(1))` for every ordinary character
`χ` of a block of defect `d`, where `|G|_p = p ^ a`. The field `K` need not split `G`. -/
theorem sub_blockDefect_le_degreeValuation (hb : IsBlockIdempotent b)
    (hχ : χ ∈ blockCharacters K (b : MonoidAlgebra O G)) :
    (Nat.card G).factorization p -
      blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) ≤ degreeValuation p χ := by
  obtain ⟨D, hD, hi⟩ := hb.exists_isDefectGroup_factorization_index (p := p)
  obtain ⟨n, ρ, hρ, rfl, -⟩ := mem_blockCharacters_iff.1 hχ
  have := hρ.nontrivial
  rw [← hi, degreeValuation_character]
  exact ((Fact.out : p.Prime).pow_dvd_iff_le_factorization Module.finrank_pos.ne').1
    (hb.ordProj_index_dvd_of_mem_blockCharacters hD hχ ρ.char_one)

/-- **The height does not truncate**: `h(χ) + (a - d) = ν(χ(1))` for every ordinary character `χ` of
a block of defect `d`, where `|G|_p = p ^ a`. The field `K` need not split `G`. -/
theorem characterHeight_add_eq_degreeValuation (hb : IsBlockIdempotent b)
    (hχ : χ ∈ blockCharacters K (b : MonoidAlgebra O G)) :
    characterHeight p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) χ +
        ((Nat.card G).factorization p -
          blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G))) =
      degreeValuation p χ := by
  rw [characterHeight_def, Nat.sub_add_cancel (hb.sub_blockDefect_le_degreeValuation hχ)]

/-- **The defect of a character is at most the defect of its block.** The field `K` need not split
`G`. -/
theorem characterDefect_le_blockDefect (hb : IsBlockIdempotent b)
    (hχ : χ ∈ blockCharacters K (b : MonoidAlgebra O G)) :
    characterDefect p χ ≤ blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) := by
  have h := hb.sub_blockDefect_le_degreeValuation (p := p) hχ
  rw [characterDefect_def]
  lia

/-- **Height zero in terms of the degree**: `h(χ) = 0` exactly when `ν(χ(1)) = a - d`, for an
ordinary character `χ` of a block of defect `d`, where `|G|_p = p ^ a`. The field `K` need not split
`G`. -/
theorem characterHeight_eq_zero_iff_degreeValuation_eq (hb : IsBlockIdempotent b)
    (hχ : χ ∈ blockCharacters K (b : MonoidAlgebra O G)) :
    characterHeight p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) χ = 0 ↔
      degreeValuation p χ = (Nat.card G).factorization p -
        blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) := by
  rw [characterHeight_eq_zero_iff]
  exact ⟨fun h ↦ h.antisymm (hb.sub_blockDefect_le_degreeValuation hχ), fun h ↦ h.le⟩

/-! ### Characters over a splitting field -/

variable (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)

include hK

/-- **`h(χ) + d(χ) = d`**: when `K` splits `G`, the height and the defect of an ordinary character
of a block add up to the defect of the block. -/
theorem characterHeight_add_characterDefect (hb : IsBlockIdempotent b)
    (hχ : χ ∈ blockCharacters K (b : MonoidAlgebra O G)) :
    characterHeight p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) χ + characterDefect p χ =
      blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) := by
  have h := hb.characterHeight_add_eq_degreeValuation (p := p) hχ
  have ha := degreeValuation_le_of_mem_irreducibleCharacters hK p
    (blockCharacters_subset_irreducibleCharacters K _ hχ)
  have hd := blockDefect_le (p := p) (mapRingHom G (residue O) (b : MonoidAlgebra O G))
  rw [characterDefect_def]
  lia

/-- **Height zero in terms of the defect**: when `K` splits `G`, an ordinary character of a block
has height zero exactly when its defect is that of the block. -/
theorem characterHeight_eq_zero_iff_characterDefect_eq (hb : IsBlockIdempotent b)
    (hχ : χ ∈ blockCharacters K (b : MonoidAlgebra O G)) :
    characterHeight p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) χ = 0 ↔
      characterDefect p χ =
        blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) := by
  have h := hb.characterHeight_add_characterDefect hK (p := p) hχ
  lia

/-- When `K` splits `G`, the characters of height zero of a block are its characters whose defect is
that of the block. -/
theorem mem_heightZeroCharacters_iff_characterDefect_eq (hb : IsBlockIdempotent b) :
    χ ∈ heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G) ↔
      χ ∈ blockCharacters K (b : MonoidAlgebra O G) ∧ characterDefect p χ =
        blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G)) := by
  rw [mem_heightZeroCharacters_iff]
  exact and_congr_right fun hχ ↦ hb.characterHeight_eq_zero_iff_characterDefect_eq hK hχ

/-- **Every block has a character of height zero**, when `K` splits `G` (Martínez, Theorem 3.4,
p. 18). -/
theorem heightZeroCharacters_nonempty (hb : IsBlockIdempotent b) :
    (heightZeroCharacters K p (residue O) (b : MonoidAlgebra O G)).Nonempty := by
  obtain ⟨D, hD, hi⟩ := hb.exists_isDefectGroup_factorization_index (p := p)
  obtain ⟨χ, hχ, n, hn, h⟩ := hb.exists_mem_blockCharacters_factorization_eq hK hD
  refine ⟨χ, mem_heightZeroCharacters_iff.2 ⟨hχ, ?_⟩⟩
  rw [hb.characterHeight_eq_zero_iff_degreeValuation_eq hχ, degreeValuation_eq hn, h, hi]

/-- **The defect of a block is the largest defect of its ordinary characters**, when `K` splits `G`
(Martínez, §3.2, p. 18). -/
theorem isGreatest_characterDefect_image_blockCharacters (hb : IsBlockIdempotent b) :
    IsGreatest (characterDefect p '' blockCharacters K (b : MonoidAlgebra O G))
      (blockDefect p (mapRingHom G (residue O) (b : MonoidAlgebra O G))) := by
  refine ⟨?_, Set.forall_mem_image.2 fun _ hχ ↦ hb.characterDefect_le_blockDefect hχ⟩
  obtain ⟨χ, hχ⟩ := hb.heightZeroCharacters_nonempty hK (p := p)
  obtain ⟨hχb, h⟩ := (hb.mem_heightZeroCharacters_iff_characterDefect_eq hK).1 hχ
  exact ⟨χ, hχb, h⟩

end TauCeti.IsBlockIdempotent
