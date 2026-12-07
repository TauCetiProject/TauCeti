/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
public import TauCeti.RepresentationTheory.Crystal.Abstract.Hom

/-!
# Tensor products, weight-shift crystals, and elementary crystals

For abstract crystals `B₁` and `B₂` over `(α, h)`, Kashiwara's tensor product `B₁ ⊗ B₂` (Banff
§7.3) is the abstract crystal on `B₁ × B₂` with weight `wt (x₁, x₂) = wt x₁ + wt x₂`, string
functions

* `ε i (x₁, x₂) = max (ε i x₁) (ε i x₂ - ⟨hᵢ, wt x₁⟩)`,
* `φ i (x₁, x₂) = max (φ i x₁ + ⟨hᵢ, wt x₂⟩) (φ i x₂)`,

and root operators acting by Kashiwara's tie convention:

* `e i (x₁, x₂) = (e i x₁, x₂)` if `ε i x₂ ≤ φ i x₁`, and `(x₁, e i x₂)` otherwise;
* `f i (x₁, x₂) = (f i x₁, x₂)` if `ε i x₂ < φ i x₁`, and `(x₁, f i x₂)` otherwise.

This file proves the crystal axioms for `tensor`, preserves seminormality, derives Banff Lemma 4.1
(`tensor_e_eq_none_iff`, `tensor_f_eq_none_iff`), constructs functoriality on morphisms and
isomorphisms, the associator `(B₁ ⊗ B₂) ⊗ B₃ ≅ B₁ ⊗ (B₂ ⊗ B₃)` (Banff Lemma 7.1), and the
reversal isomorphism `(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨` (Banff §7.4).

It also constructs the standard non-seminormal examples:
* `TauCeti.AbstractCrystal.weightShift`: Kashiwara's one-element crystal `T_λ` (Banff Example 7.3),
  with `T_λ ⊗ T_μ ≅ T_(λ+μ)` and `T₀` neutral on both sides;
* `TauCeti.AbstractCrystal.elementary`: Kashiwara's elementary crystal `Bᵢ = {bᵢ(n) : n ∈ ℤ}`
  (Banff Example 7.4);
* `TauCeti.AbstractCrystal.rankOneString`: the rank-one seminormal string `B(n)`, together with
  explicit checks of Kashiwara's tie rule on `B(1) ⊗ B(1)`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §4.3, §7.3–7.4, Examples 7.3–7.4.
-/

public section

namespace TauCeti

namespace AbstractCrystal

universe u v x₁ x₂ x₃ x₄ x₅ x₆

variable {ι : Type u} {X : Type v} [AddCommGroup X] {α : ι → X} {h : ι → X →ₗ[ℤ] ℤ}
  {B₁ : Type x₁} {B₂ : Type x₂} {B₃ : Type x₃}

/-! ### Tensor product of abstract crystals -/

section Tensor

variable (c : AbstractCrystal α h B₁) (d : AbstractCrystal α h B₂)

private theorem tensor_φ_eq (i : ι) (x : B₁ × B₂) :
    max (c.φ i x.1 + (h i (d.wt x.2) : ℤ)) (d.φ i x.2) =
      max (c.ε i x.1) (d.ε i x.2 + (-h i (c.wt x.1) : ℤ)) +
        (h i (c.wt x.1 + d.wt x.2) : ℤ) := by
  rw [← max_add_add_right, c.φ_eq, d.φ_eq, map_add, WithBot.coe_add, add_assoc (c.ε i x.1),
    add_assoc (d.ε i x.2), ← WithBot.coe_add (h i (c.wt x.1)),
    ← WithBot.coe_add (-h i (c.wt x.1)), neg_add_cancel_left, WithBot.coe_add]

private theorem tensor_f_eq_some_iff {i : ι} {x y : B₁ × B₂} :
    (if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2) else (d.f i x.2).map (x.1, ·)) =
        some y ↔
      (if d.ε i y.2 ≤ c.φ i y.1 then (c.e i y.1).map (·, y.2) else (d.e i y.2).map (y.1, ·)) =
        some x := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  dsimp only
  constructor
  · intro hxy
    split_ifs at hxy with hlt
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
      have hφ := c.φ_of_f_eq_some hz
      have hle : d.ε i x₂ ≤ c.φ i z := by
        (cases h1 : c.φ i z <;> cases h2 : c.φ i x₁ <;> cases h3 : d.ε i x₂ <;>
          simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
      rw [ite_eq_left hle, c.e_eq_some_iff.2 hz, Option.map_some]
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
      have hε := d.ε_of_f_eq_some hz
      have hne := d.ε_ne_bot_of_f_eq_some hz
      have hgt : c.φ i x₁ < d.ε i z := by
        (cases h1 : d.ε i x₂ <;> cases h2 : c.φ i x₁ <;>
          simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
      rw [ite_eq_right (not_le.mpr hgt), d.e_eq_some_iff.2 hz, Option.map_some]
  · intro hyx
    split_ifs at hyx with hle
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 hyx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      have hφ := c.φ_of_e_eq_some hz
      have hne := c.φ_ne_bot_of_e_eq_some hz
      have hlt : d.ε i y₂ < c.φ i z := by
        (cases h1 : c.φ i y₁ <;> cases h2 : d.ε i y₂ <;>
          simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
      rw [ite_eq_left hlt, c.f_eq_some_iff.2 hz, Option.map_some]
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 hyx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      have hε := d.ε_of_e_eq_some hz
      have hle' : c.φ i y₁ ≤ d.ε i z := by
        (cases h1 : d.ε i z <;> cases h2 : d.ε i y₂ <;> cases h3 : c.φ i y₁ <;>
          simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
      rw [ite_eq_right (not_lt.mpr hle'), d.f_eq_some_iff.2 hz, Option.map_some]

private theorem tensor_ε_of_e_eq_some {i : ι} {x y : B₁ × B₂}
    (he : (if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2)
        else (d.e i x.2).map (x.1, ·)) = some y) :
    max (c.ε i y.1) (d.ε i y.2 + (-h i (c.wt y.1) : ℤ)) + 1 =
      max (c.ε i x.1) (d.ε i x.2 + (-h i (c.wt x.1) : ℤ)) := by
  obtain ⟨x₁, x₂⟩ := x
  dsimp only at he ⊢
  split_ifs at he with hle
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    dsimp only
    have hεz := c.ε_of_e_eq_some hz
    have hφz := c.φ_of_e_eq_some hz
    rw [c.φ_eq] at hle
    rw [c.φ_eq, c.φ_eq] at hφz
    have h1 : d.ε i x₂ + (-h i (c.wt x₁) : ℤ) ≤ c.ε i x₁ := by
      (cases hε : c.ε i x₁ <;> cases hdε : d.ε i x₂ <;>
        simp_all [← WithBot.coe_add]); omega
    have h2 : d.ε i x₂ + (-h i (c.wt z) : ℤ) + 1 ≤ c.ε i x₁ := by
      (cases hcz : c.ε i z <;> cases hcx : c.ε i x₁ <;> cases hdε : d.ε i x₂ <;>
        simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
    rw [max_eq_left h1, ← max_add_add_right, max_eq_left (by rw [hεz]; exact h2), hεz]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    dsimp only
    have hlt := not_le.mp hle
    rw [c.φ_eq] at hlt
    have hεz := d.ε_of_e_eq_some hz
    have h1 : c.ε i x₁ ≤ d.ε i x₂ + (-h i (c.wt x₁) : ℤ) := by
      (cases hε : c.ε i x₁ <;> cases hdε : d.ε i x₂ <;>
        simp_all [← WithBot.coe_add]); omega
    have h2 : c.ε i x₁ ≤ d.ε i z + (-h i (c.wt x₁) : ℤ) := by
      (cases hdz : d.ε i z <;> cases hdx : d.ε i x₂ <;> cases hcx : c.ε i x₁ <;>
        simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
    rw [max_eq_right h1, max_eq_right h2, add_right_comm, hεz]

private theorem tensor_φ_of_e_eq_some {i : ι} {x y : B₁ × B₂}
    (he : (if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2)
        else (d.e i x.2).map (x.1, ·)) = some y) :
    max (c.φ i y.1 + (h i (d.wt y.2) : ℤ)) (d.φ i y.2) =
      max (c.φ i x.1 + (h i (d.wt x.2) : ℤ)) (d.φ i x.2) + 1 := by
  obtain ⟨x₁, x₂⟩ := x
  dsimp only at he ⊢
  split_ifs at he with hle
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    dsimp only
    have h1 : d.φ i x₂ ≤ c.φ i x₁ + (h i (d.wt x₂) : ℤ) := by
      rw [d.φ_eq]
      gcongr
    have h2 : d.φ i x₂ ≤ c.φ i z + (h i (d.wt x₂) : ℤ) := by
      rw [c.φ_of_e_eq_some hz]
      (cases hcφ : c.φ i x₁ <;> cases hdφ : d.φ i x₂ <;>
        simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
    rw [max_eq_left h1, max_eq_left h2, c.φ_of_e_eq_some hz, add_right_comm]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    dsimp only
    have _hlt := not_le.mp hle
    have h1 : c.φ i x₁ + (h i (d.wt x₂) : ℤ) ≤ d.φ i x₂ := by
      rw [d.φ_eq]
      (cases hcφ : c.φ i x₁ <;> cases hdε : d.ε i x₂ <;>
        simp_all [← WithBot.coe_add]); omega
    have h2 : c.φ i x₁ + (h i (d.wt z) : ℤ) ≤ d.φ i z := by
      rw [d.φ_eq]
      have hεz := d.ε_of_e_eq_some hz
      have hle' : c.φ i x₁ ≤ d.ε i z := by
        (cases hdz : d.ε i z <;> cases hdx : d.ε i x₂ <;> cases hcx : c.φ i x₁ <;>
          simp_all [← WithBot.coe_one, ← WithBot.coe_add]); omega
      gcongr
    rw [max_eq_right h1, max_eq_right h2, d.φ_of_e_eq_some hz]

/-- The **tensor product** `B₁ ⊗ B₂` of two abstract crystals (Banff §7.3), with Kashiwara's tie
convention: on a tie `φ i x₁ = ε i x₂`, raising acts on the left factor and lowering on the
right factor. -/
def tensor : AbstractCrystal α h (B₁ × B₂) where
  wt x := c.wt x.1 + d.wt x.2
  e i x := if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2) else (d.e i x.2).map (x.1, ·)
  f i x := if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2) else (d.f i x.2).map (x.1, ·)
  ε i x := max (c.ε i x.1) (d.ε i x.2 + (-h i (c.wt x.1) : ℤ))
  φ i x := max (c.φ i x.1 + (h i (d.wt x.2) : ℤ)) (d.φ i x.2)
  φ_eq := tensor_φ_eq c d
  f_eq_some_iff := tensor_f_eq_some_iff c d
  wt_of_e_eq_some {i x y} he := by
    obtain ⟨x₁, x₂⟩ := x
    split_ifs at he
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
      rw [c.wt_of_e_eq_some hz, add_right_comm]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
      rw [d.wt_of_e_eq_some hz, add_assoc]
  ε_of_e_eq_some := tensor_ε_of_e_eq_some c d
  φ_of_e_eq_some := tensor_φ_of_e_eq_some c d
  e_eq_none_of_φ_eq_bot {i x} hbot := by
    have h1 : c.φ i x.1 = ⊥ := by
      have := le_trans (le_max_left _ _) hbot.le
      simpa using eq_bot_mono this rfl
    have h2 : d.φ i x.2 = ⊥ := eq_bot_mono (le_max_right _ _) hbot
    split_ifs <;> simp [c.e_eq_none_of_φ_eq_bot h1, d.e_eq_none_of_φ_eq_bot h2]
  f_eq_none_of_φ_eq_bot {i x} hbot := by
    have h1 : c.φ i x.1 = ⊥ := by
      have := le_trans (le_max_left _ _) hbot.le
      simpa using eq_bot_mono this rfl
    have h2 : d.φ i x.2 = ⊥ := eq_bot_mono (le_max_right _ _) hbot
    split_ifs <;> simp [c.f_eq_none_of_φ_eq_bot h1, d.f_eq_none_of_φ_eq_bot h2]

variable {c d}

@[simp]
theorem tensor_wt (x : B₁ × B₂) : (c.tensor d).wt x = c.wt x.1 + d.wt x.2 := (rfl)

@[simp]
theorem tensor_ε (i : ι) (x : B₁ × B₂) :
    (c.tensor d).ε i x = max (c.ε i x.1) (d.ε i x.2 + (-h i (c.wt x.1) : ℤ)) := (rfl)

@[simp]
theorem tensor_φ (i : ι) (x : B₁ × B₂) :
    (c.tensor d).φ i x = max (c.φ i x.1 + (h i (d.wt x.2) : ℤ)) (d.φ i x.2) := (rfl)

theorem tensor_e (i : ι) (x : B₁ × B₂) :
    (c.tensor d).e i x =
      if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2) else (d.e i x.2).map (x.1, ·) :=
  (rfl)

theorem tensor_f (i : ι) (x : B₁ × B₂) :
    (c.tensor d).f i x =
      if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2) else (d.f i x.2).map (x.1, ·) :=
  (rfl)

@[simp]
theorem tensor_e_of_le {i : ι} {x₁ : B₁} {x₂ : B₂} (hle : d.ε i x₂ ≤ c.φ i x₁) :
    (c.tensor d).e i (x₁, x₂) = (c.e i x₁).map (·, x₂) :=
  ite_eq_left hle

@[simp]
theorem tensor_e_of_lt {i : ι} {x₁ : B₁} {x₂ : B₂} (hlt : c.φ i x₁ < d.ε i x₂) :
    (c.tensor d).e i (x₁, x₂) = (d.e i x₂).map (x₁, ·) :=
  ite_eq_right hlt.not_ge

@[simp]
theorem tensor_f_of_lt {i : ι} {x₁ : B₁} {x₂ : B₂} (hlt : d.ε i x₂ < c.φ i x₁) :
    (c.tensor d).f i (x₁, x₂) = (c.f i x₁).map (·, x₂) :=
  ite_eq_left hlt

@[simp]
theorem tensor_f_of_le {i : ι} {x₁ : B₁} {x₂ : B₂} (hle : c.φ i x₁ ≤ d.ε i x₂) :
    (c.tensor d).f i (x₁, x₂) = (d.f i x₂).map (x₁, ·) :=
  ite_eq_right hle.not_gt

private theorem IsSeminormal.tensor_ε_eq_zero_iff {c : AbstractCrystal α h B₁}
    {d : AbstractCrystal α h B₂} (hc : c.IsSeminormal) (hd : d.IsSeminormal)
    (i : ι) (x : B₁ × B₂) :
    (c.tensor d).ε i x = 0 ↔ (c.tensor d).e i x = none := by
  obtain ⟨x₁, x₂⟩ := x
  have hε1 := hc.ε_nonneg i x₁
  have hφ1 := hc.φ_nonneg i x₁
  have hε2 := hd.ε_nonneg i x₂
  simp only [tensor_ε, tensor_e]
  split_ifs with hle
  · have hsub : d.ε i x₂ + (-h i (c.wt x₁) : ℤ) ≤ c.ε i x₁ := by
      rw [c.φ_eq] at hle
      (cases hcε : c.ε i x₁ <;> cases hdε : d.ε i x₂ <;>
        simp_all [← WithBot.coe_add]); omega
    rw [max_eq_left hsub, Option.map_eq_none_iff, ← hc.ε_eq_zero_iff]
  · have hlt := not_le.mp hle
    constructor
    · intro hmax
      have hlt0 : (0 : WithBot ℤ) < max (c.ε i x₁) (d.ε i x₂ + (-h i (c.wt x₁) : ℤ)) := by
        refine lt_max_of_lt_right ?_
        rw [c.φ_eq] at hlt
        (cases hcε : c.ε i x₁ <;> cases hdε : d.ε i x₂ <;>
          simp_all [← WithBot.coe_zero, ← WithBot.coe_add]); omega
      exact absurd hmax hlt0.ne'
    · intro hnone
      rw [Option.map_eq_none_iff, ← hd.ε_eq_zero_iff] at hnone
      rw [hnone] at hlt
      exact absurd hlt hφ1.not_gt

private theorem IsSeminormal.tensor_φ_eq_zero_iff {c : AbstractCrystal α h B₁}
    {d : AbstractCrystal α h B₂} (hc : c.IsSeminormal) (hd : d.IsSeminormal)
    (i : ι) (x : B₁ × B₂) :
    (c.tensor d).φ i x = 0 ↔ (c.tensor d).f i x = none := by
  obtain ⟨x₁, x₂⟩ := x
  have hφ1 := hc.φ_nonneg i x₁
  have hε2 := hd.ε_nonneg i x₂
  have hφ2 := hd.φ_nonneg i x₂
  simp only [tensor_φ, tensor_f]
  split_ifs with hlt
  · constructor
    · intro hmax
      have hlt0 : (0 : WithBot ℤ) < max (c.φ i x₁ + (h i (d.wt x₂) : ℤ)) (d.φ i x₂) := by
        refine lt_max_of_lt_left ?_
        have hadd : d.ε i x₂ + (h i (d.wt x₂) : ℤ) < c.φ i x₁ + (h i (d.wt x₂) : ℤ) := by
          cases hcφ : c.φ i x₁ <;> cases hdε : d.ε i x₂ <;>
            simp_all [← WithBot.coe_add]
        rw [← d.φ_eq] at hadd
        exact lt_of_le_of_lt hφ2 hadd
      exact absurd hmax hlt0.ne'
    · intro hnone
      rw [Option.map_eq_none_iff, ← hc.φ_eq_zero_iff] at hnone
      rw [hnone] at hlt
      exact absurd hlt hε2.not_gt
  · have hle := not_lt.mp hlt
    have hsub : c.φ i x₁ + (h i (d.wt x₂) : ℤ) ≤ d.φ i x₂ := by
      rw [d.φ_eq]
      gcongr
    rw [max_eq_right hsub, Option.map_eq_none_iff, ← hd.φ_eq_zero_iff]

/-- The tensor product of two seminormal crystals is seminormal. -/
theorem IsSeminormal.tensor {c : AbstractCrystal α h B₁} {d : AbstractCrystal α h B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) : (c.tensor d).IsSeminormal where
  ε_nonneg i x := le_max_of_le_left (hc.ε_nonneg i x.1)
  φ_nonneg i x := le_max_of_le_right (hd.φ_nonneg i x.2)
  ε_eq_zero_iff := IsSeminormal.tensor_ε_eq_zero_iff hc hd
  φ_eq_zero_iff := IsSeminormal.tensor_φ_eq_zero_iff hc hd

/-- **Banff Lemma 4.1 (raising)**: for seminormal crystals `B₁, B₂`, `e i (b₁ ⊗ b₂) = 0` iff
`e i b₁ = 0` and `εᵢ(b₂) ≤ φᵢ(b₁)`. -/
theorem IsSeminormal.tensor_e_eq_none_iff {c : AbstractCrystal α h B₁} {d : AbstractCrystal α h B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (i : ι) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).e i (x₁, x₂) = none ↔ c.e i x₁ = none ∧ d.ε i x₂ ≤ c.φ i x₁ := by
  rw [← (hc.tensor hd).ε_eq_zero_iff, tensor_ε, ← hc.ε_eq_zero_iff]
  dsimp only
  have hε1 := hc.ε_nonneg i x₁
  have hε2 := hd.ε_nonneg i x₂
  have hφ1 := hc.φ_nonneg i x₁
  rw [c.φ_eq] at hφ1 ⊢
  cases hcε : c.ε i x₁ with
  | bot => exact absurd hcε (hc.ε_ne_bot i x₁)
  | coe a =>
    cases hdε : d.ε i x₂ with
    | bot => exact absurd hdε (hd.ε_ne_bot i x₂)
    | coe b =>
      rw [hcε] at hε1 hφ1
      rw [hdε] at hε2
      rw [← WithBot.coe_add, ← WithBot.coe_max, ← WithBot.coe_add, ← WithBot.coe_zero,
        WithBot.coe_inj, WithBot.coe_inj, WithBot.coe_le_coe]
      rw [← WithBot.coe_zero, WithBot.coe_le_coe] at hε1 hε2
      rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe] at hφ1
      omega

/-- **Banff Lemma 4.1 (lowering)**: for seminormal crystals `B₁, B₂`, `f i (b₁ ⊗ b₂) = 0` iff
`f i b₂ = 0` and `φᵢ(b₁) ≤ εᵢ(b₂)`. -/
theorem IsSeminormal.tensor_f_eq_none_iff {c : AbstractCrystal α h B₁} {d : AbstractCrystal α h B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (i : ι) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).f i (x₁, x₂) = none ↔ d.f i x₂ = none ∧ c.φ i x₁ ≤ d.ε i x₂ := by
  rw [← (hc.tensor hd).φ_eq_zero_iff, tensor_φ, ← hd.φ_eq_zero_iff]
  dsimp only
  have hφ1 := hc.φ_nonneg i x₁
  have hε2 := hd.ε_nonneg i x₂
  have hφ2 := hd.φ_nonneg i x₂
  rw [d.φ_eq] at hφ2 ⊢
  cases hcφ : c.φ i x₁ with
  | bot => exact absurd hcφ (hc.φ_ne_bot i x₁)
  | coe a =>
    cases hdε : d.ε i x₂ with
    | bot => exact absurd hdε (hd.ε_ne_bot i x₂)
    | coe b =>
      rw [hcφ] at hφ1
      rw [hdε] at hε2 hφ2
      rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_max, ← WithBot.coe_zero,
        WithBot.coe_inj, WithBot.coe_inj, WithBot.coe_le_coe]
      rw [← WithBot.coe_zero, WithBot.coe_le_coe] at hφ1 hε2
      rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe] at hφ2
      omega

end Tensor

/-! ### Functoriality of the tensor product -/

section Functoriality

variable {B₄ : Type x₄} {B₅ : Type x₅} {B₆ : Type x₆}
  {c : AbstractCrystal α h B₁} {c' : AbstractCrystal α h B₂} {c'' : AbstractCrystal α h B₃}
  {d : AbstractCrystal α h B₄} {d' : AbstractCrystal α h B₅} {d'' : AbstractCrystal α h B₆}

/-- The tensor product `ψ ⊗ χ` of two crystal morphisms, acting factorwise and returning `none`
whenever either factor does. -/
def Hom.tensor (ψ : Hom c c') (χ : Hom d d') : Hom (c.tensor d) (c'.tensor d') where
  toFun x := (ψ x.1).bind fun y₁ => (χ x.2).map (y₁, ·)
  wt_of_eq_some := fun hxy => by
    rw [Option.bind_eq_some_iff] at hxy
    obtain ⟨y₁, hy₁, hy₂⟩ := hxy
    rw [Option.map_eq_some_iff] at hy₂
    obtain ⟨y₂, hy₂, rfl⟩ := hy₂
    simp [ψ.wt_of_eq_some hy₁, χ.wt_of_eq_some hy₂]
  ε_of_eq_some i := fun hxy => by
    rw [Option.bind_eq_some_iff] at hxy
    obtain ⟨y₁, hy₁, hy₂⟩ := hxy
    rw [Option.map_eq_some_iff] at hy₂
    obtain ⟨y₂, hy₂, rfl⟩ := hy₂
    simp [ψ.ε_of_eq_some i hy₁, χ.ε_of_eq_some i hy₂, ψ.wt_of_eq_some hy₁]
  e_of_eq_some i := fun {x x' y y'} hxy he hxy' => by
    rw [Option.bind_eq_some_iff] at hxy hxy'
    obtain ⟨y₁, hy₁, h2⟩ := hxy
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨y₂, hy₂, rfl⟩ := h2
    obtain ⟨y₁', hy₁', h2'⟩ := hxy'
    rw [Option.map_eq_some_iff] at h2'
    obtain ⟨y₂', hy₂', rfl⟩ := h2'
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨x₁', x₂'⟩ := x'
    rw [tensor_e] at he
    simp only [tensor_e, χ.ε_of_eq_some i hy₂, ψ.φ_of_eq_some i hy₁]
    split_ifs at he with hle
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      have hy₂eq : y₂' = y₂ := Option.some.inj (hy₂'.symm.trans hy₂)
      subst hy₂eq
      rw [ite_eq_left hle, ψ.e_of_eq_some i hy₁ hz hy₁', Option.map_some]
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      have hy₁eq : y₁' = y₁ := Option.some.inj (hy₁'.symm.trans hy₁)
      subst hy₁eq
      rw [ite_eq_right hle, χ.e_of_eq_some i hy₂ hz hy₂', Option.map_some]

@[simp]
theorem Hom.tensor_apply (ψ : Hom c c') (χ : Hom d d') (x : B₁ × B₄) :
    ψ.tensor χ x = (ψ x.1).bind fun y₁ => (χ x.2).map (y₁, ·) := (rfl)

@[simp]
theorem Hom.tensor_id :
    (Hom.id c).tensor (Hom.id d) = Hom.id (c.tensor d) :=
  Hom.ext fun _ => by simp

theorem Hom.tensor_comp (ψ : Hom c c') (ψ' : Hom c' c'') (χ : Hom d d') (χ' : Hom d' d'') :
    (ψ'.comp ψ).tensor (χ'.comp χ) = (ψ'.tensor χ').comp (ψ.tensor χ) := by
  ext ⟨x₁, x₂⟩
  cases h1 : ψ x₁ <;> cases h2 : χ x₂ <;> simp [h1, h2]

private theorem Hom.IsStrict.tensor_e {ψ : Hom c c'} {χ : Hom d d'}
    (hψ : ψ.IsStrict) (hχ : χ.IsStrict) (i : ι) (x : B₁ × B₄) :
    (ψ.tensor χ x).bind ((c'.tensor d').e i) = ((c.tensor d).e i x).bind (ψ.tensor χ) := by
  obtain ⟨x₁, x₂⟩ := x
  have h1e := hψ.e_bind i x₁
  have h2e := hχ.e_bind i x₂
  rw [AbstractCrystal.tensor_e]
  cases h1 : ψ x₁ with
  | none =>
    simp only [tensor_apply, h1]
    split_ifs
    · cases he : c.e i x₁ with
      | none => simp
      | some z =>
        have hz : ψ z = none := by simpa [h1, he] using h1e.symm
        simp [hz]
    · cases he : d.e i x₂ <;> simp [h1]
  | some y₁ =>
    cases h2 : χ x₂ with
    | none =>
      simp only [tensor_apply, h2]
      split_ifs
      · cases he : c.e i x₁ <;> simp [h2]
      · cases he : d.e i x₂ with
        | none => simp
        | some z =>
          have hz : χ z = none := by simpa [h2, he] using h2e.symm
          simp [hz]
    | some y₂ =>
      simp only [tensor_apply, h1, h2, Option.bind_some, Option.map_some, AbstractCrystal.tensor_e,
        χ.ε_of_eq_some i h2, ψ.φ_of_eq_some i h1]
      split_ifs
      · simp only [h1, Option.bind_some] at h1e
        rw [h1e]
        cases he : c.e i x₁ with
        | none => simp
        | some z => cases hψz : ψ z <;> simp [hψz, h2]
      · simp only [h2, Option.bind_some] at h2e
        rw [h2e]
        cases he : d.e i x₂ with
        | none => simp
        | some z => cases hχz : χ z <;> simp [hχz, h1]

private theorem Hom.IsStrict.tensor_f {ψ : Hom c c'} {χ : Hom d d'}
    (hψ : ψ.IsStrict) (hχ : χ.IsStrict) (i : ι) (x : B₁ × B₄) :
    (ψ.tensor χ x).bind ((c'.tensor d').f i) = ((c.tensor d).f i x).bind (ψ.tensor χ) := by
  obtain ⟨x₁, x₂⟩ := x
  have h1f := hψ.f_bind i x₁
  have h2f := hχ.f_bind i x₂
  rw [AbstractCrystal.tensor_f]
  cases h1 : ψ x₁ with
  | none =>
    simp only [tensor_apply, h1]
    split_ifs
    · cases hf : c.f i x₁ with
      | none => simp
      | some z =>
        have hz : ψ z = none := by simpa [h1, hf] using h1f.symm
        simp [hz]
    · cases hf : d.f i x₂ <;> simp [h1]
  | some y₁ =>
    cases h2 : χ x₂ with
    | none =>
      simp only [tensor_apply, h2]
      split_ifs
      · cases hf : c.f i x₁ <;> simp [h2]
      · cases hf : d.f i x₂ with
        | none => simp
        | some z =>
          have hz : χ z = none := by simpa [h2, hf] using h2f.symm
          simp [hz]
    | some y₂ =>
      simp only [tensor_apply, h1, h2, Option.bind_some, Option.map_some, AbstractCrystal.tensor_f,
        χ.ε_of_eq_some i h2, ψ.φ_of_eq_some i h1]
      split_ifs
      · simp only [h1, Option.bind_some] at h1f
        rw [h1f]
        cases hf : c.f i x₁ with
        | none => simp
        | some z => cases hψz : ψ z <;> simp [hψz, h2]
      · simp only [h2, Option.bind_some] at h2f
        rw [h2f]
        cases hf : d.f i x₂ with
        | none => simp
        | some z => cases hχz : χ z <;> simp [hχz, h1]

theorem Hom.IsStrict.tensor {ψ : Hom c c'} {χ : Hom d d'}
    (hψ : ψ.IsStrict) (hχ : χ.IsStrict) : (ψ.tensor χ).IsStrict :=
  ⟨Hom.IsStrict.tensor_e hψ hχ, Hom.IsStrict.tensor_f hψ hχ⟩

theorem Hom.IsEmbedding.tensor {ψ : Hom c c'} {χ : Hom d d'}
    (hψ : ψ.IsEmbedding) (hχ : χ.IsEmbedding) : (ψ.tensor χ).IsEmbedding := by
  rw [Hom.isEmbedding_iff] at hψ hχ ⊢
  refine ⟨fun ⟨x₁, x₂⟩ => ?_, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ heq => ?_⟩
  · simp only [Hom.tensor_apply]
    obtain ⟨z₁, hz₁⟩ := Option.ne_none_iff_exists'.mp (hψ.1 x₁)
    obtain ⟨z₂, hz₂⟩ := Option.ne_none_iff_exists'.mp (hχ.1 x₂)
    simp [hz₁, hz₂]
  · obtain ⟨z₁, hz₁⟩ := Option.ne_none_iff_exists'.mp (hψ.1 x₁)
    obtain ⟨z₂, hz₂⟩ := Option.ne_none_iff_exists'.mp (hχ.1 x₂)
    obtain ⟨w₁, hw₁⟩ := Option.ne_none_iff_exists'.mp (hψ.1 y₁)
    obtain ⟨w₂, hw₂⟩ := Option.ne_none_iff_exists'.mp (hχ.1 y₂)
    simp only [Hom.tensor_apply, hz₁, hz₂, hw₁, hw₂, Option.bind_some, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at heq
    ext
    · exact hψ.2 (hz₁.trans (congrArg some heq.1) |>.trans hw₁.symm)
    · exact hχ.2 (hz₂.trans (congrArg some heq.2) |>.trans hw₂.symm)

/-- The tensor product `ψ ⊗ χ` of two crystal isomorphisms. -/
def Iso.tensor (ψ : Iso c c') (χ : Iso d d') : Iso (c.tensor d) (c'.tensor d') where
  toEquiv := Equiv.prodCongr ψ.toEquiv χ.toEquiv
  wt_toFun x := by simp
  ε_toFun i x := by simp
  e_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.prodCongr_apply, Prod.map_apply, Iso.coe_toEquiv,
      tensor_e, ε_apply, φ_apply]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

@[simp]
theorem Iso.tensor_apply (ψ : Iso c c') (χ : Iso d d') (x : B₁ × B₄) :
    ψ.tensor χ x = (ψ x.1, χ x.2) := (rfl)

end Functoriality

/-! ### Associativity and reversal of tensor products -/

section AssocAndDual

variable (c : AbstractCrystal α h B₁) (d : AbstractCrystal α h B₂) (g : AbstractCrystal α h B₃)

private theorem tensorAssoc_e_aux (i : ι) (x₁ : B₁) (x₂ : B₂) (x₃ : B₃) :
    (c.tensor (d.tensor g)).e i (x₁, x₂, x₃) =
      (((c.tensor d).tensor g).e i ((x₁, x₂), x₃)).map (Equiv.prodAssoc B₁ B₂ B₃) := by
  by_cases h1 : d.ε i x₂ ≤ c.φ i x₁
  · by_cases h2 : g.ε i x₃ ≤ c.φ i x₁ + (h i (d.wt x₂) : ℤ)
    · have hleft : (d.tensor g).ε i (x₂, x₃) ≤ c.φ i x₁ := by
        rw [tensor_ε, max_le_iff]
        refine ⟨h1, ?_⟩
        (cases hg : g.ε i x₃ <;> cases hc : c.φ i x₁ <;>
          simp_all [← WithBot.coe_add]); omega
      have hright : g.ε i x₃ ≤ (c.tensor d).φ i (x₁, x₂) := by
        rw [tensor_φ]
        exact le_max_of_le_left h2
      rw [tensor_e_of_le hleft, tensor_e_of_le hright, tensor_e_of_le h1]
      simp [Option.map_map, Function.comp_def]
    · have hgt : c.φ i x₁ + (h i (d.wt x₂) : ℤ) < g.ε i x₃ := not_le.mp h2
      have hd_lt : d.φ i x₂ < g.ε i x₃ := by
        rw [d.φ_eq]
        exact lt_of_le_of_lt (by gcongr) hgt
      have houter : (c.tensor d).φ i (x₁, x₂) < g.ε i x₃ := by
        rw [tensor_φ]
        exact max_lt hgt hd_lt
      have hleft : c.φ i x₁ < (d.tensor g).ε i (x₂, x₃) := by
        rw [tensor_ε]
        refine lt_max_of_lt_right ?_
        (cases hg : g.ε i x₃ <;> cases hc : c.φ i x₁ <;>
          simp_all [← WithBot.coe_add]); omega
      rw [tensor_e_of_lt hleft, tensor_e_of_lt hd_lt, tensor_e_of_lt houter]
      simp [Option.map_map, Function.comp_def]
  · have hgt : c.φ i x₁ < d.ε i x₂ := not_le.mp h1
    have hleft : c.φ i x₁ < (d.tensor g).ε i (x₂, x₃) := by
      rw [tensor_ε]
      exact lt_max_of_lt_left hgt
    by_cases h2 : g.ε i x₃ ≤ d.φ i x₂
    · have hright : g.ε i x₃ ≤ (c.tensor d).φ i (x₁, x₂) := by
        rw [tensor_φ]
        exact le_max_of_le_right h2
      rw [tensor_e_of_lt hleft, tensor_e_of_le h2, tensor_e_of_le hright, tensor_e_of_lt hgt]
      simp [Option.map_map, Function.comp_def]
    · have hd_lt : d.φ i x₂ < g.ε i x₃ := not_le.mp h2
      have hcd_le : c.φ i x₁ + (h i (d.wt x₂) : ℤ) ≤ d.φ i x₂ := by
        rw [d.φ_eq]
        gcongr
      have houter : (c.tensor d).φ i (x₁, x₂) < g.ε i x₃ := by
        rw [tensor_φ, max_eq_right hcd_le]
        exact hd_lt
      rw [tensor_e_of_lt hleft, tensor_e_of_lt hd_lt, tensor_e_of_lt houter]
      simp [Option.map_map, Function.comp_def]

/-- The **associator** `(B₁ ⊗ B₂) ⊗ B₃ ≅ B₁ ⊗ (B₂ ⊗ B₃)` of abstract crystals (Banff Lemma 7.1). -/
def tensorAssoc : Iso ((c.tensor d).tensor g) (c.tensor (d.tensor g)) where
  toEquiv := Equiv.prodAssoc B₁ B₂ B₃
  wt_toFun x := by simp [add_assoc]
  ε_toFun i x := by
    obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
    dsimp only [Equiv.prodAssoc]
    simp only [tensor_ε, tensor_wt, map_add, neg_add, WithBot.coe_add]
    rw [← max_add_add_right, max_assoc, add_assoc]
    congr 3
    exact add_comm _ _
  e_toFun i x := by
    obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
    exact tensorAssoc_e_aux c d g i x₁ x₂ x₃

@[simp]
theorem tensorAssoc_apply (x : (B₁ × B₂) × B₃) :
    c.tensorAssoc d g x = (x.1.1, x.1.2, x.2) := (rfl)

@[simp]
theorem tensorAssoc_symm_apply (x : B₁ × B₂ × B₃) :
    (c.tensorAssoc d g).symm x = ((x.1, x.2.1), x.2.2) := by
  rw [Iso.symm_apply]
  rfl

/-- The **reversal isomorphism** `(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨` (Banff §7.4). -/
def dualTensor : Iso (c.tensor d).dual (d.dual.tensor c.dual) where
  toEquiv := Equiv.prodComm B₁ B₂
  wt_toFun x := by simp [add_comm]
  ε_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    dsimp only [Equiv.prodComm, Prod.swap_prod_mk]
    simp only [dual_ε, tensor_φ, tensor_ε, dual_wt, map_neg, neg_neg, max_comm]
  e_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    dsimp only [Equiv.prodComm, Prod.swap_prod_mk]
    simp only [dual_e]
    by_cases hle : c.φ i x₁ ≤ d.ε i x₂
    · rw [tensor_e_of_le (c := d.dual) (d := c.dual) (by simpa using hle), tensor_f_of_le hle]
      simp [Option.map_map, Function.comp_def]
    · have hlt := lt_of_not_ge hle
      rw [tensor_e_of_lt (c := d.dual) (d := c.dual) (by simpa using hlt), tensor_f_of_lt hlt]
      simp [Option.map_map, Function.comp_def]

@[simp]
theorem dualTensor_apply (x : B₁ × B₂) : c.dualTensor d x = x.swap := (rfl)

@[simp]
theorem dualTensor_symm_apply (x : B₂ × B₁) : (c.dualTensor d).symm x = x.swap := by
  rw [Iso.symm_apply]
  rfl

end AssocAndDual

/-! ### Weight-shift crystals `T_λ` -/

section WeightShift

variable (α h)

/-- Kashiwara's **weight-shift crystal** `T_λ` (Banff Example 7.3): a one-element crystal of weight
`λ` on which `eᵢ = fᵢ = 0` and `εᵢ = φᵢ = -∞`. -/
def weightShift (lam : X) : AbstractCrystal α h PUnit where
  wt _ := lam
  e _ _ := none
  f _ _ := none
  ε _ _ := ⊥
  φ _ _ := ⊥
  φ_eq _ _ := (WithBot.bot_add _).symm
  f_eq_some_iff := by simp
  wt_of_e_eq_some he := by simp at he
  ε_of_e_eq_some he := by simp at he
  φ_of_e_eq_some he := by simp at he
  e_eq_none_of_φ_eq_bot _ := rfl
  f_eq_none_of_φ_eq_bot _ := rfl

@[simp]
theorem weightShift_wt (lam : X) (u : PUnit) : (weightShift α h lam).wt u = lam := (rfl)

@[simp]
theorem weightShift_e (lam : X) (i : ι) (u : PUnit) :
    (weightShift α h lam).e i u = none := (rfl)

@[simp]
theorem weightShift_f (lam : X) (i : ι) (u : PUnit) :
    (weightShift α h lam).f i u = none := (rfl)

@[simp]
theorem weightShift_ε (lam : X) (i : ι) (u : PUnit) :
    (weightShift α h lam).ε i u = ⊥ := (rfl)

@[simp]
theorem weightShift_φ (lam : X) (i : ι) (u : PUnit) :
    (weightShift α h lam).φ i u = ⊥ := (rfl)

theorem not_isSeminormal_weightShift [Nonempty ι] (lam : X) :
    ¬ (weightShift α h lam).IsSeminormal := by
  intro hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hs.ε_ne_bot i PUnit.unit rfl

/-- Tensoring `T_λ` with `T_μ` is isomorphic to `T_(λ+μ)`. -/
def weightShiftTensor (lam mu : X) :
    Iso ((weightShift α h lam).tensor (weightShift α h mu)) (weightShift α h (lam + mu)) where
  toEquiv := Equiv.prodPUnit PUnit
  wt_toFun _ := rfl
  ε_toFun _ _ := by simp
  e_toFun _ _ := by rw [tensor_e]; simp

variable {α h} (c : AbstractCrystal α h B₁)

theorem tensor_weightShift_wt (lam : X) (x : B₁ × PUnit) :
    (c.tensor (weightShift α h lam)).wt x = c.wt x.1 + lam := (rfl)

theorem tensor_weightShift_ε (lam : X) (i : ι) (x : B₁ × PUnit) :
    (c.tensor (weightShift α h lam)).ε i x = c.ε i x.1 := by
  simp

theorem tensor_weightShift_φ (lam : X) (i : ι) (x : B₁ × PUnit) :
    (c.tensor (weightShift α h lam)).φ i x = c.φ i x.1 + (h i lam : ℤ) := by
  simp

@[simp]
theorem tensor_weightShift_e (lam : X) (i : ι) (x : B₁ × PUnit) :
    (c.tensor (weightShift α h lam)).e i x = (c.e i x.1).map (·, PUnit.unit) := by
  rw [tensor_e]
  simp

@[simp]
theorem tensor_weightShift_f (lam : X) (i : ι) (x : B₁ × PUnit) :
    (c.tensor (weightShift α h lam)).f i x = (c.f i x.1).map (·, PUnit.unit) := by
  rw [tensor_f]
  by_cases hbot : c.φ i x.1 = ⊥
  · simp [hbot, c.f_eq_none_of_φ_eq_bot hbot]
  · simp [bot_lt_iff_ne_bot.mpr hbot]

/-- `T₀` is a right unit for the tensor product. -/
def tensorWeightShiftZero : Iso (c.tensor (weightShift α h 0)) c where
  toEquiv := Equiv.prodPUnit B₁
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun _ _ := by rw [tensor_e]; simp [Option.map_map, Function.comp_def]

@[simp]
theorem tensorWeightShiftZero_apply (x : B₁ × PUnit) :
    c.tensorWeightShiftZero x = x.1 := (rfl)

/-- `T₀` is a left unit for the tensor product. -/
def weightShiftZeroTensor : Iso ((weightShift α h 0).tensor c) c where
  toEquiv := Equiv.punitProd B₁
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun i x := by
    obtain ⟨u, x₁⟩ := x
    dsimp only [Equiv.punitProd]
    rw [tensor_e]
    simp only [weightShift_φ]
    split_ifs with hbot
    · simp [c.e_eq_none_of_ε_eq_bot (le_bot_iff.mp hbot)]
    · simp [Option.map_map, Function.comp_def]

@[simp]
theorem weightShiftZeroTensor_apply (x : PUnit × B₁) :
    c.weightShiftZeroTensor x = x.2 := (rfl)

end WeightShift

/-! ### Elementary crystals `Bᵢ` and rank-one strings -/

section Elementary

/-- Kashiwara's **elementary crystal** `Bᵢ = {bᵢ(n) : n ∈ ℤ}` (Banff Example 7.4): `wt(n) = nαᵢ`,
`e i n = n + 1`, `f i n = n - 1`, `εᵢ(n) = -n`, `φᵢ(n) = n`, and `e j = f j = 0`, `εⱼ = φⱼ = -∞` for
`j ≠ i`. -/
def elementary [DecidableEq ι] (α : ι → X) (h : ι → X →ₗ[ℤ] ℤ) (i : ι)
    (hi : h i (α i) = 2) : AbstractCrystal α h ℤ where
  wt n := n • α i
  e j n := if j = i then some (n + 1) else none
  f j n := if j = i then some (n - 1) else none
  ε j n := if j = i then ((-n : ℤ) : WithBot ℤ) else ⊥
  φ j n := if j = i then ((n : ℤ) : WithBot ℤ) else ⊥
  φ_eq j n := by
    split_ifs with hj
    · subst hj
      simp only [map_zsmul, hi, smul_eq_mul, ← WithBot.coe_add, WithBot.coe_inj]
      omega
    · simp
  f_eq_some_iff {j x y} := by
    split_ifs with hj
    · simp only [Option.some.injEq]
      omega
    · simp
  wt_of_e_eq_some {j x y} he := by
    split_ifs at he with hj
    subst hj
    cases he
    rw [add_zsmul, one_zsmul]
  ε_of_e_eq_some {j x y} he := by
    split_ifs at he with hj
    subst hj
    cases he
    simp [← WithBot.coe_one, ← WithBot.coe_add]
  φ_of_e_eq_some {j x y} he := by
    split_ifs at he with hj
    subst hj
    cases he
    simp [← WithBot.coe_one, ← WithBot.coe_add]
  e_eq_none_of_φ_eq_bot {j n} hbot := by
    split_ifs at hbot with hj
    · exact absurd hbot WithBot.coe_ne_bot
    · exact ite_eq_right hj
  f_eq_none_of_φ_eq_bot {j n} hbot := by
    split_ifs at hbot with hj
    · exact absurd hbot WithBot.coe_ne_bot
    · exact ite_eq_right hj

@[simp]
theorem elementary_wt [DecidableEq ι] (i : ι) (hi : h i (α i) = 2) (n : ℤ) :
    (elementary α h i hi).wt n = n • α i := (rfl)

@[simp]
theorem elementary_e_self [DecidableEq ι] (i : ι) (hi : h i (α i) = 2) (n : ℤ) :
    (elementary α h i hi).e i n = some (n + 1) :=
  ite_eq_left rfl

@[simp]
theorem elementary_f_self [DecidableEq ι] (i : ι) (hi : h i (α i) = 2) (n : ℤ) :
    (elementary α h i hi).f i n = some (n - 1) :=
  ite_eq_left rfl

@[simp]
theorem elementary_ε_self [DecidableEq ι] (i : ι) (hi : h i (α i) = 2) (n : ℤ) :
    (elementary α h i hi).ε i n = ((-n : ℤ) : WithBot ℤ) :=
  ite_eq_left rfl

@[simp]
theorem elementary_φ_self [DecidableEq ι] (i : ι) (hi : h i (α i) = 2) (n : ℤ) :
    (elementary α h i hi).φ i n = ((n : ℤ) : WithBot ℤ) :=
  ite_eq_left rfl

theorem not_isSeminormal_elementary [DecidableEq ι] (i : ι) (hi : h i (α i) = 2) :
    ¬ (elementary α h i hi).IsSeminormal := by
  intro hs
  have h1 := hs.ε_nonneg i 1
  simp [← WithBot.coe_zero, WithBot.coe_le_coe] at h1

/-- The rank-one seminormal crystal string `B(n)` of length `n` starting at a weight `λ` with
`⟨h, λ⟩ = n`. -/
def rankOneString (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2) (n : ℕ)
    (lam : X) (hlam : h () lam = n) : AbstractCrystal α h (Fin (n + 1)) where
  wt k := lam - (k : ℕ) • α ()
  e _ k := if hk : 0 < (k : ℕ) then some ⟨k - 1, by omega⟩ else none
  f _ k := if hk : (k : ℕ) < n then some ⟨k + 1, by omega⟩ else none
  ε _ k := ((k : ℤ) : WithBot ℤ)
  φ _ k := (((n - k : ℕ) : ℤ) : WithBot ℤ)
  φ_eq _ k := by
    simp only [map_sub, map_nsmul, hlam, hα, nsmul_eq_mul, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  f_eq_some_iff {_ x y} := by
    split_ifs with h1 h2
    · simp only [Option.some.injEq, Fin.ext_iff]
      omega
    · simp only [Option.some.injEq, iff_false]
      intro hxy
      have := congrArg Fin.val hxy
      dsimp at this
      omega
    · simp only [Option.some.injEq, false_iff]
      intro hxy
      have := congrArg Fin.val hxy
      dsimp at this
      omega
    · simp
  wt_of_e_eq_some {_ x y} he := by
    split_ifs at he with hk
    cases he
    have hk1 : (x : ℕ) = (x : ℕ) - 1 + 1 := by omega
    conv_rhs => rw [hk1, add_nsmul, one_nsmul, sub_add_eq_sub_sub, sub_add_cancel]
  ε_of_e_eq_some {_ x y} he := by
    split_ifs at he with hk
    cases he
    simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  φ_of_e_eq_some {_ x y} he := by
    split_ifs at he with hk
    cases he
    have := x.isLt
    simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    omega
  e_eq_none_of_φ_eq_bot {_ x} hbot := absurd hbot WithBot.coe_ne_bot
  f_eq_none_of_φ_eq_bot {_ x} hbot := absurd hbot WithBot.coe_ne_bot

@[simp]
theorem rankOneString_wt (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2) (n : ℕ)
    (lam : X) (hlam : h () lam = n) (k : Fin (n + 1)) :
    (rankOneString α h hα n lam hlam).wt k = lam - (k : ℕ) • α () := (rfl)

@[simp]
theorem rankOneString_e (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2) (n : ℕ)
    (lam : X) (hlam : h () lam = n) (i : Unit) (k : Fin (n + 1)) :
    (rankOneString α h hα n lam hlam).e i k =
      if hk : 0 < (k : ℕ) then some ⟨k - 1, by omega⟩ else none := (rfl)

@[simp]
theorem rankOneString_f (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2) (n : ℕ)
    (lam : X) (hlam : h () lam = n) (i : Unit) (k : Fin (n + 1)) :
    (rankOneString α h hα n lam hlam).f i k =
      if hk : (k : ℕ) < n then some ⟨k + 1, by omega⟩ else none := (rfl)

@[simp]
theorem rankOneString_ε (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2) (n : ℕ)
    (lam : X) (hlam : h () lam = n) (i : Unit) (k : Fin (n + 1)) :
    (rankOneString α h hα n lam hlam).ε i k = ((k : ℤ) : WithBot ℤ) := (rfl)

@[simp]
theorem rankOneString_φ (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2) (n : ℕ)
    (lam : X) (hlam : h () lam = n) (i : Unit) (k : Fin (n + 1)) :
    (rankOneString α h hα n lam hlam).φ i k = (((n - k : ℕ) : ℤ) : WithBot ℤ) := (rfl)

theorem isSeminormal_rankOneString (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ) (hα : h () (α ()) = 2)
    (n : ℕ) (lam : X) (hlam : h () lam = n) :
    (rankOneString α h hα n lam hlam).IsSeminormal := by
  refine ⟨fun _ k => by simp [← WithBot.coe_zero, WithBot.coe_le_coe],
    fun _ k => by simp [← WithBot.coe_zero, WithBot.coe_le_coe], fun _ k => ?_, fun _ k => ?_⟩
  · simp only [rankOneString_ε, rankOneString_e]
    split_ifs with hk
    · simp only [iff_false]
      rw [← WithBot.coe_zero, WithBot.coe_inj]
      omega
    · simp only [iff_true]
      have hk0 : (k : ℕ) = 0 := by omega
      simp [hk0]
  · simp only [rankOneString_φ, rankOneString_f]
    split_ifs with hk
    · simp only [iff_false]
      rw [← WithBot.coe_zero, WithBot.coe_inj]
      omega
    · simp only [iff_true]
      have hkn : n - (k : ℕ) = 0 := by omega
      simp [hkn]

private theorem rankOneString_one_tensor_check (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ)
    (hα : h () (α ()) = 2) (lam : X) (hlam : h () lam = 1) :
    ((rankOneString α h hα 1 lam hlam).tensor (rankOneString α h hα 1 lam hlam)).f () (0, 0) =
        some (1, 0) ∧
      ((rankOneString α h hα 1 lam hlam).tensor (rankOneString α h hα 1 lam hlam)).f () (1, 0) =
        some (1, 1) ∧
      ((rankOneString α h hα 1 lam hlam).tensor (rankOneString α h hα 1 lam hlam)).e () (0, 1) =
        none := by
  refine ⟨?_, ?_, ?_⟩
  · have hlt : (rankOneString α h hα 1 lam hlam).ε () 0 <
        (rankOneString α h hα 1 lam hlam).φ () 0 := by
      simp
    simp [tensor_f_of_lt hlt]
  · have hle : (rankOneString α h hα 1 lam hlam).φ () 1 ≤
        (rankOneString α h hα 1 lam hlam).ε () 0 := by
      simp
    simp [tensor_f_of_le hle]
  · have hle : (rankOneString α h hα 1 lam hlam).ε () 1 ≤
        (rankOneString α h hα 1 lam hlam).φ () 0 := by
      simp
    simp [tensor_e_of_le hle]

end Elementary

end AbstractCrystal

end TauCeti
