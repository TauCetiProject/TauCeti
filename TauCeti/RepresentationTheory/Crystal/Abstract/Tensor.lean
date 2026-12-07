/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
public import TauCeti.RepresentationTheory.Crystal.Abstract.Examples
public import TauCeti.RepresentationTheory.Crystal.Abstract.Hom

/-!
# Tensor products of abstract crystals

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
isomorphisms, the associator `(B₁ ⊗ B₂) ⊗ B₃ ≅ B₁ ⊗ (B₂ ⊗ B₃)` (Banff Lemma 7.1), the reversal
isomorphism `(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨` (Banff §7.4), tensor product isomorphisms for the
weight-shift crystals `T_λ` (defined in `TauCeti.RepresentationTheory.Crystal.Abstract.Examples`)
including `T_λ ⊗ T_μ ≅ T_(λ+μ)` and `T₀` neutrality on both sides, and an explicit verification
`TauCeti.AbstractCrystal.rankOneString_one_tensor_tie` of Kashiwara's tie rule on `B(1) ⊗ B(1)`.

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

private theorem withBot_le_of_lt_add_one {a b : WithBot ℤ} (h : a < b + 1) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | coe x =>
    cases b with
    | bot => simp at h
    | coe y =>
      simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe] at h
      exact WithBot.coe_le_coe.mpr (by omega)

private theorem withBot_lt_add_one_of_le {a b : WithBot ℤ} (hle : a ≤ b) (hb : b ≠ ⊥) :
    a < b + 1 := by
  cases a with
  | bot =>
    cases b with
    | bot => exact absurd rfl hb
    | coe y => simp [← WithBot.coe_one, ← WithBot.coe_add]
  | coe x =>
    cases b with
    | bot => exact absurd rfl hb
    | coe y =>
      simp only [WithBot.coe_le_coe] at hle
      simp only [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_lt_coe]
      omega

private theorem withBot_add_neg_le_iff {a b : WithBot ℤ} {k : ℤ} :
    a + ((-k : ℤ) : WithBot ℤ) ≤ b ↔ a ≤ b + (k : WithBot ℤ) := by
  cases a with
  | bot => simp
  | coe x =>
    cases b with
    | bot => simp [← WithBot.coe_add]
    | coe y =>
      simp only [← WithBot.coe_add, WithBot.coe_le_coe]
      omega

private theorem withBot_le_add_neg_iff {a b : WithBot ℤ} {k : ℤ} :
    a ≤ b + ((-k : ℤ) : WithBot ℤ) ↔ a + (k : WithBot ℤ) ≤ b := by
  simpa [neg_neg] using (withBot_add_neg_le_iff (a := a) (b := b) (k := -k)).symm

private theorem withBot_lt_add_neg_iff {a b : WithBot ℤ} {k : ℤ} :
    a < b + ((-k : ℤ) : WithBot ℤ) ↔ a + (k : WithBot ℤ) < b := by
  rw [← not_le, ← not_le, withBot_add_neg_le_iff]

private theorem withBot_le_add_one (a : WithBot ℤ) : a ≤ a + 1 := by
  cases a with
  | bot => simp
  | coe x => simp [← WithBot.coe_one, ← WithBot.coe_add]

variable (c : AbstractCrystal α h B₁) (d : AbstractCrystal α h B₂)

private theorem tensor_φ_eq (i : ι) (x : B₁ × B₂) :
    max (c.φ i x.1 + (h i (d.wt x.2) : ℤ)) (d.φ i x.2) =
      max (c.ε i x.1) (d.ε i x.2 + (-h i (c.wt x.1) : ℤ)) +
        (h i (c.wt x.1 + d.wt x.2) : ℤ) := by
  rw [← max_add_add_right, c.φ_eq, d.φ_eq, map_add]
  simp only [add_assoc, ← WithBot.coe_add, neg_add_cancel_left]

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
      have hle : d.ε i x₂ ≤ c.φ i z :=
        withBot_le_of_lt_add_one (c.φ_of_f_eq_some hz ▸ hlt)
      rw [ite_eq_left hle, c.e_eq_some_iff.2 hz, Option.map_some]
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 hxy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
      have hgt : c.φ i x₁ < d.ε i z := by
        rw [d.ε_of_f_eq_some hz]
        exact withBot_lt_add_one_of_le (not_lt.mp hlt) (d.ε_ne_bot_of_f_eq_some hz)
      rw [ite_eq_right (not_le.mpr hgt), d.e_eq_some_iff.2 hz, Option.map_some]
  · intro hyx
    split_ifs at hyx with hle
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 hyx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      have hlt : d.ε i y₂ < c.φ i z := by
        rw [c.φ_of_e_eq_some hz]
        exact withBot_lt_add_one_of_le hle (c.φ_ne_bot_of_e_eq_some hz)
      rw [ite_eq_left hlt, c.f_eq_some_iff.2 hz, Option.map_some]
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 hyx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      have hle' : c.φ i y₁ ≤ d.ε i z :=
        withBot_le_of_lt_add_one (d.ε_of_e_eq_some hz ▸ not_le.mp hle)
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
    have h1 : d.ε i x₂ + (-h i (c.wt x₁) : ℤ) ≤ c.ε i x₁ :=
      withBot_add_neg_le_iff.mpr (c.φ_eq i x₁ ▸ hle)
    have h2 : d.ε i x₂ + (-h i (c.wt z) : ℤ) + 1 ≤ c.ε i x₁ := by
      have hle1 : d.ε i x₂ + 1 ≤ c.ε i z + (h i (c.wt z) : ℤ) := by
        rw [← c.φ_eq, c.φ_of_e_eq_some hz]
        gcongr
      rw [← hεz, add_right_comm]
      exact le_trans (withBot_add_neg_le_iff.mpr hle1) (withBot_le_add_one _)
    rw [max_eq_left h1, ← max_add_add_right, max_eq_left (by rw [hεz]; exact h2), hεz]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    dsimp only
    have hlt := not_le.mp hle
    have hεz := d.ε_of_e_eq_some hz
    have h1 : c.ε i x₁ ≤ d.ε i x₂ + (-h i (c.wt x₁) : ℤ) :=
      (withBot_lt_add_neg_iff.mpr (c.φ_eq i x₁ ▸ hlt)).le
    have h2 : c.ε i x₁ ≤ d.ε i z + (-h i (c.wt x₁) : ℤ) :=
      withBot_le_add_neg_iff.mpr (withBot_le_of_lt_add_one (by rw [← c.φ_eq, hεz]; exact hlt))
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
      exact le_trans h1 (by gcongr; exact withBot_le_add_one _)
    rw [max_eq_left h1, max_eq_left h2, c.φ_of_e_eq_some hz, add_right_comm]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 he
    dsimp only
    have hlt := not_le.mp hle
    have h1 : c.φ i x₁ + (h i (d.wt x₂) : ℤ) ≤ d.φ i x₂ := by
      rw [d.φ_eq]
      gcongr
    have h2 : c.φ i x₁ + (h i (d.wt z) : ℤ) ≤ d.φ i z := by
      rw [d.φ_eq]
      have hle' : c.φ i x₁ ≤ d.ε i z :=
        withBot_le_of_lt_add_one (d.ε_of_e_eq_some hz ▸ hlt)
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

section DualTensor

variable (c : AbstractCrystal α h B₁) (d : AbstractCrystal α h B₂)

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
  simp [Iso.symm_apply, dualTensor, Equiv.prodComm_symm]

end DualTensor

private theorem IsSeminormal.tensor_ε_eq_zero_iff {c : AbstractCrystal α h B₁}
    {d : AbstractCrystal α h B₂} (hc : c.IsSeminormal) (hd : d.IsSeminormal)
    (i : ι) (x : B₁ × B₂) :
    (c.tensor d).ε i x = 0 ↔ (c.tensor d).e i x = none := by
  obtain ⟨x₁, x₂⟩ := x
  have hε1 := hc.ε_nonneg i x₁
  have hφ1 := hc.φ_nonneg i x₁
  simp only [tensor_ε, tensor_e]
  split_ifs with hle
  · have hsub : d.ε i x₂ + (-h i (c.wt x₁) : ℤ) ≤ c.ε i x₁ :=
      withBot_add_neg_le_iff.mpr (c.φ_eq i x₁ ▸ hle)
    rw [max_eq_left hsub, Option.map_eq_none_iff, ← hc.ε_eq_zero_iff]
  · have hlt := not_le.mp hle
    constructor
    · intro hmax
      have hlt0 : (0 : WithBot ℤ) < max (c.ε i x₁) (d.ε i x₂ + (-h i (c.wt x₁) : ℤ)) :=
        lt_max_of_lt_right (lt_of_le_of_lt hε1 (withBot_lt_add_neg_iff.mpr (c.φ_eq i x₁ ▸ hlt)))
      exact absurd hmax hlt0.ne'
    · intro hnone
      rw [Option.map_eq_none_iff, ← hd.ε_eq_zero_iff] at hnone
      rw [hnone] at hlt
      exact absurd hlt hφ1.not_gt

/-- The tensor product of two seminormal crystals is seminormal. -/
theorem IsSeminormal.tensor {c : AbstractCrystal α h B₁} {d : AbstractCrystal α h B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) : (c.tensor d).IsSeminormal where
  ε_nonneg i x := le_max_of_le_left (hc.ε_nonneg i x.1)
  φ_nonneg i x := le_max_of_le_right (hd.φ_nonneg i x.2)
  ε_eq_zero_iff := IsSeminormal.tensor_ε_eq_zero_iff hc hd
  φ_eq_zero_iff i x := by
    rw [← dual_ε, ← (c.dualTensor d).ε_apply i x,
      hd.dual.tensor_ε_eq_zero_iff hc.dual i (c.dualTensor d x),
      (c.dualTensor d).e_apply i x, Option.map_eq_none_iff, dual_e]

/-- **Banff Lemma 4.1 (raising)**: for seminormal crystals `B₁, B₂`, `e i (b₁ ⊗ b₂) = 0` iff
`e i b₁ = 0` and `εᵢ(b₂) ≤ φᵢ(b₁)`. -/
theorem IsSeminormal.tensor_e_eq_none_iff {c : AbstractCrystal α h B₁} {d : AbstractCrystal α h B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (i : ι) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).e i (x₁, x₂) = none ↔ c.e i x₁ = none ∧ d.ε i x₂ ≤ c.φ i x₁ := by
  by_cases hle : d.ε i x₂ ≤ c.φ i x₁
  · simp [tensor_e_of_le hle, hle]
  · have hlt : c.φ i x₁ < d.ε i x₂ := not_le.mp hle
    have hne : d.e i x₂ ≠ none :=
      mt (hd.ε_eq_zero_iff i x₂).mpr (lt_of_le_of_lt (hc.φ_nonneg i x₁) hlt).ne'
    simp [tensor_e_of_lt hlt, hne, hle]

/-- **Banff Lemma 4.1 (lowering)**: for seminormal crystals `B₁, B₂`, `f i (b₁ ⊗ b₂) = 0` iff
`f i b₂ = 0` and `φᵢ(b₁) ≤ εᵢ(b₂)`. -/
theorem IsSeminormal.tensor_f_eq_none_iff {c : AbstractCrystal α h B₁} {d : AbstractCrystal α h B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (i : ι) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).f i (x₁, x₂) = none ↔ d.f i x₂ = none ∧ c.φ i x₁ ≤ d.ε i x₂ := by
  rw [← Option.map_eq_none_iff (f := c.dualTensor d), ← dual_e, ← (c.dualTensor d).e_apply]
  simpa [dualTensor_apply] using hd.dual.tensor_e_eq_none_iff hc.dual i x₂ x₁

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

private theorem Hom.tensor_map_swap (ψ : Hom c c') (χ : Hom d d') (x : B₁ × B₄) :
    (ψ.tensor χ x).map Prod.swap = (χ.dual.tensor ψ.dual) x.swap := by
  cases h1 : ψ x.1 <;> cases h2 : χ x.2 <;> simp [Hom.tensor_apply, h1, h2]

private theorem tensor_f_map_swap (c : AbstractCrystal α h B₁) (d : AbstractCrystal α h B₂)
    (i : ι) (y : B₁ × B₂) :
    ((c.tensor d).f i y).map Prod.swap = (d.dual.tensor c.dual).e i y.swap := by
  rw [show (Prod.swap : B₁ × B₂ → B₂ × B₁) = c.dualTensor d from
    funext fun z => (c.dualTensor_apply d z).symm]
  simpa [dualTensor_apply] using ((c.dualTensor d).e_apply i y).symm

private theorem Hom.IsStrict.tensor_f {ψ : Hom c c'} {χ : Hom d d'}
    (hψ : ψ.IsStrict) (hχ : χ.IsStrict) (i : ι) (x : B₁ × B₄) :
    (ψ.tensor χ x).bind ((c'.tensor d').f i) = ((c.tensor d).f i x).bind (ψ.tensor χ) := by
  apply Option.map_injective Prod.swap_injective
  rw [Option.map_bind, Option.map_bind]
  dsimp only [Function.comp_def]
  have hL : ((ψ.tensor χ x).bind fun y => ((c'.tensor d').f i y).map Prod.swap) =
      ((χ.dual.tensor ψ.dual) x.swap).bind ((d'.dual.tensor c'.dual).e i) := by
    simp_rw [tensor_f_map_swap, ← Hom.tensor_map_swap]
    cases ψ.tensor χ x <;> simp
  have hR : (((c.tensor d).f i x).bind fun y => (ψ.tensor χ y).map Prod.swap) =
      ((d.dual.tensor c.dual).e i x.swap).bind (χ.dual.tensor ψ.dual) := by
    simp_rw [Hom.tensor_map_swap, ← tensor_f_map_swap]
    cases (c.tensor d).f i x <;> simp
  rw [hL, hR]
  exact Hom.IsStrict.tensor_e hχ.dual hψ.dual i x.swap

/-- The tensor product of two strict crystal morphisms is strict. -/
theorem Hom.IsStrict.tensor {ψ : Hom c c'} {χ : Hom d d'}
    (hψ : ψ.IsStrict) (hχ : χ.IsStrict) : (ψ.tensor χ).IsStrict :=
  ⟨Hom.IsStrict.tensor_e hψ hχ, Hom.IsStrict.tensor_f hψ hχ⟩

/-- The tensor product of two crystal embeddings is an embedding. -/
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

/-! ### Associativity of tensor products -/

section Assoc

variable (c : AbstractCrystal α h B₁) (d : AbstractCrystal α h B₂) (g : AbstractCrystal α h B₃)

private theorem tensorAssoc_e_aux (i : ι) (x₁ : B₁) (x₂ : B₂) (x₃ : B₃) :
    (c.tensor (d.tensor g)).e i (x₁, x₂, x₃) =
      (((c.tensor d).tensor g).e i ((x₁, x₂), x₃)).map (Equiv.prodAssoc B₁ B₂ B₃) := by
  by_cases h1 : d.ε i x₂ ≤ c.φ i x₁
  · by_cases h2 : g.ε i x₃ ≤ c.φ i x₁ + (h i (d.wt x₂) : ℤ)
    · have hleft : (d.tensor g).ε i (x₂, x₃) ≤ c.φ i x₁ := by
        rw [tensor_ε, max_le_iff]
        exact ⟨h1, withBot_add_neg_le_iff.mpr h2⟩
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
        exact lt_max_of_lt_right (withBot_lt_add_neg_iff.mpr hgt)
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
  simp [Iso.symm_apply, tensorAssoc, Equiv.prodAssoc_symm_apply]

end Assoc

/-! ### Tensor products with weight-shift crystals and `B(1) ⊗ B(1)` -/

section WeightShiftTensor

variable (α h)

/-- Tensoring `T_λ` with `T_μ` is isomorphic to `T_(λ+μ)`. -/
def weightShiftTensor (lam mu : X) :
    Iso ((weightShift α h lam).tensor (weightShift α h mu)) (weightShift α h (lam + mu)) where
  toEquiv := Equiv.prodPUnit PUnit
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun _ _ := by rw [tensor_e]; simp

variable {α h} (c : AbstractCrystal α h B₁)

theorem tensor_weightShift_wt (lam : X) (x : B₁ × PUnit) :
    (c.tensor (weightShift α h lam)).wt x = c.wt x.1 + lam := by
  simp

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

/-- Explicit verification of Kashiwara's tie convention on `B(1) ⊗ B(1)`: `f () (0, 0) = (1, 0)`,
`f () (1, 0) = (1, 1)` (the tie `φ () 1 = 0 = ε () 0` lowers on the right), and `e () (0, 1) = 0`
(the tie `φ () 0 = 1 = ε () 1` raises on the left). -/
theorem rankOneString_one_tensor_tie (α : Unit → X) (h : Unit → X →ₗ[ℤ] ℤ)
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

end WeightShiftTensor

end AbstractCrystal

end TauCeti
