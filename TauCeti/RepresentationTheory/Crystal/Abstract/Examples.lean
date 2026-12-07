/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Abstract.Basic

/-!
# Standard examples of abstract crystals

This file constructs the standard examples of abstract crystals over `(α, h)` (Kashiwara, Banff
Examples 7.3–7.4):

* the non-seminormal examples: `TauCeti.AbstractCrystal.weightShift` (Kashiwara's one-element
  weight-shift crystal `T_λ`) and `TauCeti.AbstractCrystal.elementary` (Kashiwara's elementary
  crystal `Bᵢ = {bᵢ(n) : n ∈ ℤ}`);
* the seminormal rank-one string `TauCeti.AbstractCrystal.rankOneString` (`B(n)`).

## Main definitions

* `TauCeti.AbstractCrystal.weightShift`: the one-element crystal `T_λ`.
* `TauCeti.AbstractCrystal.elementary`: the elementary crystal `Bᵢ`.
* `TauCeti.AbstractCrystal.rankOneString`: the rank-one seminormal string `B(n)`.

## Main results

* `TauCeti.AbstractCrystal.not_isSeminormal_weightShift`: `T_λ` is not seminormal when `ι` is
  nonempty.
* `TauCeti.AbstractCrystal.not_isSeminormal_elementary`: `Bᵢ` is not seminormal.
* `TauCeti.AbstractCrystal.isSeminormal_rankOneString`: `B(n)` is seminormal.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Examples 7.3–7.4.
-/

public section

namespace TauCeti

namespace AbstractCrystal

universe u v

variable {ι : Type u} {X : Type v} [AddCommGroup X]

/-! ### Weight-shift crystals `T_λ` -/

section WeightShift

variable (α : ι → X) (h : ι → X →ₗ[ℤ] ℤ)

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

/-- Over a nonempty index set, the weight-shift crystal `T_λ` is not seminormal. -/
theorem not_isSeminormal_weightShift [Nonempty ι] (lam : X) :
    ¬ (weightShift α h lam).IsSeminormal := by
  intro hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hs.ε_ne_bot i PUnit.unit rfl

end WeightShift

/-! ### Elementary crystals `Bᵢ` and rank-one strings -/

section Elementary

variable {α : ι → X} {h : ι → X →ₗ[ℤ] ℤ}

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

@[simp]
theorem elementary_e_of_ne [DecidableEq ι] {i j : ι} (hi : h i (α i) = 2) (hj : j ≠ i) (n : ℤ) :
    (elementary α h i hi).e j n = none :=
  ite_eq_right hj

@[simp]
theorem elementary_f_of_ne [DecidableEq ι] {i j : ι} (hi : h i (α i) = 2) (hj : j ≠ i) (n : ℤ) :
    (elementary α h i hi).f j n = none :=
  ite_eq_right hj

@[simp]
theorem elementary_ε_of_ne [DecidableEq ι] {i j : ι} (hi : h i (α i) = 2) (hj : j ≠ i) (n : ℤ) :
    (elementary α h i hi).ε j n = ⊥ :=
  ite_eq_right hj

@[simp]
theorem elementary_φ_of_ne [DecidableEq ι] {i j : ι} (hi : h i (α i) = 2) (hj : j ≠ i) (n : ℤ) :
    (elementary α h i hi).φ j n = ⊥ :=
  ite_eq_right hj

/-- The elementary crystal `Bᵢ` is not seminormal. -/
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

/-- The rank-one string crystal `B(n)` is seminormal. -/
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

end Elementary

end AbstractCrystal

end TauCeti
