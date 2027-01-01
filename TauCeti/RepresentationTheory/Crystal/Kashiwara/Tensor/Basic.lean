/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Basic
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.SuccPred.WithBot

/-!
# Tensor products of Kashiwara crystals

For crystals `B₁` and `B₂` over a Cartan datum `D` (`TauCeti.KashiwaraCrystal`), the tensor
product `B₁ ⊗ B₂` is the crystal on `B₁ × B₂` with weight `wt (b₁ ⊗ b₂) = wt b₁ + wt b₂`, string
functions

* `εᵢ (b₁ ⊗ b₂) = max (εᵢ b₁) (εᵢ b₂ − ⟨wt b₁, hᵢ⟩)`,
* `φᵢ (b₁ ⊗ b₂) = max (φᵢ b₁ + ⟨wt b₂, hᵢ⟩) (φᵢ b₂)`

in `ℤ ∪ {−∞}`, and root operators acting on one factor by Kashiwara's rule:

* `eᵢ (b₁ ⊗ b₂) = eᵢ b₁ ⊗ b₂` if `φᵢ b₁ ≥ εᵢ b₂`, and `b₁ ⊗ eᵢ b₂` otherwise;
* `fᵢ (b₁ ⊗ b₂) = fᵢ b₁ ⊗ b₂` if `φᵢ b₁ > εᵢ b₂`, and `b₁ ⊗ fᵢ b₂` otherwise.

If the operator on the factor it acts on returns `0` (`none`), so does the operator on the tensor
product. On a tie `φᵢ b₁ = εᵢ b₂` the raising operator acts on the left factor and the lowering
operator on the right one; this is the convention of `TauCeti.NormalCrystal.tensor`, under which
the concatenation of Littelmann paths corresponds to the tensor product.

The tensor product is associative: `TauCeti.KashiwaraCrystal.tensor_assoc` identifies
`(B₁ ⊗ B₂) ⊗ B₃` with the transport of `B₁ ⊗ (B₂ ⊗ B₃)` along the associator of the product
types. Tensoring with the one-element crystal `T_λ` (`TauCeti.KashiwaraCrystal.ofWeight`) on the
right shifts weights by `λ`, keeps `εᵢ`, adds `⟨λ, hᵢ⟩` to `φᵢ` and lets the root operators act
on the left factor.

## Main definitions

* `TauCeti.KashiwaraCrystal.tensor`: the tensor product of two crystals.

## Main results

* `TauCeti.KashiwaraCrystal.tensor_e_of_le`, `TauCeti.KashiwaraCrystal.tensor_e_of_lt`,
  `TauCeti.KashiwaraCrystal.tensor_f_of_lt`, `TauCeti.KashiwaraCrystal.tensor_f_of_le`: the
  tensor product rule on each side of the tie.
* `TauCeti.KashiwaraCrystal.tensor_e_eq_none_iff`, `TauCeti.KashiwaraCrystal.tensor_f_eq_none_iff`:
  the vanishing of the root operators on a tensor product. They assume only the two consequences of
  seminormality that are needed at `b₁` and `b₂`.
* `TauCeti.KashiwaraCrystal.tensor_ε_of_le`, `TauCeti.KashiwaraCrystal.tensor_φ_of_le`:
  `εᵢ (b₁ ⊗ b₂) = εᵢ b₁` if `εᵢ b₂ ≤ φᵢ b₁`, and `φᵢ (b₁ ⊗ b₂) = φᵢ b₂` if `φᵢ b₁ ≤ εᵢ b₂`.
* `TauCeti.KashiwaraCrystal.tensor_ε_of_ge`, `TauCeti.KashiwaraCrystal.tensor_φ_of_ge`:
  `εᵢ (b₁ ⊗ b₂) = εᵢ b₂ - ⟨wt b₁, hᵢ⟩` if `φᵢ b₁ ≤ εᵢ b₂`, and
  `φᵢ (b₁ ⊗ b₂) = φᵢ b₁ + ⟨wt b₂, hᵢ⟩` if `εᵢ b₂ ≤ φᵢ b₁`.
* `TauCeti.KashiwaraCrystal.tensor_assoc`: associativity of the tensor product.
* `TauCeti.KashiwaraCrystal.tensor_ofWeight_ε`, `TauCeti.KashiwaraCrystal.tensor_ofWeight_φ`,
  `TauCeti.KashiwaraCrystal.tensor_ofWeight_e`, `TauCeti.KashiwaraCrystal.tensor_ofWeight_f`:
  the crystal `B ⊗ T_λ`.
* `TauCeti.KashiwaraCrystal.tensor_equivWeight_symm`: over a datum with empty index set, the tensor
  product is the product of sets with the sum of the weights.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.3, Lemma 4.1 and Lemma 7.1.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B₁ B₂ B₃ : Type*}

/-! ### Arithmetic in `ℤ ∪ {−∞}`

Each identity below is checked by splitting every variable into `−∞` and an integer. -/

/-- The identity behind `φᵢ = εᵢ + ⟨wt, hᵢ⟩` on a tensor product. -/
private lemma max_add_add_coe_eq (a b : WithBot ℤ) (m n : ℤ) :
    max (a + (m : WithBot ℤ) + n) (b + n) =
      max a (b + ((-m : ℤ) : WithBot ℤ)) + ((m + n : ℤ) : WithBot ℤ) := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp [← WithBot.coe_add, ← WithBot.coe_sup] <;> omega

/-- The shift of `εᵢ` on a tensor product when the raising operator acts on the left factor. -/
private lemma max_add_one_of_le {a b : WithBot ℤ} {m : ℤ} (hb : b ≤ a + 1 + (m : WithBot ℤ)) :
    max a (b + ((-(m + 2) : ℤ) : WithBot ℤ)) + 1 = max (a + 1) (b + ((-m : ℤ) : WithBot ℤ)) := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_one]
  omega

/-- The shift of `εᵢ` on a tensor product when the raising operator acts on the right factor. -/
private lemma max_add_one_of_not_le {a b : WithBot ℤ} {m : ℤ}
    (hb : ¬b + 1 ≤ a + (m : WithBot ℤ)) :
    max a (b + ((-m : ℤ) : WithBot ℤ)) + 1 = max a (b + 1 + ((-m : ℤ) : WithBot ℤ)) := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_one] <;> omega

section Tensor

variable (c : KashiwaraCrystal D B₁) (d : KashiwaraCrystal D B₂)

/-- The **tensor product** `B₁ ⊗ B₂` of two crystals, on the product type, with Kashiwara's
rule: `eᵢ` acts on the left factor when `εᵢ b₂ ≤ φᵢ b₁` and `fᵢ` when `εᵢ b₂ < φᵢ b₁`, and both
act on the right factor otherwise. -/
def tensor : KashiwaraCrystal D (B₁ × B₂) where
  wt x := c.wt x.1 + d.wt x.2
  e i x := if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2) else (d.e i x.2).map (x.1, ·)
  f i x := if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2) else (d.f i x.2).map (x.1, ·)
  ε i x := max (c.ε i x.1) (d.ε i x.2 + ((-D.pairing (c.wt x.1) (D.coroot i) : ℤ) : WithBot ℤ))
  φ i x := max (c.φ i x.1 + (D.pairing (d.wt x.2) (D.coroot i) : WithBot ℤ)) (d.φ i x.2)
  φ_eq_ε_add i x := by
    rw [c.φ_eq_ε_add, d.φ_eq_ε_add, map_add, LinearMap.add_apply]
    exact max_add_add_coe_eq _ _ _ _
  f_eq_some_iff {i x y} := by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    dsimp only
    constructor
    · intro h
      split_ifs at h with hx
      · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
        have hle : d.ε i x₂ ≤ c.φ i z :=
          WithBot.le_of_lt_add_one (by rwa [c.φ_of_f_eq_some hz])
        rw [ite_eq_left hle, c.e_eq_some_iff.2 hz, Option.map_some]
      · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzy
        have hlt : c.φ i x₁ < d.ε i z := by
          rw [d.ε_of_f_eq_some hz]
          exact (not_lt.1 hx).trans_lt (WithBot.lt_add_one (d.ε_ne_bot_of_f_eq_some hz))
        rw [ite_eq_right hlt.not_ge, d.e_eq_some_iff.2 hz, Option.map_some]
    · intro h
      split_ifs at h with hy
      · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
        have hlt : d.ε i y₂ < c.φ i z := by
          rw [c.φ_of_e_eq_some hz]
          exact hy.trans_lt (WithBot.lt_add_one (mt c.φ_eq_bot_iff.1 (c.ε_ne_bot_of_e_eq_some hz)))
        rw [ite_eq_left hlt, c.f_eq_some_iff.2 hz, Option.map_some]
      · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
        have hle : c.φ i y₁ ≤ d.ε i z :=
          WithBot.le_of_lt_add_one (by rw [d.ε_of_e_eq_some hz]; exact not_le.1 hy)
        rw [ite_eq_right (not_lt.2 hle), d.f_eq_some_iff.2 hz, Option.map_some]
  wt_of_e_eq_some {i x y} h := by
    obtain ⟨x₁, x₂⟩ := x
    dsimp only at h ⊢
    split_ifs at h
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [c.wt_of_e_eq_some hz, add_right_comm]
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [d.wt_of_e_eq_some hz, add_assoc]
  ε_of_e_eq_some {i x y} h := by
    obtain ⟨x₁, x₂⟩ := x
    dsimp only at h ⊢
    split_ifs at h with hx <;> rw [c.φ_eq_ε_add] at hx
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [← c.ε_of_e_eq_some hz] at hx ⊢
      rw [c.wt_of_e_eq_some hz, D.pairing_add_root_coroot_self]
      exact max_add_one_of_le hx
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [← d.ε_of_e_eq_some hz] at hx ⊢
      exact max_add_one_of_not_le hx
  e_eq_none_of_ε_eq_bot {i x} h := by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨h₁, h₂⟩ := max_eq_bot.1 h
    have h₂' : d.ε i x₂ = ⊥ := by simpa using h₂
    dsimp only
    split_ifs
    · rw [c.e_eq_none_of_ε_eq_bot h₁, Option.map_none]
    · rw [d.e_eq_none_of_ε_eq_bot h₂', Option.map_none]

variable {c d}

@[simp]
theorem tensor_wt (x : B₁ × B₂) : (c.tensor d).wt x = c.wt x.1 + d.wt x.2 := (rfl)

@[simp]
theorem tensor_ε (i : ι) (x : B₁ × B₂) :
    (c.tensor d).ε i x =
      max (c.ε i x.1) (d.ε i x.2 + ((-D.pairing (c.wt x.1) (D.coroot i) : ℤ) : WithBot ℤ)) :=
  (rfl)

@[simp]
theorem tensor_φ (i : ι) (x : B₁ × B₂) :
    (c.tensor d).φ i x =
      max (c.φ i x.1 + (D.pairing (d.wt x.2) (D.coroot i) : WithBot ℤ)) (d.φ i x.2) :=
  (rfl)

theorem tensor_e (i : ι) (x : B₁ × B₂) :
    (c.tensor d).e i x = if d.ε i x.2 ≤ c.φ i x.1 then (c.e i x.1).map (·, x.2)
      else (d.e i x.2).map (x.1, ·) := (rfl)

theorem tensor_f (i : ι) (x : B₁ × B₂) :
    (c.tensor d).f i x = if d.ε i x.2 < c.φ i x.1 then (c.f i x.1).map (·, x.2)
      else (d.f i x.2).map (x.1, ·) := (rfl)

variable {i : ι} {x₁ : B₁} {x₂ : B₂}

/-- The tensor product rule for raising, when it acts on the left factor (including the tie). -/
@[simp]
theorem tensor_e_of_le (h : d.ε i x₂ ≤ c.φ i x₁) :
    (c.tensor d).e i (x₁, x₂) = (c.e i x₁).map (·, x₂) :=
  ite_eq_left h

/-- The tensor product rule for raising, when it acts on the right factor. -/
@[simp]
theorem tensor_e_of_lt (h : c.φ i x₁ < d.ε i x₂) :
    (c.tensor d).e i (x₁, x₂) = (d.e i x₂).map (x₁, ·) :=
  ite_eq_right h.not_ge

/-- The tensor product rule for lowering, when it acts on the left factor. -/
@[simp]
theorem tensor_f_of_lt (h : d.ε i x₂ < c.φ i x₁) :
    (c.tensor d).f i (x₁, x₂) = (c.f i x₁).map (·, x₂) :=
  ite_eq_left h

/-- The tensor product rule for lowering, when it acts on the right factor (including the
tie). -/
@[simp]
theorem tensor_f_of_le (h : c.φ i x₁ ≤ d.ε i x₂) :
    (c.tensor d).f i (x₁, x₂) = (d.f i x₂).map (x₁, ·) :=
  ite_eq_right h.not_gt

/-- **Kashiwara's Lemma 4.1**: suppose that `0 ≤ φᵢ b₁`, and that `εᵢ b₂ = 0` if `eᵢ b₂ = 0`. Then
`eᵢ (b₁ ⊗ b₂) = 0` exactly when `eᵢ b₁ = 0` and `εᵢ b₂ ≤ φᵢ b₁`. Both conditions hold for seminormal
crystals. -/
theorem tensor_e_eq_none_iff (hφ : 0 ≤ c.φ i x₁) (he : d.e i x₂ = none → d.ε i x₂ = 0) :
    (c.tensor d).e i (x₁, x₂) = none ↔ c.e i x₁ = none ∧ d.ε i x₂ ≤ c.φ i x₁ := by
  by_cases h : d.ε i x₂ ≤ c.φ i x₁
  · simp [tensor_e_of_le h, h]
  · have hpos : 0 < d.ε i x₂ := hφ.trans_lt (not_le.1 h)
    simp [tensor_e_of_lt (not_le.1 h), h, mt he hpos.ne']

/-- Suppose that `φᵢ b₁ = 0` if `fᵢ b₁ = 0`, and that `0 ≤ εᵢ b₂`. Then `fᵢ (b₁ ⊗ b₂) = 0` exactly
when `fᵢ b₂ = 0` and `φᵢ b₁ ≤ εᵢ b₂`. Both conditions hold for seminormal crystals. -/
theorem tensor_f_eq_none_iff (hf : c.f i x₁ = none → c.φ i x₁ = 0) (hε : 0 ≤ d.ε i x₂) :
    (c.tensor d).f i (x₁, x₂) = none ↔ d.f i x₂ = none ∧ c.φ i x₁ ≤ d.ε i x₂ := by
  by_cases h : c.φ i x₁ ≤ d.ε i x₂
  · simp [tensor_f_of_le h, h]
  · have hpos : 0 < c.φ i x₁ := hε.trans_lt (not_le.1 h)
    simp [tensor_f_of_lt (not_le.1 h), h, mt hf hpos.ne']

/-- If `εᵢ b₂ ≤ φᵢ b₁`, then `εᵢ (b₁ ⊗ b₂) = εᵢ b₁`. -/
theorem tensor_ε_of_le (h : d.ε i x₂ ≤ c.φ i x₁) : (c.tensor d).ε i (x₁, x₂) = c.ε i x₁ := by
  rw [tensor_ε]
  refine max_eq_left ((add_le_add_left h _).trans_eq ?_)
  rw [c.φ_eq_ε_add, add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

/-- If `φᵢ b₁ ≤ εᵢ b₂`, then `φᵢ (b₁ ⊗ b₂) = φᵢ b₂`. -/
theorem tensor_φ_of_le (h : c.φ i x₁ ≤ d.ε i x₂) : (c.tensor d).φ i (x₁, x₂) = d.φ i x₂ := by
  rw [tensor_φ]
  exact max_eq_right ((add_le_add_left h _).trans_eq (d.φ_eq_ε_add i x₂).symm)

/-- If `φᵢ b₁ ≤ εᵢ b₂`, then `εᵢ (b₁ ⊗ b₂) = εᵢ b₂ - ⟨wt b₁, hᵢ⟩`. -/
theorem tensor_ε_of_ge (h : c.φ i x₁ ≤ d.ε i x₂) : (c.tensor d).ε i (x₁, x₂) =
    d.ε i x₂ + ((-D.pairing (c.wt x₁) (D.coroot i) : ℤ) : WithBot ℤ) := by
  rw [tensor_ε]
  refine max_eq_right (le_trans (Eq.le ?_) (add_le_add_left h _))
  rw [c.φ_eq_ε_add, add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

/-- If `εᵢ b₂ ≤ φᵢ b₁`, then `φᵢ (b₁ ⊗ b₂) = φᵢ b₁ + ⟨wt b₂, hᵢ⟩`. -/
theorem tensor_φ_of_ge (h : d.ε i x₂ ≤ c.φ i x₁) : (c.tensor d).φ i (x₁, x₂) =
    c.φ i x₁ + (D.pairing (d.wt x₂) (D.coroot i) : WithBot ℤ) := by
  rw [tensor_φ]
  exact max_eq_left ((d.φ_eq_ε_add i x₂).trans_le (add_le_add_left h _))

end Tensor

/-! ### Associativity -/

section Assoc

/-- The three-term identity behind associativity of the string functions `εᵢ`. -/
private lemma max_max_add_coe (a₁ a₂ a₃ : WithBot ℤ) (m n : ℤ) :
    max (max a₁ (a₂ + ((-m : ℤ) : WithBot ℤ))) (a₃ + ((-(m + n) : ℤ) : WithBot ℤ)) =
      max a₁ (max a₂ (a₃ + ((-n : ℤ) : WithBot ℤ)) + ((-m : ℤ) : WithBot ℤ)) := by
  induction a₁ using WithBot.recBotCoe <;> induction a₂ using WithBot.recBotCoe <;>
    induction a₃ using WithBot.recBotCoe <;> simp [← WithBot.coe_add, ← WithBot.coe_sup]
  all_goals omega

/-- The raising operator of `(b₁ ⊗ b₂) ⊗ b₃` acts on `b₁` exactly when that of
`b₁ ⊗ (b₂ ⊗ b₃)` does; here `p₁ = φᵢ b₁`, `a₂ = εᵢ b₂`, `a₃ = εᵢ b₃` and `n = ⟨wt b₂, hᵢ⟩`. -/
private lemma assoc_left_iff (p₁ a₂ a₃ : WithBot ℤ) (n : ℤ) :
    (a₃ ≤ max (p₁ + (n : WithBot ℤ)) (a₂ + n) ∧ a₂ ≤ p₁) ↔
      max a₂ (a₃ + ((-n : ℤ) : WithBot ℤ)) ≤ p₁ := by
  induction p₁ using WithBot.recBotCoe <;> induction a₂ using WithBot.recBotCoe <;>
    induction a₃ using WithBot.recBotCoe <;> simp [← WithBot.coe_add, ← WithBot.coe_sup]
  omega

/-- The raising operator of `(b₁ ⊗ b₂) ⊗ b₃` acts on `b₂` exactly when that of
`b₁ ⊗ (b₂ ⊗ b₃)` does. -/
private lemma assoc_mid_iff (p₁ a₂ a₃ : WithBot ℤ) (n : ℤ) :
    (a₃ ≤ max (p₁ + (n : WithBot ℤ)) (a₂ + n) ∧ ¬a₂ ≤ p₁) ↔
      (¬max a₂ (a₃ + ((-n : ℤ) : WithBot ℤ)) ≤ p₁ ∧ a₃ ≤ a₂ + n) := by
  induction p₁ using WithBot.recBotCoe <;> induction a₂ using WithBot.recBotCoe <;>
    induction a₃ using WithBot.recBotCoe <;> simp [← WithBot.coe_add, ← WithBot.coe_sup]
  omega

variable (c₁ : KashiwaraCrystal D B₁) (c₂ : KashiwaraCrystal D B₂) (c₃ : KashiwaraCrystal D B₃)

/-- The raising operators of `(B₁ ⊗ B₂) ⊗ B₃` and `B₁ ⊗ (B₂ ⊗ B₃)` correspond under the
associator of the product types. -/
theorem tensor_tensor_e (i : ι) (x : (B₁ × B₂) × B₃) :
    ((c₁.tensor c₂).tensor c₃).e i x =
      ((c₁.tensor (c₂.tensor c₃)).e i (Equiv.prodAssoc B₁ B₂ B₃ x)).map
        (Equiv.prodAssoc B₁ B₂ B₃).symm := by
  obtain ⟨⟨x₁, x₂⟩, x₃⟩ := x
  have hφ₂ := c₂.φ_eq_ε_add i x₂
  have hL := assoc_left_iff (c₁.φ i x₁) (c₂.ε i x₂) (c₃.ε i x₃) (D.pairing (c₂.wt x₂) (D.coroot i))
  have hM := assoc_mid_iff (c₁.φ i x₁) (c₂.ε i x₂) (c₃.ε i x₃) (D.pairing (c₂.wt x₂) (D.coroot i))
  rw [← hφ₂] at hL hM
  simp only [Equiv.prodAssoc_apply]
  by_cases hR : (c₂.tensor c₃).ε i (x₂, x₃) ≤ c₁.φ i x₁
  · obtain ⟨hO, hI⟩ := hL.2 hR
    rw [tensor_e_of_le (by simpa using hO), tensor_e_of_le hI, tensor_e_of_le hR]
    simp [Option.map_map, Function.comp_def]
  · by_cases hR' : c₃.ε i x₃ ≤ c₂.φ i x₂
    · obtain ⟨hO, hI⟩ := hM.2 ⟨hR, hR'⟩
      rw [tensor_e_of_le (by simpa using hO), tensor_e_of_lt (not_le.1 hI),
        tensor_e_of_lt (not_le.1 hR), tensor_e_of_le hR']
      simp [Option.map_map, Function.comp_def]
    · have hO : ¬c₃.ε i x₃ ≤ (c₁.tensor c₂).φ i (x₁, x₂) := fun hO => by
        by_cases hI : c₂.ε i x₂ ≤ c₁.φ i x₁
        · exact hR (hL.1 ⟨by simpa using hO, hI⟩)
        · exact hR' (hM.1 ⟨by simpa using hO, hI⟩).2
      rw [tensor_e_of_lt (not_le.1 hO), tensor_e_of_lt (not_le.1 hR), tensor_e_of_lt (not_le.1 hR')]
      simp [Option.map_map, Function.comp_def]

/-- **Associativity of the tensor product** (Kashiwara's Lemma 7.1): `(B₁ ⊗ B₂) ⊗ B₃` is the
transport of `B₁ ⊗ (B₂ ⊗ B₃)` along the associator `B₁ × (B₂ × B₃) ≃ (B₁ × B₂) × B₃`. -/
theorem tensor_assoc :
    (c₁.tensor c₂).tensor c₃ =
      (c₁.tensor (c₂.tensor c₃)).transport (Equiv.prodAssoc B₁ B₂ B₃).symm := by
  refine KashiwaraCrystal.ext ?_ ?_ ?_
  · funext x
    simp [add_assoc]
  · funext i x
    rw [tensor_tensor_e, transport_e, Equiv.symm_symm]
  · funext i x
    simp only [tensor_ε, tensor_wt, transport_ε, Equiv.symm_symm, Equiv.prodAssoc_apply, map_add,
      LinearMap.add_apply]
    exact max_max_add_coe _ _ _ _ _

end Assoc

/-! ### Tensoring with `T_λ` -/

section OfWeight

variable (c : KashiwaraCrystal D B) (μ : X) (i : ι) (x : B) (u : Unit)

/-- Tensoring with `T_λ` on the right keeps `εᵢ`. -/
theorem tensor_ofWeight_ε : (c.tensor (ofWeight D μ)).ε i (x, u) = c.ε i x := by
  simp

/-- Tensoring with `T_λ` on the right adds `⟨λ, hᵢ⟩` to `φᵢ`. -/
theorem tensor_ofWeight_φ :
    (c.tensor (ofWeight D μ)).φ i (x, u) = c.φ i x + (D.pairing μ (D.coroot i) : WithBot ℤ) := by
  simp

/-- On `B ⊗ T_λ` the raising operators act on the left factor. -/
theorem tensor_ofWeight_e : (c.tensor (ofWeight D μ)).e i (x, u) = (c.e i x).map (·, u) :=
  tensor_e_of_le (by simp)

/-- On `B ⊗ T_λ` the lowering operators act on the left factor. -/
@[simp]
theorem tensor_ofWeight_f : (c.tensor (ofWeight D μ)).f i (x, u) = (c.f i x).map (·, u) := by
  rcases eq_or_ne (c.φ i x) ⊥ with h | h
  · rw [tensor_f_of_le (by simp [h]), c.f_eq_none_of_φ_eq_bot h]
    simp
  · exact tensor_f_of_lt (by simpa [bot_lt_iff_ne_bot] using h)

end OfWeight

/-- Over a Cartan datum with empty index set, the tensor product is the product of sets with the sum
of the weights. -/
theorem tensor_equivWeight_symm (D : CartanDatum ι X Y) [IsEmpty ι] (w₁ : B₁ → X) (w₂ : B₂ → X) :
    ((equivWeight D B₁).symm w₁).tensor ((equivWeight D B₂).symm w₂) =
      (equivWeight D (B₁ × B₂)).symm fun x => w₁ x.1 + w₂ x.2 :=
  (equivWeight D _).injective (by ext x; simp)

end KashiwaraCrystal

end TauCeti
