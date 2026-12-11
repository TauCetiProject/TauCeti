/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Hom
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.Order.SuccPred.WithBot
import TauCeti.Algebra.Order.WithBot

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
* `TauCeti.KashiwaraCrystal.dualTensor`: the reversal isomorphism
  `(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨`.
* `TauCeti.KashiwaraCrystal.Hom.tensor`, `TauCeti.KashiwaraCrystal.Iso.tensor`: functoriality of
  the tensor product on morphisms and isomorphisms.
* `TauCeti.KashiwaraCrystal.tensorAssoc`: the associator `(B₁ ⊗ B₂) ⊗ B₃ ≅ B₁ ⊗ (B₂ ⊗ B₃)`.
* `TauCeti.KashiwaraCrystal.ofWeightTensor`, `TauCeti.KashiwaraCrystal.tensorOfWeightZero`,
  `TauCeti.KashiwaraCrystal.ofWeightZeroTensor`: `T_λ ⊗ T_μ ≅ T_(λ+μ)` and `T₀` neutrality.

## Main results

* `TauCeti.KashiwaraCrystal.tensor_e_of_le`, `TauCeti.KashiwaraCrystal.tensor_e_of_lt`,
  `TauCeti.KashiwaraCrystal.tensor_f_of_lt`, `TauCeti.KashiwaraCrystal.tensor_f_of_le`: the
  tensor product rule on each side of the tie.
* `TauCeti.KashiwaraCrystal.IsSeminormal.tensor`: preservation of seminormality.
* `TauCeti.KashiwaraCrystal.IsSeminormal.tensor_e_eq_none_iff`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.tensor_f_eq_none_iff`: Banff Lemma 4.1.
* `TauCeti.KashiwaraCrystal.Hom.IsStrict.tensor`,
  `TauCeti.KashiwaraCrystal.Hom.IsEmbedding.tensor`: preservation of strictness and embeddings.
* `TauCeti.KashiwaraCrystal.tensor_assoc`: associativity of the tensor product.
* `TauCeti.KashiwaraCrystal.tensor_ofWeight_ε`, `TauCeti.KashiwaraCrystal.tensor_ofWeight_φ`,
  `TauCeti.KashiwaraCrystal.tensor_ofWeight_e`, `TauCeti.KashiwaraCrystal.tensor_ofWeight_f`:
  the crystal `B ⊗ T_λ`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §4.3, §7.3–7.4, and Lemma 7.1.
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

/-! ### Reversal of the tensor product -/

section DualTensor

variable (c : KashiwaraCrystal D B₁) (d : KashiwaraCrystal D B₂)

/-- The **reversal isomorphism** `(B₁ ⊗ B₂)^∨ ≅ B₂^∨ ⊗ B₁^∨` (Banff §7.4). -/
def dualTensor : Iso (c.tensor d).dual (d.dual.tensor c.dual) where
  toEquiv := Equiv.prodComm B₁ B₂
  wt_toFun x := by simp [add_comm]
  ε_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.prodComm_apply, Prod.swap_prod_mk, dual_ε, tensor_φ,
      tensor_ε, dual_wt, map_neg, LinearMap.neg_apply, neg_neg, max_comm]
  e_toFun i x := by
    obtain ⟨x₁, x₂⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.prodComm_apply, Prod.swap_prod_mk, dual_e]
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

/-! ### Seminormality of tensor products and Banff Lemma 4.1 -/

section Seminormal

private theorem IsSeminormal.tensor_ε_eq_zero_iff {c : KashiwaraCrystal D B₁}
    {d : KashiwaraCrystal D B₂} (hc : c.IsSeminormal) (hd : d.IsSeminormal)
    (i : ι) (x : B₁ × B₂) :
    (c.tensor d).ε i x = 0 ↔ (c.tensor d).e i x = none := by
  obtain ⟨x₁, x₂⟩ := x
  have hε1 := hc.ε_nonneg i x₁
  have hφ1 := hc.φ_nonneg i x₁
  simp only [tensor_ε, tensor_e]
  split_ifs with hle
  · have hsub : d.ε i x₂ + ((-D.pairing (c.wt x₁) (D.coroot i) : ℤ) : WithBot ℤ) ≤ c.ε i x₁ :=
      WithBot.add_neg_le_iff_le_add.mpr (c.φ_eq_ε_add i x₁ ▸ hle)
    rw [max_eq_left hsub, Option.map_eq_none_iff, ← hc.ε_eq_zero_iff]
  · have hlt := not_le.mp hle
    constructor
    · intro hmax
      have hlt0 : (0 : WithBot ℤ) <
          max (c.ε i x₁) (d.ε i x₂ + ((-D.pairing (c.wt x₁) (D.coroot i) : ℤ) : WithBot ℤ)) :=
        lt_max_of_lt_right
          (lt_of_le_of_lt hε1 (WithBot.lt_add_neg_iff_add_lt.mpr (c.φ_eq_ε_add i x₁ ▸ hlt)))
      exact absurd hmax hlt0.ne'
    · intro hnone
      rw [Option.map_eq_none_iff, ← hd.ε_eq_zero_iff] at hnone
      rw [hnone] at hlt
      exact absurd hlt hφ1.not_gt

/-- The tensor product of two seminormal crystals is seminormal. -/
theorem IsSeminormal.tensor {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂}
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
theorem IsSeminormal.tensor_e_eq_none_iff {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂}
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
theorem IsSeminormal.tensor_f_eq_none_iff {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂}
    (hc : c.IsSeminormal) (hd : d.IsSeminormal) (i : ι) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).f i (x₁, x₂) = none ↔ d.f i x₂ = none ∧ c.φ i x₁ ≤ d.ε i x₂ := by
  rw [← Option.map_eq_none_iff (f := c.dualTensor d), ← dual_e, ← (c.dualTensor d).e_apply]
  simpa [dualTensor_apply] using hd.dual.tensor_e_eq_none_iff hc.dual i x₂ x₁

end Seminormal

/-! ### Functoriality of the tensor product -/

section Functoriality

variable {B₄ B₅ B₆ : Type*}
  {c : KashiwaraCrystal D B₁} {c' : KashiwaraCrystal D B₂} {c'' : KashiwaraCrystal D B₃}
  {d : KashiwaraCrystal D B₄} {d' : KashiwaraCrystal D B₅} {d'' : KashiwaraCrystal D B₆}

private theorem option_prod_eq_some_iff {α β : Type*} (o₁ : Option α) (o₂ : Option β)
    (y : α × β) :
    (o₁.bind fun y₁ => o₂.map (y₁, ·)) = some y ↔ o₁ = some y.1 ∧ o₂ = some y.2 := by
  cases o₁ <;> cases o₂ <;> simp [Prod.ext_iff]

/-- The tensor product `ψ ⊗ χ` of two crystal morphisms, acting factorwise and returning `none`
whenever either factor does. -/
def Hom.tensor (ψ : Hom c c') (χ : Hom d d') : Hom (c.tensor d) (c'.tensor d') where
  toFun x := (ψ x.1).bind fun y₁ => (χ x.2).map (y₁, ·)
  wt_of_eq_some := fun hxy => by
    obtain ⟨hy₁, hy₂⟩ := (option_prod_eq_some_iff ..).mp hxy
    simp [ψ.wt_of_eq_some hy₁, χ.wt_of_eq_some hy₂]
  ε_of_eq_some i := fun hxy => by
    obtain ⟨hy₁, hy₂⟩ := (option_prod_eq_some_iff ..).mp hxy
    simp [ψ.ε_of_eq_some i hy₁, χ.ε_of_eq_some i hy₂, ψ.wt_of_eq_some hy₁]
  e_of_eq_some i := fun {x x' y y'} hxy he hxy' => by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨x₁', x₂'⟩ := x'
    obtain ⟨y₁, y₂⟩ := y
    obtain ⟨y₁', y₂'⟩ := y'
    obtain ⟨hy₁, hy₂⟩ := (option_prod_eq_some_iff ..).mp hxy
    obtain ⟨hy₁', hy₂'⟩ := (option_prod_eq_some_iff ..).mp hxy'
    rw [tensor_e] at he
    simp only [tensor_e, χ.ε_of_eq_some i hy₂, ψ.φ_of_eq_some i hy₁]
    split_ifs at he with hle
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      obtain rfl : y₂' = y₂ := Option.some.inj (hy₂'.symm.trans hy₂)
      rw [ite_eq_left hle, ψ.e_of_eq_some i hy₁ hz hy₁', Option.map_some]
    · obtain ⟨z, hz, hzx⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzx
      obtain rfl : y₁' = y₁ := Option.some.inj (hy₁'.symm.trans hy₁)
      rw [ite_eq_right hle, χ.e_of_eq_some i hy₂ hz hy₂', Option.map_some]

@[simp]
theorem Hom.tensor_apply (ψ : Hom c c') (χ : Hom d d') (x : B₁ × B₄) :
    ψ.tensor χ x = (ψ x.1).bind fun y₁ => (χ x.2).map (y₁, ·) := (rfl)

/-- `ψ.tensor χ` sends `x` to `some y` iff `ψ` sends `x.1` to `some y.1` and `χ` sends `x.2` to
`some y.2`. -/
theorem Hom.tensor_eq_some_iff (ψ : Hom c c') (χ : Hom d d') (x : B₁ × B₄) (y : B₂ × B₅) :
    ψ.tensor χ x = some y ↔ ψ x.1 = some y.1 ∧ χ x.2 = some y.2 :=
  option_prod_eq_some_iff (ψ x.1) (χ x.2) y

/-- `ψ.tensor χ` sends `x` to `none` iff either `ψ x.1 = none` or `χ x.2 = none`. -/
theorem Hom.tensor_eq_none_iff (ψ : Hom c c') (χ : Hom d d') (x : B₁ × B₄) :
    ψ.tensor χ x = none ↔ ψ x.1 = none ∨ χ x.2 = none := by
  cases h1 : ψ x.1 <;> cases h2 : χ x.2 <;> simp [Hom.tensor_apply, h1, h2]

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
  by_cases hle : d.ε i x₂ ≤ c.φ i x₁
  · rw [tensor_e_of_le hle, Option.bind_map]
    cases h2 : χ x₂ with
    | none =>
      have hx : ψ.tensor χ (x₁, x₂) = none := (Hom.tensor_eq_none_iff ..).mpr (Or.inr h2)
      simp [hx, h2]
    | some y₂ =>
      rw [show (ψ.tensor χ ∘ (·, x₂)) = Option.map (·, y₂) ∘ ψ from
        funext fun z => by simp [Hom.tensor_apply, h2, Option.map_eq_bind]]
      rw [← Option.map_bind, ← hψ.e_bind i x₁]
      cases h1 : ψ x₁ with
      | none => simp [h1]
      | some y₁ =>
        have hxy : ψ.tensor χ (x₁, x₂) = some (y₁, y₂) := (Hom.tensor_eq_some_iff ..).mpr ⟨h1, h2⟩
        have hle' : d'.ε i y₂ ≤ c'.φ i y₁ := by
          simpa [ψ.φ_of_eq_some i h1, χ.ε_of_eq_some i h2] using hle
        rw [hxy, Option.bind_some, tensor_e_of_le hle', Option.bind_some]
  · have hlt : c.φ i x₁ < d.ε i x₂ := not_le.mp hle
    rw [tensor_e_of_lt hlt, Option.bind_map]
    cases h1 : ψ x₁ with
    | none =>
      have hx : ψ.tensor χ (x₁, x₂) = none := (Hom.tensor_eq_none_iff ..).mpr (Or.inl h1)
      simp [hx, h1]
    | some y₁ =>
      rw [show (ψ.tensor χ ∘ (x₁, ·)) = Option.map (y₁, ·) ∘ χ from
        funext fun z => by simp [Hom.tensor_apply, h1]]
      rw [← Option.map_bind, ← hχ.e_bind i x₂]
      cases h2 : χ x₂ with
      | none => simp [h2]
      | some y₂ =>
        have hxy : ψ.tensor χ (x₁, x₂) = some (y₁, y₂) := (Hom.tensor_eq_some_iff ..).mpr ⟨h1, h2⟩
        have hlt' : c'.φ i y₁ < d'.ε i y₂ := by
          simpa [ψ.φ_of_eq_some i h1, χ.ε_of_eq_some i h2] using hlt
        rw [hxy, Option.bind_some, tensor_e_of_lt hlt', Option.bind_some]

private theorem Hom.tensor_map_swap (ψ : Hom c c') (χ : Hom d d') (x : B₁ × B₄) :
    (ψ.tensor χ x).map Prod.swap = (χ.dual.tensor ψ.dual) x.swap :=
  Option.ext fun _ => by
    simp only [Option.map_eq_some_iff, Hom.tensor_eq_some_iff, Hom.dual_apply,
      Prod.fst_swap, Prod.snd_swap, Prod.swap_eq_iff_eq_swap, exists_eq_left, and_comm]

private theorem tensor_f_map_swap (c : KashiwaraCrystal D B₁) (d : KashiwaraCrystal D B₂)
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
  have hne : ∀ x : B₁ × B₄, ψ.tensor χ x ≠ none := fun x => by
    rw [ne_eq, Hom.tensor_eq_none_iff]
    exact not_or.mpr ⟨hψ.1 x.1, hχ.1 x.2⟩
  refine ⟨hne, fun x y heq => ?_⟩
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp (hne x)
  obtain ⟨hx₁, hx₂⟩ := (Hom.tensor_eq_some_iff ..).mp hz
  obtain ⟨hy₁, hy₂⟩ := (Hom.tensor_eq_some_iff ..).mp (heq.symm.trans hz)
  exact Prod.ext (hψ.2 (hx₁.trans hy₁.symm)) (hχ.2 (hx₂.trans hy₂.symm))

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

@[simp]
theorem Iso.tensor_toHom (ψ : Iso c c') (χ : Iso d d') :
    (ψ.tensor χ).toHom = ψ.toHom.tensor χ.toHom :=
  Hom.ext fun _ => by simp

end Functoriality

/-! ### Associativity isomorphism -/

section AssocIso

variable (c₁ : KashiwaraCrystal D B₁) (c₂ : KashiwaraCrystal D B₂) (c₃ : KashiwaraCrystal D B₃)

/-- The **associator** `(B₁ ⊗ B₂) ⊗ B₃ ≅ B₁ ⊗ (B₂ ⊗ B₃)` of crystals (Banff Lemma 7.1). -/
def tensorAssoc : Iso ((c₁.tensor c₂).tensor c₃) (c₁.tensor (c₂.tensor c₃)) where
  toEquiv := Equiv.prodAssoc B₁ B₂ B₃
  wt_toFun x := by simp [add_assoc]
  ε_toFun i x := by
    have h := congrArg (fun c => c.ε i x) (tensor_assoc c₁ c₂ c₃)
    simpa [transport_ε] using h.symm
  e_toFun i x := by
    have h := congrArg (Option.map (Equiv.prodAssoc B₁ B₂ B₃)) (c₁.tensor_tensor_e c₂ c₃ i x)
    simpa [Option.map_map, Function.comp_def] using h.symm

@[simp]
theorem tensorAssoc_apply (x : (B₁ × B₂) × B₃) :
    c₁.tensorAssoc c₂ c₃ x = (x.1.1, x.1.2, x.2) := (rfl)

@[simp]
theorem tensorAssoc_symm_apply (x : B₁ × B₂ × B₃) :
    (c₁.tensorAssoc c₂ c₃).symm x = ((x.1, x.2.1), x.2.2) := by
  simp [Iso.symm_apply, tensorAssoc, Equiv.prodAssoc_symm_apply]

end AssocIso

/-! ### Tensor product isomorphisms with `T_λ` -/

section OfWeightIso

/-- Tensoring `T_λ` with `T_μ` is isomorphic to `T_(λ+μ)`. -/
def ofWeightTensor (D : CartanDatum ι X Y) (lam mu : X) :
    Iso ((ofWeight D lam).tensor (ofWeight D mu)) (ofWeight D (lam + mu)) where
  toEquiv := Equiv.prodPUnit Unit
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun _ _ := by rw [tensor_e]; simp

@[simp]
theorem ofWeightTensor_apply (D : CartanDatum ι X Y) (lam mu : X) (x : Unit × Unit) :
    ofWeightTensor D lam mu x = () := (rfl)

@[simp]
theorem ofWeightTensor_symm_apply (D : CartanDatum ι X Y) (lam mu : X) (u : Unit) :
    (ofWeightTensor D lam mu).symm u = ((), ()) := (rfl)

/-- `T₀` is a right unit for the tensor product. -/
def tensorOfWeightZero (c : KashiwaraCrystal D B₁) : Iso (c.tensor (ofWeight D 0)) c where
  toEquiv := Equiv.prodPUnit B₁
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun _ _ := by rw [tensor_e]; simp [Option.map_map, Function.comp_def]

@[simp]
theorem tensorOfWeightZero_apply (c : KashiwaraCrystal D B₁) (x : B₁ × Unit) :
    c.tensorOfWeightZero x = x.1 := (rfl)

@[simp]
theorem tensorOfWeightZero_symm_apply (c : KashiwaraCrystal D B₁) (x : B₁) :
    c.tensorOfWeightZero.symm x = (x, ()) := by
  simp [Iso.symm_apply, tensorOfWeightZero]

/-- `T₀` is a left unit for the tensor product. -/
def ofWeightZeroTensor (c : KashiwaraCrystal D B₁) : Iso ((ofWeight D 0).tensor c) c where
  toEquiv := Equiv.punitProd B₁
  wt_toFun _ := by simp
  ε_toFun _ _ := by simp
  e_toFun i x := by
    obtain ⟨u, x₁⟩ := x
    simp only [Equiv.toFun_as_coe, Equiv.punitProd_apply]
    rw [tensor_e]
    simp only [ofWeight_φ]
    split_ifs with hbot
    · simp [c.e_eq_none_of_ε_eq_bot (le_bot_iff.mp hbot)]
    · simp [Option.map_map, Function.comp_def]

@[simp]
theorem ofWeightZeroTensor_apply (c : KashiwaraCrystal D B₁) (x : Unit × B₁) :
    c.ofWeightZeroTensor x = x.2 := (rfl)

@[simp]
theorem ofWeightZeroTensor_symm_apply (c : KashiwaraCrystal D B₁) (x : B₁) :
    c.ofWeightZeroTensor.symm x = ((), x) := by
  simp [Iso.symm_apply, ofWeightZeroTensor]

-- Explicit verification of Kashiwara's tie convention on `B(1) ⊗ B(1)`:
-- `f default (0, 0) = (1, 0)`, `f default (1, 0) = (1, 1)` (the tie `φ default 1 = 0 = ε default 0`
-- lowers on the right), and `e default (0, 1) = 0` (the tie `φ default 0 = 1 = ε default 1` raises
-- on the left).
example [Unique ι] (D : CartanDatum ι X Y) (lam : X)
    (hlam : D.pairing lam (D.coroot default) = 1) :
    ((rankOneString D 1 lam hlam).tensor (rankOneString D 1 lam hlam)).f default (0, 0) =
        some (1, 0) ∧
      ((rankOneString D 1 lam hlam).tensor (rankOneString D 1 lam hlam)).f default (1, 0) =
        some (1, 1) ∧
      ((rankOneString D 1 lam hlam).tensor (rankOneString D 1 lam hlam)).e default (0, 1) =
        none := by
  refine ⟨?_, ?_, ?_⟩
  · have hlt : (rankOneString D 1 lam hlam).ε default 0 <
        (rankOneString D 1 lam hlam).φ default 0 := by
      simp
    simp [tensor_f_of_lt hlt]
  · have hle : (rankOneString D 1 lam hlam).φ default 1 ≤
        (rankOneString D 1 lam hlam).ε default 0 := by
      simp
    simp [tensor_f_of_le hle]
  · have hle : (rankOneString D 1 lam hlam).ε default 1 ≤
        (rankOneString D 1 lam hlam).φ default 0 := by
      simp
    simp [tensor_e_of_le hle]

end OfWeightIso

end KashiwaraCrystal

end TauCeti
