/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Hom
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.UpperSeminormal

/-!
# Seminormal Kashiwara crystals

A crystal `B` over a Cartan datum (`TauCeti.KashiwaraCrystal`) is *seminormal* when its string
functions measure the lengths of its strings:

* `εᵢ b = max {n ≥ 0 : eᵢⁿ b ≠ 0}`,
* `φᵢ b = max {n ≥ 0 : fᵢⁿ b ≠ 0}`.

Here this is stated as `eᵢⁿ b ≠ 0 ↔ n ≤ εᵢ b` and `fᵢⁿ b ≠ 0 ↔ n ≤ φᵢ b` for every `n : ℕ`, with
`eᵢⁿ` and `fᵢⁿ` the iterates `Option.iterate`. In particular every string is finite and the string
functions never take the value `−∞`. Equivalently (`TauCeti.KashiwaraCrystal.isSeminormal_iff`),
`εᵢ` and `φᵢ` are nonnegative, `eᵢ b = 0` exactly when `εᵢ b = 0`, and `fᵢ b = 0` exactly when
`φᵢ b = 0`. The crystals `T_λ` and `Bᵢ` are not seminormal.

For seminormal crystals the tensor product rule takes a particularly simple form: `eᵢ` kills
`b₁ ⊗ b₂` exactly when it kills `b₁` and `εᵢ b₂ ≤ φᵢ b₁` (Kashiwara's Lemma 4.1), and the tensor
product of two seminormal crystals is seminormal. A morphism of seminormal crystals that sends no
element to `0` commutes with all root operators, so it is strict; in particular a morphism of
seminormal crystals inducing a bijection `B₁ ⊔ {0} → B₂ ⊔ {0}` is a strict isomorphism, through
`TauCeti.KashiwaraCrystal.StrictIso.ofBijective`.

## Main definitions

* `TauCeti.KashiwaraCrystal.IsSeminormal`: seminormal crystals.
* `TauCeti.KashiwaraCrystal.IsUpperSeminormal.strictIso`: the strict isomorphism of upper seminormal
  crystals given by a bijection that preserves the weights and commutes with the raising operators.

## Main results

* `TauCeti.KashiwaraCrystal.isSeminormal_iff`: the local characterization of seminormality.
* `TauCeti.KashiwaraCrystal.IsSeminormal.trivial`: the trivial crystal is seminormal.
* `TauCeti.KashiwaraCrystal.not_isSeminormal_ofWeight`,
  `TauCeti.KashiwaraCrystal.not_isSeminormal_elementary`: `T_λ` and `Bᵢ` are not seminormal.
* `TauCeti.KashiwaraCrystal.not_isSeminormal_of_f_ne_none`: neither is a nonempty crystal in which
  some lowering operator never vanishes.
* `TauCeti.KashiwaraCrystal.tensor_e_eq_none_iff`, `TauCeti.KashiwaraCrystal.tensor_f_eq_none_iff`:
  the vanishing of the root operators on a tensor product of seminormal crystals.
* `TauCeti.KashiwaraCrystal.IsSeminormal.tensor`: the tensor product of seminormal crystals is
  seminormal.
* `TauCeti.KashiwaraCrystal.IsSeminormal.transport`: the transport of a seminormal crystal along a
  bijection is seminormal.
* `TauCeti.KashiwaraCrystal.Hom.isStrict_of_isSeminormal`: a morphism of seminormal crystals
  sending no element to `0` is strict.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.2 and Lemma 4.1.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B₁ B₂ : Type*}

/-- A crystal is **seminormal** if its string functions are the lengths of its strings:
`eᵢⁿ b ≠ 0 ↔ n ≤ εᵢ b` and `fᵢⁿ b ≠ 0 ↔ n ≤ φᵢ b` for all `n : ℕ`, that is,
`εᵢ b = max {n : eᵢⁿ b ≠ 0}` and `φᵢ b = max {n : fᵢⁿ b ≠ 0}`. -/
structure IsSeminormal (c : KashiwaraCrystal D B) : Prop where
  /-- `eᵢⁿ b ≠ 0` exactly when `n ≤ εᵢ b`. -/
  isSome_iterate_e_iff (i : ι) (n : ℕ) (x : B) :
    (Option.iterate (c.e i) n x).isSome ↔ (n : WithBot ℤ) ≤ c.ε i x
  /-- `fᵢⁿ b ≠ 0` exactly when `n ≤ φᵢ b`. -/
  isSome_iterate_f_iff (i : ι) (n : ℕ) (x : B) :
    (Option.iterate (c.f i) n x).isSome ↔ (n : WithBot ℤ) ≤ c.φ i x

/-- **Local characterization of seminormality**: a crystal is seminormal exactly when its string
functions are nonnegative, `eᵢ b = 0 ↔ εᵢ b = 0` and `fᵢ b = 0 ↔ φᵢ b = 0`. -/
theorem isSeminormal_iff {c : KashiwaraCrystal D B} :
    c.IsSeminormal ↔ ∀ i x, 0 ≤ c.ε i x ∧ (c.e i x = none ↔ c.ε i x = 0) ∧ 0 ≤ c.φ i x ∧
      (c.f i x = none ↔ c.φ i x = 0) := by
  have he (i : ι) := Option.isSome_iterate_iff_forall (g := c.e i) (s := c.ε i) c.ε_of_e_eq_some
  have hf (i : ι) :=
    Option.isSome_iterate_iff_forall (g := c.f i) (s := c.φ i) fun h => c.φ_of_f_eq_some h
  refine ⟨fun h i x => ?_, fun h => ⟨fun i => (he i).2 fun x => ?_, fun i => (hf i).2 fun x => ?_⟩⟩
  · obtain ⟨he₁, he₂⟩ := (he i).1 (h.isSome_iterate_e_iff i) x
    obtain ⟨hf₁, hf₂⟩ := (hf i).1 (h.isSome_iterate_f_iff i) x
    exact ⟨he₁, he₂, hf₁, hf₂⟩
  · exact ⟨(h i x).1, (h i x).2.1⟩
  · exact ⟨(h i x).2.2.1, (h i x).2.2.2⟩

/-- The transport of an upper seminormal crystal along a bijection is upper seminormal. -/
theorem IsUpperSeminormal.transport {B' : Type*} {c : KashiwaraCrystal D B}
    (hc : c.IsUpperSeminormal) (σ : B ≃ B') : (c.transport σ).IsUpperSeminormal :=
  isUpperSeminormal_iff.2 fun i x => by simpa using isUpperSeminormal_iff.1 hc i (σ.symm x)

/-- A bijection between upper seminormal crystals that preserves the weights and commutes with the
raising operators is a **strict isomorphism**. -/
def IsUpperSeminormal.strictIso {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂}
    (hc₁ : c₁.IsUpperSeminormal) (hc₂ : c₂.IsUpperSeminormal) (σ : B₁ ≃ B₂)
    (hwt : ∀ x, c₂.wt (σ x) = c₁.wt x) (he : ∀ i x, c₂.e i (σ x) = (c₁.e i x).map σ) :
    StrictIso c₁ c₂ where
  toEquiv := σ
  wt_toFun := hwt
  ε_toFun i x := by
    have h : c₁.transport σ = c₂ := (hc₁.transport σ).ext hc₂
      (funext fun y => by rw [transport_wt, ← hwt, Equiv.apply_symm_apply])
      (funext₂ fun i y => by rw [transport_e, ← he, Equiv.apply_symm_apply])
    simp [← h]
  e_toFun := he

@[simp]
theorem IsUpperSeminormal.strictIso_apply {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂}
    (hc₁ : c₁.IsUpperSeminormal) (hc₂ : c₂.IsUpperSeminormal) (σ : B₁ ≃ B₂)
    (hwt : ∀ x, c₂.wt (σ x) = c₁.wt x) (he : ∀ i x, c₂.e i (σ x) = (c₁.e i x).map σ) (x : B₁) :
    hc₁.strictIso hc₂ σ hwt he x = σ x := (rfl)

namespace IsSeminormal

variable {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) (i : ι) (x : B)
include hc

/-- Seminormal crystals are upper seminormal. -/
theorem isUpperSeminormal : c.IsUpperSeminormal := ⟨hc.isSome_iterate_e_iff⟩

theorem zero_le_ε : 0 ≤ c.ε i x := hc.isUpperSeminormal.zero_le_ε i x

theorem zero_le_φ : 0 ≤ c.φ i x := (isSeminormal_iff.1 hc i x).2.2.1

/-- In a seminormal crystal `eᵢ b = 0` exactly when `εᵢ b = 0`. -/
theorem e_eq_none_iff : c.e i x = none ↔ c.ε i x = 0 :=
  hc.isUpperSeminormal.e_eq_none_iff i x

/-- In a seminormal crystal `fᵢ b = 0` exactly when `φᵢ b = 0`. -/
theorem f_eq_none_iff : c.f i x = none ↔ c.φ i x = 0 := (isSeminormal_iff.1 hc i x).2.2.2

/-- In a seminormal crystal every `fᵢ`-string stops. -/
theorem exists_iterate_f_eq_none : ∃ n, Option.iterate (c.f i) n x = none :=
  Option.exists_iterate_eq_none_of_isSome_imp_le fun n => (hc.isSome_iterate_f_iff i n x).1

end IsSeminormal

/-- The transport of a seminormal crystal along a bijection is seminormal. -/
theorem IsSeminormal.transport {B' : Type*} {c : KashiwaraCrystal D B} (hc : c.IsSeminormal)
    (σ : B ≃ B') : (c.transport σ).IsSeminormal :=
  isSeminormal_iff.2 fun i x => by simpa using isSeminormal_iff.1 hc i (σ.symm x)

/-- The trivial crystal is seminormal. -/
theorem IsSeminormal.trivial : (trivial D).IsSeminormal :=
  isSeminormal_iff.2 (by simp)

/-- The crystal `T_λ` is not seminormal (over a nonempty index set): its string functions are
`−∞`. -/
theorem not_isSeminormal_ofWeight [Nonempty ι] (μ : X) : ¬(ofWeight D μ).IsSeminormal := by
  intro h
  simpa using h.zero_le_ε (Classical.arbitrary ι) ()

/-- The crystal `Bᵢ` is not seminormal: `εᵢ bᵢ(1) = −1`. -/
theorem not_isSeminormal_elementary [DecidableEq ι] (i : ι) : ¬(elementary D i).IsSeminormal := by
  intro h
  have := h.zero_le_ε i 1
  rw [elementary_ε_self] at this
  exact absurd (WithBot.coe_le_coe.1 this) (by norm_num)

/-- A nonempty crystal in which some lowering operator never vanishes is not seminormal. -/
theorem not_isSeminormal_of_f_ne_none [Nonempty B] {c : KashiwaraCrystal D B} {i : ι}
    (hf : ∀ x, c.f i x ≠ none) : ¬c.IsSeminormal := by
  intro hc
  obtain ⟨n, hn⟩ := hc.exists_iterate_f_eq_none i (Classical.arbitrary B)
  exact Option.isSome_iff_ne_none.1
    (Option.isSome_iterate (fun x => Option.isSome_iff_ne_none.2 (hf x)) n _) hn

/-! ### Tensor products -/

section Tensor

variable {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂} {i : ι} {x₁ : B₁} {x₂ : B₂}

/-- **Kashiwara's Lemma 4.1**: for seminormal crystals, `eᵢ (b₁ ⊗ b₂) = 0` exactly when
`eᵢ b₁ = 0` and `εᵢ b₂ ≤ φᵢ b₁`. -/
theorem tensor_e_eq_none_iff (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (c.tensor d).e i (x₁, x₂) = none ↔ c.e i x₁ = none ∧ d.ε i x₂ ≤ c.φ i x₁ := by
  by_cases h : d.ε i x₂ ≤ c.φ i x₁
  · simp [tensor_e_of_le h, h]
  · rw [tensor_e_of_lt (not_le.1 h), Option.map_eq_none_iff, hd.e_eq_none_iff]
    have : 0 < d.ε i x₂ := (hc.zero_le_φ i x₁).trans_lt (not_le.1 h)
    simp [h, this.ne']

/-- For seminormal crystals, `fᵢ (b₁ ⊗ b₂) = 0` exactly when `fᵢ b₂ = 0` and `φᵢ b₁ ≤ εᵢ b₂`. -/
theorem tensor_f_eq_none_iff (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (c.tensor d).f i (x₁, x₂) = none ↔ d.f i x₂ = none ∧ c.φ i x₁ ≤ d.ε i x₂ := by
  by_cases h : c.φ i x₁ ≤ d.ε i x₂
  · simp [tensor_f_of_le h, h]
  · rw [tensor_f_of_lt (not_le.1 h), Option.map_eq_none_iff, hc.f_eq_none_iff]
    have : 0 < c.φ i x₁ := (hd.zero_le_ε i x₂).trans_lt (not_le.1 h)
    simp [h, this.ne']

/-- The arithmetic behind `εᵢ (b₁ ⊗ b₂) = 0`; here `a = εᵢ b₁`, `b = εᵢ b₂` and
`m = ⟨wt b₁, hᵢ⟩`. -/
private lemma max_add_neg_eq_zero_iff {a b : WithBot ℤ} (m : ℤ) (ha : 0 ≤ a) :
    max a (b + ((-m : ℤ) : WithBot ℤ)) = 0 ↔ a = 0 ∧ b ≤ a + m := by
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_zero]
  omega

/-- The arithmetic behind `φᵢ (b₁ ⊗ b₂) = 0`; here `p = φᵢ b₁`, `b = εᵢ b₂`,
`n = ⟨wt b₂, hᵢ⟩` and `b + n = φᵢ b₂`. -/
private lemma max_add_eq_zero_iff {p b : WithBot ℤ} (n : ℤ) (hp : 0 ≤ p) (hb : 0 ≤ b + n) :
    max (p + (n : WithBot ℤ)) (b + n) = 0 ↔ b + n = 0 ∧ p ≤ b := by
  induction p using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe <;>
    simp_all [← WithBot.coe_add, ← WithBot.coe_sup, ← WithBot.coe_zero]
  omega

/-- **The tensor product of seminormal crystals is seminormal.** -/
theorem IsSeminormal.tensor (hc : c.IsSeminormal) (hd : d.IsSeminormal) :
    (c.tensor d).IsSeminormal := by
  refine isSeminormal_iff.2 fun i x => ?_
  obtain ⟨x₁, x₂⟩ := x
  refine ⟨by rw [tensor_ε]; exact le_max_of_le_left (hc.zero_le_ε i x₁), ?_,
    by rw [tensor_φ]; exact le_max_of_le_right (hd.zero_le_φ i x₂), ?_⟩
  · rw [tensor_e_eq_none_iff hc hd, hc.e_eq_none_iff, tensor_ε,
      max_add_neg_eq_zero_iff _ (hc.zero_le_ε i x₁), c.φ_eq_ε_add]
  · rw [tensor_f_eq_none_iff hc hd, hd.f_eq_none_iff, tensor_φ, d.φ_eq_ε_add,
      max_add_eq_zero_iff _ (hc.zero_le_φ i x₁) (d.φ_eq_ε_add i x₂ ▸ hd.zero_le_φ i x₂)]

end Tensor

/-! ### Morphisms of seminormal crystals -/

/-- **A morphism of seminormal crystals that sends no element to `0` is strict**: it commutes with
every `eᵢ` and `fᵢ`, since in a seminormal crystal `eᵢ b = 0` and `fᵢ b = 0` are detected by the
string functions, which a morphism preserves. -/
theorem Hom.isStrict_of_isSeminormal {c₁ : KashiwaraCrystal D B₁} {c₂ : KashiwaraCrystal D B₂}
    (hc₁ : c₁.IsSeminormal) (hc₂ : c₂.IsSeminormal) (ψ : Hom c₁ c₂) (hψ : ∀ x, ψ x ≠ none) :
    ψ.IsStrict where
  map_e i x := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hψ x)
    rw [hy, Option.bind_some]
    cases he : c₁.e i x with
    | none =>
      rw [Option.bind_none, eq_comm, hc₂.e_eq_none_iff, ψ.ε_of_apply_eq_some hy,
        ← hc₁.e_eq_none_iff, he]
    | some x' =>
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (hψ x')
      rw [Option.bind_some, hy', ψ.e_of_apply_eq_some he hy hy']
  map_f i x := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hψ x)
    rw [hy, Option.bind_some]
    cases hf : c₁.f i x with
    | none =>
      rw [Option.bind_none, eq_comm, hc₂.f_eq_none_iff, ψ.φ_of_apply_eq_some hy,
        ← hc₁.f_eq_none_iff, hf]
    | some x' =>
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (hψ x')
      rw [Option.bind_some, hy', ψ.f_of_apply_eq_some hf hy hy']

end KashiwaraCrystal

end TauCeti
