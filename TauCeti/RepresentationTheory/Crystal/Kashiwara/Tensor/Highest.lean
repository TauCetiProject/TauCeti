/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Dual

/-!
# Highest elements of a tensor product of Kashiwara crystals

An element of a crystal is *highest* if every raising operator sends it to `0`, and *lowest* if
every lowering operator does. For seminormal crystals, `b₁ ⊗ b₂` is highest if and only if `b₁` is
highest and `εᵢ b₂ ≤ ⟨wt b₁, hᵢ⟩` for every `i`. For this the second crystal need only be upper
seminormal. If `u` is the only highest element of the first crystal and has weight `λ`, the highest
elements of the tensor product are therefore the `u ⊗ b` with `εᵢ b ≤ ⟨λ, hᵢ⟩` for every `i`, and
`u ⊗ b` has weight `λ + wt b`. This is the index set in the decomposition of `V(λ) ⊗ V(μ)` into
irreducible modules, with `b` in the crystal of `V(μ)`.

## Main results

* `TauCeti.KashiwaraCrystal.forall_tensor_e_eq_none_iff`: the highest elements of a tensor product.
* `TauCeti.KashiwaraCrystal.forall_tensor_f_eq_none_iff`: the lowest elements.
* `TauCeti.KashiwaraCrystal.tensorHighestEquiv`: the case of one highest element in the first
  crystal.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), Lemma 4.1 and Proposition 4.2.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B₁ B₂ : Type*} {c : KashiwaraCrystal D B₁} {d : KashiwaraCrystal D B₂}

/-- If the first crystal is seminormal and the second one is upper seminormal, then
`eᵢ (b₁ ⊗ b₂) = 0` exactly when `eᵢ b₁ = 0` and `εᵢ b₂ ≤ ⟨wt b₁, hᵢ⟩`. -/
theorem tensor_e_eq_none_iff_e_eq_none_and_ε_le_pairing (hc : c.IsSeminormal)
    (hd : d.IsUpperSeminormal) {i : ι} {x : B₁ × B₂} : (c.tensor d).e i x = none ↔
      c.e i x.1 = none ∧ d.ε i x.2 ≤ (D.pairing (c.wt x.1) (D.coroot i) : WithBot ℤ) := by
  rw [← Prod.mk.eta (p := x), tensor_e_eq_none_iff (hc.zero_le_φ i x.1)
    (hd.e_eq_none_iff i x.2).1]
  refine and_congr_right fun h => ?_
  rw [c.φ_eq_ε_add, (hc.e_eq_none_iff i _).1 h, zero_add]

/-- If the second crystal is seminormal and the dual of the first one is upper seminormal, then
`fᵢ (b₁ ⊗ b₂) = 0` exactly when `fᵢ b₂ = 0` and `φᵢ b₁ ≤ -⟨wt b₂, hᵢ⟩`. For a seminormal first
crystal the condition on its dual holds by `IsSeminormal.dual`. -/
theorem tensor_f_eq_none_iff_f_eq_none_and_φ_le_neg_pairing (hc : c.dual.IsUpperSeminormal)
    (hd : d.IsSeminormal) {i : ι} {x : B₁ × B₂} : (c.tensor d).f i x = none ↔
      d.f i x.2 = none ∧ c.φ i x.1 ≤ ((-D.pairing (d.wt x.2) (D.coroot i) : ℤ) : WithBot ℤ) := by
  have h := tensor_e_eq_none_iff_e_eq_none_and_ε_le_pairing hd.dual hc (i := i) (x := x.swap)
  have h1 := (StrictIso.dualTensor c d).e_apply (i := i) (x := x)
  rw [StrictIso.dualTensor_apply, dual_e] at h1
  rw [h1, Option.map_eq_none_iff] at h
  simpa using h

/-- **The highest elements of a tensor product of crystals**: if the first crystal is seminormal and
the second one is upper seminormal, then `b₁ ⊗ b₂` is highest if and only if `b₁` is highest and
`εᵢ b₂ ≤ ⟨wt b₁, hᵢ⟩` for every `i`. -/
theorem forall_tensor_e_eq_none_iff (hc : c.IsSeminormal) (hd : d.IsUpperSeminormal)
    {x : B₁ × B₂} : (∀ i, (c.tensor d).e i x = none) ↔ (∀ i, c.e i x.1 = none) ∧
      ∀ i, d.ε i x.2 ≤ (D.pairing (c.wt x.1) (D.coroot i) : WithBot ℤ) := by
  simp only [tensor_e_eq_none_iff_e_eq_none_and_ε_le_pairing hc hd, forall_and]

/-- **The lowest elements of a tensor product of crystals**: if the second crystal is seminormal and
the dual of the first one is upper seminormal, then `b₁ ⊗ b₂` is lowest if and only if `b₂` is
lowest and `φᵢ b₁ ≤ -⟨wt b₂, hᵢ⟩` for every `i`. -/
theorem forall_tensor_f_eq_none_iff (hc : c.dual.IsUpperSeminormal) (hd : d.IsSeminormal)
    {x : B₁ × B₂} : (∀ i, (c.tensor d).f i x = none) ↔ (∀ i, d.f i x.2 = none) ∧
      ∀ i, c.φ i x.1 ≤ ((-D.pairing (d.wt x.2) (D.coroot i) : ℤ) : WithBot ℤ) := by
  simp only [tensor_f_eq_none_iff_f_eq_none_and_φ_le_neg_pairing hc hd, forall_and]

/-- **The highest elements of `B₁ ⊗ B₂` when `u` is the only highest element of `B₁`**: they are the
`u ⊗ b` with `εᵢ b ≤ ⟨wt u, hᵢ⟩` for every `i`. Here `B₁` is seminormal and `B₂` is upper
seminormal. -/
def tensorHighestEquiv (hc : c.IsSeminormal) (hd : d.IsUpperSeminormal) {u : B₁}
    (hu : ∀ x, (∀ i, c.e i x = none) ↔ x = u) :
    {x // ∀ i, (c.tensor d).e i x = none} ≃
      {y // ∀ i, d.ε i y ≤ (D.pairing (c.wt u) (D.coroot i) : WithBot ℤ)} where
  toFun x := ⟨x.val.2, by
    have h := (forall_tensor_e_eq_none_iff hc hd).1 x.property
    exact (hu _).1 h.1 ▸ h.2⟩
  invFun y := ⟨(u, y), (forall_tensor_e_eq_none_iff hc hd).2 ⟨(hu u).2 rfl, y.property⟩⟩
  left_inv x := Subtype.ext <| Prod.ext
    ((hu _).1 ((forall_tensor_e_eq_none_iff hc hd).1 x.property).1).symm rfl
  right_inv _ := rfl

section Equiv

variable (hc : c.IsSeminormal) (hd : d.IsUpperSeminormal) {u : B₁}
  (hu : ∀ x, (∀ i, c.e i x = none) ↔ x = u)

@[simp]
theorem coe_tensorHighestEquiv_apply (x : {x // ∀ i, (c.tensor d).e i x = none}) :
    (tensorHighestEquiv hc hd hu x : B₂) = x.val.2 := (rfl)

@[simp]
theorem coe_tensorHighestEquiv_symm_apply
    (y : {y // ∀ i, d.ε i y ≤ (D.pairing (c.wt u) (D.coroot i) : WithBot ℤ)}) :
    ((tensorHighestEquiv hc hd hu).symm y : B₁ × B₂) = (u, ↑y) := (rfl)

end Equiv

end KashiwaraCrystal

end TauCeti
