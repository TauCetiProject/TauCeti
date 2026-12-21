/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Nilpotent.QuasiUnipotent

/-!
# Weil–Deligne data of the tame group

Let `A` be a ring that is an algebra over the rational numbers. The group with the generators `τ`
and `F` and the relation `F * τ * F⁻¹ = τ ^ q` is the discrete tame group. A homomorphism from it to
the units of `A` is a pair `(u, F)` with `F * u * F⁻¹ = u ^ q`. The pairs with `u` quasi-unipotent
correspond to triples `(u₀, F, N)`: a pair with the tame relation, where `u₀` has finite order, and
a nilpotent element `N` with `F * N * F⁻¹ = q • N` that commutes with `u₀`. These triples are the
Weil–Deligne parameters of the tame group with values in `A`, in terms of the generators.

**Convention for the Frobenius element.** The generator `F` is the arithmetic Frobenius element: it
raises the generator `τ` of the tame inertia group to the power `q`. If `σ` is a geometric Frobenius
element, so that `σ⁻¹ * τ * σ = τ ^ q`, and `φ` is a Weil–Deligne parameter, then `F` is the image
`φ(σ⁻¹)`. In terms of `σ`, the last condition has the form `φ(σ) * N * φ(σ)⁻¹ = q⁻¹ • N`.

## Main declarations

* `TauCeti.tamePairEquiv`: pairs with the tame relation and Weil–Deligne data.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

open Units

namespace TauCeti

variable {A : Type*} [Ring A] [Algebra ℚ A] {q : ℕ}

/-- A quasi-unipotent inertia element and Frobenius satisfying the tame relation. -/
def IsQuasiUnipotentTamePair (q : ℕ) (z : Aˣ × Aˣ) : Prop :=
  z.2 * z.1 * z.2⁻¹ = z.1 ^ q ∧ IsQuasiUnipotent z.1

omit [Algebra ℚ A] in
theorem isQuasiUnipotentTamePair_iff (z : Aˣ × Aˣ) :
    IsQuasiUnipotentTamePair q z ↔ z.2 * z.1 * z.2⁻¹ = z.1 ^ q ∧ IsQuasiUnipotent z.1 :=
  (Iff.rfl)

/-- Finite inertia, Frobenius and a compatible nilpotent operator. -/
def IsTameWeilDeligneTriple (q : ℕ) (z : (Aˣ × Aˣ) × A) : Prop :=
  (z.1.2 * z.1.1 * z.1.2⁻¹ = z.1.1 ^ q ∧ IsOfFinOrder z.1.1) ∧
        IsNilpotent z.2 ∧ Commute (z.1.1 : A) z.2 ∧ z.1.2 * z.2 * (z.1.2⁻¹ : Aˣ) = q • z.2

omit [Algebra ℚ A] in
theorem isTameWeilDeligneTriple_iff (z : (Aˣ × Aˣ) × A) :
    IsTameWeilDeligneTriple q z ↔
      (z.1.2 * z.1.1 * z.1.2⁻¹ = z.1.1 ^ q ∧ IsOfFinOrder z.1.1) ∧
        IsNilpotent z.2 ∧ Commute (z.1.1 : A) z.2 ∧ z.1.2 * z.2 * (z.1.2⁻¹ : Aˣ) = q • z.2 :=
  (Iff.rfl)

/-- **Weil–Deligne data of the tame group.** Pairs `(u, F)` of units with the tame relation
`F * u * F⁻¹ = u ^ q` and `u` quasi-unipotent correspond to triples `(u₀, F, N)`: a pair with the
tame relation such that `u₀` has finite order, and a nilpotent element `N` that commutes with `u₀`
and satisfies `F * N * F⁻¹ = q • N`. Here `F` is the image of the arithmetic Frobenius element
`σ⁻¹`; for the geometric Frobenius element `σ`, the last relation is
`φ(σ) * N * φ(σ)⁻¹ = q⁻¹ • N`. -/
noncomputable def tamePairEquiv (q : ℕ) :
    {z : Aˣ × Aˣ // IsQuasiUnipotentTamePair q z} ≃
      {z : (Aˣ × Aˣ) × A // IsTameWeilDeligneTriple q z} where
  toFun z := ⟨((finOrderPart z.val.1, z.val.2), monodromy z.val.1),
    ⟨conj_finOrderPart_of_conj_eq_pow z.property.1, isOfFinOrder_finOrderPart z.property.2⟩,
    isNilpotent_monodromy _, commute_finOrderPart_monodromy _,
    conj_monodromy_of_conj_eq_pow z.property.1⟩
  invFun z := ⟨(z.val.1.1 * nilpotentExpUnit z.property.2.1, z.val.1.2),
    z.val.1.2.conj_mul_nilpotentExpUnit_of_conj_eq_pow
      z.property.2.1 z.property.2.2.1 z.property.1.1 z.property.2.2.2,
    isQuasiUnipotent_mul_nilpotentExpUnit z.property.1.2 z.property.2.1 z.property.2.2.1⟩
  left_inv z := Subtype.ext (Prod.ext (finOrderPart_mul_nilpotentExpUnit_monodromy _) rfl)
  right_inv z := by
    obtain ⟨⟨⟨v, F⟩, x⟩, ⟨h, hv⟩, hx, hc, hF⟩ := z
    exact Subtype.ext (Prod.ext (Prod.ext (finOrderPart_mul_nilpotentExpUnit hv hx hc) rfl)
      (monodromy_mul_nilpotentExpUnit hv hx hc))

/-- The Weil–Deligne data of a pair: the part of finite order, `F` and the monodromy operator. -/
@[simp]
theorem coe_tamePairEquiv_apply
    (z : {z : Aˣ × Aˣ // IsQuasiUnipotentTamePair q z}) :
    (tamePairEquiv q z : (Aˣ × Aˣ) × A) = ((finOrderPart z.val.1, z.val.2), monodromy z.val.1) :=
  (rfl)

/-- The pair of the Weil–Deligne data `(u₀, F, N)` is `(u₀ * exp N, F)`. -/
@[simp]
theorem coe_tamePairEquiv_symm_apply
    (z : {z : (Aˣ × Aˣ) × A // IsTameWeilDeligneTriple q z}) :
    ((tamePairEquiv q).symm z : Aˣ × Aˣ) =
      (z.val.1.1 * nilpotentExpUnit ((isTameWeilDeligneTriple_iff _).mp z.property).2.1,
        z.val.1.2) :=
  (rfl)

end TauCeti
