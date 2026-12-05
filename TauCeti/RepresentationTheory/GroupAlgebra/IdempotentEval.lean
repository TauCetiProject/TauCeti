/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Evaluation of character idempotents at characters

Let `O` be a commutative ring, `H` a finite commutative group, and `χ : H →* Oˣ` a character of `H`
with character idempotent `e_χ = (#H)⁻¹ ∑_{a ∈ H} χ(a)⁻¹ a ∈ O[H]` (`TauCeti.charIdempotent χ`).
This file computes the character evaluations `MonoidHom.charEval` of `e_χ` and of its pushforward
into `O[G]` along a subgroup inclusion `H ≤ G`:

* `MonoidHom.charEval_charIdempotent_self`: when `#H` is a unit in `O`, `χ(e_χ) = 1` over any
  commutative ring `O`.
* `MonoidHom.charEval_charIdempotent_of_ne`: over a domain `O`, `ψ(e_χ) = 0` for `χ ≠ ψ`, without
  assuming `#H` is a unit.
* `MonoidHom.charEval_charIdempotent`: over a domain in which `#H` is a unit,
  `ψ(e_χ) = δ_{χψ}`.
* `MonoidHom.charEval_mapDomainAlgHom_charIdempotent_mul_eq_zero`: over a domain `O`, if `ψ`
  vanishes on `x` whenever it restricts to `χ`, then `ψ(e_χ * x) = 0`.

Together with completeness `∑_χ e_χ = 1` (`TauCeti.sum_charIdempotent`) these values split the
group algebra, after any base change: for a domain `O` with enough roots of unity in which `#H` is
a unit and any commutative `O`-algebra `A`, evaluation at the characters `χ : H →* Oˣ` is an
`A`-algebra isomorphism `A[H] ≃ₐ[A] ∏_χ A` (`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`), with
inverse `f ↦ ∑_χ f(χ) e_χ`. The coefficient ring `A` need not be a domain, and need not contain
more roots of unity than the image of `O`.
-/

public section

namespace MonoidHom

section CommRing

variable {O H G : Type*} [CommRing O] [CommGroup H] [Fintype H] [CommGroup G]

/-- When `#H` is a unit in `O`, a character `χ` evaluates to `1` on its own character idempotent
`e_χ`. No domain hypothesis on `O` is required. -/
@[simp]
theorem charEval_charIdempotent_self (hH : IsUnit (Fintype.card H : O)) (χ : H →* Oˣ) :
    χ.charEval (TauCeti.charIdempotent χ) = 1 := by
  let := Fintype.ofFinite (⊤ : Subgroup H)
  rw [TauCeti.charIdempotent_eq_smul_subgroupCharSum, map_smul,
    MonoidHom.charEval_subgroupCharSum_of_le_ker χ⁻¹ χ ⊤ (fun h _ ↦ by simp [MonoidHom.mem_ker]),
    Subgroup.card_top, smul_eq_mul, Nat.card_eq_fintype_card, Ring.inverse_mul_cancel _ hH]

/-- Over a domain, a character `ψ` vanishes on the character idempotent `e_χ` of any distinct
character `χ ≠ ψ`. No unit hypothesis on `#H` is required. -/
@[simp]
theorem charEval_charIdempotent_of_ne [IsDomain O] {χ ψ : H →* Oˣ} (h : χ ≠ ψ) :
    ψ.charEval (TauCeti.charIdempotent χ) = 0 := by
  classical
  let := Fintype.ofFinite (⊤ : Subgroup H)
  rw [TauCeti.charIdempotent_eq_smul_subgroupCharSum, map_smul,
    MonoidHom.charEval_subgroupCharSum_inv_top, ite_eq_right h, smul_zero]

/-- Over a domain in which `#H` is a unit, `e_χ` evaluates to the Kronecker delta at characters of
`H`. -/
theorem charEval_charIdempotent [IsDomain O] [DecidableEq (H →* Oˣ)]
    (hH : IsUnit (Nat.card H : O)) (χ ψ : H →* Oˣ) :
    ψ.charEval (TauCeti.charIdempotent χ) = if χ = ψ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact charEval_charIdempotent_self (Nat.card_eq_fintype_card (α := H) ▸ hH) χ
  · exact charEval_charIdempotent_of_ne h

omit [Fintype H] in
/-- Over a domain `O`, if `ψ : G →* Oˣ` vanishes on `x : O[G]` whenever `ψ` restricts to `χ` on
`H`, then `ψ` vanishes on `e_χ * x` unconditionally. No unit hypothesis on `#H` is required. -/
theorem charEval_mapDomainAlgHom_charIdempotent_mul_eq_zero [IsDomain O] {H : Subgroup G}
    [Fintype H] {χ : H →* Oˣ} {x : MonoidAlgebra O G} {ψ : G →* Oˣ}
    (hx : ψ.comp H.subtype = χ → ψ.charEval x = 0) :
    ψ.charEval (MonoidAlgebra.mapDomainAlgHom O O H.subtype (TauCeti.charIdempotent χ) * x) =
      0 := by
  rw [map_mul]
  by_cases hψ : ψ.comp H.subtype = χ
  · rw [hx hψ, mul_zero]
  · simp only [MonoidAlgebra.mapDomainAlgHom_apply, charEval_mapDomain,
      charEval_charIdempotent_of_ne (Ne.symm hψ), zero_mul]

end CommRing

section BaseChange

open MonoidAlgebra

variable {O A H : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommGroup H]

/-- Evaluation commutes with base change of the coefficients: evaluating the image of `x ∈ O[H]`
in `A[H]` at a character `χ : H →* Oˣ`, pushed into `Aˣ`, is the image in `A` of `χ(x)`. -/
@[simp]
theorem charEval_mapAlgHom (χ : H →* Oˣ) (x : MonoidAlgebra O H) :
    ((Units.map (algebraMap O A : O →* A)).comp χ).charEval
        (mapAlgHom H (Algebra.ofId O A) x) =
      algebraMap O A (χ.charEval x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single h a => simp

variable [Fintype H]

/-- Multiplying the image in `A[H]` of a character idempotent `e_χ` by `x` scales it by the value
of `x` at `χ`. -/
theorem mul_mapAlgHom_charIdempotent (χ : H →* Oˣ) (x : MonoidAlgebra A H) :
    x * mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) =
      ((Units.map (algebraMap O A : O →* A)).comp χ).charEval x •
        mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | single h a =>
    have h1 : single h a = a • single h (1 : A) := by rw [smul_single', mul_one]
    -- The one real step: `h e_χ = χ(h) e_χ` in `O[H]`, pushed into `A[H]`.
    have h2 : single h (1 : A) * mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) =
        algebraMap O A (χ h) • mapAlgHom H (Algebra.ofId O A) (TauCeti.charIdempotent χ) := by
      rw [← map_one (Algebra.ofId O A), ← mapAlgHom_single, ← map_mul,
        TauCeti.single_mul_charIdempotent, map_smul, algebraMap_smul]
    rw [h1, smul_mul_assoc, h2, smul_smul]
    simp

end BaseChange

end MonoidHom

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

section BaseChange

variable {O A H : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommGroup H] [Fintype H]
  [IsDomain O]

/-- The images in `A[H]` of the character idempotents still evaluate to the Kronecker delta at the
characters of `H`. -/
theorem charEval_mapAlgHom_charIdempotent [DecidableEq (H →* Oˣ)] (hH : IsUnit (Nat.card H : O))
    (χ ψ : H →* Oˣ) :
    ((Units.map (algebraMap O A : O →* A)).comp ψ).charEval
        (mapAlgHom H (Algebra.ofId O A) (charIdempotent χ)) =
      if χ = ψ then 1 else 0 := by
  rw [MonoidHom.charEval_mapAlgHom, MonoidHom.charEval_charIdempotent hH]
  split_ifs <;> simp

/-- The joint evaluation `A[H] → ∏_χ A` at the characters `χ : H →* Oˣ` is inverted by
`f ↦ ∑_χ f(χ) e_χ`. -/
private theorem charEval_sum_smul_mapAlgHom_charIdempotent (hH : IsUnit (Nat.card H : O))
    (f : (H →* Oˣ) → A) (ψ : H →* Oˣ) :
    ((Units.map (algebraMap O A : O →* A)).comp ψ).charEval
        (∑ χ, f χ • mapAlgHom H (Algebra.ofId O A) (charIdempotent χ)) = f ψ := by
  classical
  rw [map_sum, Finset.sum_eq_single ψ]
  · rw [map_smul, charEval_mapAlgHom_charIdempotent hH]
    simp
  · intro χ _ hχ
    rw [map_smul, charEval_mapAlgHom_charIdempotent hH]
    simp [hχ]
  · simp

variable [HasEnoughRootsOfUnity O (Monoid.exponent H)]

/-- The images in `A[H]` of the character idempotents still sum to `1`. -/
theorem sum_mapAlgHom_charIdempotent (hH : IsUnit (Nat.card H : O)) :
    ∑ χ : H →* Oˣ, mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) = 1 := by
  rw [← map_sum, sum_charIdempotent hH, map_one]

variable (O) in
/-- **Splitting a group algebra by characters.** Let `H` be a finite commutative group and `O` a
domain with enough roots of unity in which `#H` is a unit. For every commutative `O`-algebra `A`,
evaluation at the characters `χ : H →* Oˣ`, pushed into `A`, is an `A`-algebra isomorphism
`A[H] ≃ₐ[A] ∏_χ A`. Its inverse sends `f` to `∑_χ f(χ) e_χ`, where `e_χ` is the character
idempotent of `χ`, an element of `O[H]` mapped to `A[H]`
(`TauCeti.MonoidAlgebra.charEvalPiAlgEquiv_symm_apply`). -/
noncomputable def charEvalPiAlgEquiv (hH : IsUnit (Nat.card H : O)) :
    _root_.MonoidAlgebra A H ≃ₐ[A] ((H →* Oˣ) → A) :=
  AlgEquiv.ofBijective
    (AlgHom.pi fun χ ↦ ((Units.map (algebraMap O A : O →* A)).comp χ).charEval) <|
    Function.bijective_iff_has_inverse.2
      ⟨fun f ↦ ∑ χ, f χ • mapAlgHom H (Algebra.ofId O A) (charIdempotent χ),
        fun x ↦ by
          simp_rw [AlgHom.pi_apply, ← MonoidHom.mul_mapAlgHom_charIdempotent, ← Finset.mul_sum,
            sum_mapAlgHom_charIdempotent hH, mul_one],
        fun f ↦ funext fun ψ ↦ charEval_sum_smul_mapAlgHom_charIdempotent hH f ψ⟩

/-- The `χ`-coordinate of `charEvalPiAlgEquiv` is evaluation at `χ`. -/
@[simp]
theorem charEvalPiAlgEquiv_apply (hH : IsUnit (Nat.card H : O)) {x : _root_.MonoidAlgebra A H}
    {χ : H →* Oˣ} :
    charEvalPiAlgEquiv O hH x χ = ((Units.map (algebraMap O A : O →* A)).comp χ).charEval x :=
  (rfl)

/-- `charEvalPiAlgEquiv` sends `a h` to the family `χ ↦ a χ(h)`. -/
theorem charEvalPiAlgEquiv_single (hH : IsUnit (Nat.card H : O)) (h : H) (a : A)
    (χ : H →* Oˣ) :
    charEvalPiAlgEquiv O hH (single h a) χ = a * algebraMap O A (χ h) := by
  simp

/-- The inverse of `charEvalPiAlgEquiv` is `f ↦ ∑_χ f(χ) e_χ`. -/
theorem charEvalPiAlgEquiv_symm_apply (hH : IsUnit (Nat.card H : O)) (f : (H →* Oˣ) → A) :
    (charEvalPiAlgEquiv O hH).symm f =
      ∑ χ, f χ • mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) := by
  rw [AlgEquiv.symm_apply_eq]
  exact funext fun ψ ↦ (charEval_sum_smul_mapAlgHom_charIdempotent hH f ψ).symm

end BaseChange

end TauCeti.MonoidAlgebra
