/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The action on an ideal of square zero through the quotient ring

Let `I` be a two-sided ideal of a ring `R`, and let `ψ : A → R ⧸ I` be a homomorphism. If `I` has
square zero, then `I` is a module over `R ⧸ I`, and so over `A`: an element `a` acts as the
multiplication by each `r : R` that lifts `ψ a`. Conversely, if `A` acts on `I` in this way, then
`I` has square zero.

## Main definitions

* `Ideal.moduleOfMulSelfLeBot`: the action of `A` on an ideal of square zero that `ψ` gives.

## Main results

* `Ideal.coe_moduleOfMulSelfLeBot_smul`: in this action, `a` acts as each `r : R` that lifts `ψ a`.
* `Ideal.mul_self_le_bot_of_forall_smul_eq`: if `A` acts on `I` through `ψ`, then `I` has square
  zero.
* `Ideal.isScalarTower_of_forall_smul_eq`: if `ψ` commutes with the action of `k`, then such an
  action is compatible with the action of `k`.
-/

public section

namespace Ideal

section Module

variable {A R : Type*} [Semiring A] [Ring R] {I : Ideal R} [I.IsTwoSided]

/-- A two-sided ideal `I` of square zero is a module over `R ⧸ I`, and so over each semiring `A`
with a homomorphism `ψ : A → R ⧸ I`. This is not an instance, since it depends on `ψ`. -/
abbrev moduleOfMulSelfLeBot (ψ : A →+* R ⧸ I) (hI : I * I ≤ ⊥) : Module A I :=
  letI : Module (R ⧸ I) I := Module.IsTorsionBySet.module fun n r ↦
    Subtype.ext (hI (Ideal.mul_mem_mul r.property n.property))
  Module.compHom I ψ

/-- In the action of `A` on `I` that `ψ : A → R ⧸ I` gives, an element `a` acts as the
multiplication by each `r : R` that lifts `ψ a`. -/
theorem coe_moduleOfMulSelfLeBot_smul (ψ : A →+* R ⧸ I) (hI : I * I ≤ ⊥) {a : A} {r : R}
    (hr : Ideal.Quotient.mk I r = ψ a) (n : I) :
    letI := moduleOfMulSelfLeBot ψ hI
    ((a • n : I) : R) = r * n := by
  let _ := Module.IsTorsionBySet.module (R := R) (M := I) (I := I) fun n r ↦
    Subtype.ext (hI (Ideal.mul_mem_mul r.property n.property))
  let _ := moduleOfMulSelfLeBot ψ hI
  -- This is the definition of `Module.compHom`.
  have h : a • n = ψ a • n := rfl
  rw [h, ← hr, Module.IsTorsionBySet.mk_smul, Submodule.coe_smul, smul_eq_mul]

end Module

section Zero

variable {A R : Type*} [Zero A] [Ring R] {I : Ideal R} [I.IsTwoSided] [SMul A I]

/-- If the action of `A` on the two-sided ideal `I` is given by lifts to `R` of the values of a map
`ψ : A → R ⧸ I` with `ψ 0 = 0`, then `I` has square zero, since the elements of `I` lift `ψ 0`. -/
theorem mul_self_le_bot_of_forall_smul_eq {F : Type*} [FunLike F A (R ⧸ I)]
    [ZeroHomClass F A (R ⧸ I)] {ψ : F} (hψ : ∀ (a : A) (r : R) (n : I),
      Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n) : I * I ≤ ⊥ :=
  Ideal.mul_le.2 fun r hr n hn ↦ by
    -- Both `r` and `0` lift `ψ 0`.
    have h := hψ 0 r ⟨n, hn⟩ (by rwa [map_zero, Ideal.Quotient.eq_zero_iff_mem])
    simpa using h.symm.trans (hψ 0 0 ⟨n, hn⟩ (by simp))

end Zero

section Algebra

variable {k A R : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Ring R] [Algebra k R]
  {I : Ideal R} [I.IsTwoSided] [SMul A I] {F : Type*} [FunLike F A (R ⧸ I)]
  [MulActionHomClass F k A (R ⧸ I)] {ψ : F}
  (hψ : ∀ (a : A) (r : R) (n : I), Ideal.Quotient.mk I r = ψ a → ((a • n : I) : R) = r * n)

include hψ in
/-- If the action of `A` on the two-sided ideal `I` is given by lifts to `R` of the values of a map
`ψ : A → R ⧸ I` that commutes with the action of `k`, for example a homomorphism of `k`-algebras,
then it is compatible with the action of `k`. -/
theorem isScalarTower_of_forall_smul_eq : IsScalarTower k A I :=
  ⟨fun r a n ↦ Subtype.ext <| by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ψ a)
    have h : Ideal.Quotient.mk I (r • s) = ψ (r • a) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k, map_smul, map_smul, Ideal.Quotient.mkₐ_eq_mk, hs]
    rw [hψ _ _ n h, Submodule.coe_smul_of_tower, hψ a s n hs, smul_mul_assoc]⟩

end Algebra

end Ideal
