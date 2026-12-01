/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic

/-!
# The Schrödinger representation as an induced representation

Let `B : X × Y → C` be a pairing, `ψ` a character of `C`, and `H(W)` the Heisenberg group of the
symplectic form `ω((x, y), (x', y')) = B x y' - B x' y` on `W = X × Y`, in the half-form
convention `(t, w)(s, v) = (t + s + ½ω(w, v), w + v)`. The Lagrangian `Y` gives the abelian
subgroup `H(Y) = {(t, (0, y))}`, the image of `C × Y` under `LinearMap.heisenbergLagrangianHom`,
with the character `ψ_Y(t, y) = ψ t` (`AddChar.lagrangianCharacter`).

Functions `f : H(W) → V` with `f (h_Y h) = ψ_Y(h_Y) f h` (Mathlib's `Representation.coindV`) are
determined by their values on the section `u ↦ (0, (u, 0))` of `X`: every `(t, (x, y))` is
`(t + ½ B x y, (0, y)) · (0, (x, 0))`, so such an `f` is
`f (t, (x, y)) = ψ (t + ½ B x y) φ x` for `φ u = f (0, (u, 0))`, and conversely this formula is
covariant for every `φ : X → V`. This gives a linear equivalence
`LinearMap.inducedSchroedingerEquiv` between the covariant functions and `X → V`, and right
translation by `h` on covariant functions (Mathlib's `Representation.coind`) becomes the
Schrödinger operator `ρψ(h)` of `LinearMap.schroedinger`
(`LinearMap.inducedSchroedingerEquiv_coind`).

This is the algebraic part of the induced model: smoothness and compact support modulo `H(Y)`
correspond to local constancy and compact support of `φ` at a nonarchimedean place, and are not
treated here.

## Main definitions

* `LinearMap.heisenbergLagrangianHom`: the inclusion `(t, y) ↦ (t, (0, y))` of `C × Y` into the
  Heisenberg group.
* `AddChar.lagrangianCharacter`: the character `(t, y) ↦ ψ t` of `C × Y` acting on `V`.
* `LinearMap.inducedSchroedingerEquiv`: covariant functions on the Heisenberg group are functions
  on `X`, by evaluation on the section `u ↦ (0, (u, 0))`.

## Main results

* `LinearMap.heisenbergLagrangianHom_injective`, `LinearMap.mem_range_heisenbergLagrangianHom_iff`:
  `C × Y` is the subgroup `H(Y)` of elements `(t, (0, y))`.
* `LinearMap.inducedSchroedingerEquiv_apply`: the equivalence is `f ↦ (u ↦ f (0, (u, 0)))`.
* `LinearMap.inducedSchroedingerEquiv_symm_apply`: its inverse is
  `φ ↦ ((t, (x, y)) ↦ ψ (t + ½ B x y) φ x)`; in particular `f (t, (u, 0)) = ψ t φ u`.
* `LinearMap.inducedSchroedingerEquiv_coind`: it intertwines right translation with the
  Schrödinger representation.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, Lemma 2.2.
-/

public section

noncomputable section

open Multiplicative TauCeti

attribute [local instance] trivialMulDistribMulAction

namespace AddChar

variable {C Y k : Type*} [AddMonoid C] [AddMonoid Y] [CommSemiring k] (ψ : AddChar C k)
  (V : Type*) [AddCommMonoid V] [Module k V]

/-- The character `(t, y) ↦ ψ t` of `C × Y`, acting on `V` by scalars. -/
def lagrangianCharacter : Representation k (Multiplicative (C × Y)) V where
  toFun p := ψ p.toAdd.1 • LinearMap.id
  map_one' := by ext; simp
  map_mul' p q := by
    ext v
    simp only [toAdd_mul, Prod.fst_add, AddChar.map_add_eq_mul, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.id_apply, mul_smul]

/-- `(t, y)` acts on `V` by the scalar `ψ t`. -/
@[simp]
theorem lagrangianCharacter_apply (p : Multiplicative (C × Y)) (v : V) :
    ψ.lagrangianCharacter (Y := Y) V p v = ψ p.toAdd.1 • v :=
  (rfl)

end AddChar

namespace LinearMap

variable {R X Y C k : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [CommSemiring k]
  [Invertible (2 : R)] (B : X →ₗ[R] Y →ₗ[R] C)

/-- The inclusion `(t, y) ↦ (t, (0, y))` of `C × Y` into the Heisenberg group of `B`, whose image
is the subgroup `H(Y)` of the Lagrangian `Y`. -/
def heisenbergLagrangianHom :
    Multiplicative (C × Y) →*
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension where
  toFun p := ⟨ofAdd p.toAdd.1, ofAdd (0, p.toAdd.2)⟩
  map_one' := rfl
  map_mul' p q := by
    rw [halfForm_mul_eq]
    refine FactorSet.Extension.ext ?_ ?_ <;> simp

/-- `(t, y) ↦ (t, (0, y))`. -/
@[simp]
theorem heisenbergLagrangianHom_apply (p : Multiplicative (C × Y)) :
    B.heisenbergLagrangianHom p = ⟨ofAdd p.toAdd.1, ofAdd (0, p.toAdd.2)⟩ :=
  (rfl)

/-- The inclusion of `C × Y` into the Heisenberg group is injective. -/
theorem heisenbergLagrangianHom_injective : Function.Injective B.heisenbergLagrangianHom := by
  intro p q hpq
  have h₁ := congrArg (fun h ↦ h.left.toAdd) hpq
  have h₂ := congrArg (fun h ↦ h.right.toAdd.2) hpq
  simp only [heisenbergLagrangianHom_apply, toAdd_ofAdd] at h₁ h₂
  exact toAdd.injective (Prod.ext h₁ h₂)

/-- The image of `C × Y` is the subgroup `H(Y)` of elements `(t, (0, y))`. -/
theorem mem_range_heisenbergLagrangianHom_iff
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    h ∈ B.heisenbergLagrangianHom.range ↔ h.right.toAdd.1 = 0 := by
  refine ⟨?_, fun hh ↦ ⟨ofAdd (h.left.toAdd, h.right.toAdd.2), ?_⟩⟩
  · rintro ⟨p, rfl⟩
    simp
  · refine FactorSet.Extension.ext ?_ (toAdd.injective (Prod.ext ?_ rfl))
    · simp
    · simp [hh]

variable (ψ : AddChar C k) (V : Type*) [AddCommMonoid V] [Module k V]

/-- The covariant function `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x` attached to `φ : X → V`. -/
private def inducedFun (φ : X → V)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) : V :=
  ψ (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) • φ h.right.toAdd.1

private theorem inducedFun_mem (φ : X → V) :
    inducedFun B ψ V φ ∈
      Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V) := by
  rw [Representation.mem_coindV]
  intro p h
  simp only [inducedFun, halfForm_mul_eq, heisenbergLagrangianHom_apply, toAdd_ofAdd,
    Prod.fst_add, Prod.snd_add, zero_add, map_add, map_zero, LinearMap.zero_apply,
    AddChar.lagrangianCharacter_apply, smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  rw [zero_sub, smul_neg, smul_add]
  generalize ⅟(2 : R) • B h.right.toAdd.1 p.toAdd.2 = a
  generalize ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2 = b
  abel

/-- **The induced model of the Schrödinger representation.** Functions `f` on the Heisenberg
group with `f ((t, (0, y)) h) = ψ t f h` are functions on `X`, by evaluation on the section
`u ↦ (0, (u, 0))`; the inverse sends `φ` to `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x`. -/
def inducedSchroedingerEquiv :
    Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V) ≃ₗ[k]
      (X → V) where
  toFun f u := f.val ⟨1, ofAdd (u, 0)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨inducedFun B ψ V φ, inducedFun_mem B ψ V φ⟩
  left_inv f := by
    ext h
    have hh : B.heisenbergLagrangianHom (ofAdd (h.left.toAdd +
        ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2, h.right.toAdd.2)) *
        ⟨1, ofAdd (h.right.toAdd.1, 0)⟩ = h := by
      rw [halfForm_mul_eq]
      refine FactorSet.Extension.ext ?_ ?_
      · simp
      · simp
    have hf := f.property (ofAdd (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2,
      h.right.toAdd.2)) ⟨1, ofAdd (h.right.toAdd.1, 0)⟩
    rw [hh] at hf
    rw [hf]
    simp [inducedFun]
  right_inv φ := by
    ext u
    simp [inducedFun]

/-- The induced model evaluates a covariant function on the section `u ↦ (0, (u, 0))`. -/
@[simp]
theorem inducedSchroedingerEquiv_apply
    (f : Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V))
    (u : X) :
    B.inducedSchroedingerEquiv ψ V f u = f.val ⟨1, ofAdd (u, 0)⟩ :=
  (rfl)

/-- The covariant function attached to `φ` is `(t, (x, y)) ↦ ψ (t + ½ B x y) φ x`. -/
@[simp]
theorem inducedSchroedingerEquiv_symm_apply (φ : X → V)
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    ((B.inducedSchroedingerEquiv ψ V).symm φ).val h =
      ψ (h.left.toAdd + ⅟(2 : R) • B h.right.toAdd.1 h.right.toAdd.2) • φ h.right.toAdd.1 :=
  (rfl)

/-- On the section `(t, (u, 0))`, the covariant function attached to `φ` is `ψ t φ u`. -/
theorem inducedSchroedingerEquiv_symm_apply_section (φ : X → V) (t : C) (u : X) :
    ((B.inducedSchroedingerEquiv ψ V).symm φ).val ⟨ofAdd t, ofAdd (u, 0)⟩ = ψ t • φ u := by
  simp

/-- Right translation `Representation.coind` acts on the underlying functions by
`f ↦ (x ↦ f (x * h))`. -/
private theorem coind_val_apply
    (h x : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V)) :
    (Representation.coind _ _ h f).val x = f.val (x * h) :=
  (rfl)

/-- **The induced model intertwines right translation with the Schrödinger representation.** -/
theorem inducedSchroedingerEquiv_coind
    (h : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension)
    (f : Representation.coindV B.heisenbergLagrangianHom (ψ.lagrangianCharacter (Y := Y) V)) :
    B.inducedSchroedingerEquiv ψ V (Representation.coind _ _ h f) =
      B.schroedinger ψ V h (B.inducedSchroedingerEquiv ψ V f) := by
  ext u
  obtain ⟨φ, rfl⟩ := (B.inducedSchroedingerEquiv ψ V).symm.surjective f
  rw [LinearEquiv.apply_symm_apply, schroedinger_apply, inducedSchroedingerEquiv_apply,
    coind_val_apply, inducedSchroedingerEquiv_symm_apply, halfForm_mul_eq]
  simp only [toAdd_ofAdd, toAdd_one, zero_add, Prod.fst_add, Prod.snd_add, map_zero,
    sub_zero, map_add, LinearMap.add_apply, smul_add]
  congr 2
  conv_rhs => rw [← invOf_two_smul_add_invOf_two_smul R (B u h.right.toAdd.2)]
  abel

end LinearMap
