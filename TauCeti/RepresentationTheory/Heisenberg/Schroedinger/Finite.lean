/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RepresentationTheory.Character
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RepresentationTheory.Maschke
import TauCeti.LinearAlgebra.PerfectPairing.Finite
import TauCeti.RepresentationTheory.Irreducible

/-!
# The finite Schrödinger model

For a perfect pairing `B : X × Y → k` over a finite field and a nontrivial additive character
`ψ : k → K`, the Schrödinger representation on `X → K` has character `|X| ψ(t)` at `(t, 0)`
and zero elsewhere. It is irreducible when the coefficient field `K` has characteristic zero.
The character need not be injective: a nonzero linear functional onto `k` detects a nontrivial
value of `ψ`, including over nonprime finite fields.

We use the existing polarized and half-form representations. The polarized model needs no
restriction on the characteristic of `k`; the half-form model requires `2` invertible. The
irreducibility of the explicit model supplies the representation whose symplectic transports
are compared by the finite Stone–von Neumann theorem in constructing Weil operators.

The character computation follows M. Neuhauser, *An explicit construction of the metaplectic
representation over a finite field*, J. Lie Theory 12 (2002), Lemma 2.1 and its proof: translation
has zero diagonal unless it is trivial, and the sum of a nontrivial modulation character is zero.
-/

public section

noncomputable section

open Multiplicative TauCeti Module

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section Trace

variable {R X Y C K : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [Field K] [Fintype X]
  (B : X →ₗ[R] Y →ₗ[R] C) (ψ : AddChar C K)

open scoped Classical in
/-- The character of a polarized Schrödinger operator is the sum of its diagonal entries:
only a trivial translation contributes. -/
theorem character_polarizedSchroedinger
    (p : B.polarizedForm.bilinearFactorSet.Extension) :
    (B.polarizedSchroedinger ψ K).character p =
      if p.right.toAdd.1 = 0 then ∑ u : X, ψ (p.left.toAdd + B u p.right.toAdd.2) else 0 := by
  classical
  rw [Representation.character, trace_eq_matrix_trace K (Pi.basisFun K X), Matrix.trace]
  by_cases hx : p.right.toAdd.1 = 0
  · simp [hx]
  · simp [hx, add_eq_left]

omit [Fintype X] in
/-- The half-form Schrödinger character is the polarized character transported along the
polarization equivalence. -/
theorem character_schroedinger_eq [Invertible (2 : R)]
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    (B.schroedinger ψ K).character p =
      (B.polarizedSchroedinger ψ K).character (B.polarizedForm.polarizationEquiv p) := by
  rw [Representation.character, schroedinger_eq_polarizedSchroedinger,
    ← Representation.character]

open scoped Classical in
/-- The character of a half-form Schrödinger operator is the sum of its diagonal modulation
phases when its translation is zero, and is zero otherwise. -/
theorem character_schroedinger [Invertible (2 : R)]
    (p : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    (B.schroedinger ψ K).character p =
      if p.right.toAdd.1 = 0 then ∑ u : X, ψ (p.left.toAdd + B u p.right.toAdd.2) else 0 := by
  classical
  rw [character_schroedinger_eq, character_polarizedSchroedinger,
    BilinMap.polarizationEquiv_apply]
  by_cases hx : p.right.toAdd.1 = 0 <;> simp [hx]

end Trace

section FiniteField

variable {k X Y K : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [Field K] [Fintype X]
  (B : X →ₗ[k] Y →ₗ[k] k) (ψ : AddChar k K)

open scoped Classical in
/-- For a right-separating pairing and a nontrivial additive character `ψ`, the finite polarized
Schrödinger character is supported on the coefficient subgroup, where it equals `|X| ψ(t)`. -/
@[simp]
theorem character_polarizedSchroedinger_eq_ite (hB : B.SeparatingRight) (hψ : ψ ≠ 1)
    (p : B.polarizedForm.bilinearFactorSet.Extension) :
    (B.polarizedSchroedinger ψ K).character p =
      if p.right = 1 then (Fintype.card X : K) * ψ p.left.toAdd else 0 := by
  classical
  rw [character_polarizedSchroedinger]
  by_cases hx : p.right.toAdd.1 = 0
  · rw [ite_eq_left hx]
    by_cases hy : p.right.toAdd.2 = 0
    · have hp : p.right = 1 := by
        apply Multiplicative.toAdd.injective
        exact Prod.ext hx hy
      simp [hp]
    · have hp : p.right ≠ 1 := by
        intro hp
        exact hy (by simp [hp])
      simp only [ite_eq_right hp, AddChar.map_add_eq_mul, ← Finset.mul_sum]
      have hBy : B.flip p.right.toAdd.2 ≠ 0 := by
        intro h
        exact hy (hB _ fun x ↦ by simpa using congrArg (fun f : X →ₗ[k] k ↦ f x) h)
      have hnontriv : ψ.compAddMonoidHom (B.flip p.right.toAdd.2).toAddMonoidHom ≠ 1 := by
        intro h
        apply hψ
        ext a
        obtain ⟨x, rfl⟩ := LinearMap.surjective hBy a
        simpa using congrArg (fun χ : AddChar X K ↦ χ x) h
      have hz : ∑ x : X, ψ (B x p.right.toAdd.2) = 0 :=
        AddChar.sum_eq_zero_of_ne_one hnontriv
      rw [hz, mul_zero]
  · have hp : p.right ≠ 1 := by
      intro hp
      exact hx (by simp [hp])
    simp [hx, hp]

open scoped Classical in
/-- For a right-separating pairing and a nontrivial additive character `ψ`, the half-form
Schrödinger character is `|X| ψ(t)` on `(t, 0)` and zero elsewhere. -/
@[simp]
theorem character_schroedinger_eq_ite [Invertible (2 : k)] (hB : B.SeparatingRight)
    (hψ : ψ ≠ 1)
    (p : (⅟(2 : k) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :
    (B.schroedinger ψ K).character p =
      if p.right = 1 then (Fintype.card X : K) * ψ p.left.toAdd else 0 := by
  rw [character_schroedinger_eq, character_polarizedSchroedinger_eq_ite B ψ hB hψ,
    BilinMap.polarizationEquiv_apply]
  by_cases hp : p.right = 1 <;> simp [hp]

end FiniteField

section Irreducible

variable {k X Y K : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [Field K] [Finite X] [Finite k] [CharZero K]
  (B : X →ₗ[k] Y →ₗ[k] k) (ψ : AddChar k K) [B.IsPerfPair]

/-- The Schrödinger representation of a perfect pairing over a finite field, for a nontrivial
additive character, is irreducible over any coefficient field of characteristic zero. -/
theorem isIrreducible_polarizedSchroedinger (hψ : ψ ≠ 1) :
    (B.polarizedSchroedinger ψ K).IsIrreducible := by
  classical
  let := Fintype.ofFinite X
  let α := B.polarizedForm.bilinearFactorSet
  let ρ := B.polarizedSchroedinger ψ K
  let := Fintype.ofFinite k
  let e : Y ≃ X :=
    (B.flip.toPerfPair.trans (Module.Free.chooseBasis k X).toDualEquiv.symm).toEquiv
  have := IsPerfPair.finite_right B
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite α.Extension
  apply Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
  -- Only the coefficient subgroup contributes to the character norm.
  have hc (p : α.Extension) : ρ.character p * ρ.character p⁻¹ =
      if p.right = 1 then (Fintype.card X : K) ^ 2 else 0 := by
    rw [character_polarizedSchroedinger_eq_ite B ψ (inferInstance : B.IsPerfPair).separatingRight
        hψ,
      character_polarizedSchroedinger_eq_ite B ψ (inferInstance : B.IsPerfPair).separatingRight hψ]
    by_cases hp : p.right = 1
    · simp [hp, AddChar.map_neg_eq_inv, mul_mul_mul_comm, sq, (ψ.val_isUnit p.left.toAdd).ne_zero]
    · simp [hp]
  have hsum : ∑ p : α.Extension, ρ.character p * ρ.character p⁻¹ =
      (Nat.card k : K) * Fintype.card X ^ 2 := by
    simp_rw [hc]
    rw [Fintype.sum_equiv (FactorSet.Extension.equivProd α) (fun p ↦ if p.right = 1 then
      (Fintype.card X : K) ^ 2 else 0) (fun p ↦ if p.2 = 1 then
      (Fintype.card X : K) ^ 2 else 0) (fun _ ↦ by simp)]
    simp [Fintype.sum_prod_type, Nat.card_eq_fintype_card]
  have hY : Nat.card Y = Nat.card X := Nat.card_congr e
  have hcard : Nat.card α.Extension = Nat.card k * Fintype.card X ^ 2 := by
    rw [FactorSet.Extension.natCard,
      Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, hY]
    simp [Nat.card_eq_fintype_card, sq]
  have : Invertible (Nat.card α.Extension : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [hsum, ← Nat.cast_pow, ← Nat.cast_mul, ← hcard, inv_mul_cancel₀
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
  exact_mod_cast h.symm

/-- The half-form Schrödinger representation is irreducible over a coefficient field of
characteristic zero for a perfect pairing over a finite field with `2` invertible. -/
theorem isIrreducible_schroedinger [Invertible (2 : k)] (hψ : ψ ≠ 1) :
    (B.schroedinger ψ K).IsIrreducible := by
  have h := (B.polarizedForm.polarizationEquiv.isIrreducible_comp_equiv_iff
    (B.polarizedSchroedinger ψ K)).mpr (isIrreducible_polarizedSchroedinger B ψ hψ)
  apply Representation.isIrreducible_of_linearEquiv (LinearEquiv.refl K (X → K)) _ h
  intro p f
  simp [schroedinger_eq_polarizedSchroedinger]

end Irreducible

end LinearMap
