/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RingTheory.Invariant.Etale

/-!
# Finiteness for the fixed subalgebra of a semilinear action

Let `k` be a commutative semiring, let `L` be a field that is a `k`-algebra, let `A` be a
commutative `L`-algebra, and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms. Let `S` be a `k`-subalgebra of `A` that contains every fixed point of `act`.

When the automorphism group of `L/k` is finite and `act` is semilinear over `L`, the group acts
freely on the spectrum of `A`: the displacements of the faithful action on `L` generate the unit
ideal of `A`. So the free-action finiteness theorem of Chase, Harrison and Rosenberg
(`TauCeti.MulSemiringAction.moduleFinite`) shows that `A` is a finite `S`-module. When `k` is a
field and `L/k` and `A/L` are of finite type, `A` is integral and of finite type over `S`, hence
a finite `S`-module, and the Artin--Tate lemma (`fg_of_fg_of_fg`) shows that `S` is of finite
type over `k`.

## Main results

* `MonoidHom.moduleFinite_fixedSubalgebra`: `A` is a finite `S`-module.
* `MonoidHom.finiteType_fixedSubalgebra`: `S` is of finite type over `k`.

## References

* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. **52** (1965), 15–33, Theorem 1.3.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Proposition 7.8
  (Artin--Tate).
-/

public section

namespace MonoidHom

section CommSemiring

variable {k L A : Type*} [CommSemiring k] [Field L] [Algebra k L]
variable [CommRing A] [Algebra k A] [Algebra L A]

/-- Let `A` be an `L`-algebra and let `act` be an action of `L ≃ₐ[k] L` on `A` by `k`-algebra
automorphisms that is semilinear over `L`, and let `S` be a `k`-subalgebra that contains every
fixed point of `act`. When the automorphism group of `L/k` is finite, `A` is a finite
`S`-module. -/
theorem moduleFinite_fixedSubalgebra [Finite (L ≃ₐ[k] L)]
    (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (hact : ∀ σ (a : L) x, act σ (a • x) = σ a • act σ x)
    (S : Subalgebra k A) (hS : ∀ x, (∀ σ, act σ x = x) → x ∈ S) :
    Module.Finite S A := by
  let _ := MulSemiringAction.compHom A act
  have : SMulDistribClass (L ≃ₐ[k] L) L A := ⟨hact⟩
  have : Algebra.IsInvariant S A (L ≃ₐ[k] L) := ⟨fun x hx ↦ ⟨⟨x, hS x hx⟩, rfl⟩⟩
  -- The action is free on the spectrum: `algebraMap L A` is equivariant and the displacements
  -- of the faithful action on the field `L` generate the unit ideal.
  refine TauCeti.MulSemiringAction.moduleFinite (G := L ≃ₐ[k] L) fun σ hσ ↦
    Ideal.span_smul_sub_eq_top_of_isUnit_map (r := 1) (algebraMap L A)
      (fun τ b ↦ algebraMap.smul' τ b A) ?_ (by rw [map_one]; exact isUnit_one)
  rw [TauCeti.MulSemiringAction.span_range_smul_sub_eq_top_of_faithfulSMul hσ]
  exact Submodule.mem_top

end CommSemiring

variable {k L A : Type*} [Field k] [Field L] [Algebra k L]
variable [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]

/-- Let `A` be an `L`-algebra of finite type and let `act` be an action of `L ≃ₐ[k] L` on `A` by
`k`-algebra automorphisms, and let `S` be a `k`-subalgebra that contains every fixed point of
`act`. For a field extension `L/k` of finite type, `S` is of finite type over `k`. -/
theorem finiteType_fixedSubalgebra [Algebra.FiniteType k L]
    [Algebra.FiniteType L A] (act : (L ≃ₐ[k] L) →* (A ≃ₐ[k] A))
    (S : Subalgebra k A) (hS : ∀ x, (∀ σ, act σ x = x) → x ∈ S) :
    Algebra.FiniteType k S := by
  -- By Zariski's lemma `L/k` is finite, so its automorphism group is finite.
  have : Module.Finite k L := finite_of_finite_type_of_isJacobsonRing k L
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (R := k) (S := L) inferInstance
    inferInstance
  let _ := MulSemiringAction.compHom A act
  have : Algebra.IsInvariant S A (L ≃ₐ[k] L) := ⟨fun x hx ↦ ⟨⟨x, hS x hx⟩, rfl⟩⟩
  -- `A` is integral and of finite type, hence finite, over `S`.
  have : Algebra.IsIntegral S A := Algebra.IsInvariant.isIntegral S A (L ≃ₐ[k] L)
  have : Algebra.FiniteType S A := .of_restrictScalars_finiteType k S A
  have : Module.Finite S A := Algebra.IsIntegral.finite
  -- The Artin--Tate lemma.
  exact ⟨fg_of_fg_of_fg k S A Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩

end MonoidHom
