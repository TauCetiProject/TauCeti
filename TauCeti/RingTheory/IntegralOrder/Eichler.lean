/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Matrix
-- The standard order `TauCeti.M2O0 I` of `M₂(A)`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Lattice
-- `Matrix.GeneralLinearGroup.diagonal` is the diagonal conjugation carrying an order onto a
-- standard order.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
-- Clearing the denominators of a matrix over the fraction field.
import TauCeti.RingTheory.Localization.IntegerMultiple
-- Divisibility characterizes when a fraction lies in the coefficient ring.
public import TauCeti.RingTheory.Localization.FractionRing
-- Idempotents preserving the column span of a matrix, from a Smith normal form.
import TauCeti.LinearAlgebra.FreeModule.SmithSubquotient
-- A finitely generated submodule of the fraction field of a principal ideal domain is principal.
import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Eichler orders and their local form

An *Eichler order* in an algebra `E` is the intersection of two maximal orders, which may coincide
(`TauCeti.IntegralOrder.IsEichlerOrder`). Let `A` be a principal ideal domain with fraction field
`K`. The standard order of level `I`,

```text
O₀(I) = {(a b; c d) ∈ M₂(A) : c ∈ I},
```

is `TauCeti.M2O0 I`, a subalgebra of `M₂(A)`; its image in `M₂(K)` is an `A`-order there, still
written `O₀(I)`. This file proves the local form of Eichler orders: for an `A`-order `Λ` in `M₂(K)`
the following are equivalent.

1. `Λ` is an Eichler order.
2. `Λ` is a `GL₂(K)`-conjugate of `O₀(I)` for a nonzero ideal `I`.
3. `Λ` contains a `GL₂(K)`-conjugate of the two diagonal idempotents, equivalently of the diagonal
   subalgebra `A × A`.

Over a discrete valuation ring the nonzero ideals are the powers `𝔭^e` of the maximal ideal, which
gives the classical statement with the standard orders `O₀(𝔭^e)`.

**From 1 to 3.** A maximal order of `M_n(K)` is `g M_n(A) g⁻¹`, the stabilizer of the column
lattice `g Aⁿ` (`TauCeti.IntegralOrder.isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix`). For
two such lattices, conjugate the first to `Aⁿ` and scale the second into it; a Smith normal form
basis of `Aⁿ` adapted to the second lattice gives projections onto its basis lines preserving both
lattices. These are the conjugates of the diagonal idempotents. This step works for every `n`.

**From 3 to 2.** If `Λ` contains the diagonal idempotents `e₀₀` and `e₁₁`, then `eᵢᵢ x eⱼⱼ` picks
out the `(i, j)` entry of `x ∈ Λ`. The diagonal entries are integral over `A`, hence lie in `A`, and
the off-diagonal entries form finitely generated nonzero `A`-submodules `B` and `C` of `K`, which
are principal: `B = Aβ` and `C = Aγ`. Since `e₀₁ b · e₁₀ c = bc e₀₀` lies in `Λ`, the product `βγ`
lies in `A`, and conjugation by `diag(1, β)` carries `Λ` onto `O₀(βγ)`.

**From 2 to 1.** For `r ≠ 0`, `O₀(r) = M₂(A) ∩ d M₂(A) d⁻¹` with `d = diag(1, r)`. More
generally, for coprime `s` and `t`, `O₀(st)` is the intersection of the endomorphism rings of the
column lattices `A ⊕ sA` and `A ⊕ tA`.

**Uniqueness.** The maximal orders containing `O₀(I)` are the endomorphism rings of the column
lattices `A ⊕ sA` with `I ⊆ sA`, and two of them meet in `O₀(I)` exactly when they belong to
coprime `s` and `t` with `I = stA`. Over a local principal ideal domain one of `s` and `t` is then
a unit, so the two maximal orders meeting in `O₀(r)` are `M₂(A)` and `End(A ⊕ rA)`. Over a
discrete valuation ring `O₀(𝔭^e)` lies in exactly `e + 1` maximal orders, the
`End(A ⊕ 𝔭^c)` for `0 ≤ c ≤ e`; as this count is invariant under conjugation, the level `e` of
an Eichler order is unique.

## Main definitions

* `TauCeti.IntegralOrder.IsEichlerOrder F Λ`: `Λ` is the intersection of two maximal orders.

## Main results

* `TauCeti.IntegralOrder.isEichlerOrder_iff`: unfolds the definition.
* `TauCeti.IntegralOrder.IsMaximalOrder.isEichlerOrder_inf`: the intersection of two maximal orders
  is an Eichler order.
* `TauCeti.IntegralOrder.isEichlerOrder_map_iff`: algebra isomorphisms carry Eichler orders to
  Eichler orders.
* `TauCeti.IntegralOrder.IsEichlerOrder.isOrder`: over a noetherian ring with a fraction field, an
  Eichler order is an order.
* `TauCeti.IntegralOrder.IsEichlerOrder.exists_innerAut_single_mem`: over a principal ideal
  domain, an Eichler order of `M_n(K)` contains a conjugate of every diagonal idempotent.
* `TauCeti.IntegralOrder.map_M2O0_span_singleton_eq_inf`: `O₀(r) = M₂(A) ∩ d M₂(A) d⁻¹`.
* `TauCeti.IntegralOrder.isEichlerOrder_map_M2O0_span_singleton`: over an integrally closed
  domain, `O₀(r)` is an Eichler order for `r ≠ 0`.
* `TauCeti.IntegralOrder.IsOrder.isEichlerOrder_iff_exists_innerAut_single_mem`: an order of
  `M₂(K)` is Eichler exactly when it contains a conjugate of the diagonal idempotents.
* `TauCeti.IntegralOrder.isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0`: the Eichler
  orders of `M₂(K)` are the conjugates of the standard orders `O₀(I)`, `I ≠ 0`.
* `TauCeti.IntegralOrder.isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0_maximalIdeal_pow`:
  over a discrete valuation ring, they are the conjugates of the `O₀(𝔭^e)`.
* `TauCeti.IntegralOrder.mem_map_innerAut_diagonal_bot_matrix_iff`: the entries of the elements of
  `End(A ⊕ uA) = d M₂(A) d⁻¹`, `d = diag(1, u)`.
* `TauCeti.IntegralOrder.map_innerAut_diagonal_bot_matrix_eq_iff`: `End(A ⊕ sA) = End(A ⊕ tA)`
  exactly when `s` and `t` are associated.
* `TauCeti.IntegralOrder.map_M2O0_span_singleton_mul_eq_inf`: for coprime `s` and `t`,
  `O₀(st) = End(A ⊕ sA) ∩ End(A ⊕ tA)`.
* `TauCeti.IntegralOrder.isMaximalOrder_and_map_M2O0_le_iff`: over a principal ideal domain, the
  maximal orders containing `O₀(I)` are the `End(A ⊕ sA)` with `I ⊆ sA`.
* `TauCeti.IntegralOrder.isMaximalOrder_and_isMaximalOrder_and_inf_eq_map_M2O0_iff`: the pairs of
  maximal orders meeting in `O₀(I)`.
* `TauCeti.IntegralOrder.isMaximalOrder_and_isMaximalOrder_and_inf_eq_map_M2O0_span_singleton_iff`:
  over a local principal ideal domain, the only such pair for `O₀(r)` is `M₂(A)` and
  `End(A ⊕ rA)`.
* `TauCeti.IntegralOrder.natCard_isMaximalOrder_and_map_M2O0_maximalIdeal_pow_le`: over a discrete
  valuation ring, `O₀(𝔭^e)` lies in exactly `e + 1` maximal orders.
* `TauCeti.IntegralOrder.eq_of_map_innerAut_map_M2O0_maximalIdeal_pow_eq` and
  `TauCeti.IntegralOrder.IsEichlerOrder.existsUnique_eq_map_innerAut_map_M2O0_maximalIdeal_pow`:
  the level `e` of an Eichler order is unique.

## References

* J. Voight, *Quaternion algebras*, GTM 288, Definition 23.4.1 and Proposition 23.4.3.
  The equivalence in Proposition 23.4.3 uses only that the base ring is a principal ideal domain.
  Uniqueness of the pair of maximal orders holds over a local principal ideal domain; uniqueness
  of the level and the count of containing maximal orders hold over a discrete valuation ring.
-/

public section

open Matrix Matrix.GeneralLinearGroup Module

namespace TauCeti.IntegralOrder

section Definition

variable {R : Type*} (F : Type*) {E : Type*} [CommRing R] [CommRing F] [Ring E]
  [Algebra F E] [Algebra R E]

/-- An `R`-subalgebra `Λ` of an `F`-algebra `E` is an *Eichler order* if it is the intersection of
two maximal `R`-orders in `E`, which may coincide. -/
def IsEichlerOrder (Λ : Subalgebra R E) : Prop :=
  ∃ Λ₁ Λ₂ : Subalgebra R E, IsMaximalOrder F Λ₁ ∧ IsMaximalOrder F Λ₂ ∧ Λ₁ ⊓ Λ₂ = Λ

variable {F} {Λ : Subalgebra R E}

/-- `Λ` is an Eichler order exactly when it is the intersection of two maximal orders. -/
theorem isEichlerOrder_iff : IsEichlerOrder F Λ ↔
    ∃ Λ₁ Λ₂ : Subalgebra R E, IsMaximalOrder F Λ₁ ∧ IsMaximalOrder F Λ₂ ∧ Λ₁ ⊓ Λ₂ = Λ :=
  Iff.rfl

/-- The intersection of two maximal orders is an Eichler order. -/
theorem IsMaximalOrder.isEichlerOrder_inf {Λ₁ Λ₂ : Subalgebra R E} (h₁ : IsMaximalOrder F Λ₁)
    (h₂ : IsMaximalOrder F Λ₂) : IsEichlerOrder F (Λ₁ ⊓ Λ₂) :=
  ⟨Λ₁, Λ₂, h₁, h₂, rfl⟩

/-- A maximal order is an Eichler order, the intersection of itself with itself. -/
theorem IsMaximalOrder.isEichlerOrder (h : IsMaximalOrder F Λ) : IsEichlerOrder F Λ :=
  inf_idem Λ ▸ h.isEichlerOrder_inf h

variable [Algebra R F] [IsScalarTower R F E] {E' : Type*} [Ring E'] [Algebra F E'] [Algebra R E']
  [IsScalarTower R F E']

/-- An isomorphism of `F`-algebras carries Eichler orders to Eichler orders. -/
theorem IsEichlerOrder.map (h : IsEichlerOrder F Λ) (e : E ≃ₐ[F] E') :
    IsEichlerOrder F (Λ.map (e.restrictScalars R : E →ₐ[R] E')) := by
  obtain ⟨Λ₁, Λ₂, h₁, h₂, rfl⟩ := h
  exact ⟨_, _, (isMaximalOrder_map_iff e).2 h₁, (isMaximalOrder_map_iff e).2 h₂,
    (Algebra.map_inf _ e.injective _ _).symm⟩

/-- **Eichler orders are transported by isomorphisms.** For an isomorphism `e : E ≃ₐ[F] E'` of
`F`-algebras, the image of `Λ` under `e` is an Eichler order exactly when `Λ` is. -/
theorem isEichlerOrder_map_iff (e : E ≃ₐ[F] E') :
    IsEichlerOrder F (Λ.map (e.restrictScalars R : E →ₐ[R] E')) ↔ IsEichlerOrder F Λ := by
  refine ⟨fun h => ?_, fun h => h.map e⟩
  have hΛ : (Λ.map (e.restrictScalars R : E →ₐ[R] E')).map
      (e.symm.restrictScalars R : E' →ₐ[R] E) = Λ :=
    SetLike.ext fun x => by simp [Subalgebra.mem_map]
  exact hΛ ▸ h.map e.symm

end Definition

section Order

variable {R F E : Type*} [CommRing R] [IsNoetherianRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

/-- Over a noetherian ring with fraction field `F`, an Eichler order is an order. -/
theorem IsEichlerOrder.isOrder {Λ : Subalgebra R E} (h : IsEichlerOrder F Λ) : IsOrder F Λ := by
  obtain ⟨Λ₁, Λ₂, h₁, h₂, rfl⟩ := h
  exact h₁.isOrder.inf h₂.isOrder

end Order

section Diagonal

variable {A K : Type*} [CommRing A] [IsPrincipalIdealRing A] [Field K] [Algebra A K]
  [IsFractionRing A K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Two maximal orders share a conjugate of the diagonal.** Over a principal ideal domain `A`,
any two maximal orders `g₁ M_n(A) g₁⁻¹` and `g₂ M_n(A) g₂⁻¹` of `M_n(K)` both contain the conjugates
`P eᵢᵢ P⁻¹` of the diagonal idempotents, for a common `P ∈ GL_n(K)`. -/
theorem exists_innerAut_single_mem_inf_map_innerAut_bot_matrix (g₁ g₂ : GL n K) :
    ∃ P : GL n K, ∀ i, innerAut P (single i i 1) ∈
      (⊥ : Subalgebra A K).matrix.map
          ((innerAut g₁).restrictScalars A : Matrix n n K →ₐ[A] Matrix n n K) ⊓
        (⊥ : Subalgebra A K).matrix.map
          ((innerAut g₂).restrictScalars A : Matrix n n K →ₐ[A] Matrix n n K) := by
  have := IsDomain.of_faithfulSMul A K
  obtain ⟨h, rfl⟩ : ∃ h, g₂ = g₁ * h := ⟨g₁⁻¹ * g₂, by simp⟩
  -- clear the denominators of `h = g₁⁻¹ g₂`: `N = s h` has entries in `A`
  obtain ⟨⟨s, hs⟩, N, hN⟩ := TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors A)
    (h : Matrix n n K)
  have hs0 : algebraMap A K s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (nonZeroDivisors.ne_zero hs)
  rw [← algebraMap_smul K] at hN
  obtain ⟨U, hU⟩ := exists_forall_exists_mul_eq_mul_single_mul N
  refine ⟨g₁ * GeneralLinearGroup.map (algebraMap A K) U, fun i => ?_⟩
  obtain ⟨Y, hNY⟩ := hU i
  set p : Matrix n n A := (U : Matrix n n A) * single i i 1 * ((U⁻¹ : GL n A) : Matrix n n A)
  have hX : innerAut (g₁ * GeneralLinearGroup.map (algebraMap A K) U) (single i i 1) =
      (g₁ : Matrix n n K) * p.map (algebraMap A K) * (↑g₁⁻¹ : Matrix n n K) := by
    have hc (g : GL n A) : ((GeneralLinearGroup.map (algebraMap A K) g : GL n K) : Matrix n n K) =
        (g : Matrix n n A).map (algebraMap A K) := by
      ext k l
      rw [GeneralLinearGroup.map_apply, Matrix.map_apply]
    rw [innerAut_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← map_inv, hc, hc]
    simp [p, Matrix.map_mul, mul_assoc]
  have hbot (Z : Matrix n n A) : Z.map (algebraMap A K) ∈ (⊥ : Subalgebra A K).matrix :=
    fun k l => Algebra.mem_bot.2 ⟨Z k l, rfl⟩
  rw [hX]
  refine ⟨(mem_map_innerAut_iff _ _).2 ?_, (mem_map_innerAut_iff _ _).2 ?_⟩
  · simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using hbot p
  · -- `h⁻¹ p h = Y`, because `p (s h) = p N = N Y = (s h) Y`
    have hNY' : p.map (algebraMap A K) * N.map (algebraMap A K) =
        N.map (algebraMap A K) * Y.map (algebraMap A K) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hNY]
    have key : algebraMap A K s • ((↑h⁻¹ : Matrix n n K) * (p.map (algebraMap A K) * h)) =
        algebraMap A K s • Y.map (algebraMap A K) := by
      rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← hN, hNY', hN, Matrix.smul_mul,
        Matrix.mul_smul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [smul_right_injective _ hs0 key]
    exact hbot Y

/-- **Eichler orders contain a conjugate of the diagonal.** Over a principal ideal domain `A`, an
Eichler order of `M_n(K)` contains the conjugates `P eᵢᵢ P⁻¹` of the diagonal idempotents for some
`P ∈ GL_n(K)`, hence the conjugate `P Aⁿ P⁻¹` of the diagonal subalgebra. -/
theorem IsEichlerOrder.exists_innerAut_single_mem {Λ : Subalgebra A (Matrix n n K)}
    (h : IsEichlerOrder K Λ) : ∃ P : GL n K, ∀ i, innerAut P (single i i 1) ∈ Λ := by
  obtain ⟨Λ₁, Λ₂, h₁, h₂, rfl⟩ := h
  obtain ⟨g₁, rfl⟩ := isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix.1 h₁
  obtain ⟨g₂, rfl⟩ := isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix.1 h₂
  exact exists_innerAut_single_mem_inf_map_innerAut_bot_matrix g₁ g₂

/-- In an order containing the diagonal idempotents `eᵢᵢ`, the diagonal entries of every element
lie in `A`: `eᵢᵢ x eᵢᵢ + (1 - eᵢᵢ)` is a diagonal matrix in the order, so its entry `x i i` is
integral over `A`. -/
private theorem apply_self_mem_bot_of_single_mem {Λ : Subalgebra A (Matrix n n K)}
    (hΛ : IsOrder K Λ) (h : ∀ i, single i i (1 : K) ∈ Λ) {x : Matrix n n K} (hx : x ∈ Λ) (i : n) :
    x i i ∈ (⊥ : Subalgebra A K) := by
  have := IsDomain.of_faithfulSMul A K
  have hd : diagonalAlgHom A (Function.update 1 i (x i i)) ∈ Λ := by
    have : diagonalAlgHom A (Function.update 1 i (x i i)) =
        single i i 1 * x * single i i 1 + (1 - single i i 1) := by
      ext k l
      simp only [diagonalAlgHom_apply, single_mul_mul_single, one_mul, mul_one, Matrix.add_apply,
        Matrix.sub_apply, diagonal_apply, Matrix.one_apply, single_apply, Function.update_apply,
        Pi.one_apply]
      split_ifs <;> grind
    rw [this]
    exact Λ.add_mem (Λ.mul_mem (Λ.mul_mem (h i) hx) (h i)) (Λ.sub_mem Λ.one_mem (h i))
  have := ((isIntegral_algHom_iff _ Matrix.diagonal_injective).1 (hΛ.isIntegral hd)).map
    (Pi.evalAlgHom A (fun _ : n => K) i)
  rw [Pi.evalAlgHom_apply, Function.update_self] at this
  exact Algebra.mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 this)

/-- The `(i, j)` entries of the elements of an order of `M_n(K)` form a nonzero principal
`A`-submodule `Aβ` of `K`: it is finitely generated since the order is, and nonzero since the
order spans `M_n(K)`. -/
private theorem IsOrder.exists_map_entryLinearMap_eq_span {Λ : Subalgebra A (Matrix n n K)}
    (hΛ : IsOrder K Λ) (i j : n) : ∃ β : K, β ≠ 0 ∧
      (Subalgebra.toSubmodule Λ).map (entryLinearMap A K i j) = Submodule.span A {β} := by
  have := IsDomain.of_faithfulSMul A K
  set M := (Subalgebra.toSubmodule Λ).map (entryLinearMap A K i j)
  have hM : M ≠ ⊥ := by
    intro hM
    have hle : Submodule.span K (Λ : Set (Matrix n n K)) ≤
        LinearMap.ker (entryLinearMap K K i j) :=
      Submodule.span_le.2 fun x hx => by
        have : entryLinearMap A K i j x ∈ M := ⟨x, hx, rfl⟩
        rw [hM] at this
        simpa using this
    have := hle (hΛ.span_eq_top ▸ Submodule.mem_top (x := single i j 1))
    simp at this
  have : M.IsPrincipal := FractionalIdeal.isPrincipal
    (⟨M, FractionalIdeal.isFractional_of_fg ((Module.Finite.iff_fg.1 hΛ.finite).map _)⟩ :
      FractionalIdeal (nonZeroDivisors A) K)
  exact ⟨Submodule.IsPrincipal.generator M,
    (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero M).not.1 hM,
    (Submodule.IsPrincipal.span_singleton_generator M).symm⟩

end Diagonal

section Field

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- Conjugation by `d = diag(1, u)` scales the off-diagonal entries of a `2 × 2` matrix:
`d⁻¹ (a b; c e) d = (a, b u; u⁻¹ c, e)`. -/
private theorem diagGL_inv_mul_mul_diagGL_eq (u : Kˣ) (x : Matrix (Fin 2) (Fin 2) K) :
    (((GeneralLinearGroup.diagonal ![1, u])⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * x *
        GeneralLinearGroup.diagonal ![1, u] =
      !![x 0 0, x 0 1 * u; (u : K)⁻¹ * x 1 0, x 1 1] := by
  ext i j
  rw [coe_diagGL_inv_mul_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- A `2 × 2` matrix lies in `M₂(A)` exactly when its four entries lie in `A`. -/
private theorem mem_bot_matrix_iff_fin_two {x : Matrix (Fin 2) (Fin 2) K} :
    x ∈ (⊥ : Subalgebra A K).matrix ↔
      x 0 0 ∈ (⊥ : Subalgebra A K) ∧ x 0 1 ∈ (⊥ : Subalgebra A K) ∧
        x 1 0 ∈ (⊥ : Subalgebra A K) ∧ x 1 1 ∈ (⊥ : Subalgebra A K) := by
  rw [← SetLike.mem_coe, Subalgebra.coe_matrix]
  simp [AddSubmonoid.matrix, Set.mem_matrix, Fin.forall_fin_two, and_assoc, Algebra.mem_bot]

/-- **The endomorphism ring `End(A ⊕ uA)`.** A matrix of `M₂(K)` lies in `d M₂(A) d⁻¹`,
`d = diag(1, u)`, the endomorphism ring of the column lattice `A ⊕ uA`, exactly when its diagonal
entries lie in `A`, its upper-right entry lies in `u⁻¹A` and its lower-left entry lies in `uA`. -/
theorem mem_map_innerAut_diagonal_bot_matrix_iff (u : Kˣ) {x : Matrix (Fin 2) (Fin 2) K} :
    x ∈ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, u])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ↔
      x 0 0 ∈ (⊥ : Subalgebra A K) ∧ x 0 1 * u ∈ (⊥ : Subalgebra A K) ∧
        (u : K)⁻¹ * x 1 0 ∈ (⊥ : Subalgebra A K) ∧ x 1 1 ∈ (⊥ : Subalgebra A K) := by
  rw [mem_map_innerAut_iff, diagGL_inv_mul_mul_diagGL_eq, mem_bot_matrix_iff_fin_two]
  simp

/-- Conjugation by `diag(1, 1)` is the identity, so it fixes `M₂(A)`. -/
private theorem map_innerAut_diagonal_one_bot_matrix (h : algebraMap A K 1 ≠ 0) :
    (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ h])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (⊥ : Subalgebra A K).matrix := by
  ext x
  rw [mem_map_innerAut_diagonal_bot_matrix_iff, mem_bot_matrix_iff_fin_two]
  simp

/-- **`O₀(st)` for coprime `s` and `t`.** If `s` and `t` are coprime, the standard order
`O₀(st)` is the intersection `d_s M₂(A) d_s⁻¹ ∩ d_t M₂(A) d_t⁻¹` with `d_s = diag(1, s)` and
`d_t = diag(1, t)`, the intersection of the endomorphism rings of the column lattices `A ⊕ sA` and
`A ⊕ tA`. -/
theorem map_M2O0_span_singleton_mul_eq_inf {s t : A} (hs : algebraMap A K s ≠ 0)
    (ht : algebraMap A K t ≠ 0) (hst : IsCoprime s t) :
    (M2O0 (Ideal.span {s * t})).map (Algebra.ofId A K).mapMatrix =
      (⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ⊓
        (⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ ht])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨a, b, hab⟩ := hst
  have hab' : algebraMap A K a * algebraMap A K s + algebraMap A K b * algebraMap A K t = 1 := by
    simpa using congrArg (algebraMap A K) hab
  ext x
  rw [Algebra.mem_inf, mem_map_innerAut_diagonal_bot_matrix_iff,
    mem_map_innerAut_diagonal_bot_matrix_iff, mem_map_M2O0_iff]
  simp only [Units.val_mk0]
  constructor
  · rintro ⟨hx, c, hc, hcx⟩
    obtain ⟨h00, h01, -, h11⟩ := mem_bot_matrix_iff_fin_two.1 hx
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    rw [← hcx]
    refine ⟨⟨h00, Subalgebra.mul_mem _ h01 (Subalgebra.algebraMap_mem _ s),
      Algebra.mem_bot.2 ⟨d * t, ?_⟩, h11⟩, ⟨h00,
        Subalgebra.mul_mem _ h01 (Subalgebra.algebraMap_mem _ t),
        Algebra.mem_bot.2 ⟨d * s, ?_⟩, h11⟩⟩
    · simp only [map_mul, Algebra.linearMap_apply]
      field_simp
    · simp only [map_mul, Algebra.linearMap_apply]
      field_simp
  · rintro ⟨⟨h00, h01s, h10s, h11⟩, ⟨-, h01t, h10t, -⟩⟩
    obtain ⟨p, hp⟩ := Algebra.mem_bot.1 h01s
    obtain ⟨q, hq⟩ := Algebra.mem_bot.1 h01t
    obtain ⟨α, hα⟩ := Algebra.mem_bot.1 h10s
    obtain ⟨β, hβ⟩ := Algebra.mem_bot.1 h10t
    -- with `as + bt = 1`, write `x₀₁ = a (x₀₁ s) + b (x₀₁ t)` and `x₁₀ = st (a t⁻¹x₁₀ + b s⁻¹x₁₀)`
    have h10 : algebraMap A K ((a * β + b * α) * (s * t)) = x 1 0 := by
      simp only [map_add, map_mul, hα, hβ]
      field_simp
      linear_combination (x 1 0) * hab'
    refine ⟨mem_bot_matrix_iff_fin_two.2 ⟨h00, Algebra.mem_bot.2 ⟨a * p + b * q, ?_⟩,
      Algebra.mem_bot.2 ⟨_, h10⟩, h11⟩, _, Ideal.mem_span_singleton'.2 ⟨_, rfl⟩, h10⟩
    · simp only [map_add, map_mul, hp, hq]
      linear_combination (x 0 1) * hab'

/-- **`O₀(r)` is the intersection of two conjugates of `M₂(A)`.** For `r ≠ 0` the standard order
`O₀(r)` is `M₂(A) ∩ d M₂(A) d⁻¹` with `d = diag(1, r)`, the intersection of the endomorphism rings
of the column lattices `A ⊕ A` and `A ⊕ rA`. -/
theorem map_M2O0_span_singleton_eq_inf {r : A} (hr : algebraMap A K r ≠ 0) :
    (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix =
      (⊥ : Subalgebra A K).matrix ⊓ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hr])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  have h1 : algebraMap A K 1 ≠ 0 := by simp
  have := map_M2O0_span_singleton_mul_eq_inf h1 hr isCoprime_one_left
  rwa [one_mul, map_innerAut_diagonal_one_bot_matrix] at this

/-- Conjugation by `diag(1, β)`, `β ≠ 0`, carries the matrices `(a b; c d)` with `a, d ∈ A`,
`b ∈ Aβ` and `c ∈ Aγ` onto `O₀(r)`, where `r = βγ`. -/
private theorem mem_map_M2O0_diagGL_conj_iff {β γ : K} (hβ : β ≠ 0) {r : A}
    (hr : algebraMap A K r = β * γ) (x : Matrix (Fin 2) (Fin 2) K) :
    (((GeneralLinearGroup.diagonal ![1, (Units.mk0 β hβ)⁻¹])⁻¹ : GL (Fin 2) K) : Matrix (Fin 2)
        (Fin 2) K) * x *
        (GeneralLinearGroup.diagonal ![1, (Units.mk0 β hβ)⁻¹] : GL (Fin 2) K) ∈
          (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix ↔
      x 0 0 ∈ (⊥ : Subalgebra A K) ∧ x 1 1 ∈ (⊥ : Subalgebra A K) ∧
        x 0 1 ∈ Submodule.span A {β} ∧ x 1 0 ∈ Submodule.span A {γ} := by
  -- the upper-right entry: `b ∈ Aβ` iff `b β⁻¹ ∈ A`
  have e1 : x 0 1 ∈ Submodule.span A {β} ↔ x 0 1 * β⁻¹ ∈ (⊥ : Subalgebra A K) := by
    rw [Submodule.mem_span_singleton, Algebra.mem_bot, Set.mem_range]
    refine exists_congr fun a => ?_
    rw [Algebra.smul_def, eq_mul_inv_iff_mul_eq₀ hβ]
  -- the lower-left entry: `c ∈ Aγ` iff `β c ∈ Aβγ`
  have e2 : x 1 0 ∈ Submodule.span A {γ} ↔
      β * x 1 0 ∈ Submodule.map (Algebra.linearMap A K) (Ideal.span {r}) := by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a * r, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩, ?_⟩
      rw [Algebra.linearMap_apply, map_mul, hr, ← ha, Algebra.smul_def]
      ring
    · rintro ⟨c, hc, hcx⟩
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
      refine ⟨a, mul_left_cancel₀ hβ ?_⟩
      rw [Algebra.linearMap_apply, map_mul, hr] at hcx
      rw [← hcx, Algebra.smul_def]
      ring
  rw [diagGL_inv_mul_mul_diagGL_eq, mem_map_M2O0_iff, mem_bot_matrix_iff_fin_two]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, Fin.isValue, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  rw [e1, e2]
  exact ⟨fun ⟨⟨h00, h01, _, h11⟩, h10⟩ => ⟨h00, h11, h01, h10⟩,
    fun ⟨h00, h11, h01, h10⟩ => ⟨⟨h00, h01, Algebra.mem_bot.2 (by
      obtain ⟨c, -, hc⟩ := h10
      exact ⟨c, hc⟩), h11⟩, h10⟩⟩

/-- `d_s M₂(A) d_s⁻¹ ≤ d_t M₂(A) d_t⁻¹` for associated `s` and `t`, where `d_s = diag(1, s)`. -/
private theorem map_innerAut_diagonal_bot_matrix_le_of_associated {s t : A}
    (hs : algebraMap A K s ≠ 0) (ht : algebraMap A K t ≠ 0) (h : Associated s t) :
    (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ≤
      (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ ht])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨u, rfl⟩ := h
  intro x hx
  rw [mem_map_innerAut_diagonal_bot_matrix_iff] at hx ⊢
  obtain ⟨h00, h01, h10, h11⟩ := hx
  simp only [Units.val_mk0] at h01 h10 ⊢
  refine ⟨h00, ?_, ?_, h11⟩
  · rw [map_mul, ← mul_assoc]
    exact Subalgebra.mul_mem _ h01 (Subalgebra.algebraMap_mem _ _)
  · have : (algebraMap A K (s * u))⁻¹ * x 1 0 =
        (algebraMap A K s)⁻¹ * x 1 0 * algebraMap A K ↑u⁻¹ := by
      rw [map_units_inv, map_mul]
      ring
    rw [this]
    exact Subalgebra.mul_mem _ h10 (Subalgebra.algebraMap_mem _ _)

variable [IsFractionRing A K]

/-- `c e₁₀` lies in `d M₂(A) d⁻¹`, `d = diag(1, s)`, exactly when `s ∣ c`. -/
private theorem single_one_zero_mem_map_innerAut_diagonal_bot_matrix_iff {s : A}
    (hs : algebraMap A K s ≠ 0) (c : A) :
    single 1 0 (algebraMap A K c) ∈ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ↔ s ∣ c := by
  rw [mem_map_innerAut_diagonal_bot_matrix_iff, Units.val_mk0,
    ← TauCeti.IsFractionRing.inv_mul_mem_bot_iff_dvd hs]
  simp

/-- `c e₁₀` lies in `O₀(I)` exactly when `c ∈ I`. -/
private theorem single_one_zero_mem_map_M2O0_iff {I : Ideal A} (c : A) :
    single 1 0 (algebraMap A K c) ∈ (M2O0 I).map (Algebra.ofId A K).mapMatrix ↔ c ∈ I := by
  rw [mem_map_M2O0_iff, mem_bot_matrix_iff_fin_two]
  simp only [single_apply_same, ne_eq, zero_ne_one, not_false_eq_true, single_apply_of_row_ne,
    one_ne_zero, single_apply_of_col_ne, Subalgebra.zero_mem, Subalgebra.algebraMap_mem,
    true_and, Submodule.mem_map, Algebra.linearMap_apply,
    (IsFractionRing.injective A K).eq_iff, exists_eq_right]

/-- **The endomorphism rings `End(A ⊕ sA)` up to units.** For nonzero `s` and `t`, the rings
`d_s M₂(A) d_s⁻¹` and `d_t M₂(A) d_t⁻¹` of `M₂(K)`, with `d_s = diag(1, s)` and `d_t = diag(1, t)`,
coincide exactly when `s` and `t` are associated. -/
theorem map_innerAut_diagonal_bot_matrix_eq_iff {s t : A} (hs : algebraMap A K s ≠ 0)
    (ht : algebraMap A K t ≠ 0) :
    (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ ht])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ↔ Associated s t := by
  have := IsDomain.of_faithfulSMul A K
  refine ⟨fun h => associated_of_dvd_dvd ?_ ?_, fun h => le_antisymm
    (map_innerAut_diagonal_bot_matrix_le_of_associated hs ht h)
    (map_innerAut_diagonal_bot_matrix_le_of_associated ht hs h.symm)⟩
  · rw [← single_one_zero_mem_map_innerAut_diagonal_bot_matrix_iff hs, h,
      single_one_zero_mem_map_innerAut_diagonal_bot_matrix_iff]
  · rw [← single_one_zero_mem_map_innerAut_diagonal_bot_matrix_iff ht, ← h,
      single_one_zero_mem_map_innerAut_diagonal_bot_matrix_iff]

variable [IsIntegrallyClosed A]

/-- **The standard orders are Eichler orders.** Over an integrally closed domain, `O₀(r)` is the
intersection of the maximal orders `M₂(A)` and `d M₂(A) d⁻¹`, `d = diag(1, r)`, for `r ≠ 0`. -/
theorem isEichlerOrder_map_M2O0_span_singleton {r : A} (hr : r ≠ 0) :
    IsEichlerOrder K ((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix :
      Subalgebra A (Matrix (Fin 2) (Fin 2) K)) := by
  have hr' : algebraMap A K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hr
  rw [map_M2O0_span_singleton_eq_inf hr']
  exact isMaximalOrder_bot_matrix.isEichlerOrder_inf
    ((isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix)

end Field

section TwoByTwo

variable {A K : Type*} [CommRing A] [IsPrincipalIdealRing A] [Field K] [Algebra A K]
  [IsFractionRing A K] {Λ : Subalgebra A (Matrix (Fin 2) (Fin 2) K)}

/-- **The standard orders are Eichler orders.** Over a principal ideal domain, `O₀(I)` is an
Eichler order for every nonzero ideal `I`. -/
theorem isEichlerOrder_map_M2O0 {I : Ideal A} (hI : I ≠ ⊥) :
    IsEichlerOrder K
      ((M2O0 I).map (Algebra.ofId A K).mapMatrix : Subalgebra A (Matrix (Fin 2) (Fin 2) K)) := by
  have := IsDomain.of_faithfulSMul A K
  obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  exact isEichlerOrder_map_M2O0_span_singleton fun hr => hI (by simp [hr])

/-- An order of `M₂(K)` containing `e₀₀` and `e₁₁` consists of the matrices `(a b; c d)` with
`a, d ∈ A`, `b ∈ Aβ` and `c ∈ Aγ`, for some nonzero `β, γ ∈ K` with `βγ ∈ A`. -/
private theorem IsOrder.exists_forall_mem_iff_of_single_mem (hΛ : IsOrder K Λ)
    (h : ∀ i, single i i (1 : K) ∈ Λ) :
    ∃ β γ : K, β ≠ 0 ∧ γ ≠ 0 ∧ (∃ r : A, algebraMap A K r = β * γ) ∧
      ∀ x : Matrix (Fin 2) (Fin 2) K, x ∈ Λ ↔ x 0 0 ∈ (⊥ : Subalgebra A K) ∧
        x 1 1 ∈ (⊥ : Subalgebra A K) ∧ x 0 1 ∈ Submodule.span A {β} ∧
          x 1 0 ∈ Submodule.span A {γ} := by
  obtain ⟨β, hβ, hB⟩ := hΛ.exists_map_entryLinearMap_eq_span 0 1
  obtain ⟨γ, hγ, hC⟩ := hΛ.exists_map_entryLinearMap_eq_span 1 0
  -- `eᵢᵢ y eⱼⱼ = y i j eᵢⱼ`, so `Λ` contains `c eᵢⱼ` for every `(i, j)` entry `c` of its elements
  have hoff {i j : Fin 2} {c : K}
      (hc : c ∈ (Subalgebra.toSubmodule Λ).map (entryLinearMap A K i j)) : single i j c ∈ Λ := by
    obtain ⟨y, hy, rfl⟩ := hc
    simpa [single_mul_mul_single] using Λ.mul_mem (Λ.mul_mem (h i) hy) (h j)
  have hon {i : Fin 2} {c : K} (hc : c ∈ (⊥ : Subalgebra A K)) : single i i c ∈ Λ := by
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hc
    have := Λ.smul_mem (h i) a
    rwa [smul_single, Algebra.smul_def, mul_one] at this
  refine ⟨β, γ, hβ, hγ, ?_, fun x => ?_⟩
  · -- `e₀₁ β · e₁₀ γ = βγ e₀₀`, so `βγ` lies in `A`
    have h01 : single 0 1 β ∈ Λ := hoff (hB ▸ Submodule.mem_span_singleton_self β)
    have h10 : single 1 0 γ ∈ Λ := hoff (hC ▸ Submodule.mem_span_singleton_self γ)
    apply Algebra.mem_bot.1
    simpa using apply_self_mem_bot_of_single_mem hΛ h (Λ.mul_mem h01 h10) 0
  · rw [← hB, ← hC]
    refine ⟨fun hx => ⟨apply_self_mem_bot_of_single_mem hΛ h hx 0,
      apply_self_mem_bot_of_single_mem hΛ h hx 1, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩,
      fun ⟨h00, h11, h01, h10⟩ => ?_⟩
    rw [matrix_eq_sum_single x]
    simp only [Fin.sum_univ_two]
    exact add_mem (add_mem (hon h00) (hoff h01)) (add_mem (hoff h10) (hon h11))

/-- **Orders containing the diagonal idempotents.** Over a principal ideal domain, an order of
`M₂(K)` containing `e₀₀` and `e₁₁` is a conjugate `g O₀(I) g⁻¹` of a standard order, for a nonzero
ideal `I` and some `g ∈ GL₂(K)`. -/
theorem IsOrder.exists_eq_map_innerAut_map_M2O0_of_single_mem (hΛ : IsOrder K Λ)
    (h : ∀ i, single i i (1 : K) ∈ Λ) :
    ∃ (g : GL (Fin 2) K) (I : Ideal A), I ≠ ⊥ ∧
      Λ = ((M2O0 I).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨β, γ, hβ, hγ, ⟨r, hr⟩, hmem⟩ := hΛ.exists_forall_mem_iff_of_single_mem h
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hβ hγ (by simpa using hr.symm)
  -- conjugation by `diag(1, β)` carries `Λ` onto `O₀(r)`, `r = βγ`
  refine ⟨GeneralLinearGroup.diagonal ![1, (Units.mk0 β hβ)⁻¹], Ideal.span {r},
      by simpa using hr0, ?_⟩
  ext x
  rw [mem_map_innerAut_iff, mem_map_M2O0_diagGL_conj_iff hβ hr, hmem]

/-- **Orders containing a conjugate of the diagonal.** Over a principal ideal domain, an order of
`M₂(K)` containing the conjugates `P eᵢᵢ P⁻¹` of the diagonal idempotents is a conjugate of a
standard order `O₀(I)`, `I ≠ 0`. -/
theorem IsOrder.exists_eq_map_innerAut_map_M2O0_of_innerAut_single_mem (hΛ : IsOrder K Λ)
    {P : GL (Fin 2) K} (h : ∀ i, innerAut P (single i i 1) ∈ Λ) :
    ∃ (g : GL (Fin 2) K) (I : Ideal A), I ≠ ⊥ ∧
      Λ = ((M2O0 I).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  -- conjugate by `P⁻¹` to move the idempotents to the diagonal
  set Λ' := Λ.map
    ((innerAut P⁻¹).restrictScalars A : Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)
  have h' (i : Fin 2) : single i i (1 : K) ∈ Λ' := by
    rw [mem_map_innerAut_iff, inv_inv, ← innerAut_apply]
    exact h i
  obtain ⟨g, I, hI, hg⟩ :=
    ((isOrder_map_iff _).2 hΛ).exists_eq_map_innerAut_map_M2O0_of_single_mem h'
  refine ⟨P * g, I, hI, ?_⟩
  rw [← map_map_innerAut, ← hg]
  ext x
  rw [mem_map_innerAut_iff, mem_map_innerAut_iff, inv_inv]
  simp only [← mul_assoc, Units.mul_inv, one_mul]
  simp only [mul_assoc, Units.mul_inv, mul_one]

/-- **The local form of Eichler orders, idempotent version.** Over a principal ideal domain `A`
with fraction field `K`, an `A`-order of `M₂(K)` is an Eichler order exactly when it contains a
`GL₂(K)`-conjugate `P eᵢᵢ P⁻¹` of the two diagonal idempotents, that is, a conjugate of the
diagonal subalgebra `A × A`. -/
theorem IsOrder.isEichlerOrder_iff_exists_innerAut_single_mem (hΛ : IsOrder K Λ) :
    IsEichlerOrder K Λ ↔ ∃ P : GL (Fin 2) K, ∀ i, innerAut P (single i i 1) ∈ Λ := by
  refine ⟨IsEichlerOrder.exists_innerAut_single_mem, fun ⟨P, h⟩ => ?_⟩
  obtain ⟨g, I, hI, rfl⟩ := hΛ.exists_eq_map_innerAut_map_M2O0_of_innerAut_single_mem h
  exact (isEichlerOrder_map_M2O0 hI).map (innerAut g)

/-- **The local form of Eichler orders.** Over a principal ideal domain `A` with fraction field
`K`, the Eichler orders of `M₂(K)` are exactly the `GL₂(K)`-conjugates `g O₀(I) g⁻¹` of the
standard orders `O₀(I) = {(a b; c d) ∈ M₂(A) : c ∈ I}` of nonzero level `I`. -/
theorem isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0 :
    IsEichlerOrder K Λ ↔ ∃ (g : GL (Fin 2) K) (I : Ideal A), I ≠ ⊥ ∧
      Λ = ((M2O0 I).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  have := IsDomain.of_faithfulSMul A K
  refine ⟨fun h => ?_, fun ⟨g, I, hI, h⟩ => h ▸ (isEichlerOrder_map_M2O0 hI).map _⟩
  obtain ⟨P, hP⟩ := h.exists_innerAut_single_mem
  exact h.isOrder.exists_eq_map_innerAut_map_M2O0_of_innerAut_single_mem hP

/-- **The maximal orders containing `O₀(I)`.** Over a principal ideal domain, the maximal orders
of `M₂(K)` containing the standard order `O₀(I)` are the conjugates `d M₂(A) d⁻¹`, `d = diag(1, s)`,
for the nonzero `s ∈ A` with `I ⊆ sA`: the endomorphism rings of the column lattices `A ⊕ sA`
containing `A ⊕ I`. -/
theorem isMaximalOrder_and_map_M2O0_le_iff {I : Ideal A} :
    IsMaximalOrder K Λ ∧ (M2O0 I).map (Algebra.ofId A K).mapMatrix ≤ Λ ↔
      ∃ (s : A) (hs : algebraMap A K s ≠ 0), I ≤ Ideal.span {s} ∧
        Λ = (⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  have := IsDomain.of_faithfulSMul A K
  constructor
  · rintro ⟨hmax, hle⟩
    -- `O₀(I)` contains `e₀₀`, `e₁₁` and `e₀₁`
    have hle' {y : Matrix (Fin 2) (Fin 2) K} (hy : y ∈ (⊥ : Subalgebra A K).matrix)
        (h10 : y 1 0 = 0) : y ∈ Λ :=
      hle (mem_map_M2O0_iff.2 ⟨hy, 0, I.zero_mem, by simp [h10]⟩)
    have hsingle {i j : Fin 2} (hij : ¬(i = 1 ∧ j = 0)) : single i j (1 : K) ∈ Λ :=
      hle' (mem_bot_matrix_iff_fin_two.2 (by
        fin_cases i <;> fin_cases j <;> simp)) (by grind)
    obtain ⟨β, γ, -, -, ⟨r, hr⟩, hΛ⟩ :=
      hmax.isOrder.exists_forall_mem_iff_of_single_mem fun i => hsingle (by grind)
    -- `e₀₁ ∈ Λ`, so `1 ∈ Aβ`: `β⁻¹ = s` lies in `A`
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
      ((hΛ _).1 (hsingle (i := 0) (j := 1) (by simp))).2.2.1
    simp only [single_apply_same, Algebra.smul_def] at hs
    have hs0 : algebraMap A K s ≠ 0 := left_ne_zero_of_mul_eq_one hs
    have hβ : β = (algebraMap A K s)⁻¹ := eq_inv_of_mul_eq_one_right hs
    -- `Λ ⊆ d M₂(A) d⁻¹`, hence equality by maximality
    have hΛle : Λ ≤ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs0])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := fun x hx => by
      obtain ⟨h00, h11, h01, h10⟩ := (hΛ x).1 hx
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h01
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h10
      rw [mem_map_innerAut_diagonal_bot_matrix_iff, Units.val_mk0]
      refine ⟨h00, Algebra.mem_bot.2 ⟨b, ?_⟩, Algebra.mem_bot.2 ⟨c * r, ?_⟩, h11⟩
      · rw [← hb, Algebra.smul_def, hβ]
        field_simp
      · rw [← hc, Algebra.smul_def, map_mul, hr, hβ]
        ring
    have heq := hmax.eq_of_le
      ((isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix).isOrder hΛle
    refine ⟨s, hs0, fun c hc => ?_, heq⟩
    rw [Ideal.mem_span_singleton, ← single_one_zero_mem_map_innerAut_diagonal_bot_matrix_iff hs0,
      ← heq]
    exact hle ((single_one_zero_mem_map_M2O0_iff c).2 hc)
  · rintro ⟨s, hs, hI, rfl⟩
    refine ⟨(isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix, fun x hx => ?_⟩
    obtain ⟨hx, c, hc, hcx⟩ := mem_map_M2O0_iff.1 hx
    obtain ⟨h00, h01, -, h11⟩ := mem_bot_matrix_iff_fin_two.1 hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hI hc)
    rw [mem_map_innerAut_diagonal_bot_matrix_iff, Units.val_mk0]
    refine ⟨h00, Subalgebra.mul_mem _ h01 (Subalgebra.algebraMap_mem _ s),
      Algebra.mem_bot.2 ⟨a, ?_⟩, h11⟩
    rw [← hcx, ← ha, Algebra.linearMap_apply, map_mul]
    field_simp

/-- **The pairs of maximal orders meeting in `O₀(I)`.** Over a principal ideal domain, two
maximal orders of `M₂(K)` meet in the standard order `O₀(I)` exactly when they are
`d_s M₂(A) d_s⁻¹` and `d_t M₂(A) d_t⁻¹`, with `d_s = diag(1, s)` and `d_t = diag(1, t)`, for
coprime `s` and `t` with `I = stA`. -/
theorem isMaximalOrder_and_isMaximalOrder_and_inf_eq_map_M2O0_iff {I : Ideal A}
    {Λ₁ Λ₂ : Subalgebra A (Matrix (Fin 2) (Fin 2) K)} :
    IsMaximalOrder K Λ₁ ∧ IsMaximalOrder K Λ₂ ∧
        Λ₁ ⊓ Λ₂ = (M2O0 I).map (Algebra.ofId A K).mapMatrix ↔
      ∃ (s t : A) (hs : algebraMap A K s ≠ 0) (ht : algebraMap A K t ≠ 0), IsCoprime s t ∧
        Ideal.span {s * t} = I ∧
        Λ₁ = (⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hs])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ∧
        Λ₂ = (⊥ : Subalgebra A K).matrix.map
          ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ ht])).restrictScalars A :
            Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  have := IsDomain.of_faithfulSMul A K
  constructor
  · rintro ⟨h₁, h₂, hinf⟩
    obtain ⟨s, hs, -, rfl⟩ := isMaximalOrder_and_map_M2O0_le_iff.1 ⟨h₁, hinf ▸ inf_le_left⟩
    obtain ⟨t, ht, -, rfl⟩ := isMaximalOrder_and_map_M2O0_le_iff.1 ⟨h₂, hinf ▸ inf_le_right⟩
    -- a common divisor `d` of `s` and `t` gives `d⁻¹ e₀₁ ∈ O₀(I)`, so `d` is a unit
    have hst : IsCoprime s t := by
      refine IsRelPrime.isCoprime fun d hds hdt => ?_
      obtain ⟨a, rfl⟩ := hds
      obtain ⟨b, rfl⟩ := hdt
      have hd : algebraMap A K d ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hs)
      have hmem : single 0 1 (algebraMap A K d)⁻¹ ∈
          (M2O0 I).map (Algebra.ofId A K).mapMatrix := by
        rw [← hinf, Algebra.mem_inf, mem_map_innerAut_diagonal_bot_matrix_iff,
          mem_map_innerAut_diagonal_bot_matrix_iff]
        simp [hd]
      obtain ⟨e, he⟩ := Algebra.mem_bot.1
        (mem_bot_matrix_iff_fin_two.1 (mem_map_M2O0_iff.1 hmem).1).2.1
      refine IsUnit.of_mul_eq_one e (IsFractionRing.injective A K ?_)
      simp only [single_apply_same] at he
      rw [map_mul, he, map_one, mul_inv_cancel₀ hd]
    refine ⟨s, t, hs, ht, hst, ?_, rfl, rfl⟩
    -- `O₀(stA) = O₀(I)`, and `O₀(J)` determines `J`
    rw [← map_M2O0_span_singleton_mul_eq_inf hs ht hst] at hinf
    ext c
    rw [← single_one_zero_mem_map_M2O0_iff (K := K), hinf, single_one_zero_mem_map_M2O0_iff]
  · rintro ⟨s, t, hs, ht, hst, rfl, rfl, rfl⟩
    exact ⟨(isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix,
      (isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix,
      (map_M2O0_span_singleton_mul_eq_inf hs ht hst).symm⟩

/-- **The two maximal orders above `O₀(r)` over a local ring.** Over a local principal ideal
domain, such as a discrete valuation ring, the only pair of maximal orders of `M₂(K)` meeting in
the standard order `O₀(r)`, `r ≠ 0`, is `M₂(A)` and `d M₂(A) d⁻¹` with `d = diag(1, r)`: the
endomorphism rings of the column lattices `A²` and `A ⊕ rA`. -/
theorem isMaximalOrder_and_isMaximalOrder_and_inf_eq_map_M2O0_span_singleton_iff
    [IsLocalRing A] {r : A} (hr : algebraMap A K r ≠ 0)
    {Λ₁ Λ₂ : Subalgebra A (Matrix (Fin 2) (Fin 2) K)} :
    IsMaximalOrder K Λ₁ ∧ IsMaximalOrder K Λ₂ ∧
        Λ₁ ⊓ Λ₂ = (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix ↔
      Λ₁ = (⊥ : Subalgebra A K).matrix ∧
          Λ₂ = (⊥ : Subalgebra A K).matrix.map
            ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hr])).restrictScalars A :
              Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ∨
        Λ₁ = (⊥ : Subalgebra A K).matrix.map
            ((innerAut (GeneralLinearGroup.diagonal ![1, Units.mk0 _ hr])).restrictScalars A :
              Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) ∧
          Λ₂ = (⊥ : Subalgebra A K).matrix := by
  have := IsDomain.of_faithfulSMul A K
  have h1 : algebraMap A K 1 ≠ 0 := by simp
  rw [isMaximalOrder_and_isMaximalOrder_and_inf_eq_map_M2O0_iff]
  constructor
  · rintro ⟨s, t, hs, ht, ⟨a, b, hab⟩, hst, rfl, rfl⟩
    have hassoc : Associated (s * t) r := Ideal.span_singleton_eq_span_singleton.1 hst
    -- in a local ring one of two coprime elements is a unit
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with h | h
    · have hs' := isUnit_of_mul_isUnit_right h
      exact Or.inl ⟨((map_innerAut_diagonal_bot_matrix_eq_iff hs h1).2
          (associated_one_iff_isUnit.2 hs')).trans (map_innerAut_diagonal_one_bot_matrix h1),
        (map_innerAut_diagonal_bot_matrix_eq_iff ht hr).2
          ((associated_unit_mul_left t s hs').symm.trans hassoc)⟩
    · have ht' := isUnit_of_mul_isUnit_right h
      exact Or.inr ⟨(map_innerAut_diagonal_bot_matrix_eq_iff hs hr).2
          ((associated_mul_unit_left s t ht').symm.trans hassoc),
        ((map_innerAut_diagonal_bot_matrix_eq_iff ht h1).2
          (associated_one_iff_isUnit.2 ht')).trans (map_innerAut_diagonal_one_bot_matrix h1)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, r, h1, hr, isCoprime_one_left, by rw [one_mul],
        (map_innerAut_diagonal_one_bot_matrix h1).symm, rfl⟩
    · exact ⟨r, 1, hr, h1, isCoprime_one_right, by rw [mul_one], rfl,
        (map_innerAut_diagonal_one_bot_matrix h1).symm⟩

end TwoByTwo

section DiscreteValuationRing

variable {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
  [Algebra A K] [IsFractionRing A K] {Λ : Subalgebra A (Matrix (Fin 2) (Fin 2) K)}

open _root_.IsLocalRing in
/-- **The local form of Eichler orders over a discrete valuation ring.** Over a discrete valuation
ring `A` with maximal ideal `𝔭` and fraction field `K`, the Eichler orders of `M₂(K)` are exactly
the `GL₂(K)`-conjugates of the standard orders `O₀(𝔭^e) = {(a b; c d) ∈ M₂(A) : c ∈ 𝔭^e}`,
`e ≥ 0`. -/
theorem isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0_maximalIdeal_pow :
    IsEichlerOrder K Λ ↔ ∃ (g : GL (Fin 2) K) (e : ℕ),
      Λ = ((M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  -- the nonzero ideals are the powers of the maximal ideal
  have key (I : Ideal A) : I ≠ ⊥ ↔ ∃ e : ℕ, I = maximalIdeal A ^ e := by
    refine ⟨fun hI => ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
      exact ⟨e, by rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]⟩
    · rintro ⟨e, rfl⟩
      exact pow_ne_zero e (IsDiscreteValuationRing.not_a_field A)
  rw [isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0]
  constructor
  · rintro ⟨g, I, hI, rfl⟩
    obtain ⟨e, rfl⟩ := (key I).1 hI
    exact ⟨g, e, rfl⟩
  · rintro ⟨g, e, rfl⟩
    exact ⟨g, _, (key _).2 ⟨e, rfl⟩, rfl⟩

open _root_.IsLocalRing in
/-- **The number of maximal orders containing `O₀(𝔭^e)`.** Over a discrete valuation ring `A`
with maximal ideal `𝔭`, the standard order `O₀(𝔭^e)` lies in exactly `e + 1` maximal orders of
`M₂(K)`. By `TauCeti.IntegralOrder.isMaximalOrder_and_map_M2O0_le_iff` these are the endomorphism
rings of the column lattices `A ⊕ 𝔭^c` for `0 ≤ c ≤ e`. -/
theorem natCard_isMaximalOrder_and_map_M2O0_maximalIdeal_pow_le (e : ℕ) :
    Nat.card {Γ : Subalgebra A (Matrix (Fin 2) (Fin 2) K) // IsMaximalOrder K Γ ∧
      (M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix ≤ Γ} = e + 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hpow (c : ℕ) : algebraMap A K (ϖ ^ c) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (pow_ne_zero c hϖ.ne_zero)
  have hdvd {c d : ℕ} : ϖ ^ c ∣ ϖ ^ d ↔ c ≤ d := pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit
  have hle (s : A) : maximalIdeal A ^ e ≤ Ideal.span {s} ↔ s ∣ ϖ ^ e := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
  -- `c ↦ End(A ⊕ 𝔭^c)` is a bijection from `{0, …, e}`
  let f : Fin (e + 1) → {Γ : Subalgebra A (Matrix (Fin 2) (Fin 2) K) // IsMaximalOrder K Γ ∧
      (M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix ≤ Γ} := fun c =>
    ⟨_, isMaximalOrder_and_map_M2O0_le_iff.2
      ⟨ϖ ^ (c : ℕ), hpow c, (hle _).2 (hdvd.2 (Nat.lt_succ_iff.1 c.isLt)), rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun ⟨Γ, hΓ⟩ => ?_⟩
    · have := (map_innerAut_diagonal_bot_matrix_eq_iff (hpow a) (hpow b)).1
        (congrArg Subtype.val hab)
      exact Fin.ext (le_antisymm (hdvd.1 this.dvd) (hdvd.1 this.symm.dvd))
    · obtain ⟨s, hs, hI, rfl⟩ := isMaximalOrder_and_map_M2O0_le_iff.1 hΓ
      have hs0 : s ≠ 0 := fun h => hs (by simp [h])
      obtain ⟨c, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 hϖ
      have hu := associated_unit_mul_left (ϖ ^ c) _ u.isUnit
      refine ⟨⟨c, Nat.lt_succ_of_le (hdvd.1 (hu.symm.dvd.trans ((hle _).1 hI)))⟩,
        Subtype.ext ?_⟩
      exact (map_innerAut_diagonal_bot_matrix_eq_iff (hpow c) hs).2 hu.symm
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

open _root_.IsLocalRing in
/-- **The level of an Eichler order is unique.** Over a discrete valuation ring with maximal ideal
`𝔭`, if the `GL₂(K)`-conjugates `g O₀(𝔭^e) g⁻¹` and `h O₀(𝔭^f) h⁻¹` of two standard orders
coincide, then `e = f`. -/
theorem eq_of_map_innerAut_map_M2O0_maximalIdeal_pow_eq {g h : GL (Fin 2) K} {e f : ℕ}
    (H : ((M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) =
      ((M2O0 (maximalIdeal A ^ f)).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut h).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K)) : e = f := by
  -- the number of maximal orders containing an order is a conjugation invariant
  have := congrArg (fun Λ => Nat.card {Γ : Subalgebra A (Matrix (Fin 2) (Fin 2) K) //
    IsMaximalOrder K Γ ∧ Λ ≤ Γ}) H
  simp only [natCard_isMaximalOrder_and_map_le,
    natCard_isMaximalOrder_and_map_M2O0_maximalIdeal_pow_le] at this
  omega

open _root_.IsLocalRing in
/-- **The local form of Eichler orders, with a unique level.** Over a discrete valuation ring `A`
with maximal ideal `𝔭` and fraction field `K`, an Eichler order of `M₂(K)` is a `GL₂(K)`-conjugate
of the standard order `O₀(𝔭^e)` for exactly one `e`. -/
theorem IsEichlerOrder.existsUnique_eq_map_innerAut_map_M2O0_maximalIdeal_pow
    (hΛ : IsEichlerOrder K Λ) : ∃! e : ℕ, ∃ g : GL (Fin 2) K,
      Λ = ((M2O0 (maximalIdeal A ^ e)).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨g, e, rfl⟩ := isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0_maximalIdeal_pow.1 hΛ
  exact ⟨e, ⟨g, rfl⟩, fun f ⟨h, hf⟩ => (eq_of_map_innerAut_map_M2O0_maximalIdeal_pow_eq hf).symm⟩

end DiscreteValuationRing

end TauCeti.IntegralOrder
