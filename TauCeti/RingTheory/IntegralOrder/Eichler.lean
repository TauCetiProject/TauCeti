/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Matrix
-- The standard order `TauCeti.M2O0 I` of `M₂(A)`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Lattice
-- `TauCeti.diagGL` is the diagonal conjugation carrying an order onto a standard order.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
-- Clearing the denominators of a matrix over the fraction field.
import TauCeti.RingTheory.Localization.IntegerMultiple
-- Smith normal forms, and the projections onto the lines of a Smith basis.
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

**From 2 to 1.** For `r ≠ 0`, `O₀(r) = M₂(A) ∩ d M₂(A) d⁻¹` with `d = diag(1, r)`.

## Main definitions

* `TauCeti.IntegralOrder.IsEichlerOrder F Λ`: `Λ` is the intersection of two maximal orders.

## Main results

* `TauCeti.IntegralOrder.isEichlerOrder_map_iff`: algebra isomorphisms carry Eichler orders to
  Eichler orders.
* `TauCeti.IntegralOrder.IsEichlerOrder.isOrder`: over a noetherian ring with a fraction field, an
  Eichler order is an order.
* `TauCeti.IntegralOrder.IsEichlerOrder.exists_innerAut_single_mem`: over a principal ideal
  domain, an Eichler order of `M_n(K)` contains a conjugate of every diagonal idempotent.
* `TauCeti.IntegralOrder.mem_map_M2O0_iff`: the image of `O₀(I)` in `M₂(K)` consists of the
  matrices with entries in `A` and lower-left entry in `I`.
* `TauCeti.IntegralOrder.map_M2O0_span_singleton_eq_inf`: `O₀(r) = M₂(A) ∩ d M₂(A) d⁻¹`.
* `TauCeti.IntegralOrder.isEichlerOrder_map_M2O0_span_singleton`: over an integrally closed
  domain, `O₀(r)` is an Eichler order for `r ≠ 0`.
* `TauCeti.IntegralOrder.IsOrder.isEichlerOrder_iff_exists_innerAut_single_mem`: an order of
  `M₂(K)` is Eichler exactly when it contains a conjugate of the diagonal idempotents.
* `TauCeti.IntegralOrder.isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0`: the Eichler
  orders of `M₂(K)` are the conjugates of the standard orders `O₀(I)`, `I ≠ 0`.
* `TauCeti.IntegralOrder.isEichlerOrder_iff_exists_eq_map_innerAut_map_M2O0_maximalIdeal_pow`:
  over a discrete valuation ring, they are the conjugates of the `O₀(𝔭^e)`.

## References

* J. Voight, *Quaternion algebras*, GTM 288, Definition 23.4.1 and Proposition 23.4.3, whose proof
  uses only that the base ring is a principal ideal domain.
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

/-- A maximal order is an Eichler order, the intersection of itself with itself. -/
theorem IsMaximalOrder.isEichlerOrder (h : IsMaximalOrder F Λ) : IsEichlerOrder F Λ :=
  ⟨Λ, Λ, h, h, inf_idem Λ⟩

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

/-- Over a principal ideal domain, for every square matrix `N` there is `U ∈ GL_n(A)` whose
conjugated idempotents `U eᵢᵢ U⁻¹` preserve the column span of `N`: `U eᵢᵢ U⁻¹ N = N Y` for an
integral `Y`. The columns of `U` are a Smith normal form basis of `Aⁿ` adapted to that span. -/
private theorem exists_forall_exists_mul_eq_mul_single_mul [IsDomain A] (N : Matrix n n A) :
    ∃ U : GL n A, ∀ i, ∃ Y : Matrix n n A,
      N * Y = (U : Matrix n n A) * single i i 1 * ((U⁻¹ : GL n A) : Matrix n n A) * N := by
  classical
  -- a Smith normal form basis `b` of `Aⁿ` adapted to the column span `L` of `N`
  let L : Submodule A (n → A) := LinearMap.range N.mulVecLin
  obtain ⟨m, snf⟩ := L.smithNormalForm (Pi.basisFun A n)
  set b := snf.bM
  let U : GL n A := ⟨(Pi.basisFun A n).toMatrix b, b.toMatrix (Pi.basisFun A n),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨U, fun i => ?_⟩
  -- `p = U eᵢᵢ U⁻¹` is the projection onto the line `A bᵢ` along the other basis vectors
  set p : Matrix n n A := (U : Matrix n n A) * single i i 1 * ((U⁻¹ : GL n A) : Matrix n n A)
    with hpdef
  have hp (v : n → A) : p *ᵥ v = b.repr v i • b i := by
    have hU (w : n → A) : (U : Matrix n n A) *ᵥ w = ∑ j, w j • b j := by
      ext k
      simp [U, mulVec, dotProduct, Basis.toMatrix_apply, Finset.sum_apply, mul_comm]
    have hU' : ((U⁻¹ : GL n A) : Matrix n n A) *ᵥ v = b.repr v := by
      have := (Pi.basisFun A n).toMatrix_mulVec_repr b v
      rwa [show ⇑((Pi.basisFun A n).repr v) = v from funext fun k => Pi.basisFun_repr ..] at this
    rw [hpdef, ← mulVec_mulVec, ← mulVec_mulVec, hU', hU]
    simp [single_mulVec_eq, Pi.single_apply]
  -- `p` preserves `L`, so `p N = N Y` column by column
  have hpL (j : n) : p *ᵥ (N *ᵥ Pi.single j 1) ∈ L := by
    rw [hp]
    exact snf.repr_smul_mem ⟨_, rfl⟩ i
  choose y hy using fun j => LinearMap.mem_range.1 (hpL j)
  refine ⟨Matrix.of fun k j => y j k, ?_⟩
  ext k j
  have := congrFun (hy j) k
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_single_one, col_apply] at this
  rw [← this]
  rfl

/-- **Two maximal orders share a conjugate of the diagonal.** Over a principal ideal domain `A`,
any two maximal orders `g₁ M_n(A) g₁⁻¹` and `g₂ M_n(A) g₂⁻¹` of `M_n(K)` both contain the conjugates
`P eᵢᵢ P⁻¹` of the diagonal idempotents, for a common `P ∈ GL_n(K)`. -/
theorem exists_innerAut_single_mem_inf_map_innerAut_bot_matrix (g₁ g₂ : GL n K) :
    ∃ P : GL n K, ∀ i, innerAut P (single i i 1) ∈
      (⊥ : Subalgebra A K).matrix.map
          ((innerAut g₁).restrictScalars A : Matrix n n K →ₐ[A] Matrix n n K) ⊓
        (⊥ : Subalgebra A K).matrix.map
          ((innerAut g₂).restrictScalars A : Matrix n n K →ₐ[A] Matrix n n K) := by
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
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
        (g : Matrix n n A).map (algebraMap A K) := rfl
    rw [innerAut_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← map_inv, hc, hc]
    simp [p, Matrix.map_mul, mul_assoc]
  have hbot (Z : Matrix n n A) : Z.map (algebraMap A K) ∈ (⊥ : Subalgebra A K).matrix :=
    fun k l => Algebra.mem_bot.2 ⟨Z k l, rfl⟩
  rw [hX]
  refine ⟨(mem_map_innerAut_matrix_iff _ _).2 ?_, (mem_map_innerAut_matrix_iff _ _).2 ?_⟩
  · simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using hbot p
  · -- `h⁻¹ p h = Y`, because `p (s h) = p N = N Y = (s h) Y`
    have hN' : N.map (algebraMap A K) = algebraMap A K s • (h : Matrix n n K) := hN
    have hNY' : p.map (algebraMap A K) * N.map (algebraMap A K) =
        N.map (algebraMap A K) * Y.map (algebraMap A K) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hNY]
    have key : algebraMap A K s • ((↑h⁻¹ : Matrix n n K) * (p.map (algebraMap A K) * h)) =
        algebraMap A K s • Y.map (algebraMap A K) := by
      rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← hN', hNY', hN', Matrix.smul_mul,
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
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
  have hd : diagonalAlgHom A (Function.update 1 i (x i i)) ∈ Λ := by
    have : diagonalAlgHom A (Function.update 1 i (x i i)) =
        single i i 1 * x * single i i 1 + (1 - single i i 1) := by
      ext k l
      rw [diagonalAlgHom_apply, single_mul_mul_single, one_mul, mul_one, Matrix.add_apply,
        Matrix.sub_apply, diagonal_apply, Matrix.one_apply, single_apply, single_apply]
      by_cases hk : k = l
      · subst hk
        by_cases hi : k = i
        · subst hi
          simp
        · simp [hi, Ne.symm hi]
      · simp only [hk, ite_false]
        grind
    rw [this]
    exact Λ.add_mem (Λ.mul_mem (Λ.mul_mem (h i) hx) (h i)) (Λ.sub_mem Λ.one_mem (h i))
  have := ((isIntegral_algHom_iff _ diagonal_injective).1 (hΛ.isIntegral hd)).map
    (Pi.evalAlgHom A (fun _ : n => K) i)
  rw [Pi.evalAlgHom_apply, Function.update_self] at this
  exact Algebra.mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 this)

/-- The `(i, j)` entries of the elements of an order of `M_n(K)` form a nonzero principal
`A`-submodule `Aβ` of `K`: it is finitely generated since the order is, and nonzero since the
order spans `M_n(K)`. -/
private theorem IsOrder.exists_map_entryLinearMap_eq_span {Λ : Subalgebra A (Matrix n n K)}
    (hΛ : IsOrder K Λ) (i j : n) : ∃ β : K, β ≠ 0 ∧
      (Subalgebra.toSubmodule Λ).map (entryLinearMap A K i j) = Submodule.span A {β} := by
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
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

section StandardOrder

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- A matrix over `K` lies in the image of the standard order `O₀(I)` of `M₂(A)` exactly when its
entries come from `A` and its lower-left entry comes from `I`. -/
theorem mem_map_M2O0_iff {I : Ideal A} {x : Matrix (Fin 2) (Fin 2) K} :
    x ∈ (M2O0 I).map (Algebra.ofId A K).mapMatrix ↔
      x ∈ (⊥ : Subalgebra A K).matrix ∧ x 1 0 ∈ Submodule.map (Algebra.linearMap A K) I := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i j => Algebra.mem_bot.2 ⟨y i j, rfl⟩, ⟨y 1 0, (mem_M2O0 I).1 hy, rfl⟩⟩
  · rintro ⟨hx, c, hc, hcx⟩
    choose z hz using fun i j => Algebra.mem_bot.1 (hx i j)
    refine ⟨!![z 0 0, z 0 1; c, z 1 1], by simpa using hc, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz, ← hcx]

end StandardOrder

section Field

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- **`O₀(r)` is the intersection of two conjugates of `M₂(A)`.** For `r ≠ 0` the standard order
`O₀(r)` is `M₂(A) ∩ d M₂(A) d⁻¹` with `d = diag(1, r)`, the intersection of the endomorphism rings
of the column lattices `A ⊕ A` and `A ⊕ rA`. -/
theorem map_M2O0_span_singleton_eq_inf {r : A} (hr : algebraMap A K r ≠ 0) :
    (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix =
      (⊥ : Subalgebra A K).matrix ⊓ (⊥ : Subalgebra A K).matrix.map
        ((innerAut (diagGL ![1, Units.mk0 _ hr])).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
  ext x
  rw [Algebra.mem_inf, mem_map_innerAut_matrix_iff, mem_map_M2O0_iff]
  refine and_congr_right fun hx => ?_
  have hd : (((diagGL ![1, Units.mk0 _ hr])⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      x * (diagGL ![1, Units.mk0 _ hr] : GL (Fin 2) K) =
        !![x 0 0, x 0 1 * algebraMap A K r; (algebraMap A K r)⁻¹ * x 1 0, x 1 1] := by
    rw [← map_inv, diagGL_coe, diagGL_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  rw [hd]
  constructor
  · rintro ⟨c, hc, hcx⟩ i j
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    fin_cases i <;> fin_cases j
    · exact hx 0 0
    · exact Subalgebra.mul_mem _ (hx 0 1) (Subalgebra.algebraMap_mem _ r)
    · refine Algebra.mem_bot.2 ⟨a, ?_⟩
      simp only [← hcx, Algebra.linearMap_apply, map_mul]
      field_simp
      rfl
    · exact hx 1 1
  · intro h
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (h 1 0)
    refine ⟨a * r, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩, ?_⟩
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one] at ha
    rw [Algebra.linearMap_apply, map_mul, ha]
    field_simp

/-- Conjugation by `diag(1, β)`, `β ≠ 0`, carries the matrices `(a b; c d)` with `a, d ∈ A`,
`b ∈ Aβ` and `c ∈ Aγ` onto `O₀(r)`, where `r = βγ`. -/
private theorem mem_map_M2O0_diagGL_conj_iff {β γ : K} (hβ : β ≠ 0) {r : A}
    (hr : algebraMap A K r = β * γ) (x : Matrix (Fin 2) (Fin 2) K) :
    (((diagGL ![1, (Units.mk0 β hβ)⁻¹])⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * x *
        (diagGL ![1, (Units.mk0 β hβ)⁻¹] : GL (Fin 2) K) ∈
          (M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix ↔
      x 0 0 ∈ (⊥ : Subalgebra A K) ∧ x 1 1 ∈ (⊥ : Subalgebra A K) ∧
        x 0 1 ∈ Submodule.span A {β} ∧ x 1 0 ∈ Submodule.span A {γ} := by
  have hd : (((diagGL ![1, (Units.mk0 β hβ)⁻¹])⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      x * (diagGL ![1, (Units.mk0 β hβ)⁻¹] : GL (Fin 2) K) =
        !![x 0 0, x 0 1 * β⁻¹; β * x 1 0, x 1 1] := by
    rw [← map_inv, diagGL_coe, diagGL_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  have hmat (y : Matrix (Fin 2) (Fin 2) K) : y ∈ (⊥ : Subalgebra A K).matrix ↔
      y 0 0 ∈ (⊥ : Subalgebra A K) ∧ y 0 1 ∈ (⊥ : Subalgebra A K) ∧
        y 1 0 ∈ (⊥ : Subalgebra A K) ∧ y 1 1 ∈ (⊥ : Subalgebra A K) := by
    refine ⟨fun h => ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩, fun ⟨h00, h01, h10, h11⟩ i j => ?_⟩
    fin_cases i <;> fin_cases j <;> assumption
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
  rw [hd, mem_map_M2O0_iff, hmat]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  rw [e1, e2]
  exact ⟨fun ⟨⟨h00, h01, _, h11⟩, h10⟩ => ⟨h00, h11, h01, h10⟩,
    fun ⟨h00, h11, h01, h10⟩ => ⟨⟨h00, h01, Algebra.mem_bot.2 (by
      obtain ⟨c, -, hc⟩ := h10
      exact ⟨c, hc⟩), h11⟩, h10⟩⟩

variable [IsIntegrallyClosed A] [IsFractionRing A K]

/-- **The standard orders are Eichler orders.** Over an integrally closed domain, `O₀(r)` is the
intersection of the maximal orders `M₂(A)` and `d M₂(A) d⁻¹`, `d = diag(1, r)`, for `r ≠ 0`. -/
theorem isEichlerOrder_map_M2O0_span_singleton {r : A} (hr : r ≠ 0) :
    IsEichlerOrder K ((M2O0 (Ideal.span {r})).map (Algebra.ofId A K).mapMatrix :
      Subalgebra A (Matrix (Fin 2) (Fin 2) K)) := by
  have hr' : algebraMap A K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hr
  rw [map_M2O0_span_singleton_eq_inf hr']
  exact ⟨_, _, isMaximalOrder_bot_matrix, (isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix,
    rfl⟩

end Field

section TwoByTwo

variable {A K : Type*} [CommRing A] [IsPrincipalIdealRing A] [Field K] [Algebra A K]
  [IsFractionRing A K] {Λ : Subalgebra A (Matrix (Fin 2) (Fin 2) K)}

/-- **The standard orders are Eichler orders.** Over a principal ideal domain, `O₀(I)` is an
Eichler order for every nonzero ideal `I`. -/
theorem isEichlerOrder_map_M2O0 {I : Ideal A} (hI : I ≠ ⊥) :
    IsEichlerOrder K
      ((M2O0 I).map (Algebra.ofId A K).mapMatrix : Subalgebra A (Matrix (Fin 2) (Fin 2) K)) := by
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
  obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  exact isEichlerOrder_map_M2O0_span_singleton fun hr => hI (by simp [hr])

/-- **Orders containing the diagonal idempotents.** Over a principal ideal domain, an order of
`M₂(K)` containing `e₀₀` and `e₁₁` is a conjugate `d O₀(I) d⁻¹` of a standard order, for a nonzero
ideal `I` and a diagonal `d`. Its diagonal entries lie in `A`, and its upper-right and lower-left
entries form nonzero principal `A`-submodules `Aβ` and `Aγ` of `K` with `βγ ∈ A`. -/
theorem IsOrder.exists_eq_map_innerAut_map_M2O0_of_single_mem (hΛ : IsOrder K Λ)
    (h : ∀ i, single i i (1 : K) ∈ Λ) :
    ∃ (g : GL (Fin 2) K) (I : Ideal A), I ≠ ⊥ ∧
      Λ = ((M2O0 I).map (Algebra.ofId A K).mapMatrix).map
        ((innerAut g).restrictScalars A :
          Matrix (Fin 2) (Fin 2) K →ₐ[A] Matrix (Fin 2) (Fin 2) K) := by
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
  -- `Λ` consists of the matrices `(a b; c d)` with `a, d ∈ A`, `b ∈ Aβ` and `c ∈ Aγ`
  have hmem (x : Matrix (Fin 2) (Fin 2) K) : x ∈ Λ ↔ x 0 0 ∈ (⊥ : Subalgebra A K) ∧
      x 1 1 ∈ (⊥ : Subalgebra A K) ∧ x 0 1 ∈ Submodule.span A {β} ∧
        x 1 0 ∈ Submodule.span A {γ} := by
    rw [← hB, ← hC]
    refine ⟨fun hx => ⟨apply_self_mem_bot_of_single_mem hΛ h hx 0,
      apply_self_mem_bot_of_single_mem hΛ h hx 1, ⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩,
      fun ⟨h00, h11, h01, h10⟩ => ?_⟩
    rw [matrix_eq_sum_single x]
    simp only [Fin.sum_univ_two]
    exact add_mem (add_mem (hon h00) (hoff h01)) (add_mem (hoff h10) (hon h11))
  -- `e₀₁ β · e₁₀ γ = βγ e₀₀`, so `βγ = r` lies in `A`
  obtain ⟨r, hr⟩ : β * γ ∈ (⊥ : Subalgebra A K) := by
    have h01 : single 0 1 β ∈ Λ := hoff (hB ▸ Submodule.mem_span_singleton_self β)
    have h10 : single 1 0 γ ∈ Λ := hoff (hC ▸ Submodule.mem_span_singleton_self γ)
    simpa using apply_self_mem_bot_of_single_mem hΛ h (Λ.mul_mem h01 h10) 0
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hβ hγ (by simpa using hr.symm)
  -- conjugation by `diag(1, β)` carries `Λ` onto `O₀(r)`
  refine ⟨diagGL ![1, (Units.mk0 β hβ)⁻¹], Ideal.span {r}, by simpa using hr0, ?_⟩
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
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := K)).2 (Field.toIsField K)
  refine ⟨fun h => ?_, fun ⟨g, I, hI, h⟩ => h ▸ (isEichlerOrder_map_M2O0 hI).map _⟩
  obtain ⟨P, hP⟩ := h.exists_innerAut_single_mem
  exact h.isOrder.exists_eq_map_innerAut_map_M2O0_of_innerAut_single_mem hP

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

end DiscreteValuationRing

end TauCeti.IntegralOrder
