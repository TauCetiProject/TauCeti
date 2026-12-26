/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Comap
public import TauCeti.RingTheory.PolynomialLaw.Determinant.Kernel
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Determinants on quotients

Let `D` be a `d`-dimensional determinant on an `A`-algebra `R`, over a commutative ring `A`, and
let `φ : R →ₐ[A] R'` be a surjective algebra map. Then `D` is the restriction `D' ∘ φ` of a
determinant `D'` on `R'` exactly when the kernel of `φ` lies in the kernel `Ker(D)`, and `D'` is
then unique: it is the determinant `D.liftOfSurjective hφ h`, whose law sends the image of
`y ∈ S ⊗ R` in `S ⊗ R'` to `D_S(y)`. The preimage of its kernel under `φ` is `Ker(D)`, so it is
faithful exactly when `Ker(D) ≤ ker φ`.

For a two-sided ideal `K` of `R` and the quotient map `R → R ⧸ K`, this says that `Ker(D)` is the
largest two-sided ideal `K` such that `D` factors through a determinant of `R ⧸ K`, and that the
determinant induced on `R ⧸ Ker(D)` is faithful. Quotients of this kind are how a determinant
is passed to the algebra `R ⧸ Ker(D)`, or to a group algebra `A[G ⧸ H]` along `A[G] → A[G ⧸ H]`.

## Main declarations

* `TauCeti.Determinant.ker_comap_of_surjective`: along a surjective `φ`, the kernel of `D ∘ φ` is
  the preimage of `Ker(D)`; `TauCeti.Determinant.ker_le_ker_comap`: it contains `ker φ`.
* `TauCeti.Determinant.comap_injective`: restriction along a surjective algebra map is injective.
* `TauCeti.Determinant.liftOfSurjective`: the determinant induced on `R'` when `ker φ ≤ Ker(D)`,
  with `comap_liftOfSurjective`, `liftOfSurjective_toFun`, `liftOfSurjective_apply` and the
  characteristic polynomial `charpoly_liftOfSurjective`.
* `TauCeti.Determinant.exists_comap_eq_iff_ker_le_ker`: `D` factors through `φ` if and only if
  `ker φ ≤ Ker(D)`.
* `TauCeti.Determinant.ker_liftOfSurjective_eq_bot_iff`: the induced determinant is faithful if
  and only if `Ker(D) ≤ ker φ`.
* `TauCeti.Determinant.liftQ`: the determinant induced on `R ⧸ K` for `K ≤ Ker(D)`, with its
  kernel `TauCeti.Determinant.comap_ker_liftQ`, `TauCeti.Determinant.ker_liftQ_eq_bot_iff`,
  `TauCeti.Determinant.exists_comap_mkₐ_eq_iff_le_ker` (the kernel is the largest such `K`) and
  `TauCeti.Determinant.ker_liftQ_ker_eq_bot` (the determinant induced on `R ⧸ Ker(D)` is faithful).
* `TauCeti.Determinant.apply_eq_of_sub_mem_ker`, `TauCeti.Determinant.charpoly_eq_of_sub_mem_ker`:
  elements congruent modulo `Ker(D)` have the same value and the same characteristic polynomial.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415), §1.17 and
  Lemma 1.19(ii), p. 17
-/

public section

noncomputable section

universe u

open TensorProduct

namespace TauCeti.Determinant

variable {A : Type u} [CommRing A] {R : Type*} [Ring R] [Algebra A R] {R' : Type*} [Ring R']
  [Algebra A R'] {d : ℕ}

section Comap

variable (D : Determinant A R' d) (φ : R →ₐ[A] R')

/-- The preimage of `Ker(D)` under `φ` lies in the kernel of the restriction `D ∘ φ`. -/
theorem comap_ker_le_ker_comap : TwoSidedIdeal.comap φ D.ker ≤ (D.comap φ).ker := fun x hx ↦ by
  rw [mem_ker, toLaw_comap]
  exact PolynomialLaw.comap_ker_le_ker_comp_toPolynomialLaw _ _
    ((D.mem_ker).mp ((TwoSidedIdeal.mem_comap φ).mp hx))

/-- The kernel of `φ` lies in the kernel of the restriction `D ∘ φ`. -/
theorem ker_le_ker_comap : TwoSidedIdeal.ker φ ≤ (D.comap φ).ker := fun x hx ↦
  D.comap_ker_le_ker_comap φ <| (TwoSidedIdeal.mem_comap φ).mpr <| by
    rw [(TwoSidedIdeal.mem_ker φ).mp hx]
    exact D.ker.zero_mem

variable {φ}

/-- Along a surjective algebra map `φ`, the kernel of the restriction `D ∘ φ` is the preimage of
`Ker(D)`. -/
theorem ker_comap_of_surjective (hφ : Function.Surjective φ) :
    (D.comap φ).ker = TwoSidedIdeal.comap φ D.ker := by
  ext x
  rw [mem_ker, toLaw_comap, PolynomialLaw.ker_comp_toPolynomialLaw_of_surjective _ hφ,
    TwoSidedIdeal.mem_comap, mem_ker, Submodule.mem_comap, AlgHom.toLinearMap_apply]

/-- Restriction of determinants along a surjective algebra map is injective. -/
theorem comap_injective (hφ : Function.Surjective φ) :
    Function.Injective fun D : Determinant A R' d ↦ D.comap φ := fun D₁ D₂ h ↦
  Determinant.ext <| PolynomialLaw.comp_toPolynomialLaw_injective (u := φ.toLinearMap) hφ <| by
    simpa only [toLaw_comap] using congrArg Determinant.toLaw h

end Comap

section LiftOfSurjective

variable (D : Determinant A R d) {φ : R →ₐ[A] R'} (hφ : Function.Surjective φ)
  (h : TwoSidedIdeal.ker φ ≤ D.ker)

/-- The determinant on `R'` induced by `D` along a surjective algebra map `φ : R →ₐ[A] R'` whose
kernel lies in `Ker(D)`: the unique determinant whose restriction along `φ` is `D`
(`comap_liftOfSurjective`, `comap_injective`). -/
def liftOfSurjective : Determinant A R' d where
  toLaw := D.toLaw.liftOfSurjective φ.toLinearMap (by simpa using hφ) fun x hx ↦
    (D.mem_ker).mp <| h <| (TwoSidedIdeal.mem_ker φ).mpr (LinearMap.mem_ker.mp hx)
  isHomogeneousOfDegree :=
    .of_comp_toPolynomialLaw (u := φ.toLinearMap) (by simpa using hφ) <| by
      rw [PolynomialLaw.liftOfSurjective_comp]
      exact D.isHomogeneousOfDegree
  isMultiplicative := .of_comp_toPolynomialLaw hφ <| by
    rw [PolynomialLaw.liftOfSurjective_comp]
    exact D.isMultiplicative

/-- The restriction of `D.liftOfSurjective hφ h` along `φ` is `D`. -/
@[simp]
theorem comap_liftOfSurjective : (D.liftOfSurjective hφ h).comap φ = D :=
  Determinant.ext <| by
    rw [toLaw_comap]
    exact PolynomialLaw.liftOfSurjective_comp _ _

/-- After scalar extension to `S`, the law of `D.liftOfSurjective hφ h` sends the image of
`y ∈ S ⊗ R` to `D_S(y)`. -/
@[simp]
theorem liftOfSurjective_toFun (S : Type*) [CommSemiring S] [Algebra A S] (y : S ⊗[A] R) :
    (D.liftOfSurjective hφ h).toLaw.toFun S (Algebra.TensorProduct.map (AlgHom.id A S) φ y) =
      D.toLaw.toFun S y := by
  rw [← comap_toFun, comap_liftOfSurjective]

/-- The `toFun'` form of `liftOfSurjective_toFun`, for `S` in the universe of `A`. -/
theorem liftOfSurjective_toFun' (S : Type u) [CommSemiring S] [Algebra A S] (y : S ⊗[A] R) :
    (D.liftOfSurjective hφ h).toLaw.toFun' S (Algebra.TensorProduct.map (AlgHom.id A S) φ y) =
      D.toLaw.toFun' S y := by
  rw [← comap_toFun', comap_liftOfSurjective]

/-- The value of `D.liftOfSurjective hφ h` at `φ x` is `D x`. -/
@[simp]
theorem liftOfSurjective_apply (x : R) : D.liftOfSurjective hφ h (φ x) = D x := by
  rw [← comap_apply, comap_liftOfSurjective]

/-- The characteristic coefficients of `D.liftOfSurjective hφ h` at `φ x` are those of `D` at
`x`. -/
@[simp]
theorem charCoeff_liftOfSurjective (i : ℕ) (x : R) :
    (D.liftOfSurjective hφ h).charCoeff i (φ x) = D.charCoeff i x := by
  rw [← charCoeff_comap, comap_liftOfSurjective]

/-- The trace of `D.liftOfSurjective hφ h` at `φ x` is the trace of `D` at `x`. -/
@[simp]
theorem trace_liftOfSurjective (x : R) : (D.liftOfSurjective hφ h).trace (φ x) = D.trace x := by
  rw [← trace_comap, comap_liftOfSurjective]

/-- The characteristic polynomial of `D.liftOfSurjective hφ h` at `φ x` is that of `D` at `x`. -/
@[simp]
theorem charpoly_liftOfSurjective (x : R) :
    (D.liftOfSurjective hφ h).charpoly (φ x) = D.charpoly x := by
  rw [← charpoly_comap, comap_liftOfSurjective]

/-- A determinant on `R'` is induced along `φ` by its own restriction. -/
@[simp]
theorem liftOfSurjective_comap (D' : Determinant A R' d) :
    (D'.comap φ).liftOfSurjective hφ (D'.ker_le_ker_comap φ) = D' :=
  comap_injective hφ (comap_liftOfSurjective _ hφ _)

include hφ in
/-- **A determinant factors through a surjection exactly when the surjection's kernel lies in the
kernel of the determinant** ([Chenevier, Lemma 1.19(ii)](https://arxiv.org/abs/0809.0415)): `D` is
the restriction along a surjective algebra map `φ` of a determinant on its target if and only if
`ker φ ≤ Ker(D)`. -/
theorem exists_comap_eq_iff_ker_le_ker :
    (∃ D' : Determinant A R' d, D'.comap φ = D) ↔ TwoSidedIdeal.ker φ ≤ D.ker := by
  refine ⟨?_, fun h ↦ ⟨D.liftOfSurjective hφ h, D.comap_liftOfSurjective hφ h⟩⟩
  rintro ⟨D', rfl⟩
  exact D'.ker_le_ker_comap φ

/-- The preimage under `φ` of the kernel of `D.liftOfSurjective hφ h` is `Ker(D)`. -/
@[simp]
theorem comap_ker_liftOfSurjective :
    TwoSidedIdeal.comap φ (D.liftOfSurjective hφ h).ker = D.ker := by
  rw [← ker_comap_of_surjective _ hφ, comap_liftOfSurjective]

/-- The determinant induced along `φ` is faithful exactly when `Ker(D)` lies in the kernel of `φ`,
that is, when `ker φ = Ker(D)`. -/
theorem ker_liftOfSurjective_eq_bot_iff :
    (D.liftOfSurjective hφ h).ker = ⊥ ↔ D.ker ≤ TwoSidedIdeal.ker φ := by
  have hmem (x : R) : φ x ∈ (D.liftOfSurjective hφ h).ker ↔ x ∈ D.ker := by
    rw [← TwoSidedIdeal.mem_comap, comap_ker_liftOfSurjective]
  refine ⟨fun hb x hx ↦ ?_, fun hle ↦ ?_⟩
  · rw [TwoSidedIdeal.mem_ker, ← TwoSidedIdeal.mem_bot, ← hb, hmem]
    exact hx
  · refine eq_bot_iff.mpr fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := hφ y
    rw [TwoSidedIdeal.mem_bot, ← TwoSidedIdeal.mem_ker]
    exact hle ((hmem x).mp hy)

end LiftOfSurjective

section Quotient

variable (D : Determinant A R d) (K : TwoSidedIdeal R)

/-- The determinant on `R ⧸ K` induced by `D` for a two-sided ideal `K ≤ Ker(D)`: the unique
determinant whose restriction along the quotient map is `D` (`comap_liftQ`). -/
def liftQ (hK : K ≤ D.ker) : Determinant A (R ⧸ K) d :=
  D.liftOfSurjective (TwoSidedIdeal.Quotient.mkₐ_surjective K)
    ((TwoSidedIdeal.Quotient.ker_mkₐ (R := A) K).trans_le hK)

variable {K} (hK : K ≤ D.ker)

/-- The restriction of `D.liftQ K hK` along the quotient map `R → R ⧸ K` is `D`. -/
@[simp]
theorem comap_liftQ : (D.liftQ K hK).comap (TwoSidedIdeal.Quotient.mkₐ A K) = D :=
  comap_liftOfSurjective ..

/-- The value of `D.liftQ K hK` at the class of `x` is `D x`. -/
@[simp]
theorem liftQ_mk (x : R) : D.liftQ K hK (TwoSidedIdeal.Quotient.mk K x) = D x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← comap_apply, comap_liftQ]

/-- The characteristic coefficients of `D.liftQ K hK` at the class of `x` are those of `D` at
`x`. -/
@[simp]
theorem charCoeff_liftQ_mk (i : ℕ) (x : R) :
    (D.liftQ K hK).charCoeff i (TwoSidedIdeal.Quotient.mk K x) = D.charCoeff i x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← charCoeff_comap, comap_liftQ]

/-- The trace of `D.liftQ K hK` at the class of `x` is the trace of `D` at `x`. -/
@[simp]
theorem trace_liftQ_mk (x : R) :
    (D.liftQ K hK).trace (TwoSidedIdeal.Quotient.mk K x) = D.trace x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← trace_comap, comap_liftQ]

/-- The characteristic polynomial of `D.liftQ K hK` at the class of `x` is that of `D` at `x`. -/
@[simp]
theorem charpoly_liftQ_mk (x : R) :
    (D.liftQ K hK).charpoly (TwoSidedIdeal.Quotient.mk K x) = D.charpoly x := by
  rw [← TwoSidedIdeal.Quotient.coe_mkₐ (R := A), ← charpoly_comap, comap_liftQ]

/-- The preimage under the quotient map of the kernel of `D.liftQ K hK` is `Ker(D)`. -/
@[simp]
theorem comap_ker_liftQ :
    TwoSidedIdeal.comap (TwoSidedIdeal.Quotient.mkₐ A K) (D.liftQ K hK).ker = D.ker :=
  comap_ker_liftOfSurjective ..

/-- The determinant induced on `R ⧸ K` is faithful exactly when `K = Ker(D)`. -/
theorem ker_liftQ_eq_bot_iff : (D.liftQ K hK).ker = ⊥ ↔ D.ker ≤ K := by
  rw [liftQ, ker_liftOfSurjective_eq_bot_iff, TwoSidedIdeal.Quotient.ker_mkₐ]

variable (K) in
/-- **The kernel of a determinant is the largest two-sided ideal through which it factors**
([Chenevier, Lemma 1.19(ii)](https://arxiv.org/abs/0809.0415)): `D` is the restriction of a
determinant on `R ⧸ K` along the quotient map if and only if `K ≤ Ker(D)`. -/
theorem exists_comap_mkₐ_eq_iff_le_ker :
    (∃ D' : Determinant A (R ⧸ K) d, D'.comap (TwoSidedIdeal.Quotient.mkₐ A K) = D) ↔
      K ≤ D.ker := by
  rw [exists_comap_eq_iff_ker_le_ker _ (TwoSidedIdeal.Quotient.mkₐ_surjective K),
    TwoSidedIdeal.Quotient.ker_mkₐ]

/-- **The determinant induced on `R ⧸ Ker(D)` is faithful.** -/
@[simp]
theorem ker_liftQ_ker_eq_bot : (D.liftQ D.ker le_rfl).ker = ⊥ :=
  (D.ker_liftQ_eq_bot_iff le_rfl).mpr le_rfl

/-- Elements congruent modulo `Ker(D)` have the same value under `D`. -/
theorem apply_eq_of_sub_mem_ker {x y : R} (h : x - y ∈ D.ker) : D x = D y := by
  rw [← D.liftQ_mk le_rfl x, ← D.liftQ_mk le_rfl y, TwoSidedIdeal.Quotient.eq.mpr h]

/-- Elements congruent modulo `Ker(D)` have the same characteristic polynomial. -/
theorem charpoly_eq_of_sub_mem_ker {x y : R} (h : x - y ∈ D.ker) :
    D.charpoly x = D.charpoly y := by
  rw [← D.charpoly_liftQ_mk le_rfl x, ← D.charpoly_liftQ_mk le_rfl y,
    TwoSidedIdeal.Quotient.eq.mpr h]

end Quotient

end TauCeti.Determinant
