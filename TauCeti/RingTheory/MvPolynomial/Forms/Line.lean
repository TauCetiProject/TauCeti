/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.Algebra.TensorProduct.Galois

/-!
# Separable forms of the affine line are trivial

Let `L / k` be a field extension. A `k`-algebra `A` with `L ⊗[k] A ≃ₐ[L] L[X]` is a *form* of the
polynomial ring in one variable that is split by `L`. This file shows that a form split by a
separable algebraic extension is itself a polynomial ring: `A ≃ₐ[k] k[X]`.

The argument is Galois descent for one subspace. An automorphism `σ` of `L / k` acts on
`L ⊗[k] A` through the scalar factor, hence on `L[X]` by a ring automorphism, which is semilinear
and not `L`-linear. Such an automorphism still preserves degrees
(`Polynomial.natDegree_map_ringEquivClass`), so the polynomials of degree at most one form a stable
subspace of `L ⊗[k] A`. Stable subspaces are extended from `A`, so some `a : A` corresponds to a
polynomial of degree one, and `a` is then a coordinate of `A`: evaluation at `a` is an isomorphism
`k[X] ≃ₐ[k] A`, because it becomes one over `L`. No finiteness of `L / k` is used.

Separability cannot be dropped: `TauCeti.InseparableLine` is a nontrivial form split by a purely
inseparable extension.

## Main results

* `AlgEquiv.bijective_aeval_of_natDegree_eq_one`: an element of a form of the line that has degree
  one over `L` is a coordinate.
* `AlgEquiv.nonempty_algEquiv_polynomial_of_isInvariant`: a form of the line split by an extension
  `L / k` whose automorphism group has fixed field `k` is trivial.
* `AlgEquiv.nonempty_algEquiv_polynomial_of_isSeparable`: a form of the line split by a separable
  algebraic extension is trivial.

## References

* T. Kambayashi, *On the absence of nontrivial separable forms of the affine plane*, J. Algebra 35
  (1975), 449–456.
* A. K. Dutta, N. Gupta and A. Lahiri, *On separable `𝔸²` and `𝔸³`-forms*, Nagoya Math. J. 239
  (2020), 346–354, Theorem 2.9.
-/

public section

open Polynomial
open scoped TensorProduct

namespace AlgEquiv

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]

/-- Let `A` be a `k`-algebra that becomes a polynomial ring in one variable over an extension field
`L`. An element of `A` that corresponds to a polynomial of degree one over `L` is a coordinate:
evaluation at it is an isomorphism from `k[X]` to `A`. -/
theorem bijective_aeval_of_natDegree_eq_one (e : L ⊗[k] A ≃ₐ[L] L[X]) {a : A}
    (ha : (e (1 ⊗ₜ a)).natDegree = 1) : Function.Bijective (aeval (R := k) a) := by
  obtain ⟨q, -, hq₁, hq₂⟩ := exists_comp_eq_X_of_natDegree_eq_one ha
  have hbij : Function.Bijective (aeval (R := L) (e (1 ⊗ₜ[k] a))) :=
    Function.bijective_iff_has_inverse.2 ⟨aeval q,
      fun p ↦ by simp only [← comp_eq_aeval, comp_assoc, hq₁, comp_X],
      fun p ↦ by simp only [← comp_eq_aeval, comp_assoc, hq₂, comp_X]⟩
  have hcomp : (e : L ⊗[k] A →ₐ[L] L[X]).comp ((Algebra.TensorProduct.map (.id L L) (aeval a)).comp
      (polyEquivTensor' k L : L[X] →ₐ[L] L ⊗[k] k[X])) = aeval (e (1 ⊗ₜ a)) := by
    ext
    simp
  rw [← hcomp] at hbij
  have hmap := (Function.Bijective.of_comp_iff _ (polyEquivTensor' k L).bijective).1
    ((e.bijective.of_comp_iff' _).1 hbij)
  exact ((aeval a).toLinearMap.baseChange_bijective_iff (A := L)).1 hmap

/-- **Forms of the line split by a Galois extension are trivial.** Let `L / k` be a field extension
whose automorphism group has fixed field `k`, for instance a finite or infinite Galois extension.
A `k`-algebra that becomes a polynomial ring in one variable over `L` is a polynomial ring in one
variable over `k`. -/
theorem nonempty_algEquiv_polynomial_of_isInvariant [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
    (e : L ⊗[k] A ≃ₐ[L] L[X]) : Nonempty (A ≃ₐ[k] k[X]) := by
  let W (n : WithBot ℕ) : Submodule L (L ⊗[k] A) :=
    (degreeLE L n).comap (e : L ⊗[k] A →ₐ[L] L[X]).toLinearMap
  have hW (n : ℕ) (x : L ⊗[k] A) : x ∈ W n ↔ (e x).natDegree ≤ n :=
    mem_degreeLE.trans natDegree_le_iff_degree_le.symm
  have hWσ (σ : L ≃ₐ[k] L) (x) (hx : x ∈ W (1 : ℕ)) :
      TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W (1 : ℕ) := by
    let s : L ⊗[k] A ≃ₐ[k] L ⊗[k] A := Algebra.TensorProduct.congr σ .refl
    let φ : L[X] ≃ₐ[k] L[X] := ((e.symm.restrictScalars k).trans s).trans (e.restrictScalars k)
    have hs : TensorProduct.map σ.toLinearMap LinearMap.id = s.toLinearMap :=
      TensorProduct.ext' fun l a ↦ by simp [s]
    have hφ : φ (e x) = e (s x) := by simp [φ]
    rw [hW] at hx ⊢
    rwa [hs, toLinearMap_apply, ← hφ, natDegree_map_ringEquivClass]
  obtain ⟨a, ha⟩ : ∃ a : A, (e (1 ⊗ₜ a)).natDegree = 1 := by
    by_contra! hne
    have hle : W (1 : ℕ) ≤ W (0 : ℕ) := by
      rw [← (W (1 : ℕ)).baseChange_comap_eq_of_forall_map_mem hWσ,
        Submodule.baseChange_le_iff_le_comap]
      exact fun a ha ↦ (hW 0 _).2 (Nat.lt_one_iff.1 (((hW 1 _).1 ha).lt_of_ne (hne a))).le
    have hX := (hW 0 _).1 (hle ((hW 1 (e.symm X)).2 (by simp)))
    simp at hX
  exact ⟨(ofBijective _ (e.bijective_aeval_of_natDegree_eq_one ha)).symm⟩

/-- **Separable forms of the line are trivial.** Let `L / k` be a separable algebraic field
extension, finite or infinite. A `k`-algebra that becomes a polynomial ring in one variable over
`L` is a polynomial ring in one variable over `k`. -/
theorem nonempty_algEquiv_polynomial_of_isSeparable [Algebra.IsSeparable k L]
    (e : L ⊗[k] A ≃ₐ[L] L[X]) : Nonempty (A ≃ₐ[k] k[X]) := by
  -- `A` embeds in the commutative ring `L[X]`.
  let : CommRing A :=
    { ‹Ring A› with
      mul_comm a b := by
        refine Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
          (e.injective ?_)
        simp only [map_mul, mul_comm] }
  -- Extend scalars further to a separable closure of `k`, which is Galois over `k`.
  let Ω := SeparableClosure k
  let i : L →ₐ[k] Ω := IsSepClosed.lift
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k L Ω := .of_algebraMap_eq' i.comp_algebraMap.symm
  exact nonempty_algEquiv_polynomial_of_isInvariant (L := Ω) <|
    (Algebra.TensorProduct.cancelBaseChange k L Ω Ω A).symm.trans <|
      (Algebra.TensorProduct.congr .refl e).trans (polyEquivTensor' L Ω).symm

end AlgEquiv
