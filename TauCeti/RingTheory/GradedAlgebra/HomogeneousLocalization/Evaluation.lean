/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Evaluating homogeneous polynomials at homogeneous fractions

Let `A` be a graded `R`-algebra, `f ∈ A` homogeneous of degree `d`, and `x = (xⱼ)` elements of `A`
of the same degree `d`. The fractions `xⱼ / f` lie in the degree-zero localization `A_(f)`, and a
homogeneous polynomial `P` of degree `n` takes the value `P(x) / fⁿ` at them.

On projective space this says how substituting forms of degree `d` acts on the standard charts:
the map given by forms `x` pulls the function `P / Xᵢⁿ` on the chart `D₊(Xᵢ)` back to
`P(x) / xᵢⁿ`.

## Main results

* `MvPolynomial.IsHomogeneous.aeval_mem`: `P(x)` is homogeneous of degree `n • d`.
* `MvPolynomial.IsHomogeneous.aeval_awayMk`: `P(x₀ / f, x₁ / f, …) = P(x) / fⁿ` in `A_(f)`.
-/

public section

open HomogeneousLocalization

namespace MvPolynomial.IsHomogeneous

variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [GradedAlgebra 𝒜]

/-- A homogeneous polynomial of degree `n` evaluated at elements of degree `d` of a graded algebra
has degree `n • d`. -/
theorem aeval_mem {x : σ → A} {d : ℕ} (hx : ∀ j, x j ∈ 𝒜 d) {P : MvPolynomial σ R} {n : ℕ}
    (hP : P.IsHomogeneous n) : MvPolynomial.aeval x P ∈ 𝒜 (n • d) := by
  have h := hP.aeval_smul_mem (ℳ := 𝒜) (r := d)
    (fun j e m hm ↦ by rw [smul_eq_mul, add_comm]; exact SetLike.mul_mem_graded (hx j) hm)
    SetLike.GradedOne.one_mem
  simp only [smul_eq_mul, mul_one, zero_add] at h ⊢
  exact h

/-- **Evaluation at fractions with a common denominator**: a homogeneous polynomial `P` of degree
`n`, evaluated at the fractions `xⱼ / f` of the degree-zero localization `A_(f)`, is `P(x) / fⁿ`. -/
theorem aeval_awayMk {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) {x : σ → A} (hx : ∀ j, x j ∈ 𝒜 d)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.aeval (fun j ↦ Away.mk 𝒜 hf 1 (x j) (by simpa using hx j)) P =
      Away.mk 𝒜 hf n (MvPolynomial.aeval x P) (hP.aeval_mem hx) := by
  apply val_injective
  let L := Localization.Away f
  -- the inverse of `f` in the full localization
  let c : L := Localization.mk 1 ⟨f, 1, pow_one f⟩
  have hcoord : algebraMap (Away 𝒜 f) L ∘
      (fun j ↦ Away.mk 𝒜 hf 1 (x j) (by simpa using hx j)) =
      fun j ↦ c * (algebraMap A L ∘ x) j := by
    ext j
    rw [Function.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
      Function.comp_apply, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    congr 1
    · simp
    · exact Subtype.ext (by simp)
  have hbase : (algebraMap (Away 𝒜 f) L).comp (algebraMap R _) =
      (algebraMap A L).comp (algebraMap R A) :=
    (IsScalarTower.algebraMap_eq R _ L).symm.trans (IsScalarTower.algebraMap_eq R _ L)
  rw [aeval_def, ← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left, hbase, hcoord,
    hP.eval₂_const_mul, ← eval₂_comp_left, Away.val_mk, ← aeval_def,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
  congr 1
  · simp
  · exact Subtype.ext (by simp)

end MvPolynomial.IsHomogeneous
