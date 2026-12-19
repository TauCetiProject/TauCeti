/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.GradedBialgebra
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis

/-!
# The map from a connected graded bialgebra with a character to the quasisymmetric functions

Let `B` be a bialgebra over a commutative semiring `R`, graded by submodules `𝒜 n` for `n : ℕ`,
whose comultiplication preserves degree and whose elements of degree `0` are the scalars, and let
`ζ : B →ₐ[R] R` be a character. For each `d` the algebra map
`Ψ_d : B →ₐ[R] MvPolynomial (Fin d) R` of `AlgHom.toQuasisymmetricPolynomial` has quasisymmetric
values, sends elements of degree `n` to homogeneous polynomials of degree `n`, and turns into
`Ψ_d` when the last variable of `Ψ_(d+1)` is set to zero. So the `Ψ_d` are the specializations of
one algebra map `Ψ : B →ₐ[R] QSym_R` to the ring of quasisymmetric functions,
`AlgHom.toQuasisymmetricFunction`.

The map `Ψ` is graded, with `Ψ(b) = ∑_(α ⊨ n) ζ_α(b) M_α` for `b` of degree `n`, where `ζ_α` is the
functional `AlgHom.compositionFunctional` and `M_α` the monomial quasisymmetric function. For
every `b` the coordinate of `Ψ(b)` at `M_α` is `ζ_α(b)`. Substituting `1` for `x_0` and `0` for the
other variables turns `Ψ(b)` into `ζ(b)`: the character `ζ_Q` of `QSym_R` given by this
substitution, `TauCeti.QuasisymmetricFunction.eval` at `(1, 0, …, 0)`, satisfies `ζ_Q ∘ Ψ = ζ`.

The map `Ψ` is assembled from the `Ψ_d` through `TauCeti.QuasisymmetricFunction.ext_specialization`,
as the inclusion `TauCeti.SymmetricFunction.toQuasisymmetricFunction` of the symmetric functions is
assembled from the inclusions in each finite alphabet.

## Main definitions

* `AlgHom.toQuasisymmetricFunction ζ hΔ h₀`: the algebra map `Ψ : B →ₐ[R] QSym_R`.

## Main results

* `AlgHom.specialization_toQuasisymmetricFunction`: the specialization of `Ψ` to `d` variables is
  `Ψ_d`.
* `AlgHom.toQuasisymmetricFunction_of_mem`: `Ψ(b) = ∑_(α ⊨ n) ζ_α(b) M_α` for `b` of degree `n`.
* `AlgHom.monomialBasis_repr_toQuasisymmetricFunction`: the coordinate of `Ψ(b)` at `M_α` is
  `ζ_α(b)`.
* `AlgHom.eval_single_comp_toQuasisymmetricFunction`: `ζ_Q ∘ Ψ = ζ`.

## References

* M. Aguiar, N. Bergeron, F. Sottile, *Combinatorial Hopf algebras and generalized Dehn–Sommerville
  relations*, Compos. Math. 142 (2006), Theorem 4.1, over a field and for finite-dimensional
  homogeneous components.
* D. Grinberg, V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Theorem 7.1.3, over a
  commutative ring.
-/

public section

open MvPolynomial TauCeti

namespace AlgHom

variable {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B] (ζ : B →ₐ[R] R)
  {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := B)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)
  (h₀ : Function.Surjective (algebraMap R (𝒜 0)))

/-- The maps `Ψ_d` on the elements of degree `n`, as a quasisymmetric function of degree `n`. -/
private noncomputable def toStableQuasisymmetric (n : ℕ) :
    𝒜 n →ₗ[R] stableQuasisymmetricSubmodule R n :=
  LinearMap.codRestrict _
    (LinearMap.pi fun d => (ζ.toQuasisymmetricPolynomial 𝒜 d).toLinearMap ∘ₗ (𝒜 n).subtype)
    fun b => mem_stableQuasisymmetricSubmodule.mpr fun d =>
      ⟨ζ.isQuasisymmetric_toQuasisymmetricPolynomial hΔ h₀ d b,
        ζ.isHomogeneous_toQuasisymmetricPolynomial hΔ h₀ d b.property,
        ζ.aeval_snoc_zero_toQuasisymmetricPolynomial hΔ h₀ d b⟩

/-- The linear map underlying `Ψ`: apply the maps `Ψ_d` to each homogeneous component. -/
private noncomputable def toQuasisymmetricFunctionLinearMap :
    B →ₗ[R] QuasisymmetricFunction R :=
  DirectSum.lmap (toStableQuasisymmetric ζ hΔ h₀) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private theorem specialization_toQuasisymmetricFunctionLinearMap (d : ℕ) (b : B) :
    QuasisymmetricFunction.specialization R d (toQuasisymmetricFunctionLinearMap ζ hΔ h₀ b) =
      ζ.toQuasisymmetricPolynomial 𝒜 d b := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp only [map_zero]
  | homogeneous b =>
    -- An element of degree `n` decomposes as itself in degree `n`.
    simp only [toQuasisymmetricFunctionLinearMap, toStableQuasisymmetric, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
      DirectSum.lmap_of, QuasisymmetricFunction.specialization_of, stableQuasisymmetricProj_apply,
      LinearMap.codRestrict_apply, LinearMap.pi_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply]
  | add b c hb hc => rw [map_add, map_add, hb, hc, map_add]

/-- **The algebra map `Ψ` from a connected graded bialgebra with a character to the quasisymmetric
functions.** Let the comultiplication of `B` preserve degree (`hΔ`) and let every element of degree
`0` be a scalar (`h₀`). Then `Ψ` sends `b` to the quasisymmetric function whose specialization to
`d` variables is `Ψ_d(b)` (`AlgHom.specialization_toQuasisymmetricFunction`), with `Ψ_d` the
algebra map `AlgHom.toQuasisymmetricPolynomial`. It is graded, with
`Ψ(b) = ∑_(α ⊨ n) ζ_α(b) M_α` for `b` of degree `n` (`AlgHom.toQuasisymmetricFunction_of_mem`). -/
noncomputable def toQuasisymmetricFunction : B →ₐ[R] QuasisymmetricFunction R :=
  AlgHom.ofLinearMap (toQuasisymmetricFunctionLinearMap ζ hΔ h₀)
    (QuasisymmetricFunction.ext_specialization fun d => by
      rw [specialization_toQuasisymmetricFunctionLinearMap, map_one, map_one])
    fun a b => QuasisymmetricFunction.ext_specialization fun d => by
      simp only [map_mul, specialization_toQuasisymmetricFunctionLinearMap]

/-- **The specializations of `Ψ` are the maps `Ψ_d`**: the specialization to `d` variables of the
quasisymmetric function `Ψ(b)` is `Ψ_d(b)`. -/
@[simp]
theorem specialization_toQuasisymmetricFunction (d : ℕ) (b : B) :
    QuasisymmetricFunction.specialization R d (ζ.toQuasisymmetricFunction hΔ h₀ b) =
      ζ.toQuasisymmetricPolynomial 𝒜 d b := by
  rw [toQuasisymmetricFunction, AlgHom.ofLinearMap_apply,
    specialization_toQuasisymmetricFunctionLinearMap]

/-- **The expansion of `Ψ` in the monomial quasisymmetric functions**: `Ψ` is graded, and
`Ψ(b) = ∑_(α ⊨ n) ζ_α(b) M_α` for `b` of degree `n`. -/
theorem toQuasisymmetricFunction_of_mem {n : ℕ} {b : B} (hb : b ∈ 𝒜 n) :
    ζ.toQuasisymmetricFunction hΔ h₀ b = DirectSum.of _ n
      (∑ α : Composition n, ζ.compositionFunctional 𝒜 α b • stableMonomialQuasisymmetric R α) :=
  QuasisymmetricFunction.ext_specialization fun d => by
    simp [ζ.toQuasisymmetricPolynomial_of_mem hΔ h₀ d hb]

/-- **The monomial coordinates of `Ψ` are the functionals `ζ_α`**: for every `b`, the coordinate of
`Ψ(b)` at the monomial quasisymmetric function `M_α` is `ζ_α(b)`. -/
theorem monomialBasis_repr_toQuasisymmetricFunction (b : B) (α : Σ n : ℕ, Composition n) :
    (QuasisymmetricFunction.monomialBasis R).repr (ζ.toQuasisymmetricFunction hΔ h₀ b) α =
      ζ.compositionFunctional 𝒜 α.2 b := by
  -- Read the coordinate off the coefficient of `x_0^(a_0) ⋯ x_(k-1)^(a_(k-1))` in `k` variables.
  rw [QuasisymmetricFunction.monomialBasis_repr_eq_coeff_specialization _ α (φ := id)
      strictMono_id, specialization_toQuasisymmetricFunction,
    ζ.coeff_toQuasisymmetricPolynomial_eq_compositionFunctional hΔ h₀ b _
      (α.2.degree_sum_single_blocksFun id), α.2.ofFinsupp_sum_single strictMono_id]

/-- **`Ψ` recovers the character**: evaluating `Ψ(b)` at `x_0 = 1` and `x_i = 0` for `i ≥ 1`
gives `ζ(b)`, in every alphabet `Fin (d + 1)`. -/
@[simp]
theorem eval_single_toQuasisymmetricFunction (d : ℕ) (b : B) :
    QuasisymmetricFunction.eval R (Pi.single 0 1 : Fin (d + 1) → R)
      (ζ.toQuasisymmetricFunction hΔ h₀ b) = ζ b := by
  rw [QuasisymmetricFunction.eval_apply, specialization_toQuasisymmetricFunction,
    ζ.aeval_single_toQuasisymmetricPolynomial hΔ h₀]

/-- **`ζ_Q ∘ Ψ = ζ`**, for the character `ζ_Q` of `QSym_R` that evaluates at `x_0 = 1` and
`x_i = 0` for `i ≥ 1`, in any alphabet `Fin (d + 1)`. -/
theorem eval_single_comp_toQuasisymmetricFunction (d : ℕ) :
    (QuasisymmetricFunction.eval R (Pi.single 0 1 : Fin (d + 1) → R)).comp
      (ζ.toQuasisymmetricFunction hΔ h₀) = ζ :=
  AlgHom.ext (ζ.eval_single_toQuasisymmetricFunction hΔ h₀ d)

end AlgHom
