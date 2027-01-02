/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.Langlands.LGroup.EulerFactor.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Euler factors of `GL_n`

The L-group of `GL_n` is the direct product `GL_n(A) × W`, so the standard representation of `GL_n`
gives a representation of it. At the class of `(t, w)` its Euler polynomial is `det (1 - T t)`,
which is `∏ᵢ (1 - αᵢ T)` if `t` has the eigenvalues `αᵢ`.

Let `ρ` be a representation of `GL_n` over a nonarchimedean local field with residue cardinality
`q`, with Satake parameter `t`. The parameter is normalized so that its determinant is the
value at a uniformizer of the character by which scalar matrices act, while the eigenvalues `θ(Tᵢ)`
of the standard Hecke operators carry powers of `q`. In terms of these eigenvalues the Euler factor
is

`L(s, ρ) = (∑ i, (-1) ^ i q ^ (i (i - 1) / 2) θ(Tᵢ) q ^ (-i (s + (n - 1) / 2)))⁻¹`.

So the roots of the Hecke polynomial are `q ^ ((n - 1) / 2)` times the Satake roots, and the
L-function in the variable of the Hecke polynomial is shifted by `(n - 1) / 2`.

## Main results

* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_stdRep_mk`: the Euler polynomial of the
  standard representation.
* `TauCeti.Langlands.LGroup.ConjClass.eulerPolynomial_stdRep_mk_of_charpoly_eq_prod` and
  `TauCeti.Langlands.LGroup.ConjClass.eulerFactor_stdRep_mk_of_charpoly_eq_prod`: the Euler
  polynomial and the Euler factor in terms of the eigenvalues.
* `Representation.HasSatakeParameter.eulerFactor_stdRep_mk`: the Euler factor of a representation
  of `GL_n` in terms of its Hecke eigenvalues.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §13.1.
* T. Tamagawa, *On the ζ-functions of a division algebra*, for the Hecke polynomial.
-/

public section

noncomputable section

open CategoryTheory HeckeRing.GLn IsLocalRing Matrix Polynomial SemidirectProduct
open Subgroup.HeckeFunctionAlgebra TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup.ConjClass

universe u

variable {k : Type u} [CommRing k] {W : Type*} [Group W] {n : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} (hσ : σ = 1) {A : Type*} [CommRing A]
  [Algebra k A]

/-- **The Euler polynomial of the standard representation of `GL_n`** at the class of `x` is
`det (1 - T t)`, where `t` is the matrix of `x`. -/
theorem eulerPolynomial_stdRep_mk (x : LGroup σ A) :
    eulerPolynomial ((stdRep A n).comp (toGeneralLinear hσ)) (.mk x) =
      (toGeneralLinear hσ x).val.charpolyRev := by
  rw [eulerPolynomial_mk_eq_charpolyRev (Pi.basisFun A (Fin n)), MonoidHom.comp_apply,
    stdRep_apply, LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]

/-- **The Euler polynomial in terms of Satake roots**: if the characteristic
polynomial of the matrix of `x` is `∏ᵢ (X - αᵢ)`, then the Euler polynomial of the standard
representation is `∏ᵢ (1 - αᵢ T)`. -/
theorem eulerPolynomial_stdRep_mk_of_charpoly_eq_prod {x : LGroup σ A} {α : Fin n → A}
    (h : (toGeneralLinear hσ x).val.charpoly = ∏ i, (X - C (α i))) :
    eulerPolynomial ((stdRep A n).comp (toGeneralLinear hσ)) (.mk x) =
      ∏ i, (1 - C (α i) * X) :=
  eulerPolynomial_mk_of_charpoly_eq_prod <| by
    rwa [MonoidHom.comp_apply, stdRep_apply, charpoly_mulVecLin]

/-- **The Euler factor in terms of Satake roots**: if the characteristic polynomial of the matrix of
`x` is `∏ᵢ (X - αᵢ)`, then the Euler factor of the standard representation is
`∏ᵢ (1 - αᵢ q ^ (-s))⁻¹`. -/
theorem eulerFactor_stdRep_mk_of_charpoly_eq_prod
    {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ n)} (hσ : σ = 1) {x : LGroup σ ℂ}
    {α : Fin n → ℂ} (h : (toGeneralLinear hσ x).val.charpoly = ∏ i, (X - C (α i))) (q : ℕ) (s : ℂ) :
    eulerFactor ((stdRep ℂ n).comp (toGeneralLinear hσ)) (.mk x) q s =
      ∏ i, (1 - α i * (q : ℂ) ^ (-s))⁻¹ := by
  simp [eulerFactor_def, eulerPolynomial_stdRep_mk_of_charpoly_eq_prod hσ h, eval_prod]

end TauCeti.Langlands.LGroup.ConjClass

namespace Representation.HasSatakeParameter

open TauCeti TauCeti.Langlands TauCeti.Langlands.LGroup

variable {R K V W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module ℂ V] [Group W] {n : ℕ}
  {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra ℂ n)} {hσ : σ = 1}
  {ρ : Representation ℂ (GL (Fin n) K) V} {ϖ : R} {π : Kˣ}

/-- **The Euler factor of `GL_n` in terms of Hecke eigenvalues.** Let the Satake parameter of `ρ` be
the matrix of `x`, and let the Hecke algebra act on the fixed vectors through `θ`, with the
eigenvalues `θ(Tᵢ)` at the standard Hecke operators. With `q` the cardinality of the residue field,
the Euler factor of the standard representation at the class of `x` is
`(∑ i, (-1) ^ i q ^ (i (i - 1) / 2) θ(Tᵢ) q ^ (-i (s + (n - 1) / 2)))⁻¹`. -/
theorem eulerFactor_stdRep_mk {x : LGroup σ ℂ} (h : ρ.HasSatakeParameter R (toGeneralLinear hσ x))
    {θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hθ : ρ.HasSphericalCharacter _ θ) (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (s : ℂ) :
    ConjClass.eulerFactor ((stdRep ℂ n).comp (toGeneralLinear hσ)) (.mk x)
        (Nat.card (ResidueField R)) s =
      (∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * (Nat.card (ResidueField R) : ℂ) ^ (i : ℕ).choose 2 *
        θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n i)) *
          ((Nat.card (ResidueField R) : ℂ) ^ (-(s + (n - 1 : ℕ) / 2))) ^ (i : ℕ))⁻¹ := by
  have hq : (Nat.card (ResidueField R) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hs : (√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) *
      (Nat.card (ResidueField R) : ℂ) ^ (-(s + (n - 1 : ℕ) / 2)) =
        (Nat.card (ResidueField R) : ℂ) ^ (-s) := by
    rw [← Complex.natCast_cpow_one_half, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq]
    ring_nf
  have hP := congrArg (eval ((Nat.card (ResidueField R) : ℂ) ^ (-(s + (n - 1 : ℕ) / 2))))
    (h.charpolyRev_smul_eq hθ hϖ hπ)
  rw [charpolyRev_smul, eval_comp, eval_mul, eval_C, eval_X, hs] at hP
  rw [ConjClass.eulerFactor_def, ConjClass.eulerPolynomial_stdRep_mk, hP]
  simp [eval_finsetSum]

end Representation.HasSatakeParameter
