/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Heisenberg
public import TauCeti.RingTheory.DifferentialPolynomial.Screening

/-!
# The Virasoro λ-bracket and the Miura transformation

If `u` is a differential polynomial with `{u_λ u} = c λ`, then its Miura transform `q = u² - u'`
satisfies

`{q_λ q} = c (4 q λ + 2 q' - λ³)`.

The right-hand side depends only on `q`, so it defines a λ-bracket on the differential polynomials
in one indeterminate `q`, the *Virasoro λ-bracket*, with the central term `-c λ³`. If `4 c` is
invertible, then `L = q / (2 c)` satisfies the usual formula
`{L_λ L} = 2 L λ + L' - λ³ / (4 c)`.

The substitution `q ↦ u² - u'` is a homomorphism from the Virasoro λ-bracket. For the Heisenberg
λ-bracket in one indeterminate `u` it is injective, and so the Jacobi identity for the Virasoro
λ-bracket at constants follows from the one for the Heisenberg λ-bracket. Over the ring of constants
`k[λ][μ]` this gives the Jacobi identity for the coefficients.

## Main definitions

* `TauCeti.DifferentialPolynomial.virasoroMatrix c`: the matrix of the Virasoro λ-bracket. The
  bracket itself is `lambdaBracket (virasoroMatrix c)`.

## Main results

* `TauCeti.DifferentialPolynomial.lambdaBracket_sq_sub_deriv`: the bracket of a Miura transform.
* `TauCeti.DifferentialPolynomial.map_lambdaBracket_virasoroMatrix`: the Miura substitution is a
  homomorphism of λ-brackets.
* `TauCeti.DifferentialPolynomial.formalAdjoint_lambdaBracket_virasoroMatrix`: skew-symmetry.
* `TauCeti.DifferentialPolynomial.lie_lambdaBracketAt_virasoroMatrix`: the Jacobi identity at
  constants of `k`.
* `TauCeti.DifferentialPolynomial.coeff_lambdaBracket_virasoroMatrix_jacobi`: the Jacobi identity
  for the coefficients.
* `TauCeti.DifferentialPolynomial.lambdaBracket_screeningKerGen_self`: the bracket of
  `(yᵢ / 2)² - (yᵢ / 2)'`, which for `A i i = 2` is one of the generators of the kernel of the
  `i`-th screening derivation.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing
open MvPolynomial (C X)
open OreExtension (coeff smul_eq_C_mul)

variable {k ι : Type*} [CommRing k]

/-- **The matrix of the Virasoro λ-bracket**, with the single entry
`{q_λ q} = c (4 q λ + 2 q' - λ³)`. The bracket itself is `lambdaBracket (virasoroMatrix c)`. -/
def virasoroMatrix (c : k) : Matrix Unit Unit (deriv k Unit).OperatorRing := fun _ _ ↦
  c • (4 • (OreExtension.C (X ((), 0)) * OreExtension.X) + 2 • OreExtension.C (X ((), 1)) -
    OreExtension.X ^ 3)

@[simp]
theorem virasoroMatrix_apply (c : k) (i j : Unit) : virasoroMatrix c i j =
    c • (4 • (OreExtension.C (X ((), 0)) * OreExtension.X) + 2 • OreExtension.C (X ((), 1)) -
      OreExtension.X ^ 3) :=
  (rfl)

/-- The matrix of the Virasoro λ-bracket is skew-adjoint. -/
theorem formalAdjoint_virasoroMatrix (c : k) (i j : Unit) :
    formalAdjoint (virasoroMatrix c i j) = -virasoroMatrix c j i := by
  simp only [virasoroMatrix_apply, map_smul, map_sub, map_add, map_nsmul, formalAdjoint_mul,
    formalAdjoint_C, formalAdjoint_X, formalAdjoint_pow, neg_mul, X_mul_C, deriv_X,
    Odd.neg_pow (by decide : Odd 3)]
  module

/-- **Skew-symmetry of the Virasoro λ-bracket**: `{b_λ a} = -{a_{-λ-∂} b}`. -/
theorem formalAdjoint_lambdaBracket_virasoroMatrix (c : k) (a b : DifferentialPolynomial k Unit) :
    formalAdjoint (lambdaBracket (virasoroMatrix c) a b) =
      -lambdaBracket (virasoroMatrix c) b a :=
  formalAdjoint_lambdaBracket (formalAdjoint_virasoroMatrix c) a b

/-- The image of the entry of the Virasoro matrix under a homomorphism `φ` of differential rings
over a homomorphism `ψ` of the rings of constants. -/
private theorem map_virasoroMatrix_apply {K κ : Type*} [CommRing K] {ψ : k →+* K}
    {φ : DifferentialPolynomial k Unit →+* DifferentialPolynomial K κ}
    (hC : ∀ r, φ (C r) = C (ψ r)) (hφ : ∀ a, φ (deriv k Unit a) = deriv K κ (φ a))
    (c : k) (i j : Unit) : map φ hφ (virasoroMatrix c i j) =
      ψ c • (4 • (OreExtension.C (φ (X ((), 0))) * OreExtension.X) +
        2 • OreExtension.C (φ (X ((), 1))) - OreExtension.X ^ 3) := by
  simp only [virasoroMatrix_apply, Algebra.smul_def (R := k), Algebra.smul_def (R := K),
    OreExtension.algebraMap_apply, map_mul, map_sub (map _ _), map_add (map _ _),
    map_nsmul (map _ _)]
  simp [-nsmul_eq_mul, hC]

/-- The matrix of the Virasoro λ-bracket is compatible with a change of the ring of constants. -/
theorem virasoroMatrix_map {K : Type*} [CommRing K] (ψ : k →+* K) (c : k) :
    (virasoroMatrix c).map (map (MvPolynomial.map ψ) (map_deriv ψ)) = virasoroMatrix (ψ c) := by
  ext i j : 2
  rw [Matrix.map_apply, map_virasoroMatrix_apply (MvPolynomial.map_C ψ), MvPolynomial.map_X,
    MvPolynomial.map_X, virasoroMatrix_apply]

variable {H : Matrix ι ι (deriv k ι).OperatorRing}

/-- **The bracket of a Miura transform.** If `{u_λ u} = c λ`, then `q = u² - u'` satisfies
`{q_λ q} = c (4 q λ + 2 q' - λ³)`. -/
theorem lambdaBracket_sq_sub_deriv {c : k} {u : DifferentialPolynomial k ι}
    (hu : lambdaBracket H u u = c • OreExtension.X) :
    lambdaBracket H (u ^ 2 - deriv k ι u) (u ^ 2 - deriv k ι u) =
      c • (4 • (OreExtension.C (u ^ 2 - deriv k ι u) * OreExtension.X) +
        2 • OreExtension.C (deriv k ι (u ^ 2 - deriv k ι u)) - OreExtension.X ^ 3) := by
  have h (f : DifferentialPolynomial k ι) (P : (deriv k ι).OperatorRing) :
      OreExtension.X * (OreExtension.C f * P) =
        OreExtension.C f * (OreExtension.X * P) + OreExtension.C (deriv k ι f) * P := by
    simpa only [smul_eq_C_mul] using X_mul_smul (deriv k ι) f P
  simp only [pow_succ, pow_zero, one_mul, map_sub, sub_apply, lambdaBracket_mul_left, hu,
    smul_eq_C_mul, lambdaBracket_deriv_left, lambdaBracket_deriv_right, smul_mul_assoc,
    mul_smul_comm, X_mul_C, mul_add, mul_assoc, h, Derivation.leibniz, map_add, smul_eq_mul,
    OreExtension.C_mul, sub_mul, mul_neg]
  module

/-- **The Miura substitution is a homomorphism of λ-brackets.** If `{u_λ u} = c λ`, then the
substitution `q ↦ u² - u'` maps the Virasoro λ-bracket to the given one. -/
theorem map_lambdaBracket_virasoroMatrix {c : k} {u : DifferentialPolynomial k ι}
    (hu : lambdaBracket H u u = c • OreExtension.X) (a b : DifferentialPolynomial k Unit) :
    map (lift (deriv k ι) fun _ : Unit ↦ u ^ 2 - deriv k ι u).toRingHom
        (lift_deriv (deriv k ι) _) (lambdaBracket (virasoroMatrix c) a b) =
      lambdaBracket H (lift (deriv k ι) (fun _ ↦ u ^ 2 - deriv k ι u) a)
        (lift (deriv k ι) (fun _ ↦ u ^ 2 - deriv k ι u) b) := by
  refine map_lambdaBracket _ (fun i j ↦ ?_) a b
  rw [map_virasoroMatrix_apply (ψ := .id k) (MvPolynomial.algHom_C _)]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_X, Function.iterate_zero, id_eq,
    Function.iterate_one, lambdaBracket_sq_sub_deriv hu, RingHom.id_apply]

/-- **The Jacobi identity for the Virasoro λ-bracket** at constants `l` and `m`. -/
theorem lie_lambdaBracketAt_virasoroMatrix (c l m : k) (a b : DifferentialPolynomial k Unit) :
    ⁅lambdaBracketAt (virasoroMatrix c) l a, lambdaBracketAt (virasoroMatrix c) m b⁆ =
      lambdaBracketAt (virasoroMatrix c) (l + m) (lambdaBracketAt (virasoroMatrix c) l a b) := by
  let A : Matrix Unit Unit k := fun _ _ ↦ c
  have hu : lambdaBracket (heisenbergMatrix A) (X ((), 0)) (X ((), 0)) = c • OreExtension.X := by
    rw [lambdaBracket_X_zero_X_zero, heisenbergMatrix_apply]
  let φ : DifferentialPolynomial k Unit →ₐ[k] DifferentialPolynomial k Unit :=
    lift (deriv k Unit) fun _ ↦ X ((), 0) ^ 2 - deriv k Unit (X ((), 0))
  have hφ : Function.Injective φ := by
    simpa [φ] using lift_sq_sub_deriv_injective (k := k) (ι := Unit)
  have h (l : k) (a b : DifferentialPolynomial k Unit) :
      φ (lambdaBracketAt (virasoroMatrix c) l a b) =
        lambdaBracketAt (heisenbergMatrix A) l (φ a) (φ b) :=
    map_lambdaBracketAt (ψ := .id k) (φ := φ.toRingHom) (MvPolynomial.algHom_C _)
      (lift_deriv _ _) (fun i j ↦ by
        have h := map_lambdaBracket_virasoroMatrix hu (X (i, 0)) (X (j, 0))
        rwa [lambdaBracket_X_zero_X_zero] at h) l a b
  refine Derivation.ext fun p ↦ hφ ?_
  have hJ := congr($(lie_lambdaBracketAt_heisenbergMatrix (c := A) rfl l m (φ a) (φ b)) (φ p))
  simpa only [Derivation.commutator_apply, map_sub, h] using hJ

/-- **The Jacobi identity for the coefficients of the Virasoro λ-bracket.** -/
theorem coeff_lambdaBracket_virasoroMatrix_jacobi (c : k) (m n : ℕ)
    (a b f : DifferentialPolynomial k Unit) :
    coeff (lambdaBracket (virasoroMatrix c) a (coeff (lambdaBracket (virasoroMatrix c) b f) n)) m -
        coeff (lambdaBracket (virasoroMatrix c) b
          (coeff (lambdaBracket (virasoroMatrix c) a f) m)) n =
      ∑ p ∈ Finset.antidiagonal (m + n), p.2.choose n •
        coeff (lambdaBracket (virasoroMatrix c)
          (coeff (lambdaBracket (virasoroMatrix c) a b) p.1) f) p.2 :=
  coeff_lambdaBracket_jacobi_of_lie (virasoroMatrix_map _ c).symm
    (lie_lambdaBracketAt_virasoroMatrix _ _ _ _ _) m n f

/-- For the Heisenberg λ-bracket of a matrix `A`, the element `q = (yᵢ / 2)² - (yᵢ / 2)'` satisfies
`{q_λ q} = (A i i / 4) (4 q λ + 2 q' - λ³)`. If `A i i = 2`, then `q` is one of the generators of
the kernel of the `i`-th screening derivation, and the bracket is `2 q λ + q' - λ³ / 2`. -/
theorem lambdaBracket_screeningKerGen_self [Invertible (2 : k)] (A : Matrix ι ι k) (i : ι) :
    lambdaBracket (heisenbergMatrix A) (screeningKerGen A i i) (screeningKerGen A i i) =
      (⅟2 ^ 2 * A i i) • (4 • (OreExtension.C (screeningKerGen A i i) * OreExtension.X) +
        2 • OreExtension.C (deriv k ι (screeningKerGen A i i)) - OreExtension.X ^ 3) := by
  have h : screeningKerGen A i i = (C ⅟2 * X (i, 0)) ^ 2 - deriv k ι (C ⅟2 * X (i, 0)) := by
    simp
  rw [h]
  refine lambdaBracket_sq_sub_deriv ?_
  simp only [← MvPolynomial.smul_eq_C_mul, map_smul, Derivation.map_smul, smul_apply,
    lambdaBracket_X_zero_X_zero, heisenbergMatrix_apply, smul_smul]
  congr 1
  ring

end TauCeti.DifferentialPolynomial
