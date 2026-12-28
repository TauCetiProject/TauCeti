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
λ-bracket follows from the one for the Heisenberg λ-bracket.

## Main definitions

* `TauCeti.DifferentialPolynomial.virasoro c`: the matrix of the Virasoro λ-bracket.

## Main results

* `TauCeti.DifferentialPolynomial.lambdaBracket_sq_sub_deriv`: the bracket of a Miura transform.
* `TauCeti.DifferentialPolynomial.map_lambdaBracket_virasoro`: the Miura substitution is a
  homomorphism of λ-brackets.
* `TauCeti.DifferentialPolynomial.lie_lambdaBracketAt_virasoro`: the Jacobi identity.
* `TauCeti.DifferentialPolynomial.lambdaBracket_screeningKerGen_self`: the brackets of the
  generators `(yᵢ / 2)² - (yᵢ / 2)'` of the kernels of the screening derivations.

## References

* A. Barakat, A. De Sole and V. G. Kac, *Poisson vertex algebras in the theory of Hamiltonian
  equations*, Jpn. J. Math. **4** (2009), 141–252.
-/

public section

noncomputable section

namespace TauCeti.DifferentialPolynomial

open Derivation.OperatorRing
open MvPolynomial (C X rename rename_X rename_injective mkDerivation mkDerivation_X)
open OreExtension (smul_eq_C_mul)

variable {k ι : Type*} [CommRing k]

/-- **The Virasoro λ-bracket**, given by its matrix, which has one entry
`{q_λ q} = c (4 q λ + 2 q' - λ³)`. -/
def virasoro (c : k) : Matrix Unit Unit (deriv k Unit).OperatorRing := fun _ _ ↦
  c • (4 • (OreExtension.C (X ((), 0)) * OreExtension.X) + 2 • OreExtension.C (X ((), 1)) -
    OreExtension.X ^ 3)

theorem virasoro_apply (c : k) (i j : Unit) : virasoro c i j =
    c • (4 • (OreExtension.C (X ((), 0)) * OreExtension.X) + 2 • OreExtension.C (X ((), 1)) -
      OreExtension.X ^ 3) :=
  (rfl)

/-- The matrix of the Virasoro λ-bracket is skew-adjoint. -/
theorem formalAdjoint_virasoro (c : k) (i j : Unit) :
    formalAdjoint (virasoro c i j) = -virasoro c j i := by
  simp only [virasoro_apply, map_smul, map_sub, map_add, map_nsmul, formalAdjoint_mul,
    formalAdjoint_C, formalAdjoint_X, formalAdjoint_pow, neg_mul, X_mul_C, deriv_X,
    Odd.neg_pow (by decide : Odd 3)]
  module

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
    rw [← mul_assoc, X_mul_C, add_mul, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, map_sub, sub_apply, lambdaBracket_mul_left, hu,
    smul_eq_C_mul, lambdaBracket_deriv_left, lambdaBracket_deriv_right, smul_mul_assoc,
    mul_smul_comm, X_mul_C, mul_add, mul_assoc, h, Derivation.leibniz, map_add, smul_eq_mul,
    OreExtension.C_mul, sub_mul, mul_neg]
  module

/-- The elements `yⱼ² - yⱼ'` and their derivatives are algebraically independent. -/
theorem lift_sq_sub_deriv_injective :
    Function.Injective (lift (deriv k ι) fun j ↦ X (j, 0) ^ 2 - X (j, 1)) := by
  -- Adjoin solutions `Tⱼ` of the Riccati equations `δ Tⱼ = Tⱼ² - yⱼ`; then `yⱼ ↦ Tⱼ` is a left
  -- inverse with values in this extension.
  let E := MvPolynomial (ι ⊕ ι × ℕ) k
  let δ : Derivation k E E := mkDerivation k <|
    Sum.elim (fun j ↦ X (.inl j) ^ 2 - X (.inr (j, 0))) fun p ↦ X (.inr (p.1, p.2 + 1))
  have hδ (j : ι) : δ (X (.inl j)) = X (.inl j) ^ 2 - X (.inr (j, 0)) := mkDerivation_X _ _ _
  have hδn (j : ι) (n : ℕ) : δ^[n] (X (.inr (j, 0))) = X (.inr (j, n)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; exact mkDerivation_X _ _ _
  let Ψ : DifferentialPolynomial k ι →ₐ[k] E := lift δ fun j ↦ X (.inl j)
  have hrename : (rename .inr : _ →ₐ[k] E) = lift δ fun j ↦ X (.inr (j, 0)) :=
    MvPolynomial.algHom_ext fun p ↦ by rw [rename_X, lift_X, hδn]
  refine .of_comp (f := Ψ) ?_
  have : Ψ ∘ lift (deriv k ι) (fun j ↦ X (j, 0) ^ 2 - X (j, 1)) = (rename .inr : _ →ₐ[k] E) := by
    funext P
    rw [Function.comp_apply, map_lift _ Ψ (lift_deriv _ _), hrename]
    simp [Ψ, hδ]
  rw [this]
  exact rename_injective _ Sum.inr_injective

/-- **The Miura substitution is a homomorphism of λ-brackets.** If `{u_λ u} = c λ`, then the
substitution `q ↦ u² - u'` maps the Virasoro λ-bracket to the given one. -/
theorem map_lambdaBracket_virasoro {c : k} {u : DifferentialPolynomial k ι}
    (hu : lambdaBracket H u u = c • OreExtension.X) (a b : DifferentialPolynomial k Unit) :
    map (lift (deriv k ι) fun _ : Unit ↦ u ^ 2 - deriv k ι u).toRingHom
        (lift_deriv (deriv k ι) _) (lambdaBracket (virasoro c) a b) =
      lambdaBracket H (lift (deriv k ι) (fun _ ↦ u ^ 2 - deriv k ι u) a)
        (lift (deriv k ι) (fun _ ↦ u ^ 2 - deriv k ι u) b) := by
  refine map_lambdaBracket _ (fun i j ↦ ?_) a b
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_X, Function.iterate_zero, id_eq,
    lambdaBracket_sq_sub_deriv hu, virasoro_apply, Algebra.smul_def (R := k),
    OreExtension.algebraMap_apply, map_mul, map_sub (map _ _), map_add (map _ _),
    map_nsmul (map _ _)]
  simp [-nsmul_eq_mul]

/-- **The Jacobi identity for the Virasoro λ-bracket** at constants `l` and `m`. -/
theorem lie_lambdaBracketAt_virasoro (c l m : k) (a b : DifferentialPolynomial k Unit) :
    ⁅lambdaBracketAt (virasoro c) l a, lambdaBracketAt (virasoro c) m b⁆ =
      lambdaBracketAt (virasoro c) (l + m) (lambdaBracketAt (virasoro c) l a b) := by
  let A : Matrix Unit Unit k := fun _ _ ↦ c
  have hu : lambdaBracket (heisenberg A) (X ((), 0)) (X ((), 0)) = c • OreExtension.X := by
    rw [lambdaBracket_X_X, heisenberg_apply]
  let φ : DifferentialPolynomial k Unit →ₐ[k] DifferentialPolynomial k Unit :=
    lift (deriv k Unit) fun _ ↦ X ((), 0) ^ 2 - deriv k Unit (X ((), 0))
  have hφ : Function.Injective φ := by
    simpa [φ] using lift_sq_sub_deriv_injective (k := k) (ι := Unit)
  have h (l : k) (a b : DifferentialPolynomial k Unit) :
      φ (lambdaBracketAt (virasoro c) l a b) = lambdaBracketAt (heisenberg A) l (φ a) (φ b) :=
    map_lambdaBracketAt (ψ := .id k) (φ := φ.toRingHom) (MvPolynomial.algHom_C _)
      (lift_deriv _ _) (fun i j ↦ by
        rw [← lambdaBracket_X_X (virasoro c)]
        exact map_lambdaBracket_virasoro hu _ _) l a b
  refine Derivation.ext fun p ↦ hφ ?_
  have hJ := congr($(lie_lambdaBracketAt_heisenberg (c := A) rfl l m (φ a) (φ b)) (φ p))
  simpa only [Derivation.commutator_apply, map_sub, h] using hJ

/-- For the Heisenberg λ-bracket of a matrix `A`, the generator `q = (yᵢ / 2)² - (yᵢ / 2)'` of the
kernel of the `i`-th screening derivation satisfies `{q_λ q} = (A i i / 4) (4 q λ + 2 q' - λ³)`. If
`A i i = 2`, this is `2 q λ + q' - λ³ / 2`. -/
theorem lambdaBracket_screeningKerGen_self [Invertible (2 : k)] (A : Matrix ι ι k) (i : ι) :
    lambdaBracket (heisenberg A) (screeningKerGen A i i) (screeningKerGen A i i) =
      (⅟2 ^ 2 * A i i) • (4 • (OreExtension.C (screeningKerGen A i i) * OreExtension.X) +
        2 • OreExtension.C (deriv k ι (screeningKerGen A i i)) - OreExtension.X ^ 3) := by
  have h : screeningKerGen A i i = (C ⅟2 * X (i, 0)) ^ 2 - deriv k ι (C ⅟2 * X (i, 0)) := by
    simp
  rw [h]
  refine lambdaBracket_sq_sub_deriv ?_
  simp only [← MvPolynomial.smul_eq_C_mul, map_smul, Derivation.map_smul, smul_apply,
    lambdaBracket_X_X, heisenberg_apply, smul_smul]
  congr 1
  ring

end TauCeti.DifferentialPolynomial
