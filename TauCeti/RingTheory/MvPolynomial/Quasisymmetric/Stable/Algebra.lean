/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra

/-!
# The graded algebra of quasisymmetric functions

The quasisymmetric functions of degree `n` over a commutative semiring `R`, the compatible families
`TauCeti.stableQuasisymmetricSubmodule R n`, are multiplied componentwise: setting a variable to
zero is a ring homomorphism, quasisymmetric polynomials form a subalgebra, and the product of
homogeneous polynomials of degrees `n` and `m` has degree `n + m`. So these submodules of the
product of the polynomial rings form a graded monoid (`SetLike.GradedMonoid`), and the direct sum
of the degree-`n` pieces, the **ring of quasisymmetric functions** `QSym_R`, inherits Mathlib's
graded commutative `R`-algebra structure on internally graded submodules. It plays the role of
the ring of symmetric functions `TauCeti.SymmetricFunction R`.

Reading off the members of the families in `d` variables is an algebra homomorphism to the
polynomial ring. These specializations detect equality, and recover each homogeneous component.

Every symmetric function is quasisymmetric: the componentwise inclusions assemble into an injective
graded algebra homomorphism `ι : Λ_R → QSym_R`,
`TauCeti.SymmetricFunction.toQuasisymmetricFunction R`, which commutes with the specializations.

## Main definitions

* `TauCeti.QuasisymmetricFunction R`: the ring of quasisymmetric functions, the direct sum over `n`
  of the quasisymmetric functions of degree `n`. It is a commutative `R`-algebra, and a commutative
  ring when `R` is one.
* `TauCeti.QuasisymmetricFunction.specialization R d`: the algebra homomorphism from `QSym_R` to
  polynomials in `Fin d`, which sets all but `d` of the variables to zero. It is the inclusion
  `DirectSum.coeAlgHom` followed by evaluation at `d`.
* `TauCeti.QuasisymmetricFunction.eval R a`: the evaluation at a family `a : Fin d → A`, the
  specialization to `d` variables followed by substituting `a`.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction R`: the algebra homomorphism
  `ι : Λ_R → QSym_R`.

## Main results

* `TauCeti.QuasisymmetricFunction.ext_specialization`: a quasisymmetric function is determined by
  its specializations to all finite alphabets.
* `TauCeti.QuasisymmetricFunction.aeval_snoc_zero_specialization`,
  `TauCeti.QuasisymmetricFunction.killCompl_specialization`: the specializations are compatible,
  along the last variable and along every inclusion `Fin d → Fin e`.
* `TauCeti.QuasisymmetricFunction.isQuasisymmetric_specialization`: every specialization is a
  quasisymmetric polynomial.
* `TauCeti.QuasisymmetricFunction.homogeneousComponent_specialization`: the component of degree `n`
  of a specialization is the specialization of the component of degree `n`.
* `TauCeti.SymmetricFunction.specialization_toQuasisymmetricFunction`: `ι` commutes with the
  specializations.
* `TauCeti.SymmetricFunction.coe_toQuasisymmetricFunction`: `ι` is the direct sum of the inclusions
  in each degree.
* `TauCeti.SymmetricFunction.toQuasisymmetricFunction_injective`: `ι` is injective.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1: the ring `QSym` as a
  subring of the power series in countably many variables, containing `Λ`.
-/

public section

namespace TauCeti

open MvPolynomial DirectSum

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- **The quasisymmetric functions form a graded monoid** inside the product of the polynomial
rings: the constant family `1` has degree zero, and the componentwise product of families of
degrees `n` and `m` is a family of degree `n + m`, because setting a variable to zero is a ring
homomorphism, quasisymmetric polynomials form a subalgebra, and degrees of homogeneous polynomials
add. The graded commutative algebra structure on `TauCeti.QuasisymmetricFunction` is inherited
from this instance. -/
instance : SetLike.GradedMonoid (stableQuasisymmetricSubmodule R) where
  one_mem := mem_stableQuasisymmetricSubmodule.mpr fun d =>
    ⟨IsQuasisymmetric.one, isHomogeneous_one _ _, map_one _⟩
  mul_mem n m f g hf hg := mem_stableQuasisymmetricSubmodule.mpr fun d =>
    have hf := mem_stableQuasisymmetricSubmodule.mp hf d
    have hg := mem_stableQuasisymmetricSubmodule.mp hg d
    ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, by simp only [Pi.mul_apply, map_mul, hf.2.2, hg.2.2]⟩

variable (R)

/-- **The ring of quasisymmetric functions** `QSym_R` over a commutative semiring `R`: the direct
sum over `n` of the quasisymmetric functions of degree `n`, with the componentwise product of
compatible families. -/
abbrev QuasisymmetricFunction : Type _ :=
  ⨁ n, stableQuasisymmetricSubmodule R n

namespace QuasisymmetricFunction

/-- **The specialization of quasisymmetric functions to the alphabet `Fin d`**: the algebra
homomorphism sending a quasisymmetric function of degree `n` to its member in `d` variables. -/
noncomputable def specialization (d : ℕ) :
    QuasisymmetricFunction R →ₐ[R] MvPolynomial (Fin d) R :=
  (Pi.evalAlgHom R (fun d => MvPolynomial (Fin d) R) d).comp
    (DirectSum.coeAlgHom (stableQuasisymmetricSubmodule R))

variable {R}

/-- A quasisymmetric function of degree `n` specializes to its member in `d` variables. -/
@[simp]
theorem specialization_of (d : ℕ) (f : stableQuasisymmetricSubmodule R n) :
    specialization R d (DirectSum.of _ n f) = stableQuasisymmetricProj R n d f := by
  rw [specialization, AlgHom.comp_apply, DirectSum.coeAlgHom_of, Pi.evalAlgHom_apply,
    stableQuasisymmetricProj_apply]

/-- **The specializations are compatible**: setting the last of `d + 1` variables to zero turns the
specialization to `d + 1` variables into the specialization to `d` variables.

Not a `simp` lemma, for the reason recorded at
`TauCeti.aeval_snoc_zero_stableQuasisymmetricProj`. -/
theorem aeval_snoc_zero_specialization (d : ℕ) (x : QuasisymmetricFunction R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (specialization R (d + 1) x) =
      specialization R d x :=
  AlgHom.congr_fun (φ₁ := (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).comp
      (specialization R (d + 1))) (φ₂ := specialization R d)
    (DirectSum.algHom_ext R _ fun n f => by
      rw [AlgHom.comp_apply, specialization_of, specialization_of,
        aeval_snoc_zero_stableQuasisymmetricProj]) x

/-- **The specializations are compatible along every inclusion of alphabets**: discarding all but
the first `d` of `e ≥ d` variables (setting the others to zero) turns the specialization to `e`
variables into the specialization to `d` variables. -/
theorem killCompl_specialization {d e : ℕ} (h : d ≤ e) (x : QuasisymmetricFunction R) :
    killCompl (Fin.castLE_injective h) (specialization R e x) = specialization R d x :=
  killCompl_castLE_eq_of_aeval_snoc_zero (p := (specialization R · x))
    (fun d => aeval_snoc_zero_specialization d x) h

/-- **A specialization of a quasisymmetric function is a quasisymmetric polynomial.** -/
theorem isQuasisymmetric_specialization (d : ℕ) (x : QuasisymmetricFunction R) :
    (specialization R d x).IsQuasisymmetric := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact IsQuasisymmetric.zero
  | of n f =>
    rw [specialization_of]
    exact isQuasisymmetric_stableQuasisymmetricProj d f
  | add x y hx hy => rw [map_add]; exact hx.add hy

/-- **The homogeneous component of degree `n` of a specialization** is the specialization of the
component of degree `n`. -/
theorem homogeneousComponent_specialization (n d : ℕ) (x : QuasisymmetricFunction R) :
    homogeneousComponent n (specialization R d x) = stableQuasisymmetricProj R n d (x n) :=
  (homogeneousComponent_addMonoidHom_directSum (specialization R d).toAddMonoidHom
    (fun m f => by simpa using isHomogeneous_stableQuasisymmetricProj d f) n x).trans
    (specialization_of d (x n))

/-- **A quasisymmetric function is determined by its specializations to all finite alphabets.** -/
theorem ext_specialization {x y : QuasisymmetricFunction R}
    (h : ∀ d, specialization R d x = specialization R d y) : x = y := by
  refine DirectSum.ext fun n => stableQuasisymmetricSubmodule_ext fun d => ?_
  have := congrArg (homogeneousComponent n) (h d)
  rwa [homogeneousComponent_specialization, homogeneousComponent_specialization] at this

section Eval

variable {A : Type*} [CommSemiring A] [Algebra R A]

variable (R) in
/-- **The evaluation at a finite family** `a = (a₀, …, a_(d-1))` of elements of `A`: the
specialization to `d` variables followed by substituting `aᵢ` for the variable `xᵢ`. -/
noncomputable def eval {d : ℕ} (a : Fin d → A) : QuasisymmetricFunction R →ₐ[R] A :=
  (aeval a).comp (specialization R d)

/-- The evaluation at `a` substitutes `a` into the specialization to `d` variables. -/
theorem eval_apply {d : ℕ} (a : Fin d → A) (x : QuasisymmetricFunction R) :
    eval R a x = aeval a (specialization R d x) :=
  (rfl)

/-- **Renaming the variables of a specialization is an evaluation**: the specialization to `k`
variables followed by renaming along `g` is the evaluation at the family of variables `X ∘ g`. -/
theorem rename_comp_specialization {k : ℕ} {τ : Type*} (g : Fin k → τ) :
    (rename g).comp (specialization R k) = eval R (X ∘ g : Fin k → MvPolynomial τ R) :=
  AlgHom.ext fun x => by rw [AlgHom.comp_apply, eval_apply, rename_eq_aeval]

/-- The evaluation of a homogeneous quasisymmetric function substitutes `a` into its member in `d`
variables. -/
@[simp]
theorem eval_of {d : ℕ} (a : Fin d → A) (f : stableQuasisymmetricSubmodule R n) :
    eval R a (DirectSum.of _ n f) = aeval a (stableQuasisymmetricProj R n d f) := by
  rw [eval_apply, specialization_of]

end Eval

end QuasisymmetricFunction

namespace SymmetricFunction

/-- A symmetric function of degree `n`, as an element of the ring of quasisymmetric functions. -/
private noncomputable def toQuasisymmetricFunctionAux (n : ℕ) :
    stableSymmetricSubmodule R n →ₗ[R] QuasisymmetricFunction R :=
  DirectSum.lof R ℕ (fun n => stableQuasisymmetricSubmodule R n) n ∘ₗ
    stableSymmetricToQuasisymmetric R n

private theorem toQuasisymmetricFunctionAux_apply (n : ℕ) (f : stableSymmetricSubmodule R n) :
    toQuasisymmetricFunctionAux R n f = DirectSum.of _ n (stableSymmetricToQuasisymmetric R n f) :=
  (rfl)

/-- **The inclusion of the symmetric functions into the quasisymmetric functions**, the graded
algebra homomorphism `ι : Λ_R → QSym_R` that views a compatible family of symmetric polynomials
as a compatible family of quasisymmetric polynomials. -/
noncomputable def toQuasisymmetricFunction :
    SymmetricFunction R →ₐ[R] QuasisymmetricFunction R :=
  DirectSum.toAlgebra R _ (toQuasisymmetricFunctionAux R)
    (QuasisymmetricFunction.ext_specialization fun d => by
      simp [toQuasisymmetricFunctionAux_apply])
    fun f g => QuasisymmetricFunction.ext_specialization fun d => by
      simp [toQuasisymmetricFunctionAux_apply]

variable {R}

/-- **`ι` is graded**: it sends a symmetric function of degree `n` to the same family, as a
quasisymmetric function of degree `n`. -/
@[simp]
theorem toQuasisymmetricFunction_of (f : stableSymmetricSubmodule R n) :
    toQuasisymmetricFunction R (DirectSum.of _ n f) =
      DirectSum.of _ n (stableSymmetricToQuasisymmetric R n f) := by
  rw [toQuasisymmetricFunction, DirectSum.toAlgebra_apply]
  exact (DirectSum.toSemiring_of (fun i => (toQuasisymmetricFunctionAux R i).toAddMonoidHom) _ _
    n f).trans (toQuasisymmetricFunctionAux_apply R n f)

/-- As a function, `ι` is the direct sum of the degreewise inclusions
`TauCeti.stableSymmetricToQuasisymmetric`. -/
theorem coe_toQuasisymmetricFunction :
    ⇑(toQuasisymmetricFunction R) = DirectSum.lmap (stableSymmetricToQuasisymmetric R) := by
  have h : (toQuasisymmetricFunction R).toLinearMap =
      DirectSum.lmap (stableSymmetricToQuasisymmetric R) :=
    DirectSum.linearMap_ext R fun _ => LinearMap.ext fun f => by simp [DirectSum.lof_eq_of]
  rw [← h, AlgHom.coe_toLinearMap]

/-- The component of degree `n` of `ι x` is the component of `x` of degree `n`, as a quasisymmetric
function. -/
@[simp]
theorem toQuasisymmetricFunction_apply (x : SymmetricFunction R) (n : ℕ) :
    toQuasisymmetricFunction R x n = stableSymmetricToQuasisymmetric R n (x n) := by
  rw [coe_toQuasisymmetricFunction, DirectSum.lmap_apply]

/-- **`ι` commutes with the specializations**: a symmetric function and the quasisymmetric function
it defines have the same specialization to every finite alphabet. -/
@[simp]
theorem specialization_toQuasisymmetricFunction (d : ℕ) (x : SymmetricFunction R) :
    QuasisymmetricFunction.specialization R d (toQuasisymmetricFunction R x) =
      specialization R d x :=
  AlgHom.congr_fun (φ₁ := (QuasisymmetricFunction.specialization R d).comp
      (toQuasisymmetricFunction R)) (φ₂ := specialization R d)
    (DirectSum.algHom_ext R _ fun n f => by simp) x

/-- **`ι` is injective**: a symmetric function is determined by the quasisymmetric function it
defines. -/
theorem toQuasisymmetricFunction_injective :
    Function.Injective (toQuasisymmetricFunction R) := fun x y h =>
  ext_specialization fun d => by
    simpa using congrArg (QuasisymmetricFunction.specialization R d) h

end SymmetricFunction

end CommSemiring

end TauCeti
