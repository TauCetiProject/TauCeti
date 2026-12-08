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
homogeneous polynomials of degrees `n` and `m` has degree `n + m`. This file packages that
multiplication as a graded commutative `R`-algebra structure on the direct sum of the degree-`n`
pieces, the **ring of quasisymmetric functions** `QSym_R`, built in the same way as the ring of
symmetric functions `TauCeti.SymmetricFunction R`.

Reading off the members of the families in `d` variables is an algebra homomorphism to the
polynomial ring. These specializations detect equality, and recover each homogeneous component.

Every symmetric function is quasisymmetric: the componentwise inclusions assemble into an injective
graded algebra homomorphism `ι : Λ_R → QSym_R`,
`TauCeti.SymmetricFunction.toQuasisymmetricFunction R`, which commutes with the specializations.

## Main definitions

* `TauCeti.stableQuasisymmetricOne R`, `TauCeti.stableQuasisymmetricMul R n m`: the unit, and the
  degreewise multiplication `QSymⁿ →ₗ[R] QSymᵐ →ₗ[R] QSymⁿ⁺ᵐ`.
* `TauCeti.QuasisymmetricFunction R`: the ring of quasisymmetric functions, the direct sum over `n`
  of the quasisymmetric functions of degree `n`. It is a commutative `R`-algebra, and a commutative
  ring when `R` is one.
* `TauCeti.QuasisymmetricFunction.specialization R d`: the algebra homomorphism from `QSym_R` to
  polynomials in `Fin d`, which sets all but `d` of the variables to zero.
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

variable {R : Type*} [CommSemiring R] {n m : ℕ}

variable (R) in
/-- The unit of the quasisymmetric functions: the family of constant polynomials `1`. -/
noncomputable def stableQuasisymmetricOne : stableQuasisymmetricSubmodule R 0 :=
  ⟨fun _ => 1, mem_stableQuasisymmetricSubmodule.mpr fun _ =>
    ⟨IsQuasisymmetric.one, isHomogeneous_one _ _, map_one _⟩⟩

/-- The unit of the quasisymmetric functions, read in `d` variables, is the constant polynomial
`1`. -/
@[simp]
theorem stableQuasisymmetricProj_stableQuasisymmetricOne (d : ℕ) :
    stableQuasisymmetricProj R 0 d (stableQuasisymmetricOne R) = 1 := by
  rw [stableQuasisymmetricOne, stableQuasisymmetricProj_mk]

/-- The componentwise product of two compatible families. -/
private noncomputable def stableQuasisymmetricMulAux (f : stableQuasisymmetricSubmodule R n)
    (g : stableQuasisymmetricSubmodule R m) : stableQuasisymmetricSubmodule R (n + m) :=
  ⟨fun d => stableQuasisymmetricProj R n d f * stableQuasisymmetricProj R m d g,
    mem_stableQuasisymmetricSubmodule.mpr fun d =>
      ⟨(isQuasisymmetric_stableQuasisymmetricProj d f).mul
        (isQuasisymmetric_stableQuasisymmetricProj d g),
      (isHomogeneous_stableQuasisymmetricProj d f).mul
        (isHomogeneous_stableQuasisymmetricProj d g),
      by simp only [map_mul, aeval_snoc_zero_stableQuasisymmetricProj]⟩⟩

private theorem stableQuasisymmetricProj_stableQuasisymmetricMulAux (d : ℕ)
    (f : stableQuasisymmetricSubmodule R n) (g : stableQuasisymmetricSubmodule R m) :
    stableQuasisymmetricProj R (n + m) d (stableQuasisymmetricMulAux f g) =
      stableQuasisymmetricProj R n d f * stableQuasisymmetricProj R m d g := by
  rw [stableQuasisymmetricMulAux, stableQuasisymmetricProj_mk]

variable (R n m) in
/-- **The multiplication of quasisymmetric functions in degrees `n` and `m`**: the componentwise
product of compatible families. -/
noncomputable def stableQuasisymmetricMul :
    stableQuasisymmetricSubmodule R n →ₗ[R] stableQuasisymmetricSubmodule R m →ₗ[R]
      stableQuasisymmetricSubmodule R (n + m) :=
  LinearMap.mk₂ R stableQuasisymmetricMulAux
    (fun _ _ _ => stableQuasisymmetricSubmodule_ext fun _ => by
      simp [stableQuasisymmetricProj_stableQuasisymmetricMulAux, add_mul])
    (fun _ _ _ => stableQuasisymmetricSubmodule_ext fun _ => by
      simp [stableQuasisymmetricProj_stableQuasisymmetricMulAux])
    (fun _ _ _ => stableQuasisymmetricSubmodule_ext fun _ => by
      simp [stableQuasisymmetricProj_stableQuasisymmetricMulAux, mul_add])
    (fun _ _ _ => stableQuasisymmetricSubmodule_ext fun _ => by
      simp [stableQuasisymmetricProj_stableQuasisymmetricMulAux])

/-- **The product of quasisymmetric functions is computed in each finite alphabet.** -/
@[simp]
theorem stableQuasisymmetricProj_stableQuasisymmetricMul (d : ℕ)
    (f : stableQuasisymmetricSubmodule R n) (g : stableQuasisymmetricSubmodule R m) :
    stableQuasisymmetricProj R (n + m) d (stableQuasisymmetricMul R n m f g) =
      stableQuasisymmetricProj R n d f * stableQuasisymmetricProj R m d g :=
  stableQuasisymmetricProj_stableQuasisymmetricMulAux d f g

noncomputable instance : GradedMonoid.GOne fun n => stableQuasisymmetricSubmodule R n where
  one := stableQuasisymmetricOne R

noncomputable instance : GradedMonoid.GMul fun n => stableQuasisymmetricSubmodule R n where
  mul f g := stableQuasisymmetricMul R _ _ f g

/-- The graded unit of the quasisymmetric functions is `TauCeti.stableQuasisymmetricOne`. -/
@[simp]
theorem gOne_one_stableQuasisymmetricSubmodule :
    GradedMonoid.GOne.one (A := fun n => stableQuasisymmetricSubmodule R n) =
      stableQuasisymmetricOne R :=
  (rfl)

/-- The graded product of the quasisymmetric functions is `TauCeti.stableQuasisymmetricMul`. -/
@[simp]
theorem gMul_mul_stableQuasisymmetricSubmodule (f : stableQuasisymmetricSubmodule R n)
    (g : stableQuasisymmetricSubmodule R m) :
    GradedMonoid.GMul.mul (A := fun n => stableQuasisymmetricSubmodule R n) f g =
      stableQuasisymmetricMul R n m f g :=
  (rfl)

/-- Two graded elements of the quasisymmetric functions are equal when their degrees agree and
they agree in each finite alphabet. The members in `d` variables are compared as polynomials, so
that the two degrees need not be definitionally equal. -/
private theorem gradedMonoid_mk_eq_mk {f : stableQuasisymmetricSubmodule R n}
    {g : stableQuasisymmetricSubmodule R m} (hnm : n = m)
    (h : ∀ d, stableQuasisymmetricProj R n d f = stableQuasisymmetricProj R m d g) :
    GradedMonoid.mk (A := fun n => stableQuasisymmetricSubmodule R n) n f =
      GradedMonoid.mk m g := by
  subst hnm
  exact congrArg _ (stableQuasisymmetricSubmodule_ext h)

noncomputable instance : GradedMonoid.GCommMonoid fun n => stableQuasisymmetricSubmodule R n where
  one_mul := fun ⟨n, f⟩ => by
    exact gradedMonoid_mk_eq_mk (f := stableQuasisymmetricMul R 0 n (stableQuasisymmetricOne R) f)
      (g := f) (zero_add n) fun d => by simp
  mul_one := fun ⟨n, f⟩ => by
    exact gradedMonoid_mk_eq_mk (f := stableQuasisymmetricMul R n 0 f (stableQuasisymmetricOne R))
      (g := f) (add_zero n) fun d =>
        (stableQuasisymmetricProj_stableQuasisymmetricMul d f _).trans (by simp)
  mul_assoc := fun ⟨n, f⟩ ⟨m, g⟩ ⟨k, h⟩ => by
    exact gradedMonoid_mk_eq_mk
      (f := stableQuasisymmetricMul R (n + m) k (stableQuasisymmetricMul R n m f g) h)
      (g := stableQuasisymmetricMul R n (m + k) f (stableQuasisymmetricMul R m k g h))
      (add_assoc n m k) fun d => by simp [mul_assoc]
  mul_comm := fun ⟨n, f⟩ ⟨m, g⟩ => by
    exact gradedMonoid_mk_eq_mk (f := stableQuasisymmetricMul R n m f g)
      (g := stableQuasisymmetricMul R m n g f) (add_comm n m) fun d => by simp [mul_comm]

noncomputable instance : DirectSum.GCommSemiring fun n => stableQuasisymmetricSubmodule R n where
  mul_zero _ := map_zero _
  zero_mul g := LinearMap.map_zero₂ _ g
  mul_add _ g h := map_add _ g h
  add_mul f g h := LinearMap.map_add₂ (stableQuasisymmetricMul R _ _) f g h
  natCast k := k • stableQuasisymmetricOne R
  natCast_zero := zero_smul _ _
  natCast_succ k := succ_nsmul _ k

noncomputable instance : DirectSum.GAlgebra R fun n => stableQuasisymmetricSubmodule R n where
  toFun := (LinearMap.toSpanSingleton R _ (stableQuasisymmetricOne R)).toAddMonoidHom
  map_one := by exact one_smul R (stableQuasisymmetricOne R)
  map_mul r s := by
    exact gradedMonoid_mk_eq_mk (f := (r * s) • stableQuasisymmetricOne R)
      (g := stableQuasisymmetricMul R 0 0 (r • stableQuasisymmetricOne R)
        (s • stableQuasisymmetricOne R))
      (add_zero 0).symm fun d =>
        (by simp [mul_smul, smul_comm r s] :
          _ = stableQuasisymmetricProj R 0 d (r • stableQuasisymmetricOne R) *
            stableQuasisymmetricProj R 0 d (s • stableQuasisymmetricOne R)).trans
          (stableQuasisymmetricProj_stableQuasisymmetricMul d _ _).symm
  commutes r := fun ⟨n, f⟩ => by
    exact gradedMonoid_mk_eq_mk
      (f := stableQuasisymmetricMul R 0 n (r • stableQuasisymmetricOne R) f)
      (g := stableQuasisymmetricMul R n 0 f (r • stableQuasisymmetricOne R)) (add_comm 0 n)
      fun d => by simp only [stableQuasisymmetricProj_stableQuasisymmetricMul, mul_comm]
  smul_def r := fun ⟨n, f⟩ => by
    exact gradedMonoid_mk_eq_mk (f := r • f)
      (g := stableQuasisymmetricMul R 0 n (r • stableQuasisymmetricOne R) f) (zero_add n).symm
      fun d => by simp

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
  DirectSum.toAlgebra R _ (fun n => stableQuasisymmetricProj R n d)
    (stableQuasisymmetricProj_stableQuasisymmetricOne d)
    fun f g => stableQuasisymmetricProj_stableQuasisymmetricMul d f g

variable {R}

/-- A quasisymmetric function of degree `n` specializes to its member in `d` variables. -/
@[simp]
theorem specialization_of (d : ℕ) (f : stableQuasisymmetricSubmodule R n) :
    specialization R d (DirectSum.of _ n f) = stableQuasisymmetricProj R n d f := by
  rw [specialization, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of (fun i => (stableQuasisymmetricProj R i d).toAddMonoidHom) _ _ n f

/-- **The specializations are compatible**: setting the last of `d + 1` variables to zero turns the
specialization to `d + 1` variables into the specialization to `d` variables.

Not a `simp` lemma, for the reason recorded at
`TauCeti.aeval_snoc_zero_stableQuasisymmetricProj`. -/
theorem aeval_snoc_zero_specialization (d : ℕ) (x : QuasisymmetricFunction R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (specialization R (d + 1) x) =
      specialization R d x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f =>
    rw [specialization_of, specialization_of, aeval_snoc_zero_stableQuasisymmetricProj]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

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
    homogeneousComponent n (specialization R d x) = stableQuasisymmetricProj R n d (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [specialization_of,
      homogeneousComponent_of_mem (isHomogeneous_stableQuasisymmetricProj d f)]
    obtain rfl | hmn := eq_or_ne n m
    · simp
    · simp [hmn, DirectSum.of_eq_of_ne _ _ _ hmn]
  | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply, map_add]

/-- **A quasisymmetric function is determined by its specializations to all finite alphabets.** -/
theorem ext_specialization {x y : QuasisymmetricFunction R}
    (h : ∀ d, specialization R d x = specialization R d y) : x = y := by
  refine DirectSum.ext fun n => stableQuasisymmetricSubmodule_ext fun d => ?_
  have := congrArg (homogeneousComponent n) (h d)
  rwa [homogeneousComponent_specialization, homogeneousComponent_specialization] at this

/-- The unit of the quasisymmetric functions of degree zero is the unit of the ring of
quasisymmetric functions. -/
@[simp]
theorem of_stableQuasisymmetricOne :
    DirectSum.of _ 0 (stableQuasisymmetricOne R) = (1 : QuasisymmetricFunction R) :=
  ext_specialization fun d => by simp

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

/-- **`ι` commutes with the specializations**: a symmetric function and the quasisymmetric function
it defines have the same specialization to every finite alphabet. -/
@[simp]
theorem specialization_toQuasisymmetricFunction (d : ℕ) (x : SymmetricFunction R) :
    QuasisymmetricFunction.specialization R d (toQuasisymmetricFunction R x) =
      specialization R d x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- **`ι` is injective**: a symmetric function is determined by the quasisymmetric function it
defines. -/
theorem toQuasisymmetricFunction_injective :
    Function.Injective (toQuasisymmetricFunction R) := fun x y h =>
  ext_specialization fun d => by
    simpa using congrArg (QuasisymmetricFunction.specialization R d) h

end SymmetricFunction

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

noncomputable instance : DirectSum.GCommRing fun n => stableQuasisymmetricSubmodule R n where
  intCast k := k • stableQuasisymmetricOne R
  intCast_ofNat k := natCast_zsmul (stableQuasisymmetricOne R) k
  intCast_negSucc_ofNat k := negSucc_zsmul (stableQuasisymmetricOne R) k

/-- The ring structure on the quasisymmetric functions over a commutative ring. It is stated by
hand because `DirectSum.commRing` asks the `AddCommMonoid` on each degree to come from an
`AddCommGroup`, which instance search cannot unify with the `AddCommMonoid` of a submodule. -/
noncomputable instance : CommRing (QuasisymmetricFunction R) :=
  DirectSum.commRing fun n => stableQuasisymmetricSubmodule R n

end CommRing

end TauCeti
