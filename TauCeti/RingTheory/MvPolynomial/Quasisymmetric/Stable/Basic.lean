/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Basic

/-!
# The quasisymmetric functions of a fixed degree

A quasisymmetric function of degree `n` over a commutative semiring `R` is a quasisymmetric
polynomial of degree `n` "in infinitely many variables". As for the symmetric functions
(`TauCeti.stableSymmetricSubmodule`), this file realizes it as a **compatible family**: one
quasisymmetric polynomial `f_d`, homogeneous of degree `n`, in each finite alphabet `Fin d`, such
that setting the last of `d + 1` variables to zero turns `f_{d+1}` into `f_d`. These families
form the `R`-submodule `TauCeti.stableQuasisymmetricSubmodule R n` of the product of the
polynomial rings `MvPolynomial (Fin d) R`.

A compatible family is determined by its member in any alphabet with at least `n` letters
(`TauCeti.stableQuasisymmetricProj_injective`): a monomial of degree `n` involves at most `n`
letters, and by quasisymmetry its coefficient does not change when these letters are moved, in
order, onto the first `n` letters (`MvPolynomial.IsQuasisymmetric.eq_of_aeval_snoc_zero_eq`). This
holds over every commutative semiring, and needs no basis.

The monomial quasisymmetric polynomials `M_α` are stable under setting the last variable to zero,
so each composition `α` of `n` gives a compatible family, the **monomial quasisymmetric function**
`TauCeti.stableMonomialQuasisymmetric R α`. Every symmetric function of degree `n` is a
quasisymmetric function of degree `n`, through the injective linear map
`TauCeti.stableSymmetricToQuasisymmetric R n`.

## Main definitions

* `TauCeti.stableQuasisymmetricSubmodule R n`: the compatible families of quasisymmetric
  polynomials of degree `n`, that is, the quasisymmetric functions of degree `n`.
* `TauCeti.stableQuasisymmetricProj R n d`: the projection to the alphabet `Fin d`.
* `TauCeti.stableMonomialQuasisymmetric R α`: the monomial quasisymmetric function `M_α`.
* `TauCeti.stableSymmetricToQuasisymmetric R n`: a symmetric function of degree `n` as a
  quasisymmetric function of degree `n`.

## Main results

* `TauCeti.stableQuasisymmetricSubmodule_ext`: a quasisymmetric function is determined by its
  projections to all finite alphabets.
* `TauCeti.stableQuasisymmetricProj_injective`: it is determined by its projection to any
  alphabet with at least `n` letters.
* `TauCeti.stableSymmetricToQuasisymmetric_injective`: a symmetric function is determined by the
  quasisymmetric function it defines.

## References

* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984), where quasisymmetric functions are introduced.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, §7.19.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, §5.1.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommSemiring R] (n : ℕ)

/-- **The quasisymmetric functions of degree `n`**: the families `(f_d)_d` of polynomials, one in
each finite alphabet `Fin d`, that are quasisymmetric and homogeneous of degree `n`, and that are
compatible under setting the last variable to zero,
`f_{d+1}(x₀, …, x_{d-1}, 0) = f_d(x₀, …, x_{d-1})`. It is the product over `d` of the
quasisymmetric homogeneous polynomials of degree `n`, cut down by the equalizers of the
compatibility maps; `TauCeti.mem_stableQuasisymmetricSubmodule` unfolds the membership. -/
noncomputable def stableQuasisymmetricSubmodule :
    Submodule R (∀ d : ℕ, MvPolynomial (Fin d) R) :=
  Submodule.pi Set.univ (fun d =>
      (quasisymmetricSubalgebra (Fin d) R).toSubmodule ⊓ homogeneousSubmodule (Fin d) R n) ⊓
    ⨅ d, LinearMap.eqLocus
      ((aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)).toLinearMap ∘ₗ
        LinearMap.proj (d + 1))
      (LinearMap.proj d)

variable {R n}

/-- A family of polynomials is a quasisymmetric function of degree `n` exactly when each member is
quasisymmetric and homogeneous of degree `n`, and setting the last variable to zero turns each
member into the previous one. -/
@[simp]
theorem mem_stableQuasisymmetricSubmodule {f : ∀ d : ℕ, MvPolynomial (Fin d) R} :
    f ∈ stableQuasisymmetricSubmodule R n ↔ ∀ d, (f d).IsQuasisymmetric ∧ (f d).IsHomogeneous n ∧
      aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (f (d + 1)) = f d := by
  simp only [stableQuasisymmetricSubmodule, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, Subalgebra.mem_toSubmodule, mem_quasisymmetricSubalgebra,
    mem_homogeneousSubmodule, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply,
    ← forall_and, and_assoc]

variable (R n) in
/-- The projection of the quasisymmetric functions of degree `n` to the polynomials in the
alphabet `Fin d`: the member of a compatible family in `d` variables. -/
noncomputable def stableQuasisymmetricProj (d : ℕ) :
    stableQuasisymmetricSubmodule R n →ₗ[R] MvPolynomial (Fin d) R :=
  (LinearMap.proj d).comp (stableQuasisymmetricSubmodule R n).subtype

/-- The projection to `d` variables reads off the member of the family in `d` variables. -/
theorem stableQuasisymmetricProj_apply (d : ℕ) (f : stableQuasisymmetricSubmodule R n) :
    stableQuasisymmetricProj R n d f = (f : ∀ d : ℕ, MvPolynomial (Fin d) R) d :=
  (rfl)

/-- The projection to `d` variables of a compatible family given by its members. -/
@[simp]
theorem stableQuasisymmetricProj_mk (d : ℕ) (f : ∀ d : ℕ, MvPolynomial (Fin d) R)
    (hf : f ∈ stableQuasisymmetricSubmodule R n) : stableQuasisymmetricProj R n d ⟨f, hf⟩ = f d :=
  (rfl)

/-- The projection of a quasisymmetric function to `d` variables is quasisymmetric. -/
theorem isQuasisymmetric_stableQuasisymmetricProj (d : ℕ)
    (f : stableQuasisymmetricSubmodule R n) : (stableQuasisymmetricProj R n d f).IsQuasisymmetric :=
  (mem_stableQuasisymmetricSubmodule.mp f.property d).1

/-- The projection of a quasisymmetric function of degree `n` to `d` variables is homogeneous of
degree `n`. -/
theorem isHomogeneous_stableQuasisymmetricProj (d : ℕ) (f : stableQuasisymmetricSubmodule R n) :
    (stableQuasisymmetricProj R n d f).IsHomogeneous n :=
  (mem_stableQuasisymmetricSubmodule.mp f.property d).2.1

/-- Setting the last variable to zero in the projection to `d + 1` variables gives the projection
to `d` variables.

Not a `simp` lemma: `simp` rewrites `aeval` to `bind₁` by `MvPolynomial.aeval_eq_bind₁`, so this
left-hand side is not in `simp`-normal form. -/
theorem aeval_snoc_zero_stableQuasisymmetricProj (d : ℕ) (f : stableQuasisymmetricSubmodule R n) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (stableQuasisymmetricProj R n (d + 1) f) = stableQuasisymmetricProj R n d f :=
  (mem_stableQuasisymmetricSubmodule.mp f.property d).2.2

/-- **The projections are compatible along every inclusion of alphabets**: discarding all but the
first `d` of `e ≥ d` variables (setting the others to zero) turns the projection to `e` variables
into the projection to `d` variables. -/
theorem killCompl_stableQuasisymmetricProj {d e : ℕ} (h : d ≤ e)
    (f : stableQuasisymmetricSubmodule R n) :
    killCompl (Fin.castLE_injective h) (stableQuasisymmetricProj R n e f) =
      stableQuasisymmetricProj R n d f :=
  killCompl_castLE_eq_of_aeval_snoc_zero (p := (stableQuasisymmetricProj R n · f))
    (fun d => aeval_snoc_zero_stableQuasisymmetricProj d f) h

/-- Two quasisymmetric functions are equal when all their projections to finite alphabets are. -/
theorem stableQuasisymmetricSubmodule_ext {f g : stableQuasisymmetricSubmodule R n}
    (h : ∀ d, stableQuasisymmetricProj R n d f = stableQuasisymmetricProj R n d g) : f = g :=
  Subtype.ext (funext h)

/-- **A quasisymmetric function of degree `n` is determined by its projection to any alphabet with
at least `n` letters.** In a larger alphabet every monomial of degree `n` involves at most `n`
letters, and its coefficient is the coefficient of a monomial in the first `n` letters. -/
theorem stableQuasisymmetricProj_injective {d : ℕ} (hn : n ≤ d) :
    Function.Injective (stableQuasisymmetricProj R n d) := by
  intro f g hfg
  refine stableQuasisymmetricSubmodule_ext <| congrFun <|
    eq_of_aeval_snoc_zero_of_eq (fun e => aeval_snoc_zero_stableQuasisymmetricProj e f)
      (fun e => aeval_snoc_zero_stableQuasisymmetricProj e g) (fun e hde ih => ?_) hfg
  refine (isQuasisymmetric_stableQuasisymmetricProj _ f).eq_of_aeval_snoc_zero_eq
    (isQuasisymmetric_stableQuasisymmetricProj _ g)
    ((isHomogeneous_stableQuasisymmetricProj _ f).totalDegree_le.trans (hn.trans hde))
    ((isHomogeneous_stableQuasisymmetricProj _ g).totalDegree_le.trans (hn.trans hde)) ?_
  rw [aeval_snoc_zero_stableQuasisymmetricProj, aeval_snoc_zero_stableQuasisymmetricProj, ih]

section Monomial

variable (R) in
/-- **The monomial quasisymmetric function** `M_α` of a composition `α` of `n`: the compatible
family of the monomial quasisymmetric polynomials of `α` in all finite alphabets. -/
noncomputable def stableMonomialQuasisymmetric (α : Composition n) :
    stableQuasisymmetricSubmodule R n :=
  ⟨fun d => monomialQuasisymmetric (Fin d) R α, mem_stableQuasisymmetricSubmodule.mpr fun d =>
    ⟨isQuasisymmetric_monomialQuasisymmetric α, isHomogeneous_monomialQuasisymmetric α,
      aeval_snoc_zero_monomialQuasisymmetric d α⟩⟩

/-- The projection of a monomial quasisymmetric function to `d` variables is the monomial
quasisymmetric polynomial in `d` variables. -/
@[simp]
theorem stableQuasisymmetricProj_stableMonomialQuasisymmetric (d : ℕ) (α : Composition n) :
    stableQuasisymmetricProj R n d (stableMonomialQuasisymmetric R α) =
      monomialQuasisymmetric (Fin d) R α :=
  (rfl)

end Monomial

section Symmetric

/-- The members of a symmetric function, as polynomials, form a quasisymmetric function. -/
private theorem coe_stableSymmetricProj_mem_stableQuasisymmetricSubmodule
    (f : stableSymmetricSubmodule R n) :
    (fun d => (stableSymmetricProj R n d f : MvPolynomial (Fin d) R)) ∈
      stableQuasisymmetricSubmodule R n := mem_stableQuasisymmetricSubmodule.mpr fun d =>
  ⟨(mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).prop).1.isQuasisymmetric,
    (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R n d f).prop).2,
    aeval_snoc_zero_stableSymmetricProj d f⟩

variable (R n) in
/-- **A symmetric function of degree `n` is a quasisymmetric function of degree `n`**: its members
are symmetric, hence quasisymmetric, polynomials of degree `n`. -/
noncomputable def stableSymmetricToQuasisymmetric :
    stableSymmetricSubmodule R n →ₗ[R] stableQuasisymmetricSubmodule R n where
  toFun f := ⟨_, coe_stableSymmetricProj_mem_stableQuasisymmetricSubmodule f⟩
  map_add' _ _ := stableQuasisymmetricSubmodule_ext fun _ => by simp
  map_smul' _ _ := stableQuasisymmetricSubmodule_ext fun _ => by simp

/-- A symmetric function, viewed as a quasisymmetric function, has the same members. -/
@[simp]
theorem stableQuasisymmetricProj_stableSymmetricToQuasisymmetric (d : ℕ)
    (f : stableSymmetricSubmodule R n) :
    stableQuasisymmetricProj R n d (stableSymmetricToQuasisymmetric R n f) =
      stableSymmetricProj R n d f :=
  (rfl)

/-- **A symmetric function is determined by the quasisymmetric function it defines.** -/
theorem stableSymmetricToQuasisymmetric_injective :
    Function.Injective (stableSymmetricToQuasisymmetric R n) := fun f g h =>
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    simpa using congrArg (stableQuasisymmetricProj R n d) h

end Symmetric

end TauCeti
