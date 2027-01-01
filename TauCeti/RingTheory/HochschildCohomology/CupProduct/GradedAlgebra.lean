/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Algebra
public import TauCeti.RingTheory.HochschildCohomology.Center
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Functoriality
import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedCommutative

/-!
# The Hochschild cohomology algebra

Let `A` be an algebra over a commutative ring `R`. The cup product
`HHᵖ(A, A) × HH^q(A, A) → HHⁿ(A, A)`, for `p + q = n`, is associative and bilinear, and its unit is
the class of `1 : A`. It makes `HH^•(A, A) = ⨁ n, HHⁿ(A, A)` a graded `R`-algebra, which is
commutative up to the sign `y x = (-1)^(p q) x y` for `x ∈ HHᵖ(A, A)` and `y ∈ HH^q(A, A)`. Its part
of degree zero is the centre of `A`, which is central in `HH^•(A, A)`, and the product with a
central element `z` is multiplication of the values of cocycles by `z`. An isomorphism of algebras
induces an isomorphism of Hochschild cohomology algebras.

The algebra `HH^•(A, A)` is equal to its part of degree zero exactly when `HHⁿ(A, A) = 0` for every
`n > 0`, as for a separable algebra.

## Main definitions

* `TauCeti.hochschildBimoduleCohomologyGRing`, `TauCeti.hochschildBimoduleCohomologyGAlgebra`: the
  graded algebra structure on Hochschild cohomology.
* `TauCeti.gradedHochschildBimoduleCohomology`: the algebra `⨁ n, HHⁿ(A, A)`.
* `TauCeti.gradedHochschildBimoduleCohomologyZeroAlgHom`: the inclusion of the centre of `A` as the
  part of degree zero.
* `AlgEquiv.gradedHochschildBimoduleCohomologyCongr`: the isomorphism of Hochschild cohomology
  algebras induced by an isomorphism of algebras.

## Main results

* `TauCeti.hochschildBimoduleCohomology.cup_centerEquiv_mk`,
  `TauCeti.hochschildBimoduleCohomology.cup_centerEquiv_comm`: the product with a central element.
* `TauCeti.of_mul_of_hochschildBimoduleCohomology`,
  `TauCeti.of_mul_of_hochschildBimoduleCohomology_comm`: the product of homogeneous elements of
  `⨁ n, HHⁿ(A, A)`, and its graded commutativity.
* `TauCeti.gradedHochschildBimoduleCohomologyZeroAlgHom_injective`,
  `TauCeti.range_gradedHochschildBimoduleCohomologyZeroAlgHom`,
  `TauCeti.commute_gradedHochschildBimoduleCohomologyZeroAlgHom`: the part of degree zero is the
  centre of `A`, and it is central.
* `TauCeti.gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_iff`: the part of degree zero is
  everything exactly when Hochschild cohomology vanishes in positive degree.

## References

* M. Gerstenhaber, *The cohomology structure of an associative ring*, Annals of Mathematics 78
  (1963), 267--288, §7.
* J.-L. Loday, *Cyclic Homology*, §1.5.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.6.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti

/-! ### Products with central elements -/

namespace hochschildBimoduleCohomology

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}

variable (R A) in
/-- The class of the central element `1` is the unit class. -/
@[simp]
theorem centerEquiv_one : centerEquiv R A 1 = one R A := by
  simp only [centerEquiv_apply, one_def, OneMemClass.coe_one]

/-- The cup product of the class of a central element `z` with the class of a cocycle `ψ` is the
class of `z ψ`. -/
@[simp]
theorem cup_centerEquiv_mk (z : Subalgebra.center R A) (ψ : hochschildBimoduleCocycles R A A n) :
    cup R A 0 n n (zero_add n) (centerEquiv R A z) (mk R A A n ψ) =
      mk R A A n ⟨(z : A) • ψ.val,
        smul_mem_hochschildBimoduleCocycles_of_mem_center z.property ψ.property⟩ := by
  rw [centerEquiv_apply, cup_mk_mk]
  exact congrArg _ (Subtype.ext (hochschildCupProduct_constOfIsEmpty_left _ _))

/-- Classes of degree zero commute with every class. -/
theorem cup_centerEquiv_comm (z : Subalgebra.center R A)
    (α : hochschildBimoduleCohomology R A A n) :
    cup R A n 0 n (add_zero n) α (centerEquiv R A z) =
      cup R A 0 n n (zero_add n) (centerEquiv R A z) α := by
  rw [cup_gradedComm (zero_add n), zero_mul, pow_zero, one_smul]

/-- The product of the classes of two central elements is the class of their product. -/
@[simp]
theorem cup_centerEquiv_centerEquiv (z w : Subalgebra.center R A) :
    cup R A 0 0 0 (add_zero 0) (centerEquiv R A z) (centerEquiv R A w) =
      centerEquiv R A (z * w) := by
  rw [centerEquiv_apply w, centerEquiv_apply (z * w), cup_centerEquiv_mk]
  exact congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp))

end hochschildBimoduleCohomology

open hochschildBimoduleCohomology

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-! ### The graded algebra -/

/-- **The graded ring structure on Hochschild cohomology**: the product is the cup product and the
unit is the class of `1 : A`. -/
instance hochschildBimoduleCohomologyGRing :
    DirectSum.GRing fun n ↦ hochschildBimoduleCohomology R A A n :=
  DirectSum.gRingOfBilinear (A := fun n ↦ hochschildBimoduleCohomology R A A n) (cup R A) (one R A)
    one_cup cup_one (cup_assoc _ _ _ _)

/-- **The graded `R`-algebra structure on Hochschild cohomology**: the structure map sends `r : R`
to the class of `r · 1` in `HH⁰(A, A)`. -/
instance hochschildBimoduleCohomologyGAlgebra :
    DirectSum.GAlgebra R fun n ↦ hochschildBimoduleCohomology R A A n :=
  DirectSum.gAlgebraOfBilinear (A := fun n ↦ hochschildBimoduleCohomology R A A n) (cup R A)
    (one R A) one_cup cup_one (cup_assoc _ _ _ _)

/-- **The Hochschild cohomology algebra** `HH^•(A, A) = ⨁ n, HHⁿ(A, A)`, an `R`-algebra under the
cup product. -/
abbrev gradedHochschildBimoduleCohomology := ⨁ n, hochschildBimoduleCohomology R A A n

variable {R A}

/-- The product of homogeneous elements in the graded ring `HH^•(A, A)` is the cup product. -/
@[simp]
theorem hochschildBimoduleCohomologyGRing_gMul {p q : ℕ} (x : hochschildBimoduleCohomology R A A p)
    (y : hochschildBimoduleCohomology R A A q) :
    GradedMonoid.GMul.mul (A := fun n ↦ hochschildBimoduleCohomology R A A n) x y =
      cup R A p q (p + q) rfl x y :=
  (rfl)

variable (R A) in
/-- The unit of the graded ring `HH^•(A, A)` is the unit class. -/
@[simp]
theorem hochschildBimoduleCohomologyGRing_gOne :
    GradedMonoid.GOne.one (A := fun n ↦ hochschildBimoduleCohomology R A A n) = one R A :=
  (rfl)

/-- The structure map of the graded algebra `HH^•(A, A)` sends `r : R` to the class of the central
element `r · 1`. -/
@[simp]
theorem hochschildBimoduleCohomologyGAlgebra_toFun (r : R) :
    DirectSum.GAlgebra.toFun (R := R) (A := fun n ↦ hochschildBimoduleCohomology R A A n) r =
      centerEquiv R A (algebraMap R _ r) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, centerEquiv_one]
  -- the structure map of `TauCeti.DirectSum.gAlgebraOfBilinear` is `r ↦ r • 1` by definition
  rfl

/-- The product of homogeneous elements in `⨁ n, HHⁿ(A, A)`, in any degree `n = p + q`. -/
theorem of_mul_of_hochschildBimoduleCohomology {p q n : ℕ} (h : p + q = n)
    (x : hochschildBimoduleCohomology R A A p) (y : hochschildBimoduleCohomology R A A q) :
    (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) p x *
        DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) q y :
      gradedHochschildBimoduleCohomology R A) =
      DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) n (cup R A p q n h x y) := by
  subst h
  rw [DirectSum.of_mul_of, hochschildBimoduleCohomologyGRing_gMul]

/-- **Graded commutativity of `⨁ n, HHⁿ(A, A)`**: `y x = (-1)^(p q) x y` for `x ∈ HHᵖ(A, A)` and
`y ∈ HH^q(A, A)`. -/
theorem of_mul_of_hochschildBimoduleCohomology_comm {p q : ℕ}
    (x : hochschildBimoduleCohomology R A A p) (y : hochschildBimoduleCohomology R A A q) :
    (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) q y *
        DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) p x :
      gradedHochschildBimoduleCohomology R A) =
      (-1 : ℤ) ^ (p * q) • (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) p x *
        DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) q y) := by
  rw [of_mul_of_hochschildBimoduleCohomology (rfl : p + q = p + q),
    of_mul_of_hochschildBimoduleCohomology (add_comm q p), cup_gradedComm rfl, map_zsmul]

/-! ### The part of degree zero -/

variable (R A) in
/-- The inclusion of the centre of `A` into the Hochschild cohomology algebra `⨁ n, HHⁿ(A, A)`, as
the part of degree zero. -/
def gradedHochschildBimoduleCohomologyZeroAlgHom :
    Subalgebra.center R A →ₐ[R] gradedHochschildBimoduleCohomology R A :=
  AlgHom.ofLinearMap
    (DirectSum.lof R ℕ (fun n ↦ hochschildBimoduleCohomology R A A n) 0 ∘ₗ
      (centerEquiv R A).toLinearMap)
    (by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lof_eq_of, centerEquiv_one,
      DirectSum.one_def, hochschildBimoduleCohomologyGRing_gOne])
    fun z w ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lof_eq_of]
      rw [of_mul_of_hochschildBimoduleCohomology (add_zero 0), cup_centerEquiv_centerEquiv]

/-- The inclusion of the centre of `A` sends `z` to its class in degree zero. -/
@[simp]
theorem gradedHochschildBimoduleCohomologyZeroAlgHom_apply (z : Subalgebra.center R A) :
    gradedHochschildBimoduleCohomologyZeroAlgHom R A z =
      DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) 0 (centerEquiv R A z) :=
  (rfl)

/-- The centre of `A` is a subalgebra of the Hochschild cohomology algebra of `A`. -/
theorem gradedHochschildBimoduleCohomologyZeroAlgHom_injective :
    Function.Injective (gradedHochschildBimoduleCohomologyZeroAlgHom R A) :=
  (DirectSum.of_injective (β := fun n ↦ hochschildBimoduleCohomology R A A n) 0).comp
    (centerEquiv R A).injective

/-- The image of the centre of `A` in the Hochschild cohomology algebra is the part of degree
zero. -/
theorem range_gradedHochschildBimoduleCohomologyZeroAlgHom :
    LinearMap.range (gradedHochschildBimoduleCohomologyZeroAlgHom R A).toLinearMap =
      LinearMap.range
        (DirectSum.lof R ℕ (fun n ↦ hochschildBimoduleCohomology R A A n) 0) :=
  -- the linear map underlying the inclusion is the composite `Z(A) → HH⁰(A, A) → ⨁ n, HHⁿ(A, A)`
  (congrArg LinearMap.range (AlgHom.toLinearMap_ofLinearMap _ _ _)).trans
    (LinearMap.range_comp_of_range_eq_top _ (centerEquiv R A).range)

/-- The centre of `A` is central in the Hochschild cohomology algebra of `A`. -/
theorem commute_gradedHochschildBimoduleCohomologyZeroAlgHom (z : Subalgebra.center R A)
    (x : gradedHochschildBimoduleCohomology R A) :
    Commute (gradedHochschildBimoduleCohomologyZeroAlgHom R A z) x := by
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of n x =>
    rw [gradedHochschildBimoduleCohomologyZeroAlgHom_apply, commute_iff_eq,
      of_mul_of_hochschildBimoduleCohomology (zero_add n),
      of_mul_of_hochschildBimoduleCohomology (add_zero n), cup_centerEquiv_comm]
  | add x y hx hy => exact hx.add_right hy

/-- The Hochschild cohomology algebra of `A` is the centre of `A` exactly when the Hochschild
cohomology `HHⁿ(A, A)` vanishes in every positive degree. -/
theorem gradedHochschildBimoduleCohomologyZeroAlgHom_bijective_iff :
    Function.Bijective (gradedHochschildBimoduleCohomologyZeroAlgHom R A) ↔
      ∀ n, Subsingleton (hochschildBimoduleCohomology R A A (n + 1)) := by
  refine ⟨fun h n ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_,
    fun h ↦ ⟨gradedHochschildBimoduleCohomologyZeroAlgHom_injective, fun x ↦ ?_⟩⟩
  · obtain ⟨z, hz⟩ := h.2 (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) (n + 1) x)
    have hx := DFunLike.congr_fun hz (n + 1)
    rw [gradedHochschildBimoduleCohomologyZeroAlgHom_apply, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne _ _ _ n.succ_ne_zero] at hx
    exact hx.symm
  · rw [← AlgHom.mem_range]
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of n x =>
      cases n with
      | zero => exact ⟨(centerEquiv R A).symm x, by simp⟩
      | succ n => rw [Subsingleton.elim x 0, map_zero]; exact zero_mem _
    | add x y hx hy => exact add_mem hx hy

end TauCeti

/-! ### Naturality for isomorphisms of algebras -/

namespace AlgEquiv

open TauCeti

universe u v

variable {R : Type u} {A B C : Type v} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Ring C] [Algebra R C]

/-- The transport of Hochschild cohomology along `e` preserves the products of homogeneous elements
of the graded rings. -/
private theorem hochschildBimoduleCohomologyCongr_gMul (e : A ≃ₐ[R] B) {p q : ℕ}
    (x : hochschildBimoduleCohomology R A A p) (y : hochschildBimoduleCohomology R A A q) :
    e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp) (fun a x ↦ by simp)
        (p + q) (GradedMonoid.GMul.mul (A := fun n ↦ hochschildBimoduleCohomology R A A n) x y) =
      GradedMonoid.GMul.mul (A := fun n ↦ hochschildBimoduleCohomology R B B n)
        (e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp)
          (fun a x ↦ by simp) p x)
        (e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp)
          (fun a x ↦ by simp) q y) := by
  rw [hochschildBimoduleCohomologyGRing_gMul, hochschildBimoduleCohomologyGRing_gMul,
    hochschildBimoduleCohomologyCongr_cup]

/-- **The Hochschild cohomology algebra is natural for isomorphisms**: an isomorphism
`e : A ≃ₐ[R] B` induces an isomorphism `⨁ n, HHⁿ(A, A) ≃ₐ[R] ⨁ n, HHⁿ(B, B)`, which sends the
class of a cocycle `ψ` to the class of `e ∘ ψ ∘ (e⁻¹ × ⋯ × e⁻¹)`. -/
def gradedHochschildBimoduleCohomologyCongr (e : A ≃ₐ[R] B) :
    gradedHochschildBimoduleCohomology R A ≃ₐ[R] gradedHochschildBimoduleCohomology R B :=
  TauCeti.DirectSum.algEquivCongr
    (fun n ↦ e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp)
      (fun a x ↦ by simp) n)
    e.hochschildBimoduleCohomologyCongr_gMul

/-- In degree `n`, the isomorphism of Hochschild cohomology algebras is the transport of
`HHⁿ(A, A)` along `e`. -/
@[simp]
theorem gradedHochschildBimoduleCohomologyCongr_of (e : A ≃ₐ[R] B) {n : ℕ}
    (x : hochschildBimoduleCohomology R A A n) :
    e.gradedHochschildBimoduleCohomologyCongr
        (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) n x) =
      DirectSum.of (fun n ↦ hochschildBimoduleCohomology R B B n) n
        (e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp)
          (fun a x ↦ by simp) n x) :=
  TauCeti.DirectSum.algEquivCongr_of _ e.hochschildBimoduleCohomologyCongr_gMul n x

/-- Isomorphisms of Hochschild cohomology algebras are determined by the classes of cocycles. -/
private theorem gradedHochschildBimoduleCohomology_ext
    {f g : gradedHochschildBimoduleCohomology R A ≃ₐ[R] gradedHochschildBimoduleCohomology R B}
    (h : ∀ n (ψ : hochschildBimoduleCocycles R A A n),
      f (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) n
        (hochschildBimoduleCohomology.mk R A A n ψ)) =
        g (DirectSum.of (fun n ↦ hochschildBimoduleCohomology R A A n) n
        (hochschildBimoduleCohomology.mk R A A n ψ))) :
    f = g := by
  have hfg : f.toAlgHom = g.toAlgHom := DirectSum.algHom_ext R _ fun n x ↦ by
    obtain ⟨ψ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective R A A n x
    exact h n ψ
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun hfg x

/-- The identity of `A` induces the identity of its Hochschild cohomology algebra. -/
@[simp]
theorem gradedHochschildBimoduleCohomologyCongr_refl :
    (AlgEquiv.refl : A ≃ₐ[R] A).gradedHochschildBimoduleCohomologyCongr = AlgEquiv.refl :=
  gradedHochschildBimoduleCohomology_ext fun n ψ ↦ by
    rw [gradedHochschildBimoduleCohomologyCongr_of, hochschildBimoduleCohomologyCongr_mk]
    exact congrArg _ (congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp)))

/-- The isomorphisms of Hochschild cohomology algebras compose. -/
theorem gradedHochschildBimoduleCohomologyCongr_trans (e : A ≃ₐ[R] B) (e' : B ≃ₐ[R] C) :
    (e.trans e').gradedHochschildBimoduleCohomologyCongr =
      e.gradedHochschildBimoduleCohomologyCongr.trans
        e'.gradedHochschildBimoduleCohomologyCongr :=
  gradedHochschildBimoduleCohomology_ext fun n ψ ↦ by
    rw [AlgEquiv.trans_apply, gradedHochschildBimoduleCohomologyCongr_of,
      gradedHochschildBimoduleCohomologyCongr_of, gradedHochschildBimoduleCohomologyCongr_of,
      hochschildBimoduleCohomologyCongr_mk, hochschildBimoduleCohomologyCongr_mk,
      hochschildBimoduleCohomologyCongr_mk]
    exact congrArg _ (congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp)))

/-- The inverse of an isomorphism of algebras induces the inverse isomorphism of Hochschild
cohomology algebras. -/
@[simp]
theorem gradedHochschildBimoduleCohomologyCongr_symm (e : A ≃ₐ[R] B) :
    e.symm.gradedHochschildBimoduleCohomologyCongr =
      e.gradedHochschildBimoduleCohomologyCongr.symm :=
  AlgEquiv.ext fun x ↦ (AlgEquiv.eq_symm_apply _).2 <| by
    rw [← AlgEquiv.trans_apply, ← gradedHochschildBimoduleCohomologyCongr_trans,
      AlgEquiv.symm_trans_self, gradedHochschildBimoduleCohomologyCongr_refl, AlgEquiv.coe_refl,
      id_eq]

/-- On `HH⁰(A, A)`, which is the centre of `A`, the transport along `e` is the isomorphism of
centres induced by `e`. -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_centerEquiv (e : A ≃ₐ[R] B)
    (z : Subalgebra.center R A) :
    e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp) (fun a x ↦ by simp) 0
        (hochschildBimoduleCohomology.centerEquiv R A z) =
      hochschildBimoduleCohomology.centerEquiv R B (Subalgebra.centerCongr e z) := by
  rw [hochschildBimoduleCohomology.centerEquiv_apply,
    hochschildBimoduleCohomology.centerEquiv_apply, hochschildBimoduleCohomologyCongr_mk]
  -- `Subalgebra.centerCongr` acts on central elements as `e`, by definition.
  have hz : (Subalgebra.centerCongr e z : B) = e z := rfl
  exact congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp [hz]))

/-- On the part of degree zero, the isomorphism of Hochschild cohomology algebras induced by `e` is
the isomorphism of centres induced by `e`. -/
theorem gradedHochschildBimoduleCohomologyCongr_zeroAlgHom (e : A ≃ₐ[R] B)
    (z : Subalgebra.center R A) :
    e.gradedHochschildBimoduleCohomologyCongr (gradedHochschildBimoduleCohomologyZeroAlgHom R A z) =
      gradedHochschildBimoduleCohomologyZeroAlgHom R B
        (Subalgebra.centerCongr e z) := by
  simp

end AlgEquiv
