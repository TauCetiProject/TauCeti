/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Commutative
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedAlgebra
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.HochschildCohomology.CupProduct.GradedCommutative

/-!
# The Hochschild cohomology algebra of a commutative algebra

Let `A` be a commutative algebra over a commutative ring `k`. Then `A` acts on `HHⁿ(A, A)` through
the values of cochains (`TauCeti.hochschildCommBimoduleCohomology`), and since `A` is its own
centre, this action is the cup product with classes of degree zero. Classes of degree zero commute
with every class, so the cup product is `A`-bilinear and makes `HH^•(A, A) = ⨁ n, HHⁿ(A, A)` a
graded `A`-algebra, rather than only a graded `k`-algebra. Its underlying ring is the Hochschild
cohomology algebra `TauCeti.gradedHochschildBimoduleCohomology` over `k`, in which `a : A` is the
class of the cochain `a` of degree zero.

## Main definitions

* `TauCeti.hochschildCommBimoduleCohomology.cup`: the cup product as an `A`-bilinear map.
* `TauCeti.hochschildCommBimoduleCohomology.one`: the unit class.
* `TauCeti.hochschildCommBimoduleCohomologyGRing`,
  `TauCeti.hochschildCommBimoduleCohomologyGAlgebra`: the graded `A`-algebra structure on Hochschild
  cohomology.
* `TauCeti.gradedHochschildCommBimoduleCohomology`: the `A`-algebra `⨁ n, HHⁿ(A, A)`.
* `TauCeti.gradedHochschildCommBimoduleCohomologyRingEquiv`: its underlying ring is the Hochschild
  cohomology algebra over `k`.

## Main results

* `TauCeti.hochschildCommBimoduleCohomologyAddEquiv_smul`: the action of `a : A` is the cup product
  with the class of `a`.
* `TauCeti.hochschildCommBimoduleCohomology.cup_gradedComm`: graded commutativity.
* `TauCeti.gradedHochschildCommBimoduleCohomologyRingEquiv_algebraMap`: the structure map of the
  `A`-algebra is the inclusion of the part of degree zero.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §6.6.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti

universe u v

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]

/-- **The action of a commutative algebra `A` on `HHⁿ(A, A)` is the cup product with classes of
degree zero.** -/
theorem hochschildCommBimoduleCohomologyAddEquiv_smul {n : ℕ} (a : A)
    (x : hochschildCommBimoduleCohomology k A A n) :
    hochschildCommBimoduleCohomologyAddEquiv k A A n (a • x) =
      hochschildBimoduleCohomology.cup k A 0 n n (zero_add n)
        (hochschildBimoduleCohomology.centerEquiv k A
          ⟨a, Subalgebra.mem_center_iff.2 fun b ↦ mul_comm b a⟩)
        (hochschildCommBimoduleCohomologyAddEquiv k A A n x) := by
  obtain ⟨z, rfl⟩ := (hochschildCommBimoduleCochainComplex k A A).moduleCat_homologyπ_surjective n x
  rw [← map_smul, hochschildCommBimoduleCohomologyAddEquiv_homologyπ,
    hochschildCommBimoduleCohomologyAddEquiv_homologyπ,
    hochschildBimoduleCohomology.cup_centerEquiv_mk]
  exact congrArg _ (Subtype.ext (by simp only [map_smul]))

namespace hochschildCommBimoduleCohomology

variable (k A) in
/-- **The cup product on the Hochschild cohomology of a commutative algebra**
`HHᵖ(A, A) × HH^q(A, A) → HHⁿ(A, A)`, for `p + q = n`, as an `A`-bilinear map. It is the cup product
of `TauCeti.hochschildBimoduleCohomology.cup` on the underlying groups
(`TauCeti.hochschildCommBimoduleCohomology.addEquiv_cup`). -/
def cup (p q n : ℕ) (h : p + q = n) :
    hochschildCommBimoduleCohomology k A A p →ₗ[A] hochschildCommBimoduleCohomology k A A q →ₗ[A]
      hochschildCommBimoduleCohomology k A A n :=
  LinearMap.mk₂ A
    (fun x y ↦ (hochschildCommBimoduleCohomologyAddEquiv k A A n).symm
      (hochschildBimoduleCohomology.cup k A p q n h
        (hochschildCommBimoduleCohomologyAddEquiv k A A p x)
        (hochschildCommBimoduleCohomologyAddEquiv k A A q y)))
    (fun x x' y ↦ by simp only [map_add, LinearMap.add_apply])
    (fun a x y ↦ (AddEquiv.symm_apply_eq _).2 <| by
      rw [hochschildCommBimoduleCohomologyAddEquiv_smul,
        hochschildCommBimoduleCohomologyAddEquiv_smul, AddEquiv.apply_symm_apply,
        hochschildBimoduleCohomology.cup_assoc (zero_add p) h h (zero_add n)])
    (fun x y y' ↦ by simp only [map_add])
    (fun a x y ↦ (AddEquiv.symm_apply_eq _).2 <| by
      rw [hochschildCommBimoduleCohomologyAddEquiv_smul,
        hochschildCommBimoduleCohomologyAddEquiv_smul, AddEquiv.apply_symm_apply,
        ← hochschildBimoduleCohomology.cup_assoc (add_zero p) h (zero_add q) h,
        hochschildBimoduleCohomology.cup_centerEquiv_comm,
        hochschildBimoduleCohomology.cup_assoc (zero_add p) h h (zero_add n)])

/-- On the underlying groups, the `A`-bilinear cup product is the cup product of Hochschild
cohomology over `k`. -/
@[simp]
theorem addEquiv_cup {p q n : ℕ} (h : p + q = n) (x : hochschildCommBimoduleCohomology k A A p)
    (y : hochschildCommBimoduleCohomology k A A q) :
    hochschildCommBimoduleCohomologyAddEquiv k A A n (cup k A p q n h x y) =
      hochschildBimoduleCohomology.cup k A p q n h
        (hochschildCommBimoduleCohomologyAddEquiv k A A p x)
        (hochschildCommBimoduleCohomologyAddEquiv k A A q y) :=
  AddEquiv.apply_symm_apply _ _

variable (k A) in
/-- The unit class in `HH⁰(A, A)`, for a commutative algebra `A`. -/
def one : hochschildCommBimoduleCohomology k A A 0 :=
  (hochschildCommBimoduleCohomologyAddEquiv k A A 0).symm (hochschildBimoduleCohomology.one k A)

variable (k A) in
/-- The unit class is the unit class of Hochschild cohomology over `k`. -/
@[simp]
theorem addEquiv_one :
    hochschildCommBimoduleCohomologyAddEquiv k A A 0 (one k A) =
      hochschildBimoduleCohomology.one k A :=
  AddEquiv.apply_symm_apply _ _

/-- The multiple `a • 1` of the unit class is the class of the cochain `a` of degree zero. -/
theorem addEquiv_smul_one (a : A) :
    hochschildCommBimoduleCohomologyAddEquiv k A A 0 (a • one k A) =
      hochschildBimoduleCohomology.centerEquiv k A
        ⟨a, Subalgebra.mem_center_iff.2 fun b ↦ mul_comm b a⟩ := by
  rw [hochschildCommBimoduleCohomologyAddEquiv_smul, addEquiv_one,
    hochschildBimoduleCohomology.cup_one]

/-- **Associativity** of the `A`-bilinear cup product. -/
theorem cup_assoc {p q r m l n : ℕ} (h₁ : p + q = m) (h₂ : m + r = n) (h₃ : q + r = l)
    (h₄ : p + l = n) (x : hochschildCommBimoduleCohomology k A A p)
    (y : hochschildCommBimoduleCohomology k A A q) (z : hochschildCommBimoduleCohomology k A A r) :
    cup k A m r n h₂ (cup k A p q m h₁ x y) z = cup k A p l n h₄ x (cup k A q r l h₃ y z) :=
  (hochschildCommBimoduleCohomologyAddEquiv k A A n).injective <| by
    simp only [addEquiv_cup, hochschildBimoduleCohomology.cup_assoc h₁ h₂ h₃ h₄]

/-- The unit class is a left unit for the `A`-bilinear cup product. -/
@[simp]
theorem one_cup {n : ℕ} (x : hochschildCommBimoduleCohomology k A A n) :
    cup k A 0 n n (zero_add n) (one k A) x = x :=
  (hochschildCommBimoduleCohomologyAddEquiv k A A n).injective <| by simp

/-- The unit class is a right unit for the `A`-bilinear cup product. -/
@[simp]
theorem cup_one {n : ℕ} (x : hochschildCommBimoduleCohomology k A A n) :
    cup k A n 0 n (add_zero n) x (one k A) = x :=
  (hochschildCommBimoduleCohomologyAddEquiv k A A n).injective <| by simp

/-- **Graded commutativity** of the `A`-bilinear cup product: `y ∪ x = (-1)^(p q) x ∪ y` for
`x ∈ HHᵖ(A, A)` and `y ∈ HH^q(A, A)`. -/
theorem cup_gradedComm {p q n : ℕ} (h : p + q = n) (x : hochschildCommBimoduleCohomology k A A p)
    (y : hochschildCommBimoduleCohomology k A A q) :
    cup k A q p n ((add_comm q p).trans h) y x = (-1 : ℤ) ^ (p * q) • cup k A p q n h x y :=
  (hochschildCommBimoduleCohomologyAddEquiv k A A n).injective <| by
    rw [map_zsmul, addEquiv_cup, addEquiv_cup, hochschildBimoduleCohomology.cup_gradedComm h]

end hochschildCommBimoduleCohomology

open hochschildCommBimoduleCohomology

variable (k A)

/-- **The graded ring structure on the Hochschild cohomology of a commutative algebra** `A`, for the
cohomology groups regarded as `A`-modules. -/
instance hochschildCommBimoduleCohomologyGRing :
    DirectSum.GRing fun n ↦ hochschildCommBimoduleCohomology k A A n :=
  DirectSum.gRingOfBilinear (A := fun n ↦ hochschildCommBimoduleCohomology k A A n) (cup k A)
    (one k A) one_cup cup_one (cup_assoc _ _ _ _)

/-- **The graded `A`-algebra structure on the Hochschild cohomology of a commutative algebra** `A`:
the structure map sends `a : A` to the multiple `a • 1` of the unit class. -/
instance hochschildCommBimoduleCohomologyGAlgebra :
    DirectSum.GAlgebra A fun n ↦ hochschildCommBimoduleCohomology k A A n :=
  DirectSum.gAlgebraOfBilinear (A := fun n ↦ hochschildCommBimoduleCohomology k A A n) (cup k A)
    (one k A) one_cup cup_one (cup_assoc _ _ _ _)

/-- **The Hochschild cohomology algebra of a commutative algebra** `A`, the `A`-algebra
`HH^•(A, A) = ⨁ n, HHⁿ(A, A)` under the cup product. -/
abbrev gradedHochschildCommBimoduleCohomology := ⨁ n, hochschildCommBimoduleCohomology k A A n

variable {k A}

/-- The product of homogeneous elements in the graded ring `HH^•(A, A)` is the cup product. -/
@[simp]
theorem hochschildCommBimoduleCohomologyGRing_gMul {p q : ℕ}
    (x : hochschildCommBimoduleCohomology k A A p) (y : hochschildCommBimoduleCohomology k A A q) :
    GradedMonoid.GMul.mul (A := fun n ↦ hochschildCommBimoduleCohomology k A A n) x y =
      cup k A p q (p + q) rfl x y :=
  (rfl)

variable (k A) in
/-- The unit of the graded ring `HH^•(A, A)` is the unit class. -/
@[simp]
theorem hochschildCommBimoduleCohomologyGRing_gOne :
    GradedMonoid.GOne.one (A := fun n ↦ hochschildCommBimoduleCohomology k A A n) = one k A :=
  (rfl)

/-- The structure map of the graded `A`-algebra `HH^•(A, A)` sends `a` to `a • 1`. -/
@[simp]
theorem hochschildCommBimoduleCohomologyGAlgebra_toFun (a : A) :
    DirectSum.GAlgebra.toFun (R := A) (A := fun n ↦ hochschildCommBimoduleCohomology k A A n) a =
      a • one k A :=
  (rfl)

/-- The product of homogeneous elements in the `A`-algebra `⨁ n, HHⁿ(A, A)`, in any degree
`n = p + q`. -/
theorem of_mul_of_hochschildCommBimoduleCohomology {p q n : ℕ} (h : p + q = n)
    (x : hochschildCommBimoduleCohomology k A A p) (y : hochschildCommBimoduleCohomology k A A q) :
    (DirectSum.of (fun n ↦ hochschildCommBimoduleCohomology k A A n) p x *
        DirectSum.of (fun n ↦ hochschildCommBimoduleCohomology k A A n) q y :
      gradedHochschildCommBimoduleCohomology k A) =
      DirectSum.of (fun n ↦ hochschildCommBimoduleCohomology k A A n) n (cup k A p q n h x y) := by
  subst h
  rw [DirectSum.of_mul_of, hochschildCommBimoduleCohomologyGRing_gMul]

/-- The identification of `HHⁿ(A, A)` over `A` and over `k` preserves the products of homogeneous
elements of the graded rings. -/
private theorem addEquiv_gMul {p q : ℕ} (x : hochschildCommBimoduleCohomology k A A p)
    (y : hochschildCommBimoduleCohomology k A A q) :
    hochschildCommBimoduleCohomologyAddEquiv k A A (p + q)
        (GradedMonoid.GMul.mul (A := fun n ↦ hochschildCommBimoduleCohomology k A A n) x y) =
      GradedMonoid.GMul.mul (A := fun n ↦ hochschildBimoduleCohomology k A A n)
        (hochschildCommBimoduleCohomologyAddEquiv k A A p x)
        (hochschildCommBimoduleCohomologyAddEquiv k A A q y) := by
  rw [hochschildCommBimoduleCohomologyGRing_gMul, hochschildBimoduleCohomologyGRing_gMul,
    addEquiv_cup]

variable (k A) in
/-- The ring underlying the `A`-algebra `⨁ n, HHⁿ(A, A)` is the Hochschild cohomology algebra of `A`
over `k`. -/
def gradedHochschildCommBimoduleCohomologyRingEquiv :
    gradedHochschildCommBimoduleCohomology k A ≃+* gradedHochschildBimoduleCohomology k A :=
  DirectSum.congrRingEquiv (fun n ↦ hochschildCommBimoduleCohomologyAddEquiv k A A n) addEquiv_gMul

/-- The degree-`n` component of the identification of the Hochschild cohomology algebras over `A`
and over `k` is `TauCeti.hochschildCommBimoduleCohomologyAddEquiv`. -/
@[simp]
theorem gradedHochschildCommBimoduleCohomologyRingEquiv_apply
    (x : gradedHochschildCommBimoduleCohomology k A) (n : ℕ) :
    gradedHochschildCommBimoduleCohomologyRingEquiv k A x n =
      hochschildCommBimoduleCohomologyAddEquiv k A A n (x n) :=
  DirectSum.congrRingEquiv_apply _ addEquiv_gMul x n

/-- In degree `n`, the identification of the Hochschild cohomology algebras over `A` and over `k` is
`TauCeti.hochschildCommBimoduleCohomologyAddEquiv`. -/
@[simp]
theorem gradedHochschildCommBimoduleCohomologyRingEquiv_of {n : ℕ}
    (x : hochschildCommBimoduleCohomology k A A n) :
    gradedHochschildCommBimoduleCohomologyRingEquiv k A
        (DirectSum.of (fun n ↦ hochschildCommBimoduleCohomology k A A n) n x) =
      DirectSum.of (fun n ↦ hochschildBimoduleCohomology k A A n) n
        (hochschildCommBimoduleCohomologyAddEquiv k A A n x) :=
  DirectSum.congrRingEquiv_of _ addEquiv_gMul n x

/-- In degree `n`, the inverse of the identification of the Hochschild cohomology algebras over `A`
and over `k` is the inverse of `TauCeti.hochschildCommBimoduleCohomologyAddEquiv`. -/
@[simp]
theorem gradedHochschildCommBimoduleCohomologyRingEquiv_symm_of {n : ℕ}
    (x : hochschildBimoduleCohomology k A A n) :
    (gradedHochschildCommBimoduleCohomologyRingEquiv k A).symm
        (DirectSum.of (fun n ↦ hochschildBimoduleCohomology k A A n) n x) =
      DirectSum.of (fun n ↦ hochschildCommBimoduleCohomology k A A n) n
        ((hochschildCommBimoduleCohomologyAddEquiv k A A n).symm x) :=
  DirectSum.congrRingEquiv_symm_of _ addEquiv_gMul n x

/-- The structure map of the `A`-algebra `⨁ n, HHⁿ(A, A)` is the inclusion of `A`, which is its own
centre, as the part of degree zero of the Hochschild cohomology algebra. -/
@[simp]
theorem gradedHochschildCommBimoduleCohomologyRingEquiv_algebraMap (a : A) :
    gradedHochschildCommBimoduleCohomologyRingEquiv k A (algebraMap A _ a) =
      gradedHochschildBimoduleCohomologyZeroAlgHom k A
        ⟨a, Subalgebra.mem_center_iff.2 fun b ↦ mul_comm b a⟩ := by
  rw [DirectSum.algebraMap_apply, hochschildCommBimoduleCohomologyGAlgebra_toFun,
    gradedHochschildCommBimoduleCohomologyRingEquiv_of, addEquiv_smul_one,
    gradedHochschildBimoduleCohomologyZeroAlgHom_apply]

end TauCeti
