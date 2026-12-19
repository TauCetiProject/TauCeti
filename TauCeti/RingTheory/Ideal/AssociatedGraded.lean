/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The associated graded ring of an ideal

For an ideal `I` of a commutative ring `R`, this file constructs the associated graded ring
`gr_I R = ⨁ n, I ^ n ⧸ I ^ (n + 1)` on its native direct-sum carrier. The product of the class of
`x ∈ I ^ m` in degree `m` and the class of `y ∈ I ^ n` in degree `n` is the class of `x * y` in
degree `m + n`. For a maximal ideal this is the ring of the tangent cone; for the maximal ideal of
a regular local ring it is a polynomial ring over the residue field, which is the standard route to
the multiplicativity of the order function.

For a generating family `aᵢ` of `I`, sending `Xᵢ` to the degree-one class of `aᵢ` gives a
surjective `R ⧸ I`-algebra map from `(R ⧸ I)[Xᵢ]` to `gr_I R`. It sends the reduction of a
homogeneous polynomial of degree `ν` to the degree-`ν` class of its value at `a`.

## Main definitions

* `Ideal.GradedPiece I n`: the degree-`n` piece `I ^ n ⧸ I ^ (n + 1)`.
* `Ideal.AssociatedGraded I`: the direct sum `⨁ n, I ^ n ⧸ I ^ (n + 1)`, a commutative
  `R`-algebra and an `R ⧸ I`-algebra.
* `Ideal.AssociatedGraded.mk I n`: the `R`-linear map sending `x ∈ I ^ n` to its class in
  degree `n`.
* `Ideal.gradedPieceZeroEquiv I`: the degree-zero piece is `R ⧸ I`.
* `Ideal.gradedPieceMap f h n`: the map `Iⁿ ⧸ Iⁿ⁺¹ → Jⁿ ⧸ Jⁿ⁺¹` induced by a ring homomorphism
  `f : R →+* S` with `I ≤ J.comap f`.
* `Ideal.AssociatedGraded.map f h`: the ring homomorphism `gr_I R →+* gr_J S` they assemble to.
* `Ideal.AssociatedGraded.mvPolynomialHom`: the map `(R ⧸ I)[Xᵢ] → gr_I R` sending `Xᵢ` to
  the degree-one class of `aᵢ ∈ I`.
* `Ideal.AssociatedGraded.grade I`: the degree-`n` summands as `R ⧸ I`-submodules, an internal
  grading of `gr_I R` over `R ⧸ I` (`Ideal.AssociatedGraded.instGradedAlgebraGrade`).

## Main results

* `Ideal.AssociatedGraded.mk_eq_zero_iff`: the class of `x ∈ I ^ n` in degree `n` vanishes exactly
  when `x ∈ I ^ (n + 1)`.
* `Ideal.AssociatedGraded.mk_mul_mk`: the product rule `[x]_m * [y]_n = [x * y]_(m + n)`.
* `Ideal.AssociatedGraded.mem_pow_of_mul_mem_pow_add`: when `gr_I R` has no zero divisors,
  cancelling a factor of exact `I`-adic degree `d` lowers an order bound by `d`.
* `Ideal.comap_map_pow_eq_of_isLocalization`: in the same setting, ideal powers are unchanged
  by extension and contraction along a localization at denominators outside the ideal.
* `Ideal.AssociatedGraded.ker_algebraMap`: the kernel of `R → gr_I R` is `I`, so
  `R ⧸ I → gr_I R` is injective (`Ideal.AssociatedGraded.algebraMap_quotient_injective`).
* `Ideal.AssociatedGraded.map_id` and `Ideal.AssociatedGraded.map_comp`: functoriality.
* `Ideal.AssociatedGraded.map_injective_iff`: `gr_I R → gr_J S` is injective exactly when
  `Iⁿ ∩ f⁻¹(Jⁿ⁺¹) ⊆ Iⁿ⁺¹` for every `n`.
* `Ideal.AssociatedGraded.map_surjective`: it is surjective when `f` is and `J ≤ I.map f`.
* `Ideal.AssociatedGraded.mvPolynomialHom_map_of_isHomogeneous`: the image of a homogeneous
  polynomial of degree `ν` is the degree-`ν` class of its value.
* `Ideal.AssociatedGraded.mvPolynomialHom_surjective`: the map is onto when the `aᵢ` generate `I`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10.
* H. Matsumura, *Commutative Ring Theory*, §14.
* The Stacks project, Lemma 00NO.
* The quotient grading is adapted from [QPainleve's associated graded ring](
  https://github.com/q-painleve-lean/QPainleve/blob/4699729cb2fef744c02c7a4af1414badd4ad43cb/QPainleve/RingTheory/Ideal/AssociatedGraded.lean)
  (Yuma Mizuno, Apache-2.0).
* The power contraction argument is adapted from [Axiom Math's `MMP`](
  https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/RegularLocalRing/SymbolicPower.lean#L93-L169),
  which formalizes the regular-local centre case in J. Kollár, *Lectures on Resolution of
  Singularities*, §3.47–3.60.

## Implementation notes

The graded multiplication, unit and scalar structures follow the pattern of
`TauCeti.Algebra.wordFiltration.AssociatedGraded`. The instance `gradedGSemiring` is stated
explicitly because `DirectSum.GRing.toGSemiring` supplies the pointwise `AddCommMonoid` through
`AddCommGroup.toAddCommMonoid`, which does not match the one instance search finds directly for the
quotient pieces.
-/

public section

open scoped DirectSum

universe u v w

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The degree-`n` piece `I ^ n ⧸ I ^ (n + 1)` of the associated graded ring of `I`. -/
abbrev GradedPiece (n : ℕ) : Type u :=
  ↥(I ^ n) ⧸ Submodule.comap (I ^ n).subtype (I ^ (n + 1))

/-- The associated graded ring `⨁ n, I ^ n ⧸ I ^ (n + 1)` of an ideal `I`. -/
abbrev AssociatedGraded : Type u :=
  ⨁ n : ℕ, I.GradedPiece n

variable {I}

/-- The class of `x ∈ I ^ n` in the degree-`n` piece vanishes exactly when `x ∈ I ^ (n + 1)`. -/
theorem gradedPiece_mk_eq_zero_iff {n : ℕ} (x : ↥(I ^ n)) :
    (Submodule.Quotient.mk x : I.GradedPiece n) = 0 ↔ (x : R) ∈ I ^ (n + 1) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

private noncomputable def filteredMul (I : Ideal R) (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(I ^ j) →ₗ[R] ↥(I ^ (i + j)) :=
  LinearMap.mk₂ R (fun x y => ⟨(x : R) * y, mul_mem_pow_add x.property y.property⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

private noncomputable def gradedPreMul (I : Ideal R) (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(I ^ j) →ₗ[R] I.GradedPiece (i + j) :=
  (filteredMul I i j).compr₂ (Submodule.mkQ _)

private theorem gradedPreMul_apply (i j : ℕ) (x : ↥(I ^ i)) (y : ↥(I ^ j)) :
    gradedPreMul I i j x y =
      Submodule.Quotient.mk (⟨(x : R) * y, mul_mem_pow_add x.property y.property⟩ : ↥(I ^ (i + j)))
          :=
  rfl

private theorem gradedPreMul_ker_left (i j : ℕ) :
    Submodule.comap (I ^ i).subtype (I ^ (i + 1)) ≤ (gradedPreMul I i j).ker := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [LinearMap.mem_ker]
  ext y
  rw [gradedPreMul_apply, LinearMap.zero_apply, gradedPiece_mk_eq_zero_iff]
  have h := mul_mem_pow_add hx y.property
  rwa [Nat.add_right_comm] at h

private theorem gradedPreMul_ker_right (i j : ℕ) :
    Submodule.comap (I ^ j).subtype (I ^ (j + 1)) ≤ (gradedPreMul I i j).flip.ker := by
  intro y hy
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hy
  rw [LinearMap.mem_ker]
  ext x
  rw [LinearMap.flip_apply, gradedPreMul_apply, LinearMap.zero_apply,
    gradedPiece_mk_eq_zero_iff]
  exact mul_mem_pow_add (i := i) (j := j + 1) x.property hy

variable (I) in
/-- The multiplication `I ^ i ⧸ I ^ (i + 1) × I ^ j ⧸ I ^ (j + 1) → I ^ (i + j) ⧸ I ^ (i + j + 1)`
of two homogeneous pieces, induced by multiplication in `R`. -/
noncomputable def gradedMul (i j : ℕ) :
    I.GradedPiece i →ₗ[R] I.GradedPiece j →ₗ[R] I.GradedPiece (i + j) :=
  (gradedPreMul I i j).liftQ₂ _ _ (gradedPreMul_ker_left i j) (gradedPreMul_ker_right i j)

/-- On representatives, the homogeneous product is induced by multiplication in `R`. -/
@[simp]
theorem gradedMul_mk (i j : ℕ) (x : ↥(I ^ i)) (y : ↥(I ^ j)) :
    gradedMul I i j (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (⟨(x : R) * y, mul_mem_pow_add x.property y.property⟩ : ↥(I ^ (i + j)))
          := by
  rw [gradedMul, LinearMap.liftQ₂_mk, gradedPreMul_apply]

private theorem gradedPiece_cast_mk {i j : ℕ} (h : i = j) (x : ↥(I ^ i)) :
    cast (congrArg I.GradedPiece h) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(x : R), h ▸ x.property⟩ : ↥(I ^ j)) := by
  subst j
  rfl

private theorem gradedMul_mk_eq_cast {i j k : ℕ} (h : i + j = k) (x : ↥(I ^ i))
    (y : ↥(I ^ j)) (z : ↥(I ^ k)) (hz : (x : R) * y = z) :
    cast (congrArg I.GradedPiece h)
        (gradedMul I i j (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk z := by
  rw [gradedMul_mk, gradedPiece_cast_mk h]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hz)

private theorem gradedMul_mk_eq_cast_rev {i j k : ℕ} (h : k = i + j) (x : ↥(I ^ i))
    (y : ↥(I ^ j)) (z : ↥(I ^ k)) (hz : (x : R) * y = z) :
    gradedMul I i j (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      cast (congrArg I.GradedPiece h) (Submodule.Quotient.mk z) := by
  subst k
  exact gradedMul_mk_eq_cast rfl x y z hz

private theorem gradedMul_assoc (i j k : ℕ) (x : I.GradedPiece i) (y : I.GradedPiece j)
    (z : I.GradedPiece k) :
    cast (congrArg I.GradedPiece (Nat.add_assoc i j k))
        (gradedMul I (i + j) k (gradedMul I i j x y) z) =
      gradedMul I i (j + k) x (gradedMul I j k y z) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  induction z using Submodule.Quotient.induction_on with | _ z =>
  rw [gradedMul_mk, gradedMul_mk j k y z]
  conv_rhs => rw [gradedMul_mk]
  exact gradedMul_mk_eq_cast (Nat.add_assoc i j k) _ z _ (mul_assoc (x : R) y z)

private theorem gradedMul_comm (i j : ℕ) (x : I.GradedPiece i) (y : I.GradedPiece j) :
    cast (congrArg I.GradedPiece (Nat.add_comm i j)) (gradedMul I i j x y) =
      gradedMul I j i y x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  conv_rhs => rw [gradedMul_mk]
  exact gradedMul_mk_eq_cast (Nat.add_comm i j) x y _ (mul_comm (x : R) y)

variable (I) in
/-- The degree-zero unit: the class of `1 ∈ I ^ 0`. -/
noncomputable def gradedOne : I.GradedPiece 0 :=
  Submodule.Quotient.mk ⟨1, I.mem_pow_zero 1⟩

variable (I) in
/-- The degree-zero class of an element of `R`. -/
noncomputable def gradedAlgebraMap₀ : R →ₗ[R] I.GradedPiece 0 :=
  (Submodule.mkQ _).comp (LinearMap.codRestrict (I ^ 0) LinearMap.id I.mem_pow_zero)

/-- The degree-zero class of `r` is the class of `r ∈ I ^ 0`. -/
theorem gradedAlgebraMap₀_apply (r : R) :
    gradedAlgebraMap₀ I r = Submodule.Quotient.mk (⟨r, I.mem_pow_zero r⟩ : ↥(I ^ 0)) :=
  (rfl)

/-- The degree-zero class of `1` is the degree-zero unit. -/
@[simp]
theorem gradedAlgebraMap₀_one : gradedAlgebraMap₀ I 1 = gradedOne I :=
  (rfl)

private theorem gradedOne_mul (k : ℕ) (x : I.GradedPiece k) :
    gradedMul I 0 k (gradedOne I) x = cast (congrArg I.GradedPiece (Nat.zero_add k).symm) x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  exact gradedMul_mk_eq_cast_rev (Nat.zero_add k).symm _ x x (one_mul (x : R))

private theorem gradedMul_one (k : ℕ) (x : I.GradedPiece k) :
    gradedMul I k 0 x (gradedOne I) = cast (congrArg I.GradedPiece (Nat.add_zero k).symm) x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  exact gradedMul_mk_eq_cast_rev (Nat.add_zero k).symm x _ x (mul_one (x : R))

private theorem gradedAlgebraMap₀_mul (r : R) (k : ℕ) (x : I.GradedPiece k) :
    cast (congrArg I.GradedPiece (Nat.zero_add k)) (gradedMul I 0 k (gradedAlgebraMap₀ I r) x) =
      r • x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [gradedAlgebraMap₀_apply, ← Submodule.Quotient.mk_smul]
  exact gradedMul_mk_eq_cast (Nat.zero_add k) _ x _ (smul_eq_mul r (x : R)).symm

private theorem gradedMul_gradedAlgebraMap₀ (r s : R) :
    gradedMul I 0 0 (gradedAlgebraMap₀ I r) (gradedAlgebraMap₀ I s) =
      gradedAlgebraMap₀ I (r * s) := by
  rw [gradedAlgebraMap₀_apply, gradedAlgebraMap₀_apply, gradedMul_mk]
  rfl

/-- The degree-zero unit supplies the `GOne` structure on the pieces. -/
noncomputable instance gradedGOne : GradedMonoid.GOne I.GradedPiece where
  one := gradedOne I

/-- The graded unit is `gradedOne`. -/
@[simp]
theorem gradedGOne_one : (GradedMonoid.GOne.one : I.GradedPiece 0) = gradedOne I :=
  rfl

/-- Homogeneous multiplication supplies the `GMul` structure on the pieces. -/
noncomputable instance gradedGMul : GradedMonoid.GMul I.GradedPiece where
  mul {i j} x y := gradedMul I i j x y

/-- The graded multiplication is `gradedMul`. -/
@[simp]
theorem gradedGMul_mul {i j : ℕ} (x : I.GradedPiece i) (y : I.GradedPiece j) :
    GradedMonoid.GMul.mul x y = gradedMul I i j x y :=
  rfl

/-- The homogeneous unit and multiplication form a commutative graded monoid. -/
noncomputable instance gradedGCommMonoid : GradedMonoid.GCommMonoid I.GradedPiece :=
  { gradedGMul, gradedGOne with
    one_mul := fun ⟨k, x⟩ => by
      apply Sigma.ext (Nat.zero_add k)
      apply heq_of_cast_eq (congrArg I.GradedPiece (Nat.zero_add k))
      -- Expose the `GOne` and `GMul` fields as the named homogeneous operations.
      change cast _ (gradedMul I 0 k (gradedOne I) x) = x
      rw [gradedOne_mul, cast_cast, cast_eq]
    mul_one := fun ⟨k, x⟩ => by
      apply Sigma.ext (Nat.add_zero k)
      apply heq_of_cast_eq (congrArg I.GradedPiece (Nat.add_zero k))
      -- Expose the `GOne` and `GMul` fields as the named homogeneous operations.
      change cast _ (gradedMul I k 0 x (gradedOne I)) = x
      rw [gradedMul_one, cast_cast, cast_eq]
    mul_assoc := fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => by
      apply Sigma.ext (Nat.add_assoc i j k)
      apply heq_of_cast_eq (congrArg I.GradedPiece (Nat.add_assoc i j k))
      exact gradedMul_assoc i j k x y z
    mul_comm := fun ⟨i, x⟩ ⟨j, y⟩ => by
      apply Sigma.ext (Nat.add_comm i j)
      apply heq_of_cast_eq (congrArg I.GradedPiece (Nat.add_comm i j))
      exact gradedMul_comm i j x y }

/-- Bilinearity of the homogeneous product makes the pieces a commutative direct-sum graded
ring. -/
noncomputable instance gradedGCommRing : DirectSum.GCommRing I.GradedPiece :=
  { gradedGCommMonoid with
    mul_zero := fun x => (gradedMul I _ _ x).map_zero
    zero_mul := fun x => LinearMap.map_zero₂ (gradedMul I _ _) x
    mul_add := fun x y z => (gradedMul I _ _ x).map_add y z
    add_mul := fun x y z => LinearMap.map_add₂ (gradedMul I _ _) x y z
    natCast := fun n => gradedAlgebraMap₀ I n
    natCast_zero := by
      rw [Nat.cast_zero]
      exact map_zero (gradedAlgebraMap₀ I)
    natCast_succ := fun n => by
      -- The cast field is the degree-zero class of the scalar cast.
      change gradedAlgebraMap₀ I ((n + 1 : ℕ) : R) = gradedAlgebraMap₀ I (n : R) + gradedOne I
      rw [Nat.cast_succ, map_add, gradedAlgebraMap₀_one]
    intCast := fun z => gradedAlgebraMap₀ I z
    intCast_ofNat := fun n => by
      -- The cast field is the degree-zero class of the scalar cast.
      change gradedAlgebraMap₀ I ((n : ℤ) : R) = gradedAlgebraMap₀ I (n : R)
      rw [Int.cast_natCast]
    intCast_negSucc_ofNat := fun n => by
      -- The cast field is the degree-zero class of the scalar cast.
      change gradedAlgebraMap₀ I ((Int.negSucc n : ℤ) : R) =
        -gradedAlgebraMap₀ I ((n + 1 : ℕ) : R)
      rw [Int.cast_negSucc, map_neg] }

/-- The graded-ring structure supplies the graded-semiring structure used by the direct sum. -/
noncomputable instance gradedGSemiring : DirectSum.GSemiring I.GradedPiece :=
  @DirectSum.GRing.toGSemiring ℕ I.GradedPiece _ _ gradedGCommRing.toGRing

/-- Degree-zero classes of scalars make the pieces a graded `R`-algebra. -/
noncomputable instance gradedGAlgebra : DirectSum.GAlgebra R I.GradedPiece where
  toFun := (gradedAlgebraMap₀ I).toAddMonoidHom
  map_one := gradedAlgebraMap₀_one
  map_mul r s := by
    apply Sigma.ext (Nat.zero_add 0).symm
    apply heq_of_cast_eq (congrArg I.GradedPiece (Nat.zero_add 0).symm)
    -- The scalar product is a degree-zero homogeneous product after this reindexing.
    change cast _ (gradedAlgebraMap₀ I (r * s)) =
      gradedMul I 0 0 (gradedAlgebraMap₀ I r) (gradedAlgebraMap₀ I s)
    rw [gradedMul_gradedAlgebraMap₀, cast_eq]
  commutes r x := mul_comm _ _
  smul_def r := fun ⟨k, x⟩ => by
    apply Sigma.ext (Nat.zero_add k).symm
    apply heq_of_cast_eq (congrArg I.GradedPiece (Nat.zero_add k).symm)
    -- The sigma-level scalar law is the degree-`k` homogeneous scalar equation.
    change cast _ (r • x) = gradedMul I 0 k (gradedAlgebraMap₀ I r) x
    rw [← gradedAlgebraMap₀_mul r k x, cast_cast, cast_eq]

/-- The graded scalar map is `gradedAlgebraMap₀`. -/
@[simp]
theorem gradedGAlgebra_toFun (r : R) :
    (DirectSum.GAlgebra.toFun r : I.GradedPiece 0) = gradedAlgebraMap₀ I r :=
  rfl

namespace AssociatedGraded

variable (I) in
/-- The class in degree `n` of an element of `I ^ n`. -/
noncomputable def mk (n : ℕ) : ↥(I ^ n) →ₗ[R] I.AssociatedGraded :=
  DirectSum.lof R ℕ I.GradedPiece n ∘ₗ Submodule.mkQ _

/-- The class in degree `n` is the summand inclusion of the quotient class. -/
theorem mk_apply (n : ℕ) (x : ↥(I ^ n)) :
    mk I n x = DirectSum.of I.GradedPiece n (Submodule.Quotient.mk x) :=
  (rfl)

/-- The class of `x ∈ I ^ n` in degree `n` vanishes exactly when `x ∈ I ^ (n + 1)`. -/
@[simp]
theorem mk_eq_zero_iff {n : ℕ} (x : ↥(I ^ n)) : mk I n x = 0 ↔ (x : R) ∈ I ^ (n + 1) := by
  rw [mk_apply, map_eq_zero_iff _ (DirectSum.of_injective n), gradedPiece_mk_eq_zero_iff]

/-- Two elements of `I ^ n` have the same class in degree `n` exactly when they agree modulo
`I ^ (n + 1)`. -/
theorem mk_eq_mk_iff {n : ℕ} (x y : ↥(I ^ n)) :
    mk I n x = mk I n y ↔ (x : R) - y ∈ I ^ (n + 1) := by
  rw [← Submodule.coe_sub, ← mk_eq_zero_iff, map_sub, sub_eq_zero]

/-- The class of an element does not depend on how its degree is written. -/
theorem mk_congr {m n : ℕ} (h : m = n) (x : ↥(I ^ m)) :
    mk I m x = mk I n ⟨(x : R), h ▸ x.property⟩ := by
  subst n
  rfl

/-- **Product rule.** The product of the classes of `x ∈ I ^ m` and `y ∈ I ^ n` is the class of
`x * y` in degree `m + n`. -/
@[simp]
theorem mk_mul_mk {m n : ℕ} (x : ↥(I ^ m)) (y : ↥(I ^ n)) :
    mk I m x * mk I n y = mk I (m + n) ⟨(x : R) * y, mul_mem_pow_add x.property y.property⟩ := by
  rw [mk_apply, mk_apply, DirectSum.of_mul_of, gradedGMul_mul, gradedMul_mk, mk_apply]

/-- The class of `r ∈ I ^ 0 = R` in degree zero is the image of `r` under the algebra map. -/
@[simp]
theorem mk_zero (r : ↥(I ^ 0)) : mk I 0 r = algebraMap R I.AssociatedGraded r := by
  rw [mk_apply, DirectSum.algebraMap_apply, gradedGAlgebra_toFun, gradedAlgebraMap₀_apply]

/-- The class of `1` in degree zero is the unit. -/
theorem mk_zero_one : mk I 0 ⟨1, I.mem_pow_zero 1⟩ = 1 := by
  rw [mk_zero, map_one]

/-- The `k`-th power of the class of `x ∈ I ^ n` is the class of `x ^ k` in degree `k * n`. -/
theorem mk_pow {n : ℕ} (x : ↥(I ^ n)) (k : ℕ) :
    mk I n x ^ k =
      mk I (k * n) ⟨(x : R) ^ k, by rw [mul_comm, pow_mul]; exact pow_mem_pow x.property k⟩ := by
  induction k with
  | zero =>
    rw [pow_zero, mk_congr (Nat.zero_mul n), ← mk_zero_one]
    exact congrArg (mk I 0) (Subtype.ext (pow_zero (x : R)).symm)
  | succ k ih =>
    rw [pow_succ, ih, mk_mul_mk, mk_congr (Nat.succ_mul k n).symm]
    simp only [pow_succ]

/-- If the associated graded ring has no zero divisors, the product of elements of exact
`I`-adic degrees `r` and `s` has exact degree `r + s`. -/
theorem mul_notMem_pow_succ [NoZeroDivisors I.AssociatedGraded] {x y : R} {r s : ℕ}
    (hx : x ∈ I ^ r) (hx' : x ∉ I ^ (r + 1)) (hy : y ∈ I ^ s)
    (hy' : y ∉ I ^ (s + 1)) : x * y ∉ I ^ (r + s + 1) := by
  have h := mul_ne_zero ((mk_eq_zero_iff ⟨x, hx⟩).not.mpr hx')
    ((mk_eq_zero_iff ⟨y, hy⟩).not.mpr hy')
  rwa [mk_mul_mk, Ne, mk_eq_zero_iff] at h

/-- If the associated graded ring has no zero divisors, cancelling a factor of exact `I`-adic
degree `d` lowers an `I`-adic order bound by `d`. -/
theorem mem_pow_of_mul_mem_pow_add [NoZeroDivisors I.AssociatedGraded] {x y : R} {d r : ℕ}
    (hx : x ∈ I ^ d) (hx' : x ∉ I ^ (d + 1)) (h : x * y ∈ I ^ (d + r)) : y ∈ I ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hy : y ∈ I ^ r := ih (Ideal.pow_le_pow_right (Nat.add_le_add_left r.le_succ d) h)
    by_contra hy'
    exact mul_notMem_pow_succ hx hx' hy hy' h

/-- If the associated graded ring has no zero divisors, cancelling the `k`th power of a factor
of exact `I`-adic degree `d` lowers an `I`-adic order bound by `d * k`. -/
theorem mem_pow_of_pow_mul_mem_pow_add [NoZeroDivisors I.AssociatedGraded] {x y : R}
    {d k r : ℕ} (hx : x ∈ I ^ d) (hx' : x ∉ I ^ (d + 1)) (h : x ^ k * y ∈ I ^ (d * k + r)) :
    y ∈ I ^ r := by
  induction k generalizing y r with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ, Nat.add_assoc] at h
    exact mem_pow_of_mul_mem_pow_add hx hx' (ih h)

/-- An element of `R` maps to zero in the associated graded ring exactly when it lies in `I`. -/
@[simp]
theorem algebraMap_eq_zero_iff (r : R) : algebraMap R I.AssociatedGraded r = 0 ↔ r ∈ I := by
  rw [← mk_zero ⟨r, I.mem_pow_zero r⟩, mk_eq_zero_iff, zero_add, pow_one]

/-- The kernel of `R → gr_I R` is `I`. -/
theorem ker_algebraMap : RingHom.ker (algebraMap R I.AssociatedGraded) = I := by
  ext r
  rw [RingHom.mem_ker, algebraMap_eq_zero_iff]

/-- The associated graded ring of `I` is an `R ⧸ I`-algebra through its degree-zero part. -/
noncomputable instance instAlgebraQuotient : Algebra (R ⧸ I) I.AssociatedGraded :=
  (Ideal.Quotient.lift I (algebraMap R I.AssociatedGraded) fun r hr =>
    (algebraMap_eq_zero_iff r).mpr hr).toAlgebra' fun _ x => mul_comm _ x

/-- The algebra map from `R ⧸ I` sends the class of `r` to the image of `r`. -/
@[simp]
theorem algebraMap_quotient_mk (r : R) :
    algebraMap (R ⧸ I) I.AssociatedGraded (Ideal.Quotient.mk I r) =
      algebraMap R I.AssociatedGraded r :=
  (rfl)

/-- The `R`-algebra structure of `gr_I R` factors through `R ⧸ I`. -/
instance : IsScalarTower R (R ⧸ I) I.AssociatedGraded :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := R ⧸ I) (A := I.AssociatedGraded) fun r =>
    (algebraMap_quotient_mk r).symm

/-- The degree-zero part of `gr_I R` is a copy of `R ⧸ I`. -/
theorem algebraMap_quotient_injective :
    Function.Injective (algebraMap (R ⧸ I) I.AssociatedGraded) :=
  RingHom.lift_injective_of_ker_le_ideal I _ ker_algebraMap.le

open DirectSum in
variable (I) in
/-- The degree-`n` summand of `gr_I R`, as an `R ⧸ I`-submodule. These submodules form the
internal grading `Ideal.AssociatedGraded.instGradedAlgebraGrade` of `gr_I R` over `R ⧸ I`. -/
noncomputable def grade (n : ℕ) : Submodule (R ⧸ I) I.AssociatedGraded where
  __ := (summand R I.GradedPiece n).toAddSubmonoid
  smul_mem' := by
    intro c x hx
    obtain ⟨a, rfl⟩ := mem_summand.mp hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact mem_summand.mpr ⟨r • a, (of_smul R n r a).trans
      (IsScalarTower.algebraMap_smul (R ⧸ I) r _).symm⟩

/-- An element lies in `Ideal.AssociatedGraded.grade I n` exactly when it lies in the image of
the degree-`n` summand inclusion. -/
theorem mem_grade_iff {n : ℕ} {x : I.AssociatedGraded} :
    x ∈ grade I n ↔ x ∈ Set.range (DirectSum.of I.GradedPiece n) :=
  DirectSum.mem_summand

/-- The degree-`n` summand inclusion lands in `Ideal.AssociatedGraded.grade I n`. -/
@[simp]
theorem of_mem_grade (n : ℕ) (x : I.GradedPiece n) :
    DirectSum.of I.GradedPiece n x ∈ grade I n :=
  mem_grade_iff.2 ⟨x, rfl⟩

/-- Over `R` and over `R ⧸ I`, the degree-`n` summands of `gr_I R` have the same elements. -/
@[simp]
theorem grade_toAddSubmonoid (n : ℕ) :
    (grade I n).toAddSubmonoid = (DirectSum.summand R I.GradedPiece n).toAddSubmonoid :=
  (rfl)

/-- **The internal grading of the associated graded ring over `R ⧸ I`.** The degree-`n`
summands `Ideal.AssociatedGraded.grade I n` grade `gr_I R` as an `R ⧸ I`-algebra, so that
constructions taking an internal grading, such as the projective spectrum, apply to `gr_I R`. -/
@[no_expose] noncomputable instance instGradedAlgebraGrade : GradedAlgebra (grade I) :=
  -- The underlying additive submonoids are definitionally those of the direct-sum grading.
  { (inferInstance : GradedAlgebra (DirectSum.summand R I.GradedPiece)) with }

/-- `R ⧸ I`-submodules of `gr_I R` form additive subgroups of the associated graded ring.
This instance lets constructions such as `AlgebraicGeometry.Proj` use the quotient grading. -/
instance instAddSubgroupClassSubmoduleQuotient :
    @AddSubgroupClass (Submodule (R ⧸ I) I.AssociatedGraded) I.AssociatedGraded
      (DirectSum.commRing I.GradedPiece).toSubNegMonoid _ :=
  -- For the additive structure fixed by Proj, search via Submodule.addSubgroupClass fails
  -- to infer the family of additive groups on the quotients I.GradedPiece i. Use the
  -- additive group from DirectSum.commRing and the module from instAlgebraQuotient.
  @Submodule.addSubgroupClass (R ⧸ I) I.AssociatedGraded
    (Ideal.Quotient.commRing I).toRing (DirectSum.commRing I.GradedPiece).toAddCommGroup
    Algebra.toModule

/-- The degree-`n` component in the quotient grading is the inclusion of the `n`-th
coordinate of the external direct sum. -/
@[simp]
theorem coe_decompose_grade (x : I.AssociatedGraded) (n : ℕ) :
    (DirectSum.decompose (grade I) x n : I.AssociatedGraded) =
      DirectSum.of I.GradedPiece n (x n) := by
  exact DirectSum.coe_decompose_summand (R := R) x n

end AssociatedGraded

variable (I) in
/-- An ideal power is unchanged by extension and contraction at denominators outside the ideal,
provided its associated graded ring has no zero divisors. -/
theorem comap_map_pow_eq_of_isLocalization [NoZeroDivisors I.AssociatedGraded]
    {M : Submonoid R} {S : Type*} [CommSemiring S] [Algebra R S] [IsLocalization M S]
    (hM : ∀ a ∈ M, a ∉ I) (n : ℕ) :
    ((I ^ n).map (algebraMap R S)).comap (algebraMap R S) = I ^ n := by
  refine le_antisymm (fun x hx ↦ ?_) le_comap_map
  obtain ⟨a, ha, hax⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff M S (I ^ n) x).mp hx
  exact AssociatedGraded.mem_pow_of_mul_mem_pow_add (d := 0)
    (by simp) (by simpa using hM a ha) (by simpa using hax)

private noncomputable def powZeroEquiv (I : Ideal R) : ↥(I ^ 0) ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ ((pow_zero I).trans one_eq_top)).trans Submodule.topEquiv

private theorem map_subtype_comap_pow_one :
    (Submodule.comap (I ^ 0).subtype (I ^ 1)).map
        (powZeroEquiv I : ↥(I ^ 0) →ₗ[R] R) = I := by
  have h : (powZeroEquiv I : ↥(I ^ 0) →ₗ[R] R) = (I ^ 0).subtype :=
    LinearMap.ext fun _ => rfl
  rw [h, Submodule.map_comap_subtype, pow_zero, one_eq_top, pow_one]
  exact top_inf_eq I

variable (I) in
/-- The degree-zero piece `I ^ 0 ⧸ I ^ 1` of the associated graded ring is `R ⧸ I`. -/
noncomputable def gradedPieceZeroEquiv : I.GradedPiece 0 ≃ₗ[R] R ⧸ I :=
  Submodule.Quotient.equiv _ I (powZeroEquiv I) map_subtype_comap_pow_one

/-- `gradedPieceZeroEquiv` sends the class of `x ∈ I ^ 0` to the class of `x` in `R ⧸ I`. -/
@[simp]
theorem gradedPieceZeroEquiv_mk (x : ↥(I ^ 0)) :
    gradedPieceZeroEquiv I (Submodule.Quotient.mk x) = Ideal.Quotient.mk I x :=
  (rfl)

/-- Under `gradedPieceZeroEquiv`, the degree-zero summand of `gr_I R` is the image of the
algebra map from `R ⧸ I`. -/
theorem AssociatedGraded.of_gradedPieceZeroEquiv_symm (q : R ⧸ I) :
    DirectSum.of I.GradedPiece 0 ((gradedPieceZeroEquiv I).symm q) =
      algebraMap (R ⧸ I) I.AssociatedGraded q := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h : (gradedPieceZeroEquiv I).symm (Ideal.Quotient.mk I r) =
      Submodule.Quotient.mk ⟨r, I.mem_pow_zero r⟩ :=
    (LinearEquiv.symm_apply_eq _).mpr
      (gradedPieceZeroEquiv_mk (I := I) ⟨r, I.mem_pow_zero r⟩).symm
  rw [h, ← mk_apply, mk_zero, algebraMap_quotient_mk]

section map

variable {S : Type v} [CommRing S] {J : Ideal S}

/-- The `f`-semilinear map `Iⁿ ⧸ Iⁿ⁺¹ → Jⁿ ⧸ Jⁿ⁺¹` induced by a ring homomorphism `f : R →+* S`
with `I ≤ J.comap f`: it sends the class of `x ∈ Iⁿ` to the class of `f x ∈ Jⁿ`. It is the
degree-`n` component of `Ideal.AssociatedGraded.map f h`. -/
noncomputable def gradedPieceMap (f : R →+* S) (h : I ≤ J.comap f) (n : ℕ) :
    I.GradedPiece n →ₛₗ[f] J.GradedPiece n :=
  Submodule.mapQ _ _
    ((f.toSemilinearMap.domRestrict (I ^ n)).codRestrict (J ^ n) fun x =>
      map_mem_pow_of_le_comap f h x.property)
    fun x hx => by
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
      exact map_mem_pow_of_le_comap f h hx

/-- `gradedPieceMap` sends the class of `x ∈ Iⁿ` to the class of `f x ∈ Jⁿ`. -/
@[simp]
theorem gradedPieceMap_mk (f : R →+* S) (h : I ≤ J.comap f) {n : ℕ} (x : ↥(I ^ n)) :
    gradedPieceMap f h n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f x, map_mem_pow_of_le_comap f h x.property⟩ : ↥(J ^ n)) :=
  (rfl)

/-- The degree-`n` map `Iⁿ ⧸ Iⁿ⁺¹ → Jⁿ ⧸ Jⁿ⁺¹` is injective exactly when every `x ∈ Iⁿ` with
`f x ∈ Jⁿ⁺¹` already lies in `Iⁿ⁺¹`, that is, when `Iⁿ ∩ f⁻¹(Jⁿ⁺¹) = Iⁿ⁺¹`. -/
theorem gradedPieceMap_injective_iff (f : R →+* S) (h : I ≤ J.comap f) (n : ℕ) :
    Function.Injective (gradedPieceMap f h n) ↔ I ^ n ⊓ (J ^ (n + 1)).comap f ≤ I ^ (n + 1) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · rintro hinj x ⟨hx, hfx⟩
    have := hinj (Submodule.Quotient.mk ⟨x, hx⟩)
      (by rw [gradedPieceMap_mk, gradedPiece_mk_eq_zero_iff]; exact hfx)
    rwa [gradedPiece_mk_eq_zero_iff] at this
  · intro hle q hq
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [gradedPieceMap_mk, gradedPiece_mk_eq_zero_iff] at hq
    rw [gradedPiece_mk_eq_zero_iff]
    exact hle ⟨x.property, hq⟩

/-- If `f` is surjective and `J ≤ I.map f`, then every degree-`n` map `Iⁿ ⧸ Iⁿ⁺¹ → Jⁿ ⧸ Jⁿ⁺¹` is
surjective. -/
theorem gradedPieceMap_surjective {f : R →+* S} (hf : Function.Surjective f)
    (h : I ≤ J.comap f) (hJ : J ≤ I.map f) (n : ℕ) :
    Function.Surjective (gradedPieceMap f h n) := by
  intro q
  induction q using Submodule.Quotient.induction_on with | _ y =>
  have hy : (y : S) ∈ (I ^ n).map f := by
    rw [Ideal.map_pow]
    exact pow_right_mono hJ n y.property
  obtain ⟨x, hx, hxy⟩ := (mem_map_iff_of_surjective f hf).mp hy
  exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, by rw [gradedPieceMap_mk]; congr 1; exact Subtype.ext hxy⟩

namespace AssociatedGraded

/-- The ring homomorphism `gr_I R →+* gr_J S` induced by a ring homomorphism `f : R →+* S`
with `I ≤ J.comap f`: it sends the class of `x ∈ I ^ n` to the class of `f x ∈ J ^ n`. -/
noncomputable def map (f : R →+* S) (h : I ≤ J.comap f) :
    I.AssociatedGraded →+* J.AssociatedGraded :=
  DirectSum.toSemiring
    (fun n => (DirectSum.of J.GradedPiece n).comp (gradedPieceMap f h n).toAddMonoidHom)
    (by
      -- The unit is the class of `1`, which `f` preserves.
      change DirectSum.of J.GradedPiece 0 (gradedPieceMap f h 0 (gradedOne I)) = 1
      rw [gradedOne, gradedPieceMap_mk, ← mk_apply, ← mk_zero_one]
      exact congrArg (mk J 0) (Subtype.ext (map_one f)))
    (fun {i j} x y => by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, gradedGMul_mul,
        gradedMul_mk, gradedPieceMap_mk, ← mk_apply, mk_mul_mk, map_mul])

/-- `AssociatedGraded.map` sends the class of `x ∈ I ^ n` to the class of `f x ∈ J ^ n`. -/
@[simp]
theorem map_mk (f : R →+* S) (h : I ≤ J.comap f) {n : ℕ} (x : ↥(I ^ n)) :
    map f h (mk I n x) = mk J n ⟨f x, map_mem_pow_of_le_comap f h x.property⟩ := by
  rw [map, mk_apply, DirectSum.toSemiring_of, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, gradedPieceMap_mk, mk_apply]

/-- `AssociatedGraded.map` is compatible with the algebra maps from `R` and `S`. -/
@[simp]
theorem map_algebraMap (f : R →+* S) (h : I ≤ J.comap f) (r : R) :
    map f h (algebraMap R I.AssociatedGraded r) = algebraMap S J.AssociatedGraded (f r) := by
  rw [← mk_zero ⟨r, I.mem_pow_zero r⟩, map_mk, mk_zero]

/-- As an additive map, `AssociatedGraded.map f h` is the direct sum `DirectSum.map` of the
degree-`n` maps `gradedPieceMap f h n`. -/
theorem toAddMonoidHom_map (f : R →+* S) (h : I ≤ J.comap f) :
    (map f h).toAddMonoidHom = DirectSum.map fun n ↦ (gradedPieceMap f h n).toAddMonoidHom :=
  DirectSum.addHom_ext fun n x ↦ by simp [map]

/-- The function underlying `AssociatedGraded.map f h` is that of the direct sum `DirectSum.map`
of the degree-`n` maps `gradedPieceMap f h n`: `toAddMonoidHom_map` read through the coercion
to functions. -/
private theorem coe_map_eq_directSumMap (f : R →+* S) (h : I ≤ J.comap f) :
    ⇑(map f h) = ⇑(DirectSum.map fun n ↦ (gradedPieceMap f h n).toAddMonoidHom) :=
  congrArg DFunLike.coe (toAddMonoidHom_map f h)

/-- The degree-`n` component of `AssociatedGraded.map f h x` is the image of the degree-`n`
component of `x` under `gradedPieceMap f h n`. -/
@[simp]
theorem map_apply (f : R →+* S) (h : I ≤ J.comap f) (x : I.AssociatedGraded) (n : ℕ) :
    map f h x n = gradedPieceMap f h n (x n) := by
  rw [coe_map_eq_directSumMap, DirectSum.map_apply, LinearMap.toAddMonoidHom_coe]

/-- `AssociatedGraded.map f h` sends the summand of degree `n` to the summand of degree `n`,
by `gradedPieceMap f h n`. -/
@[simp]
theorem map_of (f : R →+* S) (h : I ≤ J.comap f) (n : ℕ) (x : I.GradedPiece n) :
    map f h (DirectSum.of I.GradedPiece n x) =
      DirectSum.of J.GradedPiece n (gradedPieceMap f h n x) := by
  rw [coe_map_eq_directSumMap, DirectSum.map_of, LinearMap.toAddMonoidHom_coe]

/-- **Injectivity of the induced graded map.** `gr_I R → gr_J S` is injective exactly when, for
every `n`, an element `x ∈ Iⁿ` with `f x ∈ Jⁿ⁺¹` already lies in `Iⁿ⁺¹`, that is, when
`Iⁿ ∩ f⁻¹(Jⁿ⁺¹) = Iⁿ⁺¹` for all `n`. Injectivity of `f` alone does not imply this. -/
theorem map_injective_iff (f : R →+* S) (h : I ≤ J.comap f) :
    Function.Injective (map f h) ↔ ∀ n, I ^ n ⊓ (J ^ (n + 1)).comap f ≤ I ^ (n + 1) := by
  rw [coe_map_eq_directSumMap, DirectSum.map_injective]
  simp_rw [LinearMap.toAddMonoidHom_coe, gradedPieceMap_injective_iff]

/-- If `f` is surjective and `J ≤ I.map f`, for instance `J = I.map f`, then
`gr_I R → gr_J S` is surjective. -/
theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) (h : I ≤ J.comap f)
    (hJ : J ≤ I.map f) : Function.Surjective (map f h) := by
  rw [coe_map_eq_directSumMap]
  exact (DirectSum.map_surjective _).mpr fun n ↦ gradedPieceMap_surjective hf h hJ n

/-- Two ring homomorphisms out of `gr_I R` agree once they agree on every homogeneous class. -/
theorem ringHom_ext {T : Type w} [Semiring T] {φ ψ : I.AssociatedGraded →+* T}
    (h : ∀ n (x : ↥(I ^ n)), φ (mk I n x) = ψ (mk I n x)) : φ = ψ :=
  DirectSum.ringHom_ext fun n x => by
    induction x using Submodule.Quotient.induction_on with | _ x =>
    exact h n x

/-- The identity of `R` induces the identity of `gr_I R`. -/
@[simp]
theorem map_id (h : I ≤ I.comap (RingHom.id R)) : map (RingHom.id R) h = RingHom.id _ :=
  ringHom_ext fun n x => by simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp {T : Type w} [CommRing T] {K : Ideal T} (g : S →+* T) (f : R →+* S)
    (hJK : J ≤ K.comap g) (hIJ : I ≤ J.comap f) (hIK : I ≤ K.comap (g.comp f)) :
    (map g hJK).comp (map f hIJ) = map (g.comp f) hIK :=
  ringHom_ext fun n x => by simp

end AssociatedGraded

end map

namespace AssociatedGraded

open MvPolynomial

variable (I : Ideal R) {σ : Type*} {a : σ → R}

/-- The `R ⧸ I`-algebra map `(R ⧸ I)[Xᵢ] → gr_I R` sending `Xᵢ` to the degree-one class of
`aᵢ ∈ I`. -/
noncomputable def mvPolynomialHom (ha : ∀ i, a i ∈ I) :
    MvPolynomial σ (R ⧸ I) →ₐ[R ⧸ I] I.AssociatedGraded :=
  aeval fun i ↦ mk I 1 ⟨a i, by rw [pow_one]; exact ha i⟩

/-- The polynomial presentation evaluates variables at their degree-one classes. -/
theorem mvPolynomialHom_def (ha : ∀ i, a i ∈ I) :
    mvPolynomialHom I ha = aeval (fun i ↦ mk I 1 ⟨a i, by rw [pow_one]; exact ha i⟩) :=
  (rfl)

/-- `mvPolynomialHom` sends `Xᵢ` to the degree-one class of `aᵢ`. -/
@[simp]
theorem mvPolynomialHom_X (ha : ∀ i, a i ∈ I) (i : σ) :
    mvPolynomialHom I ha (X i) = mk I 1 ⟨a i, by rw [pow_one]; exact ha i⟩ :=
  aeval_X _ _

variable {I}

/-- Over `R`, a homogeneous polynomial of degree one is sent to the degree-one class of its
value. -/
private theorem aeval_mk_of_mem_homogeneousSubmodule_one (ha : ∀ i, a i ∈ I)
    {F : MvPolynomial σ R} (hF : F ∈ homogeneousSubmodule σ R 1) (h : F.eval a ∈ I ^ 1) :
    aeval (fun i ↦ mk I 1 ⟨a i, by rw [pow_one]; exact ha i⟩) F = mk I 1 ⟨F.eval a, h⟩ := by
  have hmem (x : MvPolynomial σ R) (hx : x ∈ Submodule.span R (Set.range X)) : x.eval a ∈ I ^ 1 :=
    IsHomogeneous.eval_mem_pow ha (by rwa [← homogeneousSubmodule_one_eq_span_X] at hx)
  rw [homogeneousSubmodule_one_eq_span_X] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp
  | zero => rw [map_zero, eq_comm, mk_eq_zero_iff]; simp
  | add x y hx' hy' hx hy =>
    rw [map_add, hx (hmem x hx'), hy (hmem y hy'), ← map_add]
    congr 1
    exact Subtype.ext (by simp)
  | smul r x hx' hx =>
    rw [map_smul, hx (hmem x hx'), ← map_smul]
    congr 1
    exact Subtype.ext (by simp)

/-- `mvPolynomialHom` sends the reduction of a homogeneous polynomial `F` of degree `ν` to the
degree-`ν` class of `F(a)`. -/
theorem mvPolynomialHom_map_of_isHomogeneous (ha : ∀ i, a i ∈ I) {ν : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous ν) :
    mvPolynomialHom I ha (F.map (Ideal.Quotient.mk I)) = mk I ν ⟨F.eval a, hF.eval_mem_pow ha⟩ := by
  rw [mvPolynomialHom, ← Ideal.Quotient.algebraMap_eq, aeval_map_algebraMap]
  generalize hF.eval_mem_pow ha = h
  have hmem (x : MvPolynomial σ R) (i : ℕ) (hx : x ∈ homogeneousSubmodule σ R 1 ^ i) :
      x.eval a ∈ I ^ i :=
    IsHomogeneous.eval_mem_pow ha (by rwa [homogeneousSubmodule_one_pow] at hx)
  have hF' : F ∈ homogeneousSubmodule σ R 1 ^ ν := by
    rw [homogeneousSubmodule_one_pow]
    exact hF
  clear hF
  induction hF' using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx' hy' hx hy =>
    rw [map_add, hx (hmem x i hx'), hy (hmem y i hy'), ← map_add]
    congr 1
    exact Subtype.ext (by simp)
  | mem_mul m hm i x hx' hx =>
    rw [map_mul, aeval_mk_of_mem_homogeneousSubmodule_one ha hm (hmem m 1 (by rwa [pow_one])),
      hx (hmem x i hx'), mk_mul_mk, mk_congr (Nat.add_comm 1 i)]
    congr 1
    exact Subtype.ext (by simp)

/-- The polynomial presentation preserves each homogeneous component over `R ⧸ I`. -/
theorem mvPolynomialHom_homogeneousComponent (ha : ∀ i, a i ∈ I)
    (ν : ℕ) (P : MvPolynomial σ (R ⧸ I)) :
    mvPolynomialHom I ha (homogeneousComponent ν P) =
      DirectSum.of I.GradedPiece ν (mvPolynomialHom I ha P ν) := by
  obtain ⟨F, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective P
  rw [← map_homogeneousComponent,
    mvPolynomialHom_map_of_isHomogeneous ha (homogeneousComponent_isHomogeneous _ _), mk_apply]
  conv_rhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum, DirectSum.sum_apply]
  congr 1
  rw [Finset.sum_eq_single ν]
  · rw [mvPolynomialHom_map_of_isHomogeneous ha (homogeneousComponent_isHomogeneous _ _),
      mk_apply, DirectSum.of_eq_same]
  · intro μ _ hμ
    rw [mvPolynomialHom_map_of_isHomogeneous ha (homogeneousComponent_isHomogeneous _ _),
      mk_apply, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hμ)]
  · intro hν
    rw [homogeneousComponent_eq_zero ν F (by simp only [Finset.mem_range] at hν; omega)]
    simp

/-- A homogeneous polynomial maps into the summand of the same degree. -/
theorem mvPolynomialHom_of_isHomogeneous (ha : ∀ i, a i ∈ I) {ν : ℕ}
    {P : MvPolynomial σ (R ⧸ I)} (hP : P.IsHomogeneous ν) :
    mvPolynomialHom I ha P = DirectSum.of I.GradedPiece ν (mvPolynomialHom I ha P ν) := by
  simpa [homogeneousComponent_eq_self hP] using mvPolynomialHom_homogeneousComponent ha ν P

/-- The polynomial presentation commutes with the map induced by a ring homomorphism. -/
theorem map_mvPolynomialHom {S : Type*} [CommRing S] {J : Ideal S} (f : R →+* S)
    (h : I ≤ J.comap f) (ha : ∀ i, a i ∈ I) (P : MvPolynomial σ (R ⧸ I)) :
    map f h (mvPolynomialHom I ha P) =
      mvPolynomialHom J (a := f ∘ a) (fun i ↦ Ideal.mem_comap.mp (h (ha i)))
        (P.map (Ideal.quotientMap J f h)) := by
  suffices (map f h).comp (mvPolynomialHom I ha).toRingHom =
      (mvPolynomialHom J (a := f ∘ a) (fun i ↦ Ideal.mem_comap.mp (h (ha i)))).toRingHom.comp
        (MvPolynomial.map (Ideal.quotientMap J f h)) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp [mvPolynomialHom_def]
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X,
      mvPolynomialHom_X, map_mk, Function.comp_apply]

/-- If the `aᵢ` generate `I`, then `mvPolynomialHom` is surjective: `gr_I R` is generated by the
degree-one classes of the `aᵢ` over its degree-zero part `R ⧸ I`. -/
theorem mvPolynomialHom_surjective (ha : ∀ i, a i ∈ I) (hI : I ≤ span (Set.range a)) :
    Function.Surjective (mvPolynomialHom I ha) := by
  intro g
  induction g using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of ν q =>
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨F, hF, rfl⟩ :=
      (mem_span_pow_iff_exists_isHomogeneous a y).mp (pow_right_mono hI ν hy)
    exact ⟨F.map (Ideal.Quotient.mk I),
      (mvPolynomialHom_map_of_isHomogeneous ha hF).trans (mk_apply ν _)⟩
  | add g g' hg hg' =>
    obtain ⟨F, rfl⟩ := hg
    obtain ⟨F', rfl⟩ := hg'
    exact ⟨F + F', map_add _ _ _⟩

end AssociatedGraded

end Ideal
