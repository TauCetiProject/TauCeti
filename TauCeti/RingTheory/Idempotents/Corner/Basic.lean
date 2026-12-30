/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Group.Idempotent
import TauCeti.Algebra.Algebra.NonUnitalHom
import TauCeti.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.RingTheory.Idempotents.Quotient.Kernel

/-!
# Corners cut out by two idempotents

Let `A` be a possibly nonassociative nonunital semiring with a `k`-module structure over a semiring
`k` whose scalar multiplication commutes with multiplication on either side. This file defines the
corner `eAf` as the range of Mathlib's `LinearMap.mulLeftRight k (e, f)`, the linear map
`x ↦ (e * x) * f`. When multiplication is associative and `e` and `f` are idempotent, membership
is equivalent to the fixed-point equation `e * x * f = x`.

The second part concerns Mathlib's corner ring `IsIdempotentElem.Corner` of an idempotent `e`, the
ring `eAe` with unit `e`. Mathlib gives it a semiring structure even when `A` has no unit, and a
ring structure when `A` is a nonunital ring. The corner inherits the compatible scalar action
and module structure of `A`. Over a commutative semiring `R`, this makes it an `R`-algebra,
with `algebraMap R eAe r = r • e`. When `A` is unital, this is the structure under which `eAe`
can be compared with `A` as `R`-algebras, for instance through Mathlib's `MoritaEquivalence`.
When `A` is an `R`-algebra and `e` is a central idempotent, compression `x ↦ e * x * e` is a
surjective `R`-algebra homomorphism `IsIdempotentElem.compressAlgHom`, whose kernel over a ring
is `(1 - e)`.

## Main definitions

* `TauCeti.cornerSubmodule`: the corner `eAf`, as a `k`-submodule of `A`.
* `IsIdempotentElem.compress`: the compression `x ↦ e * x * e` of `A` onto the corner ring `eAe`.
* `IsIdempotentElem.Corner.instAlgebra`: the corner `eAe` of an idempotent of a nonunital
  `R`-algebra is a unital `R`-algebra.
* `IsIdempotentElem.compressAlgHom`: for a central idempotent `e` of an `R`-algebra `A`, the
  compression `x ↦ e * x` is a surjective `R`-algebra map `A →ₐ[R] eAe`.
* `IsIdempotentElem.restrictCorner`: an `R`-algebra map `φ : A →ₐ[R] B` with `φ e = 1`
  restricts to an `R`-algebra map `eAe →ₐ[R] B`.
* `IsIdempotentElem.cornerFunctional`: the compression `x ↦ φ x / φ e` of a linear functional `φ`
  to the corner `eAe`, normalised at its unit `e`.
* `IsIdempotentElem.cornerLinearEquivCornerSubmodule`: the corner ring `eAe`, as an `R`-module,
  agrees with the corner submodule `TauCeti.cornerSubmodule R e e`.
* `IsIdempotentElem.cornerMap`: a homomorphism of nonunital semirings sending `e` to `e'`
  restricts to a unital homomorphism of corners `eAe → e'Be'`; a surjective homomorphism remains
  surjective on corners.
* `IsIdempotentElem.cornerEquiv`: a ring equivalence sending `e` to `e'` restricts to an
  equivalence of corners.
* `IsIdempotentElem.cornerAlgHom`: an algebra homomorphism sending `e` to `e'` restricts to the
  corner algebras `eAe → e'Be'`.
* `IsIdempotentElem.cornerAlgEquiv`: a scalar-equivariant equivalence of nonunital semirings
  sending `e` to `e'` restricts to a scalar-equivariant semiring equivalence of corners
  `eAe ≃ₐ[R] e'Be'`.
* `IsIdempotentElem.cornerRingEquivOfMulEq`: elements with `a b = e` and `b a = f` give the
  isomorphism of corner rings `eAe ≃+* fAf`, `c ↦ b c a`, of two idempotents of one nonunital
  semiring.
* `IsIdempotentElem.cornerPiEquiv`: the corner of an idempotent in a product of rings is the
  product of the corners of its components.
* `IsIdempotentElem.isNoetherian_corner`: the corner of a Noetherian algebra is Noetherian, so the
  corner of a finite-dimensional algebra is finite-dimensional.
* `CompleteOrthogonalIdempotents.algEquivOfIsMulCentral`: a complete family of orthogonal central
  idempotents `eᵢ` of a semiring `A` with a compatible scalar action of `R` splits it as a
  scalar-equivariant semiring equivalence `A ≃ₐ[R] ∏ᵢ eᵢ A eᵢ`, by `x ↦ (eᵢ x eᵢ)ᵢ`, whose
  underlying semiring equivalence is Mathlib's
  `CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`.

## Main results

* `TauCeti.mem_cornerSubmodule_iff_exists` and `TauCeti.mem_cornerSubmodule_iff`: membership in
  the corner `eAf` as `∃ y, e * y * f = x`, and its fixed-point characterization for idempotents.
* `TauCeti.isProj_mulLeftRight_cornerSubmodule`: for idempotents `e` and `f`, the map
  `x ↦ e * x * f` is a projection onto `eAf`.
* `NonUnitalAlgHom.cornerSubmoduleMap`: a nonunital algebra homomorphism restricts to a linear map
  between the corresponding corner submodules, and the restriction is surjective when the map is.
* `NonUnitalAlgHom.map_cornerSubmodule` and `AlgEquiv.map_cornerSubmodule`: a surjective
  homomorphism of nonunital algebras (in particular an algebra equivalence) maps `eAf` onto the
  corner between the images of `e` and `f`.
* `TauCeti.mul_mem_cornerSubmodule`: the Peirce multiplication rule `(eAf)(fAg) ⊆ eAg`.
* `TauCeti.mem_span_singleton_of_mem_cornerSubmodule`: the corner `eAf` lies in the left ideal
  `Af` without idempotency assumptions.
* `IsIdempotentElem.mul_corner_val` and `IsIdempotentElem.corner_val_mul`: an element of the
  corner ring `eAe` is fixed by `e` on both sides.
* `IsIdempotentElem.compressAlgHom_surjective` and `IsIdempotentElem.ker_compressAlgHom`:
  compression `A →ₐ[R] eAe` onto a central idempotent corner is surjective, and over a ring its
  kernel is `(1 - e)`.
* `IsIdempotentElem.ker_eq_span_one_sub_of_injective_restrictCorner`: an algebra map sending a
  central idempotent `e` to `1` and injective on `eAe` has kernel `(1 - e)`.
* `IsIdempotentElem.surjective_of_surjective_restrictCorner`: an algebra map sending `e` to `1`
  and surjective on `eAe` is surjective.
* `IsIdempotentElem.val_list_prod_map_compress`: a product of compressions in `eAe` is
  `e (x₁ e) ⋯ (xₙ e)` in `A`.
* `IsIdempotentElem.Corner.nontrivial`: the corner of a nonzero idempotent is nontrivial.
* `CompleteOrthogonalIdempotents.val_algEquivOfIsMulCentral_apply`: the component of `x` in the
  corner `eᵢ A eᵢ` is `eᵢ x`.
* `IsIdempotentElem.isNoetherianRing_corner`: the corner of a left Noetherian semiring at any
  idempotent is left Noetherian. The right Noetherian version
  `IsIdempotentElem.isNoetherianRing_corner_mulOpposite` is in
  `TauCeti.RingTheory.Idempotents.Corner.Opposite`.

## References

See I. Assem, D. Simson, A. Skowroński,
*Elements of the Representation Theory of Associative Algebras, Vol. 1*, Section I.4. For
idempotents `e = a b` and `f = b a`, see T. Y. Lam, *A First Course in Noncommutative Rings*,
2nd ed., GTM 131, Springer (2001), §21.
-/

public section

namespace TauCeti

universe u v

section NonUnitalNonAssocSemiring

variable (k : Type v) [Semiring k] {A : Type u} [NonUnitalNonAssocSemiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A]

/-- **The corner `eAf`**, as a `k`-submodule of `A`: the range of the map `x ↦ e * x * f`. -/
def cornerSubmodule (e f : A) : Submodule k A :=
  LinearMap.range (LinearMap.mulLeftRight k (e, f))

/-- The corner submodule is the range of the corner map. -/
theorem cornerSubmodule_def (e f : A) :
    cornerSubmodule k e f = LinearMap.range (LinearMap.mulLeftRight k (e, f)) := (rfl)

/-- An element belongs to the corner `eAf` if and only if it has the form `e * y * f`. -/
theorem mem_cornerSubmodule_iff_exists {e f x : A} :
    x ∈ cornerSubmodule k e f ↔ ∃ y, e * y * f = x := by
  simp only [cornerSubmodule_def, LinearMap.mem_range, LinearMap.mulLeftRight_apply]

/-- Cutting an element down by `e` on the left and `f` on the right lands in the corner `eAf`. -/
theorem mul_mul_mem_cornerSubmodule (e f x : A) : e * x * f ∈ cornerSubmodule k e f :=
  (mem_cornerSubmodule_iff_exists k).2 ⟨x, rfl⟩

end NonUnitalNonAssocSemiring

section NonUnitalSemiring

variable (k : Type v) [Semiring k] {A : Type u} [NonUnitalSemiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A]

variable {k} in
/-- **The Peirce multiplication rule** `(eAf)(fAg) ⊆ eAg`. No idempotency is needed. -/
theorem mul_mem_cornerSubmodule {e f g x y : A} (hx : x ∈ cornerSubmodule k e f)
    (hy : y ∈ cornerSubmodule k f g) : x * y ∈ cornerSubmodule k e g := by
  obtain ⟨a, rfl⟩ := (mem_cornerSubmodule_iff_exists k).1 hx
  obtain ⟨b, rfl⟩ := (mem_cornerSubmodule_iff_exists k).1 hy
  have h : e * a * f * (f * b * g) = e * (a * f * (f * b)) * g := by simp only [mul_assoc]
  rw [h]
  exact mul_mul_mem_cornerSubmodule k e g _

/-- For idempotents `e` and `f`, an element belongs to the corner `eAf` exactly when multiplying it
by `e` on the left and by `f` on the right fixes it. -/
@[simp]
theorem mem_cornerSubmodule_iff {e f x : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : x ∈ cornerSubmodule k e f ↔ e * x * f = x := by
  rw [mem_cornerSubmodule_iff_exists]
  constructor
  · rintro ⟨y, rfl⟩
    calc
      e * (e * y * f) * f = (e * e) * y * (f * f) := by simp only [mul_assoc]
      _ = e * y * f := by rw [he.eq, hf.eq]
  · exact fun h ↦ ⟨x, h⟩

/-- For idempotents `e` and `f`, the map `x ↦ e * x * f` is a projection onto the corner `eAf`. -/
theorem isProj_mulLeftRight_cornerSubmodule {e f : A} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    LinearMap.IsProj (cornerSubmodule k e f) (LinearMap.mulLeftRight k (e, f)) := by
  constructor
  · intro x
    rw [LinearMap.mulLeftRight_apply]
    exact mul_mul_mem_cornerSubmodule k e f x
  · intro x hx
    rw [LinearMap.mulLeftRight_apply]
    exact (mem_cornerSubmodule_iff k he hf).mp hx

variable {k}

/-- An element of the corner `eAf` is fixed by `e` on the left. -/
theorem mul_eq_self_of_mem_cornerSubmodule {e f x : A} (he : IsIdempotentElem e)
    (hx : x ∈ cornerSubmodule k e f) : e * x = x := by
  obtain ⟨y, rfl⟩ := (mem_cornerSubmodule_iff_exists k).1 hx
  simp only [← mul_assoc, he.eq]

/-- An element of the corner `eAf` is fixed by `f` on the right. -/
theorem mul_eq_self_of_mem_cornerSubmodule_right {e f x : A} (hf : IsIdempotentElem f)
    (hx : x ∈ cornerSubmodule k e f) : x * f = x := by
  obtain ⟨y, rfl⟩ := (mem_cornerSubmodule_iff_exists k).1 hx
  rw [mul_assoc, hf.eq]

end NonUnitalSemiring

section Semiring

variable {k : Type v} [Semiring k] {A : Type u} [Semiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A]

/-- An element of the corner `eAf` lies in the left ideal `Af`, without any idempotency
assumption. -/
theorem mem_span_singleton_of_mem_cornerSubmodule {e f x : A}
    (hx : x ∈ cornerSubmodule k e f) : x ∈ (Ideal.span {f} : Ideal A) := by
  obtain ⟨y, hy⟩ := (mem_cornerSubmodule_iff_exists k).1 hx
  exact Ideal.mem_span_singleton'.2 ⟨e * y, hy⟩

end Semiring

end TauCeti

namespace NonUnitalAlgHom

open TauCeti

variable {k A B : Type*} [Semiring k]
  [NonUnitalNonAssocSemiring A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
  [NonUnitalNonAssocSemiring B] [Module k B] [SMulCommClass k B B] [IsScalarTower k B B]
  (φ : A →ₙₐ[k] B) (e f : A)

/-- A nonunital algebra homomorphism restricts to a linear map between corresponding corners. -/
def cornerSubmoduleMap :
    cornerSubmodule k e f →ₗ[k] cornerSubmodule k (φ e) (φ f) :=
  φ.toLinearMap.restrict fun _ hx ↦ by
    rw [cornerSubmodule_def] at hx ⊢
    exact LinearMap.range_le_comap_range_of_comp_eq (φ.mulLeftRight_comp_toLinearMap e f).symm hx

/-- On ambient elements the restricted corner map is the original algebra homomorphism. -/
@[simp]
theorem coe_cornerSubmoduleMap_apply (x : cornerSubmodule k e f) :
    (φ.cornerSubmoduleMap e f x : B) = φ x := by
  rw [cornerSubmoduleMap, LinearMap.coe_restrict_apply, coe_toLinearMap]

/-- The kernel of the corner map is the ambient kernel restricted to the source corner. -/
theorem ker_cornerSubmoduleMap :
    LinearMap.ker (φ.cornerSubmoduleMap e f) =
      (LinearMap.ker φ.toLinearMap).comap (cornerSubmodule k e f).subtype := by
  rw [cornerSubmoduleMap, LinearMap.ker_restrict]

variable {φ} in
/-- A surjective homomorphism of nonunital algebras `φ` maps the corner `eAf` onto the corner
between `φ e` and `φ f`. No idempotency is needed. -/
theorem map_cornerSubmodule (hφ : Function.Surjective φ) :
    (cornerSubmodule k e f).map φ.toLinearMap = cornerSubmodule k (φ e) (φ f) := by
  have hφ' : Function.Surjective φ.toLinearMap := by rwa [coe_toLinearMap]
  rw [cornerSubmodule_def, cornerSubmodule_def]
  exact LinearMap.map_range_eq_range_of_comp_eq _ hφ' (φ.mulLeftRight_comp_toLinearMap e f)

/-- A surjective nonunital algebra homomorphism is surjective on the corresponding corners. -/
theorem cornerSubmoduleMap_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (φ.cornerSubmoduleMap e f) := by
  rw [cornerSubmoduleMap, LinearMap.surjective_restrict_iff, map_cornerSubmodule e f hφ]

end NonUnitalAlgHom

/-- An algebra equivalence `E` maps the corner `eAf` onto the corner between `E e` and `E f`. No
idempotency is needed. -/
theorem AlgEquiv.map_cornerSubmodule {k : Type*} [Semiring k] {A B : Type*}
    [NonUnitalNonAssocSemiring A] [Module k A] [SMulCommClass k A A] [IsScalarTower k A A]
    [NonUnitalNonAssocSemiring B] [Module k B] [SMulCommClass k B B] [IsScalarTower k B B]
    (E : A ≃ₐ[k] B) (e f : A) :
    (TauCeti.cornerSubmodule k e f).map E.toLinearEquiv.toLinearMap =
      TauCeti.cornerSubmodule k (E e) (E f) := by
  have hE : E.toLinearEquiv.toLinearMap =
      (NonUnitalAlgHomClass.toNonUnitalAlgSemiHom E : A →ₙₐ[k] B).toLinearMap := by
    ext x
    simp only [LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply,
      NonUnitalAlgHom.coe_toLinearMap, NonUnitalAlgHom.coe_coe]
  have hs : Function.Surjective (NonUnitalAlgHomClass.toNonUnitalAlgSemiHom E : A →ₙₐ[k] B) := by
    rw [NonUnitalAlgHom.coe_coe]
    exact E.surjective
  rw [hE, NonUnitalAlgHom.map_cornerSubmodule e f hs, NonUnitalAlgHom.coe_coe]

/-! ### The corner ring as an algebra -/

namespace IsIdempotentElem

section Semigroup

variable {A : Type u} [Semigroup A] {e : A} (he : IsIdempotentElem e)

/-- An element of the corner `eAe` is fixed by `e` on the left. -/
@[simp]
theorem mul_corner_val (b : he.Corner) : e * b.val = b.val :=
  ((Subsemigroup.mem_corner_iff he).1 b.property).1

/-- An element of the corner `eAe` is fixed by `e` on the right. -/
@[simp]
theorem corner_val_mul (b : he.Corner) : b.val * e = b.val :=
  ((Subsemigroup.mem_corner_iff he).1 b.property).2

/-- The *compression* `x ↦ e * x * e` of `A` onto the corner `eAe`. -/
def compress (x : A) : he.Corner :=
  ⟨e * x * e, (Subsemigroup.mem_corner_iff he).2
    ⟨by rw [← mul_assoc, ← mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩⟩

@[simp]
theorem val_compress (x : A) : (he.compress x).val = e * x * e := (rfl)

/-- The compression fixes the elements of the corner. -/
@[simp]
theorem compress_val (b : he.Corner) : he.compress b.val = b :=
  Subtype.ext <| by rw [val_compress, he.mul_corner_val, he.corner_val_mul]

/-- The compression of an element commuting with `e` is `e * x`. -/
theorem val_compress_of_commute {x : A} (hx : Commute e x) : (he.compress x).val = e * x := by
  rw [val_compress, mul_assoc, ← hx.eq, ← mul_assoc, he.eq]

include he in
/-- A multiplicative map injective on `EAE` is injective on the corner `eAe` of any idempotent `e`
with `E * e = e`. The element `E` need not itself be idempotent, and `e * E = e` is not needed. -/
theorem injOn_corner_of_injOn_corner {B F : Type*} [Mul B] [FunLike F A B] [MulHomClass F A B]
    {E : A} (hEe : E * e = e) {f : F} (hf : Set.InjOn f (Subsemigroup.corner E)) :
    Set.InjOn f (Subsemigroup.corner e) := by
  intro x hx y hy hxy
  have hxe : x * e = x := ((Subsemigroup.mem_corner_iff he).1 hx).2
  have hye : y * e = y := ((Subsemigroup.mem_corner_iff he).1 hy).2
  have hmem {z : A} (hz : z ∈ Subsemigroup.corner e) : z * E ∈ Subsemigroup.corner E := by
    have hEz : E * z = z := by
      rw [← ((Subsemigroup.mem_corner_iff he).1 hz).1, ← mul_assoc, hEe]
    simp only [Subsemigroup.corner, Subsemigroup.mem_mk, Set.mem_range]
    exact ⟨z, by rw [hEz]⟩
  have hmul : x * E = y * E := hf (hmem hx) (hmem hy) (by rw [map_mul, map_mul, hxy])
  calc x = x * e := hxe.symm
    _ = x * (E * e) := by rw [hEe]
    _ = x * E * e := (mul_assoc _ _ _).symm
    _ = y * E * e := by rw [hmul]
    _ = y := by rw [mul_assoc, hEe, hye]

namespace Corner

variable {he} {R : Type v} [SMul R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- A scalar action compatible with multiplication restricts to the corner. -/
instance instSMul : SMul R he.Corner where
  smul r b := ⟨r • b.val, (Subsemigroup.mem_corner_iff he).2
    ⟨by rw [mul_smul_comm, he.mul_corner_val], by rw [smul_mul_assoc, he.corner_val_mul]⟩⟩

@[simp]
theorem val_smul (r : R) (b : he.Corner) : (r • b).val = r • b.val := (rfl)

/-- A tower of scalar actions on the ambient algebra restricts to an idempotent corner. -/
instance instIsScalarTowerScalars {S : Type*} [SMul S R] [SMul S A]
    [SMulCommClass S A A] [IsScalarTower S A A] [IsScalarTower S R A] :
    IsScalarTower S R he.Corner :=
  ⟨fun a b x => Subtype.ext (smul_assoc a b x.val)⟩

end Corner

@[simp]
theorem compress_smul {R : Type v} [SMul R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (r : R) (x : A) : he.compress (r • x) = r • he.compress x :=
  Subtype.ext <| by simp [mul_smul_comm, smul_mul_assoc]

end Semigroup

namespace Corner

section NonUnitalSemiring

variable {A : Type u} [NonUnitalSemiring A] {e : A} {he : IsIdempotentElem e}

/-- The unit of the corner ring `eAe` is `e`. -/
@[simp]
theorem val_one : (1 : he.Corner).val = e := (rfl)

@[simp]
theorem val_mul (b c : he.Corner) : (b * c).val = b.val * c.val := (rfl)

@[simp]
theorem val_zero : (0 : he.Corner).val = 0 := (rfl)

@[simp]
theorem val_add (b c : he.Corner) : (b + c).val = b.val + c.val := (rfl)

/-- The underlying element of a finite sum in the corner is the sum of the underlying elements. -/
@[simp]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → he.Corner) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (⟨⟨Subtype.val, val_zero⟩, val_add⟩ : he.Corner →+ A) f s

/-- An idempotent of the corner `eAe`, read in `A`, is an idempotent of `A`. -/
theorem isIdempotentElem_val {b : he.Corner} (hb : IsIdempotentElem b) :
    IsIdempotentElem b.val := by
  rw [IsIdempotentElem, ← val_mul, hb.eq]

/-- The corner `eAe` of a nonzero idempotent `e` is nontrivial, since its unit `e` is nonzero. -/
theorem nontrivial (he : IsIdempotentElem e) (hne : e ≠ 0) : Nontrivial he.Corner :=
  ⟨1, 0, fun h ↦ hne <| by simpa only [val_one, val_zero] using congrArg Subtype.val h⟩

/-- Scalars commute with multiplication in the corner, as in the ambient algebra. Stated directly
so that corners of corners are again algebras. -/
instance instSMulCommClass {R : Type v} [SMul R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    SMulCommClass R he.Corner he.Corner :=
  ⟨fun r b c ↦ Subtype.ext (mul_smul_comm r b.val c.val).symm⟩

/-- Scalars associate with multiplication in the corner, as in the ambient algebra. Stated
directly so that corners of corners are again algebras. -/
instance instIsScalarTower {R : Type v} [SMul R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    IsScalarTower R he.Corner he.Corner :=
  ⟨fun r b c ↦ Subtype.ext (smul_mul_assoc r b.val c.val)⟩

variable {R : Type v} [Semiring R] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The corner inherits the module structure of the ambient nonunital algebra. -/
instance instModule : Module R he.Corner :=
  Function.Injective.module R ⟨⟨fun b : he.Corner ↦ b.val, rfl⟩, fun _ _ ↦ rfl⟩
    Subtype.val_injective fun _ _ ↦ rfl

end NonUnitalSemiring

section NonUnitalRing

variable {A : Type u} [NonUnitalRing A] {e : A} {he : IsIdempotentElem e}

@[simp]
theorem val_neg (b : he.Corner) : (-b).val = -b.val := (rfl)

@[simp]
theorem val_sub (b c : he.Corner) : (b - c).val = b.val - c.val := (rfl)

end NonUnitalRing

section Algebra

variable {A : Type u} [NonUnitalSemiring A] {e : A} {he : IsIdempotentElem e}
  {R : Type v} [CommSemiring R] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- **The corner `eAe` of an idempotent of a nonunital `R`-algebra is an `R`-algebra**, with
`algebraMap R eAe r = r • e`. -/
instance instAlgebra : Algebra R he.Corner :=
  Algebra.ofModule'
    (fun r b ↦ Subtype.ext <|
      (smul_mul_assoc r e b.val).trans (congrArg (r • ·) (he.mul_corner_val b)))
    (fun r b ↦ Subtype.ext <|
      (mul_smul_comm r b.val e).trans (congrArg (r • ·) (he.corner_val_mul b)))

@[simp]
theorem val_algebraMap (r : R) : (algebraMap R he.Corner r).val = r • e := (rfl)

end Algebra

end Corner

section NonUnitalSemiring

variable {A : Type u} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)

@[simp]
theorem compress_zero : he.compress 0 = 0 :=
  Subtype.ext <| by simp

@[simp]
theorem compress_add (x y : A) : he.compress (x + y) = he.compress x + he.compress y :=
  Subtype.ext <| by simp [mul_add, add_mul]

/-- For `x` commuting with `e`, the compression `e x e` commutes with an element `z` of the corner
`eAe` exactly when `x` commutes with `z` in `A`. -/
theorem commute_compress_iff {x : A} (hx : Commute e x) {z : he.Corner} :
    Commute (he.compress x) z ↔ Commute x z.val := by
  have h₁ : e * x * z.val = x * z.val := by rw [hx.eq, mul_assoc, he.mul_corner_val]
  have h₂ : z.val * (e * x) = z.val * x := by rw [← mul_assoc, he.corner_val_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · have h' := congrArg Subtype.val h.eq
    rwa [Corner.val_mul, Corner.val_mul, he.val_compress_of_commute hx, h₁, h₂] at h'
  · rw [Corner.val_mul, Corner.val_mul, he.val_compress_of_commute hx, h₁, h₂]
    exact h.eq

end NonUnitalSemiring

@[simp]
theorem compress_sub {A : Type u} [NonUnitalRing A] {e : A} (he : IsIdempotentElem e) (x y : A) :
    he.compress (x - y) = he.compress x - he.compress y :=
  Subtype.ext <| by simp [mul_sub, sub_mul]

section Semiring

variable {A : Type u} [Semiring A] {e : A} (he : IsIdempotentElem e)

/-- The compression of `1` is the unit `e` of the corner `eAe`. -/
@[simp]
theorem compress_one : he.compress 1 = 1 :=
  Subtype.ext <| by simp [he.eq]

/-- The compression of a scalar `r` is the scalar `r` of the corner `eAe`. -/
@[simp]
theorem compress_algebraMap {R : Type v} [CommSemiring R] [Algebra R A] (r : R) :
    he.compress (algebraMap R A r) = algebraMap R he.Corner r :=
  Subtype.ext <| by simp [Algebra.algebraMap_eq_smul_one]

/-- The product in the corner `eAe` of the compressions `e xᵢ e` of a list `x₁, …, xₙ` is
`e (x₁ e) ⋯ (xₙ e)`. -/
theorem val_list_prod_map_compress (l : List A) :
    (l.map he.compress).prod.val = e * (l.map (· * e)).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, mul_assoc, he.mul_self_mul]

section AlgHom

variable (R : Type v) [CommSemiring R] [Algebra R A] (hc : IsMulCentral e)

/-- The compression `x ↦ e * x` of `A` onto the corner `eAe` of a central idempotent `e`, as a
homomorphism of `R`-algebras. -/
def compressAlgHom : A →ₐ[R] he.Corner where
  toFun := he.compress
  map_one' := he.compress_one
  map_mul' x y := Subtype.ext <| by
    rw [Corner.val_mul, he.val_compress_of_commute (hc.comm _),
      he.val_compress_of_commute (hc.comm x), he.val_compress_of_commute (hc.comm y),
      ← (hc.comm x).mul_mul_mul_comm, he.eq]
  map_zero' := he.compress_zero
  map_add' := he.compress_add
  commutes' := he.compress_algebraMap

/-- The compression algebra map is the compression `x ↦ e * x * e`. -/
theorem compressAlgHom_apply (x : A) : he.compressAlgHom R hc x = he.compress x := (rfl)

/-- The compression of `x` to the corner of a central idempotent `e` is `e * x`. -/
@[simp]
theorem val_compressAlgHom (x : A) : (he.compressAlgHom R hc x).val = e * x :=
  he.val_compress_of_commute (hc.comm x)

/-- The compression algebra map fixes the elements of the corner. -/
@[simp]
theorem compressAlgHom_val (y : he.Corner) : he.compressAlgHom R hc y.val = y :=
  he.compress_val y

/-- The compression algebra map sends `e` to the unit of the corner. -/
@[simp]
theorem compressAlgHom_self : he.compressAlgHom R hc e = 1 :=
  Subtype.ext <| by rw [val_compressAlgHom, he.eq, Corner.val_one]

/-- The compression onto the corner of a central idempotent is surjective. -/
theorem compressAlgHom_surjective : Function.Surjective (he.compressAlgHom R hc) :=
  fun y ↦ ⟨y.val, he.compressAlgHom_val R hc y⟩

end AlgHom

section CompressionModule

variable (hc : IsMulCentral e)

/-- The ambient action on the corner obtained by restriction along compression. -/
abbrev cornerCompHomModule : Module A he.Corner :=
  Module.compHom he.Corner (he.compressAlgHom ℕ hc).toRingHom

/-- Compression scalars act on underlying corner elements by ambient multiplication. -/
@[simp]
theorem cornerCompHomModule_val_smul (r : A) (x : he.Corner) :
    letI := he.cornerCompHomModule hc
    (r • x).val = r * x.val := by
  let _ := he.cornerCompHomModule hc
  let f := (he.compressAlgHom ℕ hc).toRingHom
  have hfr : (f r).val = e * r := he.val_compressAlgHom ℕ hc r
  rw [RingHom.toModule_smul f, Corner.val_mul, hfr,
    (hc.comm r).eq, mul_assoc, he.mul_corner_val]

/-- Over a commutative semiring, the compression action equals the inherited corner action. -/
theorem cornerCompHomModule_eq {S : Type*} [CommSemiring S] {a : S}
    (ha : IsIdempotentElem a) (hac : IsMulCentral a) :
    ha.cornerCompHomModule hac = Corner.instModule := by
  apply Module.ext'
  intro r x
  exact Subtype.ext (ha.cornerCompHomModule_val_smul hac r x)

end CompressionModule

/-- The corner of a left Noetherian semiring at any idempotent is left Noetherian. -/
theorem isNoetherianRing_corner [IsNoetherianRing A] : IsNoetherianRing he.Corner := by
  -- Extending left ideals to A reflects inclusion: compression recovers the original ideal.
  let extend (L : Ideal he.Corner) : Ideal A :=
    Ideal.span ((fun y : he.Corner ↦ y.val) '' (L : Set he.Corner))
  have recover (L : Ideal he.Corner) (x : A) (hx : x ∈ extend L) :
      ∀ a : A, he.compress (a * x) ∈ L := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      intro a
      have h : he.compress (a * y.val) = he.compress a * y := by
        apply Subtype.ext
        simp only [val_compress, Corner.val_mul, mul_assoc, he.corner_val_mul, he.mul_corner_val]
      rw [h]
      exact L.mul_mem_left _ hy
    | zero => intro a; simp
    | add x y _ _ hx hy =>
      intro a
      simpa only [mul_add, compress_add] using L.add_mem (hx a) (hy a)
    | smul r x _ hx =>
      intro a
      simpa only [smul_eq_mul, ← mul_assoc] using hx (a * r)
  let f : Ideal he.Corner ↪o Ideal A := OrderEmbedding.ofMapLEIff extend (by
    intro L M
    constructor
    · intro h y hy
      have hmem : y.val ∈ extend M := h (Ideal.subset_span ⟨y, hy, rfl⟩)
      simpa using recover M y.val hmem 1
    · intro h
      exact Ideal.span_mono (Set.image_mono h))
  exact isNoetherian_iff.mpr f.dual.wellFoundedLT

section RestrictCorner

variable {R : Type v} [CommSemiring R] [Algebra R A] {B : Type*} [Semiring B] [Algebra R B]

/-- An algebra map `φ : A →ₐ[R] B` with `φ e = 1` restricts to a unital algebra map on the corner
`eAe`, whose unit is `e`. -/
def restrictCorner (φ : A →ₐ[R] B) (hφ : φ e = 1) : he.Corner →ₐ[R] B where
  toFun x := φ x.val
  map_one' := by rw [Corner.val_one, hφ]
  map_mul' x y := by rw [Corner.val_mul, map_mul]
  map_zero' := by rw [Corner.val_zero, map_zero]
  map_add' x y := by rw [Corner.val_add, map_add]
  commutes' r := by rw [Corner.val_algebraMap, map_smul, hφ, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem restrictCorner_apply (φ : A →ₐ[R] B) (hφ : φ e = 1) (x : he.Corner) :
    he.restrictCorner φ hφ x = φ x.val := (rfl)

/-- Compressing to the corner and then applying the restriction of an algebra map `φ` with
`φ e = 1` recovers `φ`, without centrality of `e`. -/
@[simp high]
theorem restrictCorner_compress (φ : A →ₐ[R] B) (hφ : φ e = 1) (x : A) :
    he.restrictCorner φ hφ (he.compress x) = φ x := by
  rw [restrictCorner_apply, val_compress, map_mul, map_mul, hφ, one_mul, mul_one]

/-- If the restriction of `φ` to the corner `eAe` is surjective, then so is `φ`. -/
theorem surjective_of_surjective_restrictCorner (φ : A →ₐ[R] B) (hφ : φ e = 1)
    (hsurj : Function.Surjective (he.restrictCorner φ hφ)) : Function.Surjective φ :=
  Function.Surjective.of_comp (g := Subtype.val) hsurj

end RestrictCorner

end Semiring

section CentralRing

variable (R : Type v) [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {e : A} (he : IsIdempotentElem e) (hc : IsMulCentral e)

/-- The kernel of compression `A →ₐ[R] eAe` onto a central idempotent corner is the principal
ideal `(1 - e)`. -/
theorem ker_compressAlgHom :
    RingHom.ker (he.compressAlgHom R hc : A →+* he.Corner) = Ideal.span {1 - e} :=
  he.ker_eq_span_one_sub_of_iff_mul_eq_zero (he.compressAlgHom R hc : A →+* he.Corner)
    fun x ↦ by
      rw [AlgHom.coe_toRingHom]
      have hval : (he.compressAlgHom R hc x).val = x * e :=
        (he.val_compressAlgHom R hc x).trans (hc.comm x).eq
      exact ⟨fun hx ↦ hval.symm.trans (congrArg Subtype.val hx),
        fun hx ↦ Subtype.ext (hval.trans hx)⟩

include hc in
/-- An algebra map sending a central idempotent `e` to `1` and injective on the corner `eAe` has
kernel the principal ideal `(1 - e)`. -/
theorem ker_eq_span_one_sub_of_injective_restrictCorner {B : Type*} [Semiring B] [Algebra R B]
    (φ : A →ₐ[R] B) (hφ : φ e = 1) (hinj : Function.Injective (he.restrictCorner φ hφ)) :
    RingHom.ker (φ : A →+* B) = Ideal.span {1 - e} := by
  rw [← he.ker_compressAlgHom R hc]
  ext x
  simp only [RingHom.mem_ker, AlgHom.coe_toRingHom]
  rw [← he.restrictCorner_compress φ hφ x, compressAlgHom_apply, map_eq_zero_iff _ hinj]

end CentralRing

section Functional

variable {A : Type u} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)
  {R : Type v} [Semifield R] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The *compression* of a linear functional `φ` to the corner `eAe` of an idempotent `e`,
normalised at the unit `e` of the corner: `x ↦ φ x / φ e`. When `φ e ≠ 0` it takes the value `1`
at the unit (`IsIdempotentElem.cornerFunctional_one`). -/
def cornerFunctional (φ : A →ₗ[R] R) : he.Corner →ₗ[R] R where
  toFun x := (φ e)⁻¹ * φ x.val
  map_add' x y := by rw [Corner.val_add, map_add, mul_add]
  map_smul' c x := by
    rw [Corner.val_smul, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply, mul_left_comm]

@[simp]
theorem cornerFunctional_apply (φ : A →ₗ[R] R) (x : he.Corner) :
    he.cornerFunctional φ x = (φ e)⁻¹ * φ x.val :=
  (rfl)

/-- The compression of `φ` to the corner `eAe` is normalised when `φ e ≠ 0`. -/
theorem cornerFunctional_one {φ : A →ₗ[R] R} (hφe : φ e ≠ 0) :
    he.cornerFunctional φ 1 = 1 := by
  rw [cornerFunctional_apply, Corner.val_one, inv_mul_cancel₀ hφe]

end Functional

section Map

variable {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
  {e : A} {e' : B} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')

/-- A nonunital homomorphism `f` with `f e = e'` restricts to a unital homomorphism between the
idempotent corners `eAe → e'Be'`. The corner of the image of `e` is the case
`he' := he.map f`, `h := rfl`; a general `e'` lets the target corner be one already named. -/
def cornerMap (f : A →ₙ+* B) (h : f e = e') : he.Corner →+* he'.Corner where
  toFun x := ⟨f x.val, (Subsemigroup.mem_corner_iff he').mpr
    ⟨by rw [← h, ← map_mul, he.mul_corner_val], by rw [← h, ← map_mul, he.corner_val_mul]⟩⟩
  map_one' := Subtype.ext h
  map_mul' x y := Subtype.ext (map_mul f x.val y.val)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.val y.val)

@[simp]
theorem val_cornerMap (f : A →ₙ+* B) (h : f e = e') (x : he.Corner) :
    (he.cornerMap he' f h x).val = f x.val :=
  (rfl)

/-- Restricting a nonunital homomorphism to corners commutes with compression. -/
@[simp]
theorem cornerMap_compress (f : A →ₙ+* B) (h : f e = e') (x : A) :
    he.cornerMap he' f h (he.compress x) = he'.compress (f x) :=
  Subtype.ext <| by rw [val_cornerMap, val_compress, val_compress, map_mul, map_mul, h]

/-- A surjective homomorphism is surjective on every idempotent corner. -/
theorem cornerMap_surjective (f : A →ₙ+* B) (h : f e = e') (hf : Function.Surjective f) :
    Function.Surjective (he.cornerMap he' f h) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.val
  refine ⟨he.compress x, ?_⟩
  rw [cornerMap_compress, hx, he'.compress_val]

/-- Injectivity on the ambient corner is equivalent to injectivity of the corner map. -/
theorem injOn_corner_iff_injective_cornerMap {f : A →ₙ+* B} (h : f e = e') :
    Set.InjOn f (Subsemigroup.corner e) ↔ Function.Injective (he.cornerMap he' f h) := by
  refine ⟨fun hf x y hxy => Subtype.ext (hf x.property y.property ?_),
    fun hf x hx y hy hxy => ?_⟩
  · rw [← val_cornerMap he he' f h, ← val_cornerMap he he' f h, hxy]
  · let x' : he.Corner := ⟨x, hx⟩
    let y' : he.Corner := ⟨y, hy⟩
    refine congrArg Subtype.val (@hf x' y' (Subtype.ext ?_))
    rwa [val_cornerMap, val_cornerMap]

/-- An injective homomorphism is injective on every idempotent corner. -/
theorem cornerMap_injective {f : A →ₙ+* B} (h : f e = e') (hf : Function.Injective f) :
    Function.Injective (he.cornerMap he' f h) :=
  (he.injOn_corner_iff_injective_cornerMap he' h).mp hf.injOn

/-- A nonunital homomorphism injective on `EAE` is injective on the corner of any idempotent
`e` with `E * e = e`. The element `E` need not itself be idempotent, and `e * E = e` is not
needed. -/
theorem cornerMap_injective_of_injOn_corner {E : A} (hEe : E * e = e)
    {f : A →ₙ+* B} (h : f e = e') (hf : Set.InjOn f (Subsemigroup.corner E)) :
    Function.Injective (he.cornerMap he' f h) :=
  (he.injOn_corner_iff_injective_cornerMap he' h).mp
    (he.injOn_corner_of_injOn_corner hEe hf)

/-- A ring equivalence `f` with `f e = e'` restricts to an equivalence between the corners
`eAe ≃+* e'Be'`. -/
def cornerEquiv (f : A ≃+* B) (h : f e = e') : he.Corner ≃+* he'.Corner where
  toFun := he.cornerMap he' f.toNonUnitalRingHom h
  invFun := he'.cornerMap he f.symm.toNonUnitalRingHom (f.symm_apply_eq.mpr h.symm)
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_mul' := map_mul (he.cornerMap he' f.toNonUnitalRingHom h)
  map_add' := map_add (he.cornerMap he' f.toNonUnitalRingHom h)

@[simp]
theorem val_cornerEquiv_apply (f : A ≃+* B) (h : f e = e') (x : he.Corner) :
    (he.cornerEquiv he' f h x).val = f x.val :=
  (rfl)

@[simp]
theorem val_cornerEquiv_symm_apply (f : A ≃+* B) (h : f e = e') (y : he'.Corner) :
    ((he.cornerEquiv he' f h).symm y).val = f.symm y.val :=
  (rfl)

/-- Restricting a ring equivalence to corners commutes with compression. -/
@[simp]
theorem cornerEquiv_compress (f : A ≃+* B) (h : f e = e') (x : A) :
    he.cornerEquiv he' f h (he.compress x) = he'.compress (f x) := by
  have hf : f.toNonUnitalRingHom e = e' := by rw [RingEquiv.coe_toNonUnitalRingHom', h]
  have hx : he.cornerEquiv he' f h (he.compress x) =
      he.cornerMap he' f.toNonUnitalRingHom hf (he.compress x) :=
    Subtype.ext <| by
      rw [val_cornerEquiv_apply, val_cornerMap, RingEquiv.coe_toNonUnitalRingHom']
  rw [hx, cornerMap_compress, RingEquiv.coe_toNonUnitalRingHom']

end Map

section MulEq

variable {A : Type*} [NonUnitalSemiring A] {e f : A}

/-- When `a * b = e` and `b * a = f`, the element `b c a` lies in the corner `fAf` for every `c`
in the corner `eAe`. -/
private theorem mul_val_mul_mem_corner (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {a b : A} (hab : a * b = e) (hba : b * a = f) (c : he.Corner) :
    b * c.val * a ∈ Subsemigroup.corner f := by
  refine (Subsemigroup.mem_corner_iff hf).2 ⟨?_, ?_⟩
  · rw [← hba, mul_assoc b a, ← mul_assoc a, ← mul_assoc a, hab, he.mul_corner_val, ← mul_assoc]
  · rw [← hba, mul_assoc (b * c.val), ← mul_assoc a, hab, ← mul_assoc, mul_assoc b,
      he.corner_val_mul]

/-- When `a * b = e`, conjugating an element `c` of the corner `eAe` by `b` and then by `a`
returns `c`. -/
private theorem mul_mul_val_mul_mul (he : IsIdempotentElem e) {a b : A} (hab : a * b = e)
    (c : he.Corner) : a * (b * c.val * a) * b = c.val := by
  rw [← mul_assoc, ← mul_assoc, hab, mul_assoc, hab, he.mul_corner_val, he.corner_val_mul]

/-- **Isomorphic idempotents have isomorphic corner rings.** When `a * b = e` and `b * a = f` for
idempotents `e` and `f`, the map `c ↦ b c a` is a ring isomorphism of corners `eAe ≃+* fAf`, with
inverse `d ↦ a d b`. -/
def cornerRingEquivOfMulEq (he : IsIdempotentElem e) (hf : IsIdempotentElem f) {a b : A}
    (hab : a * b = e) (hba : b * a = f) : he.Corner ≃+* hf.Corner where
  toFun c := ⟨b * c.val * a, mul_val_mul_mem_corner he hf hab hba c⟩
  invFun d := ⟨a * d.val * b, mul_val_mul_mem_corner hf he hba hab d⟩
  left_inv c := Subtype.ext (mul_mul_val_mul_mul he hab c)
  right_inv d := Subtype.ext (mul_mul_val_mul_mul hf hba d)
  map_mul' c c' := Subtype.ext <| by
    -- The structure field contains raw subtypes, before the corner coercion lemmas apply.
    change b * (c.val * c'.val) * a = b * c.val * a * (b * c'.val * a)
    rw [mul_assoc (b * c.val) a, ← mul_assoc a, ← mul_assoc a, hab, he.mul_corner_val]
    simp only [mul_assoc]
  map_add' c c' := Subtype.ext <| by
    -- The structure field contains raw subtypes, before the corner coercion lemmas apply.
    change b * (c.val + c'.val) * a = b * c.val * a + b * c'.val * a
    rw [mul_add, add_mul]

@[simp]
theorem val_cornerRingEquivOfMulEq_apply (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {a b : A} (hab : a * b = e) (hba : b * a = f) (c : he.Corner) :
    (he.cornerRingEquivOfMulEq hf hab hba c).val = b * c.val * a :=
  (rfl)

/-- The inverse of the isomorphism of corners given by the witnesses `a` and `b` is the
isomorphism given by `b` and `a`. -/
@[simp]
theorem symm_cornerRingEquivOfMulEq (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {a b : A} (hab : a * b = e) (hba : b * a = f) :
    (he.cornerRingEquivOfMulEq hf hab hba).symm = hf.cornerRingEquivOfMulEq he hba hab :=
  (rfl)

end MulEq

section AlgMap

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  {e : A} {e' : B} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')

/-- An algebra homomorphism `f` with `f e = e'` restricts to a homomorphism of corner algebras
`eAe →ₐ[R] e'Be'`: the ring map `IsIdempotentElem.cornerMap` is `R`-linear. -/
def cornerAlgHom (f : A →ₐ[R] B) (h : f e = e') : he.Corner →ₐ[R] he'.Corner where
  __ := he.cornerMap he' (f : A →+* B).toNonUnitalRingHom h
  commutes' r := Subtype.ext <| by
    calc
      _ = f (algebraMap R he.Corner r).val := val_cornerMap he he' _ h _
      _ = _ := by rw [Corner.val_algebraMap, Corner.val_algebraMap, map_smul, h]

@[simp]
theorem val_cornerAlgHom_apply (f : A →ₐ[R] B) (h : f e = e') (x : he.Corner) :
    (he.cornerAlgHom he' f h x).val = f x.val :=
  (rfl)

/-- The nonunital ring homomorphism underlying an algebra homomorphism is the same function. This
unfolds `RingHom.toNonUnitalRingHom`, for which Mathlib has no application lemma. -/
private theorem coe_toNonUnitalRingHom (f : A →ₐ[R] B) :
    ⇑(f : A →+* B).toNonUnitalRingHom = f :=
  rfl

/-- `cornerAlgHom` agrees pointwise with the corner map of the underlying ring homomorphism. -/
private theorem cornerAlgHom_apply_eq_cornerMap (f : A →ₐ[R] B) (h : f e = e') (x : he.Corner) :
    he.cornerAlgHom he' f h x = he.cornerMap he' (f : A →+* B).toNonUnitalRingHom
      (by rw [coe_toNonUnitalRingHom, h]) x :=
  Subtype.ext <| by rw [val_cornerAlgHom_apply, val_cornerMap, coe_toNonUnitalRingHom]

/-- A surjective algebra homomorphism is surjective on corners. -/
theorem cornerAlgHom_surjective {f : A →ₐ[R] B} (h : f e = e') (hf : Function.Surjective f) :
    Function.Surjective (he.cornerAlgHom he' f h) := by
  rw [funext (he.cornerAlgHom_apply_eq_cornerMap he' f h)]
  exact he.cornerMap_surjective he' _ _ (by rwa [coe_toNonUnitalRingHom])

/-- An algebra homomorphism injective on `EAE` is injective on the corner of any idempotent `e`
with `E * e = e`. The element `E` need not itself be idempotent, and `e * E = e` is not needed. -/
theorem cornerAlgHom_injective_of_injOn_corner {E : A}
    (hEe : E * e = e) {f : A →ₐ[R] B} (h : f e = e')
    (hf : Set.InjOn f (Subsemigroup.corner E)) :
    Function.Injective (he.cornerAlgHom he' f h) := by
  rw [funext (he.cornerAlgHom_apply_eq_cornerMap he' f h)]
  exact he.cornerMap_injective_of_injOn_corner he' hEe _ (by rwa [coe_toNonUnitalRingHom])

/-- An injective algebra homomorphism is injective on every idempotent corner. -/
theorem cornerAlgHom_injective {f : A →ₐ[R] B} (h : f e = e') (hf : Function.Injective f) :
    Function.Injective (he.cornerAlgHom he' f h) := by
  rw [funext (he.cornerAlgHom_apply_eq_cornerMap he' f h)]
  exact he.cornerMap_injective he' _ (by rwa [coe_toNonUnitalRingHom])

/-- Restricting an algebra homomorphism to corners commutes with compression. -/
@[simp]
theorem cornerAlgHom_compress (f : A →ₐ[R] B) (h : f e = e') (x : A) :
    he.cornerAlgHom he' f h (he.compress x) = he'.compress (f x) := by
  rw [cornerAlgHom_apply_eq_cornerMap, cornerMap_compress, coe_toNonUnitalRingHom]

end AlgMap

section NonUnitalAlgEquiv

variable {R A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
  [SMul R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [SMul R B] [SMulCommClass R B B] [IsScalarTower R B B]
  {e : A} {e' : B} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')

/-- A scalar-equivariant equivalence of nonunital semirings `f` with `f e = e'` restricts to a
scalar-equivariant semiring equivalence of corners `eAe ≃ₐ[R] e'Be'`. -/
def cornerAlgEquiv (f : A ≃ₐ[R] B) (h : f e = e') : he.Corner ≃ₐ[R] he'.Corner where
  __ := he.cornerEquiv he' f.toRingEquiv h
  map_smul' r x := Subtype.ext <| by simp

/-- The underlying semiring equivalence of `cornerAlgEquiv` is `cornerEquiv`. -/
@[simp]
theorem toRingEquiv_cornerAlgEquiv (f : A ≃ₐ[R] B) (h : f e = e') :
    (he.cornerAlgEquiv he' f h).toRingEquiv = he.cornerEquiv he' f.toRingEquiv h :=
  (rfl)

@[simp]
theorem val_cornerAlgEquiv_apply (f : A ≃ₐ[R] B) (h : f e = e') (x : he.Corner) :
    (he.cornerAlgEquiv he' f h x).val = f x.val :=
  (rfl)

@[simp]
theorem val_cornerAlgEquiv_symm_apply (f : A ≃ₐ[R] B) (h : f e = e') (y : he'.Corner) :
    ((he.cornerAlgEquiv he' f h).symm y).val = f.symm y.val :=
  (rfl)

/-- Restricting a scalar-equivariant equivalence to corners commutes with compression. -/
@[simp]
theorem cornerAlgEquiv_compress (f : A ≃ₐ[R] B) (h : f e = e') (x : A) :
    he.cornerAlgEquiv he' f h (he.compress x) = he'.compress (f x) := by
  rw [← AlgEquiv.coe_toRingEquiv, toRingEquiv_cornerAlgEquiv, cornerEquiv_compress,
    AlgEquiv.coe_toRingEquiv]

end NonUnitalAlgEquiv

section Pi

variable {ι : Type*} {A : ι → Type*} [∀ i, NonUnitalSemiring (A i)] {e : ∀ i, A i}
  (he : IsIdempotentElem e)

/-- **The corner of an idempotent in a product is the product of the corners** of its
components. -/
def cornerPiEquiv : he.Corner ≃+* ∀ i, (Pi.isIdempotentElem_iff.mp he i).Corner where
  toFun x i := ⟨x.val i, (Subsemigroup.mem_corner_iff (Pi.isIdempotentElem_iff.mp he i)).mpr
    ⟨congrFun (he.mul_corner_val x) i, congrFun (he.corner_val_mul x) i⟩⟩
  invFun y := ⟨fun i ↦ (y i).val, (Subsemigroup.mem_corner_iff he).mpr
    ⟨funext fun i ↦ (Pi.isIdempotentElem_iff.mp he i).mul_corner_val (y i),
      funext fun i ↦ (Pi.isIdempotentElem_iff.mp he i).corner_val_mul (y i)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem val_cornerPiEquiv_apply (x : he.Corner) (i : ι) : (he.cornerPiEquiv x i).val = x.val i :=
  (rfl)

@[simp]
theorem val_cornerPiEquiv_symm_apply (y : ∀ i, (Pi.isIdempotentElem_iff.mp he i).Corner) :
    (he.cornerPiEquiv.symm y).val = fun i ↦ (y i).val :=
  (rfl)

end Pi

variable {A : Type u} [NonUnitalSemiring A]
  {R : Type v} [Semiring R] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- The carrier of the corner ring `eAe` is the corner submodule `TauCeti.cornerSubmodule R e e`:
both are the range of `x ↦ e * x * e`. -/
theorem coe_corner_eq_cornerSubmodule (e : A) :
    (Subsemigroup.corner e : Set A) = TauCeti.cornerSubmodule R e e := by
  ext x
  simp only [SetLike.mem_coe, Subsemigroup.corner, Subsemigroup.mem_mk, Set.mem_range,
    TauCeti.mem_cornerSubmodule_iff_exists]

variable {e : A} (he : IsIdempotentElem e)

/-- The corner ring `eAe`, as an `R`-module, is the corner submodule
`TauCeti.cornerSubmodule R e e`. -/
def cornerLinearEquivCornerSubmodule : he.Corner ≃ₗ[R] TauCeti.cornerSubmodule R e e where
  toFun b := ⟨b.val, (Set.ext_iff.1 (coe_corner_eq_cornerSubmodule (R := R) e) b.val).1 b.property⟩
  invFun x := ⟨x.val, (Set.ext_iff.1 (coe_corner_eq_cornerSubmodule (R := R) e) x.val).2 x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_cornerLinearEquivCornerSubmodule_apply (b : he.Corner) :
    (he.cornerLinearEquivCornerSubmodule (R := R) b : A) = b.val := (rfl)

@[simp]
theorem val_cornerLinearEquivCornerSubmodule_symm_apply (x : TauCeti.cornerSubmodule R e e) :
    ((he.cornerLinearEquivCornerSubmodule (R := R)).symm x).val = x := (rfl)

/-- The inclusion of an idempotent corner in its ambient nonunital algebra, as a linear map.
It need not preserve units. -/
def cornerValLinearMap : he.Corner →ₗ[R] A :=
  (TauCeti.cornerSubmodule R e e).subtype.comp
    (he.cornerLinearEquivCornerSubmodule (R := R)).toLinearMap

@[simp]
theorem cornerValLinearMap_apply (a : he.Corner) :
    he.cornerValLinearMap (R := R) a = a.val :=
  he.coe_cornerLinearEquivCornerSubmodule_apply (R := R) a

/-- Compression onto an idempotent corner as a linear map. It is a retraction of the
inclusion, although it need not preserve multiplication. -/
def compressLinearMap : A →ₗ[R] he.Corner where
  toFun := he.compress
  map_add' := he.compress_add
  map_smul' := he.compress_smul

@[simp]
theorem compressLinearMap_apply (a : A) :
    he.compressLinearMap (R := R) a = he.compress a := (rfl)

/-- Compression is a retraction of the inclusion of the corner. -/
@[simp]
theorem compressLinearMap_comp_cornerValLinearMap :
    he.compressLinearMap (R := R) ∘ₗ he.cornerValLinearMap = LinearMap.id :=
  LinearMap.ext fun a ↦ by
    rw [LinearMap.comp_apply, cornerValLinearMap_apply, compressLinearMap_apply, compress_val,
      LinearMap.id_apply]

/-- **The corner of a Noetherian algebra is Noetherian**: if `A` is a Noetherian `R`-module, so is
`eAe`, a submodule of `A`. In particular the corner of a finite-dimensional algebra is
finite-dimensional. -/
instance isNoetherian_corner [IsNoetherian R A] : IsNoetherian R he.Corner :=
  isNoetherian_of_linearEquiv (he.cornerLinearEquivCornerSubmodule (R := R)).symm

/-- **The corner of a module-finite algebra is module-finite**: `eAe` is the image of `A` under
the surjective compression `x ↦ e * x * e`. -/
instance finite_corner [Module.Finite R A] : Module.Finite R he.Corner :=
  .of_surjective he.compressLinearMap fun b ↦
    ⟨b.val, by rw [compressLinearMap_apply, compress_val]⟩

end IsIdempotentElem

namespace CompleteOrthogonalIdempotents

variable {A ι : Type*} [Semiring A] [Fintype ι] {e : ι → A}

/-- The component of `x` in the corner `eᵢ A eᵢ` under Mathlib's
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral` is the compression `eᵢ x eᵢ`. This holds
by unfolding the definition, whose forward map is `x ↦ (eᵢ x eᵢ)ᵢ`. -/
theorem ringEquivOfIsMulCentral_apply (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) (x : A) (i : ι) :
    he.ringEquivOfIsMulCentral hc x i = (he.idem i).compress x :=
  (rfl)

/-- The inverse of Mathlib's `CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral` sends a
family of corner elements to their sum. This holds by unfolding the definition, whose inverse is
`(yᵢ)ᵢ ↦ ∑ᵢ yᵢ`. -/
@[simp]
theorem ringEquivOfIsMulCentral_symm_apply (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) (y : ∀ i, (he.idem i).Corner) :
    (he.ringEquivOfIsMulCentral hc).symm y = ∑ i, (y i).val :=
  (rfl)

/-- The component of `x` in the corner `eᵢ A eᵢ` under Mathlib's
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral` is `eᵢ x`, since `eᵢ` is central. -/
@[simp]
theorem val_ringEquivOfIsMulCentral_apply (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) (x : A) (i : ι) :
    (he.ringEquivOfIsMulCentral hc x i).val = e i * x := by
  rw [ringEquivOfIsMulCentral_apply, (he.idem i).val_compress_of_commute ((hc i).comm x)]

section SMul

variable {R : Type*} [SMul R A] [SMulCommClass R A A] [IsScalarTower R A A]

/-- **The product decomposition along central idempotents, as scalar-equivariant semiring
equivalences.** A complete family of orthogonal central idempotents `eᵢ` of a semiring `A` with a
compatible scalar action of `R` splits it as the product `A ≃ₐ[R] ∏ᵢ eᵢ A eᵢ` of its corners, by
`x ↦ (eᵢ x eᵢ)ᵢ`. Its underlying semiring equivalence is Mathlib's
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`. -/
def algEquivOfIsMulCentral (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) : A ≃ₐ[R] ∀ i, (he.idem i).Corner where
  __ := he.ringEquivOfIsMulCentral hc
  map_smul' r x := funext fun i ↦ by
    simp [ringEquivOfIsMulCentral_apply]

/-- The underlying semiring equivalence of `algEquivOfIsMulCentral` is Mathlib's
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`. -/
@[simp]
theorem toRingEquiv_algEquivOfIsMulCentral (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) :
    (he.algEquivOfIsMulCentral (R := R) hc).toRingEquiv = he.ringEquivOfIsMulCentral hc :=
  (rfl)

/-- The component of `x` in the corner `eᵢ A eᵢ` is the compression `eᵢ x eᵢ`. -/
theorem algEquivOfIsMulCentral_apply (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) (x : A) (i : ι) :
    he.algEquivOfIsMulCentral (R := R) hc x i = (he.idem i).compress x := by
  rw [← AlgEquiv.coe_toRingEquiv, toRingEquiv_algEquivOfIsMulCentral, ringEquivOfIsMulCentral_apply]

/-- The component of `x` in the corner `eᵢ A eᵢ` is `eᵢ x`, since `eᵢ` is central. -/
@[simp]
theorem val_algEquivOfIsMulCentral_apply (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) (x : A) (i : ι) :
    (he.algEquivOfIsMulCentral (R := R) hc x i).val = e i * x := by
  rw [← AlgEquiv.coe_toRingEquiv, toRingEquiv_algEquivOfIsMulCentral,
    val_ringEquivOfIsMulCentral_apply]

/-- A family of corner elements corresponds to their sum in `A`. -/
@[simp]
theorem algEquivOfIsMulCentral_symm_apply (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, IsMulCentral (e i)) (y : ∀ i, (he.idem i).Corner) :
    (he.algEquivOfIsMulCentral (R := R) hc).symm y = ∑ i, (y i).val := by
  rw [← AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_toRingEquiv, toRingEquiv_algEquivOfIsMulCentral,
    ringEquivOfIsMulCentral_symm_apply]

end SMul

end CompleteOrthogonalIdempotents
