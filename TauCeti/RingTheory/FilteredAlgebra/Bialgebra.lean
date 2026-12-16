/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.Exp.Map
public import TauCeti.RingTheory.FilteredAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.Primitive

/-!
# Completed comultiplication of a filtered bialgebra

Let `A` be a bialgebra over a commutative ring `R` with an algebra filtration `F`. When the
comultiplication `Δ` sends the order-`k` ideal of `F` into the order-`k` term of the total-degree
filtration of `A ⊗[R] A`, it extends to the *completed comultiplication*
`AlgFiltration.completedComul` from the completion `Â` to the completed tensor square `A ⊗̂ A`.
When the counit `ε` vanishes on the first ideal, it induces the *completed counit*
`AlgFiltration.completedCounit : Â → R`.

The finite-order quotients `A ⧸ F (k + 1)` are in general not quotient coalgebras, so group-like
and primitive elements are defined in the completion itself, as the completed forms of Mathlib's
`IsGroupLikeElem` and `Bialgebra.IsPrimitiveElem`:

* `AlgFiltration.IsCompletedPrimitive`: `Δ̂ x = 1 ⊗̂ x + x ⊗̂ 1`;
* `AlgFiltration.IsCompletedGroupLike`: `ε̂ x = 1` and `Δ̂ x = x ⊗̂ x`.

Here `x ⊗̂ y` is the completed pure tensor `AlgFiltration.completedTensor`. Completed primitive
elements are closed under linear combinations and commutators, and completed group-like units
form the subgroup `AlgFiltration.completedGroupLikeSubgroup` of the units of `Â`.

Over a rational algebra, the completed tensor inclusions commute with the completed exponential
of `TauCeti.RingTheory.FilteredAlgebra.Exp.Basic`, so that `exp x ⊗̂ exp x = exp (1 ⊗̂ x + x ⊗̂ 1)`
(`AlgFiltration.completedTensor_completedExp_self`). Consequently the completed exponential and
logarithm exchange the two notions: for `x` in the first completed ideal, `exp x` is completed
group-like exactly when `x` is completed primitive
(`AlgFiltration.isCompletedGroupLike_completedExp_iff`), and dually for the logarithm. When the
first ideal is the kernel of the counit, every completed group-like element is congruent to one,
and exponentiation is a bijection `AlgFiltration.completedExpPrimitiveEquiv` from the completed
primitive elements of the first completed ideal onto the completed group-like elements. No norm,
flatness or separatedness is assumed.

This is the completed form of the classical correspondence between primitive and group-like
elements of a complete Hopf algebra.

## References

* D. Quillen, *Rational homotopy theory*, Ann. of Math. 90 (1969), Appendix A, for complete
  Hopf algebras and the exponential correspondence between primitive and group-like elements.
* C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993), §3.1.
-/

public section

open scoped TensorProduct

namespace TauCeti.AlgFiltration

section TensorExp

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] [Algebra ℚ A]
  (F : AlgFiltration A)

variable {B : Type*} [Ring B] [Algebra R B] (G : AlgFiltration B)

/-- The completed left tensor inclusion commutes with completed exponentials. -/
theorem includeLeftCompletion_completedExp (x : F.completionIdeal 1) :
    F.includeLeftCompletion R G (F.completedExp x) =
      (F.tensorProduct R G).completedExp
        ⟨F.includeLeftCompletion R G x,
          F.includeLeftCompletion_mem_completionIdeal R G x.property⟩ :=
  (F.tensorProduct R G).completion_ext fun k => by
    rw [projection_includeLeftCompletion, projection_completedExp, projection_completedExp,
      projection_includeLeftCompletion]
    exact (F.isNilpotent_projection x.property k).map_exp _

/-- The completed right tensor inclusion commutes with completed exponentials. -/
theorem includeRightCompletion_completedExp [Algebra ℚ B] (y : G.completionIdeal 1) :
    F.includeRightCompletion R G (G.completedExp y) =
      (F.tensorProduct R G).completedExp
        ⟨F.includeRightCompletion R G y,
          F.includeRightCompletion_mem_completionIdeal R G y.property⟩ :=
  (F.tensorProduct R G).completion_ext fun k => by
    rw [projection_includeRightCompletion, projection_completedExp, projection_completedExp,
      projection_includeRightCompletion]
    exact (G.isNilpotent_projection y.property k).map_exp _

/-- The completed square `exp x ⊗̂ exp x` is the exponential of `1 ⊗̂ x + x ⊗̂ 1`. -/
theorem completedTensor_completedExp_self (x : F.completionIdeal 1) :
    F.completedTensor R F (F.completedExp x) (F.completedExp x) =
      (F.tensorProduct R F).completedExp
        ⟨F.completedTensor R F 1 x + F.completedTensor R F x 1,
          Ideal.add_mem _
            (by simpa using F.includeRightCompletion_mem_completionIdeal R F x.property)
            (by simpa using F.includeLeftCompletion_mem_completionIdeal R F x.property)⟩ := by
  have hcomm := F.commute_includeLeftCompletion_includeRightCompletion R F
  have hsum := (F.tensorProduct R F).completedExp_add
    ⟨_, F.includeRightCompletion_mem_completionIdeal R F x.property⟩
    ⟨_, F.includeLeftCompletion_mem_completionIdeal R F x.property⟩ (hcomm x x).symm
  simp only [completedTensor_one_left, completedTensor_one_right]
  refine Eq.trans ?_ hsum.symm
  rw [← includeLeftCompletion_completedExp, ← includeRightCompletion_completedExp,
    completedTensor_apply, (hcomm _ _).eq]

end TensorExp

section Bialgebra

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Bialgebra R A] (F : AlgFiltration A)

section Comul

variable (hΔ : ∀ k, F.ideal k ≤
  ((F.tensorProduct R F).ideal k).comap (Bialgebra.comulAlgHom R A))

/-- The completed comultiplication `Â → A ⊗̂ A` of a bialgebra whose comultiplication preserves
filtration orders, valued in the completion of the total-degree filtration of `A ⊗[R] A`. -/
noncomputable def completedComul : F.completion →ₐ[R] (F.tensorProduct R F).completion :=
  F.mapCompletionₐ (F.tensorProduct R F) (Bialgebra.comulAlgHom R A) id monotone_id
    fun k => hΔ (k + 1)

/-- The order-`k` component of the completed comultiplication is induced by the
comultiplication on the order-`k` quotients. -/
@[simp]
theorem projection_completedComul (k : ℕ) (x : F.completion) :
    (F.tensorProduct R F).projection k (F.completedComul R hΔ x) =
      Ideal.quotientMapₐ ((F.tensorProduct R F).ideal (k + 1)) (Bialgebra.comulAlgHom R A)
        (hΔ (k + 1)) (F.projection k x) :=
  F.projection_mapCompletionₐ _ _ _ monotone_id _ k x

/-- The completed comultiplication extends the comultiplication. -/
@[simp]
theorem completedComul_toCompletion (a : A) :
    F.completedComul R hΔ (F.toCompletion a) =
      (F.tensorProduct R F).toCompletion (Coalgebra.comul (R := R) a) :=
  F.mapCompletionₐ_toCompletion _ _ _ monotone_id _ a

/-- The completed comultiplication preserves every filtration order. -/
theorem completedComul_mem_completionIdeal {k : ℕ} {x : F.completion}
    (hx : x ∈ F.completionIdeal k) :
    F.completedComul R hΔ x ∈ (F.tensorProduct R F).completionIdeal k := by
  cases k with
  | zero => simp
  | succ k => exact F.mapCompletionₐ_mem_completionIdeal _ _ id monotone_id _ k hx

/-- An element of the completion is *completed primitive* when its completed comultiplication is
`1 ⊗̂ x + x ⊗̂ 1`. This is the completed form of `Bialgebra.IsPrimitiveElem`. -/
def IsCompletedPrimitive (x : F.completion) : Prop :=
  F.completedComul R hΔ x = F.completedTensor R F 1 x + F.completedTensor R F x 1

/-- Unfolding of `AlgFiltration.IsCompletedPrimitive`. -/
theorem isCompletedPrimitive_iff {x : F.completion} :
    F.IsCompletedPrimitive R hΔ x ↔
      F.completedComul R hΔ x = F.completedTensor R F 1 x + F.completedTensor R F x 1 :=
  Iff.rfl

/-- A primitive element of the bialgebra is completed primitive in its completion. -/
theorem isCompletedPrimitive_toCompletion {a : A} (ha : Bialgebra.IsPrimitiveElem R a) :
    F.IsCompletedPrimitive R hΔ (F.toCompletion a) := by
  rw [isCompletedPrimitive_iff, completedComul_toCompletion,
    Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mp ha, ← map_one F.toCompletion,
    completedTensor_toCompletion, completedTensor_toCompletion, map_add]

/-- Zero is completed primitive. -/
@[simp]
theorem isCompletedPrimitive_zero : F.IsCompletedPrimitive R hΔ 0 := by
  simp [isCompletedPrimitive_iff]

namespace IsCompletedPrimitive

variable {R F hΔ} {x y : F.completion}

/-- Completed primitive elements are closed under addition. -/
theorem add (hx : F.IsCompletedPrimitive R hΔ x) (hy : F.IsCompletedPrimitive R hΔ y) :
    F.IsCompletedPrimitive R hΔ (x + y) := by
  rw [isCompletedPrimitive_iff] at *
  rw [map_add, hx, hy, map_add, map_add, LinearMap.add_apply]
  abel

/-- Completed primitive elements are closed under scalar multiplication. -/
theorem smul (hx : F.IsCompletedPrimitive R hΔ x) (r : R) :
    F.IsCompletedPrimitive R hΔ (r • x) := by
  rw [isCompletedPrimitive_iff] at *
  rw [map_smul, hx, map_smul, map_smul, LinearMap.smul_apply, smul_add]

/-- Completed primitive elements are closed under negation. -/
theorem neg (hx : F.IsCompletedPrimitive R hΔ x) : F.IsCompletedPrimitive R hΔ (-x) := by
  simpa using hx.smul (-1 : R)

/-- Completed primitive elements are closed under subtraction. -/
theorem sub (hx : F.IsCompletedPrimitive R hΔ x) (hy : F.IsCompletedPrimitive R hΔ y) :
    F.IsCompletedPrimitive R hΔ (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

/-- Completed primitive elements are closed under commutators. -/
theorem commutator (hx : F.IsCompletedPrimitive R hΔ x) (hy : F.IsCompletedPrimitive R hΔ y) :
    F.IsCompletedPrimitive R hΔ (x * y - y * x) := by
  rw [isCompletedPrimitive_iff] at *
  simp only [completedTensor_one_left, completedTensor_one_right] at *
  have hxy := (F.commute_includeLeftCompletion_includeRightCompletion R F y x).symm.eq
  have hyx := (F.commute_includeLeftCompletion_includeRightCompletion R F x y).eq
  rw [map_sub, map_mul, map_mul, hx, hy, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul]
  simp only [add_mul, mul_add, hxy, hyx]
  abel

end IsCompletedPrimitive

section Counit

variable (hε : ∀ a ∈ F.ideal 1, Coalgebra.counit (R := R) a = 0)

/-- The completed counit `Â → R`, induced by the counit on the order-zero quotient
`A ⧸ F 1`, for a counit vanishing on the first ideal. -/
noncomputable def completedCounit : F.completion →ₐ[R] R :=
  (Ideal.Quotient.liftₐ (F.ideal 1) (Bialgebra.counitAlgHom R A)
    fun a ha => by simpa using hε a ha).comp (F.projectionₐ 0)

/-- The completed counit is computed by the counit on any representative of the order-zero
component. -/
theorem completedCounit_eq_counit {x : F.completion} {a : A}
    (ha : Ideal.Quotient.mk (F.ideal 1) a = F.projection 0 x) :
    F.completedCounit R hε x = Coalgebra.counit (R := R) a := by
  have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (F.ideal 1) (Bialgebra.counitAlgHom R A)
    fun b hb => by simpa using hε b hb) a
  rw [completedCounit, AlgHom.comp_apply, projectionₐ_apply, ← ha]
  simpa using h

/-- The completed counit extends the counit. -/
@[simp]
theorem completedCounit_toCompletion (a : A) :
    F.completedCounit R hε (F.toCompletion a) = Coalgebra.counit (R := R) a :=
  F.completedCounit_eq_counit R hε (by simp)

/-- The completed counit vanishes on the first completed ideal. -/
theorem completedCounit_eq_zero {x : F.completion} (hx : x ∈ F.completionIdeal 1) :
    F.completedCounit R hε x = 0 := by
  have hx₀ : F.projection 0 x = 0 := by simpa [completionIdeal_succ] using hx
  simp [completedCounit, hx₀]

/-- When the first ideal contains the kernel of the counit, every element of the completion is
congruent to the scalar given by its completed counit, modulo the first completed ideal. -/
theorem sub_algebraMap_completedCounit_mem
    (hker : ∀ a, Coalgebra.counit (R := R) a = 0 → a ∈ F.ideal 1) (x : F.completion) :
    x - algebraMap R F.completion (F.completedCounit R hε x) ∈ F.completionIdeal 1 := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.projection 0 x)
  have hmem : a - algebraMap R A (Coalgebra.counit (R := R) a) ∈ F.ideal 1 :=
    hker _ (by simp)
  rw [completionIdeal_succ, RingHom.mem_ker, map_sub, F.completedCounit_eq_counit R hε ha,
    projection_algebraMap, ← ha, ← Ideal.Quotient.mk_algebraMap, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

/-- An element of the completion is *completed group-like* when its completed counit is `1` and
its completed comultiplication is `x ⊗̂ x`. This is the completed form of `IsGroupLikeElem`. -/
structure IsCompletedGroupLike (x : F.completion) : Prop where
  /-- A completed group-like element has completed counit one. -/
  completedCounit_eq_one : F.completedCounit R hε x = 1
  /-- A completed group-like element satisfies `Δ̂ x = x ⊗̂ x`. -/
  completedComul_eq_completedTensor_self : F.completedComul R hΔ x = F.completedTensor R F x x

/-- A group-like element of the bialgebra is completed group-like in its completion. -/
theorem isCompletedGroupLike_toCompletion {a : A} (ha : IsGroupLikeElem R a) :
    F.IsCompletedGroupLike R hΔ hε (F.toCompletion a) where
  completedCounit_eq_one := by rw [completedCounit_toCompletion, ha.counit_eq_one]
  completedComul_eq_completedTensor_self := by
    rw [completedComul_toCompletion, ha.comul_eq_tmul_self, completedTensor_toCompletion]

namespace IsCompletedGroupLike

variable {R F hΔ hε} {x y : F.completion}

/-- One is completed group-like. -/
theorem one : F.IsCompletedGroupLike R hΔ hε 1 where
  completedCounit_eq_one := map_one _
  completedComul_eq_completedTensor_self := by simp

/-- Completed group-like elements are closed under multiplication. -/
theorem mul (hx : F.IsCompletedGroupLike R hΔ hε x) (hy : F.IsCompletedGroupLike R hΔ hε y) :
    F.IsCompletedGroupLike R hΔ hε (x * y) where
  completedCounit_eq_one := by
    rw [map_mul, hx.completedCounit_eq_one, hy.completedCounit_eq_one, one_mul]
  completedComul_eq_completedTensor_self := by
    rw [map_mul, hx.completedComul_eq_completedTensor_self,
      hy.completedComul_eq_completedTensor_self, completedTensor_mul]

/-- A two-sided inverse of a completed group-like element is completed group-like. -/
theorem of_mul_eq_one (hx : F.IsCompletedGroupLike R hΔ hε x) (hxy : x * y = 1)
    (hyx : y * x = 1) : F.IsCompletedGroupLike R hΔ hε y where
  completedCounit_eq_one := by
    calc F.completedCounit R hε y = F.completedCounit R hε y * F.completedCounit R hε x := by
          rw [hx.completedCounit_eq_one, mul_one]
      _ = 1 := by rw [← map_mul, hyx, map_one]
  completedComul_eq_completedTensor_self := by
    have h : F.completedComul R hΔ x * F.completedTensor R F y y = 1 := by
      rw [hx.completedComul_eq_completedTensor_self, ← completedTensor_mul, hxy]
      simp
    rw [← mul_one (F.completedComul R hΔ y), ← h, ← mul_assoc, ← map_mul, hyx, map_one, one_mul]

/-- When the first ideal contains the kernel of the counit, completed group-like elements are
congruent to one modulo the first completed ideal. -/
theorem sub_one_mem (hker : ∀ a, Coalgebra.counit (R := R) a = 0 → a ∈ F.ideal 1)
    (hx : F.IsCompletedGroupLike R hΔ hε x) : x - 1 ∈ F.completionIdeal 1 := by
  simpa [hx.completedCounit_eq_one] using F.sub_algebraMap_completedCounit_mem R hε hker x

end IsCompletedGroupLike

/-- The completed group-like units of the completion form a subgroup of its units. -/
def completedGroupLikeSubgroup : Subgroup F.completionˣ where
  carrier := {u | F.IsCompletedGroupLike R hΔ hε u}
  one_mem' := IsCompletedGroupLike.one
  mul_mem' hu hv := hu.mul hv
  inv_mem' {u} hu := IsCompletedGroupLike.of_mul_eq_one hu u.mul_inv u.inv_mul

/-- Membership in the subgroup of completed group-like units. -/
@[simp]
theorem mem_completedGroupLikeSubgroup {u : F.completionˣ} :
    u ∈ F.completedGroupLikeSubgroup R hΔ hε ↔ F.IsCompletedGroupLike R hΔ hε u :=
  Iff.rfl

end Counit

end Comul

section Exp

variable [Algebra ℚ A]

variable (hΔ : ∀ k, F.ideal k ≤
  ((F.tensorProduct R F).ideal k).comap (Bialgebra.comulAlgHom R A))

/-- The completed comultiplication commutes with completed exponentials. -/
theorem completedComul_completedExp (x : F.completionIdeal 1) :
    F.completedComul R hΔ (F.completedExp x) =
      (F.tensorProduct R F).completedExp
        ⟨F.completedComul R hΔ x, F.completedComul_mem_completionIdeal R hΔ x.property⟩ :=
  (F.tensorProduct R F).completion_ext fun k => by
    rw [projection_completedComul, projection_completedExp, projection_completedExp,
      projection_completedComul]
    exact (F.isNilpotent_projection x.property k).map_exp _

/-- An element `x` of the first completed ideal is completed primitive exactly when
`Δ̂ (exp x) = exp x ⊗̂ exp x`. -/
theorem isCompletedPrimitive_iff_completedComul_completedExp (x : F.completionIdeal 1) :
    F.IsCompletedPrimitive R hΔ x ↔
      F.completedComul R hΔ (F.completedExp x) =
        F.completedTensor R F (F.completedExp x) (F.completedExp x) := by
  rw [completedComul_completedExp, completedTensor_completedExp_self,
    (completedExp_injective _).eq_iff, Subtype.mk.injEq, isCompletedPrimitive_iff]

variable (hε : ∀ a ∈ F.ideal 1, Coalgebra.counit (R := R) a = 0)

/-- Completed exponentials have completed counit one. -/
@[simp]
theorem completedCounit_completedExp (x : F.completionIdeal 1) :
    F.completedCounit R hε (F.completedExp x) = 1 := by
  have h := F.completedCounit_eq_zero R hε (F.completedExp_sub_one_mem x)
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- For `x` in the first completed ideal, `exp x` is completed group-like exactly when `x` is
completed primitive. -/
theorem isCompletedGroupLike_completedExp_iff (x : F.completionIdeal 1) :
    F.IsCompletedGroupLike R hΔ hε (F.completedExp x) ↔ F.IsCompletedPrimitive R hΔ x :=
  ⟨fun h => (F.isCompletedPrimitive_iff_completedComul_completedExp R hΔ x).mpr
      h.completedComul_eq_completedTensor_self,
    fun h => ⟨F.completedCounit_completedExp R hε x,
      (F.isCompletedPrimitive_iff_completedComul_completedExp R hΔ x).mp h⟩⟩

/-- For `u` congruent to one, `log u` is completed primitive exactly when `u` is completed
group-like. -/
theorem isCompletedPrimitive_completedLog_iff
    (u : {u : F.completion // u - 1 ∈ F.completionIdeal 1}) :
    F.IsCompletedPrimitive R hΔ (F.completedLog u) ↔ F.IsCompletedGroupLike R hΔ hε u := by
  simpa using (F.isCompletedGroupLike_completedExp_iff R hΔ hε ⟨_, F.completedLog_mem u⟩).symm

/-- When the first ideal is the kernel of the counit, the completed exponential is a bijection
from the completed primitive elements of the first completed ideal onto the completed group-like
elements, with inverse the completed logarithm. -/
noncomputable def completedExpPrimitiveEquiv
    (hker : ∀ a, Coalgebra.counit (R := R) a = 0 → a ∈ F.ideal 1) :
    {x : F.completionIdeal 1 // F.IsCompletedPrimitive R hΔ x} ≃
      {u : F.completion // F.IsCompletedGroupLike R hΔ hε u} where
  toFun x := ⟨F.completedExp x.val,
    (F.isCompletedGroupLike_completedExp_iff R hΔ hε x.val).mpr x.property⟩
  invFun u := ⟨⟨F.completedLog ⟨u.val, u.property.sub_one_mem hker⟩, F.completedLog_mem _⟩,
    (F.isCompletedPrimitive_completedLog_iff R hΔ hε _).mpr u.property⟩
  left_inv x := by ext; simp
  right_inv u := by ext; simp

/-- The bijection `AlgFiltration.completedExpPrimitiveEquiv` is the completed exponential. -/
@[simp]
theorem coe_completedExpPrimitiveEquiv
    (hker : ∀ a, Coalgebra.counit (R := R) a = 0 → a ∈ F.ideal 1)
    (x : {x : F.completionIdeal 1 // F.IsCompletedPrimitive R hΔ x}) :
    (F.completedExpPrimitiveEquiv R hΔ hε hker x : F.completion) = F.completedExp x.val :=
  (rfl)

/-- The inverse of `AlgFiltration.completedExpPrimitiveEquiv` is the completed logarithm. -/
@[simp]
theorem coe_completedExpPrimitiveEquiv_symm
    (hker : ∀ a, Coalgebra.counit (R := R) a = 0 → a ∈ F.ideal 1)
    (u : {u : F.completion // F.IsCompletedGroupLike R hΔ hε u}) :
    ((F.completedExpPrimitiveEquiv R hΔ hε hker).symm u : F.completion) =
      F.completedLog ⟨u.val, u.property.sub_one_mem hker⟩ :=
  (rfl)

end Exp

end Bialgebra

end TauCeti.AlgFiltration
