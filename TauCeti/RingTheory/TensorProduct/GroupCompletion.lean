/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.NNRat.Defs
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.GrothendieckRing

import Mathlib.RingTheory.Congruence.Hom

/-!
# Group completion as a tensor product with the integers

The group completion of an additive commutative monoid `M` is `ℤ ⊗[ℕ] M`, and the group
completion of a semiring `A` is the ring `ℤ ⊗[ℕ] A`. This file proves the universal properties of
these tensor products and identifies them with Mathlib's `Algebra.GrothendieckAddGroup`. The tensor
product is the form in which group completion is a base change, so that it is compatible with the
other tensor constructions over semirings, while the Grothendieck group describes its elements.

The group completion is trivial when addition is idempotent, for instance for the Boolean
semifield `𝔹 = ℕ ⧸ (1 ~ 2)`. Conversely `𝔹 ⊗[ℕ] A` is trivial exactly when `A` is a ring, that is,
when every element of `A` has an additive inverse. So `ℤ` and `𝔹` detect complementary parts of a
semiring.

## Main definitions

* `TensorProduct.intLift`: additive maps from `M` to a commutative group are the additive maps
  out of `ℤ ⊗[ℕ] M`.
* `Algebra.TensorProduct.intLift`: semiring homomorphisms from `A` to a ring are the ring
  homomorphisms out of `ℤ ⊗[ℕ] A`.
* `Algebra.GrothendieckAddGroup.intTensorEquiv`: `ℤ ⊗[ℕ] M ≃+ GrothendieckAddGroup M`.
* `Algebra.GrothendieckAddGroup.intTensorRingEquiv`: `ℤ ⊗[ℕ] A ≃+* GrothendieckAddGroup A`.
* `NNRat.intTensorRingEquiv`: `ℤ ⊗[ℕ] ℚ≥0 ≃+* ℚ`.

## Main results

* `Algebra.TensorProduct.int_map_smul`: an additive map of `ℤ ⊗[ℕ] A`-modules that commutes with
  the elements `1 ⊗ a` is linear.
* `TensorProduct.int_exists_eq_one_tmul_sub`, `TensorProduct.int_one_tmul_eq_one_tmul_iff`: every
  element of `ℤ ⊗[ℕ] M` is a difference `1 ⊗ a - 1 ⊗ b`, and `1 ⊗ a = 1 ⊗ b` exactly when
  `a + c = b + c` for some `c : M`.
* `Algebra.TensorProduct.subsingleton_int_iff`: `ℤ ⊗[ℕ] A` is trivial exactly when `1 + c = c` for
  some `c : A`.
* `Nat.subsingleton_int_tensorProduct_quotient_ringConGen_one_two`: `ℤ ⊗[ℕ] 𝔹` is trivial.
* `Nat.subsingleton_quotient_ringConGen_one_two_tensorProduct_iff`: `𝔹 ⊗[ℕ] A` is trivial exactly
  when every element of `A` has an additive inverse.

## References

* J. Borger, J. Jun, *Facets of module theory over semirings*,
  [arXiv:2405.18645](https://arxiv.org/abs/2405.18645), §§1–2.
-/

public section

open scoped TensorProduct

open Algebra (GrothendieckAddGroup)

/-! ### Commutative monoids -/

namespace TensorProduct

variable {M G : Type*} [AddCommMonoid M]

/-- Additive maps out of `ℤ ⊗[ℕ] M` that agree on the elements `1 ⊗ m` are equal. -/
theorem int_addHom_ext [AddMonoid G] {f g : ℤ ⊗[ℕ] M →+ G}
    (h : ∀ m : M, f (1 ⊗ₜ m) = g (1 ⊗ₜ m)) : f = g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul n m =>
    let i : ℤ →+ ℤ ⊗[ℕ] M := ((TensorProduct.mk ℕ ℤ M).flip m).toAddMonoidHom
    exact DFunLike.congr_fun (AddMonoidHom.ext_int (f := f.comp i) (g := g.comp i) (h m)) n

variable [AddCommGroup G]

/-- **The universal property of `ℤ ⊗[ℕ] M` as the group completion of `M`**: an additive map from
`M` to a commutative group `G` extends uniquely along `m ↦ 1 ⊗ m`. -/
def intLift : (M →+ G) ≃ (ℤ ⊗[ℕ] M →+ G) where
  toFun f := liftAddHom (zmultiplesHom (M →+ G) f) fun r n m ↦ by
    simp [mul_smul, natCast_zsmul, smul_comm n r]
  invFun g := g.comp (TensorProduct.mk ℕ ℤ M 1).toAddMonoidHom
  left_inv f := AddMonoidHom.ext fun m ↦ by simp
  right_inv g := int_addHom_ext fun m ↦ by simp

@[simp]
theorem intLift_tmul (f : M →+ G) (n : ℤ) (m : M) : intLift f (n ⊗ₜ m) = n • f m := by
  simp [intLift]

@[simp]
theorem intLift_symm_apply (g : ℤ ⊗[ℕ] M →+ G) (m : M) : intLift.symm g m = g (1 ⊗ₜ m) :=
  (rfl)

/-- The extension `TensorProduct.intLift` is natural in the monoid. -/
theorem intLift_comp {N : Type*} [AddCommMonoid N] (g : N →+ G) (f : M →+ N) :
    intLift (g.comp f) = (intLift g).comp (f.toNatLinearMap.lTensor ℤ).toAddMonoidHom :=
  int_addHom_ext fun m ↦ by simp

/-- The restriction inverse to `TensorProduct.intLift` is natural in the group. -/
theorem intLift_symm_comp {H : Type*} [AddCommGroup H] (g : G →+ H) (f : ℤ ⊗[ℕ] M →+ G) :
    intLift.symm (g.comp f) = g.comp (intLift.symm f) :=
  (rfl)

end TensorProduct

namespace Algebra.GrothendieckAddGroup

variable {M : Type*} [AddCommMonoid M]

/-- **Group completion is the tensor product with `ℤ` over `ℕ`**: the isomorphism
`ℤ ⊗[ℕ] M ≃+ GrothendieckAddGroup M`, `n ⊗ m ↦ n • of m`. -/
noncomputable def intTensorEquiv : ℤ ⊗[ℕ] M ≃+ GrothendieckAddGroup M :=
  AddMonoidHom.toAddEquiv (TensorProduct.intLift of)
    (lift (TensorProduct.mk ℕ ℤ M 1).toAddMonoidHom)
    (TensorProduct.int_addHom_ext fun m ↦ by
      rw [AddMonoidHom.comp_apply, TensorProduct.intLift_tmul, one_zsmul, lift_of]
      simp)
    (addHom_ext fun m ↦ by rw [AddMonoidHom.comp_apply, lift_of]; simp)

@[simp]
theorem intTensorEquiv_tmul (n : ℤ) (m : M) : intTensorEquiv (n ⊗ₜ m) = n • of m :=
  TensorProduct.intLift_tmul ..

-- Not `@[simp]`, like `Algebra.GrothendieckAddGroup.lift_of`: `of m` is not in simp normal form.
/-- The inverse of `Algebra.GrothendieckAddGroup.intTensorEquiv` sends `of m` to `1 ⊗ m`. -/
theorem intTensorEquiv_symm_of (m : M) : intTensorEquiv.symm (of m) = 1 ⊗ₜ m := by
  rw [AddEquiv.symm_apply_eq, intTensorEquiv_tmul, one_zsmul]

end Algebra.GrothendieckAddGroup

namespace TensorProduct

variable {M : Type*} [AddCommMonoid M]

/-- Every element of the group completion `ℤ ⊗[ℕ] M` is a difference `1 ⊗ a - 1 ⊗ b`. -/
theorem int_exists_eq_one_tmul_sub (x : ℤ ⊗[ℕ] M) :
    ∃ a b : M, x = 1 ⊗ₜ a - 1 ⊗ₜ b := by
  obtain ⟨a, b, h⟩ := GrothendieckAddGroup.exists_eq_sub_of
    (GrothendieckAddGroup.intTensorEquiv x)
  refine ⟨a, b, GrothendieckAddGroup.intTensorEquiv.injective ?_⟩
  simpa using h

/-- Two elements of `M` have the same image in the group completion `ℤ ⊗[ℕ] M` exactly when they
become equal after adding a common element. -/
theorem int_one_tmul_eq_one_tmul_iff {a b : M} :
    (1 : ℤ) ⊗ₜ[ℕ] a = 1 ⊗ₜ b ↔ ∃ c : M, a + c = b + c := by
  rw [← GrothendieckAddGroup.of_eq_of_iff, ← GrothendieckAddGroup.intTensorEquiv_symm_of,
    ← GrothendieckAddGroup.intTensorEquiv_symm_of, EmbeddingLike.apply_eq_iff_eq]

end TensorProduct

/-! ### Semirings -/

namespace Algebra.TensorProduct

variable {A R : Type*} [Semiring A]

/-- Ring homomorphisms out of `ℤ ⊗[ℕ] A` that agree on the elements `1 ⊗ a` are equal. -/
theorem int_ringHom_ext [Semiring R] {f g : ℤ ⊗[ℕ] A →+* R}
    (h : ∀ a : A, f (1 ⊗ₜ a) = g (1 ⊗ₜ a)) : f = g :=
  RingHom.toAddMonoidHom_injective (_root_.TensorProduct.int_addHom_ext h)

/-- An additive map between modules over `ℤ ⊗[ℕ] A` that commutes with the action of the elements
`1 ⊗ a` is linear over `ℤ ⊗[ℕ] A`. -/
theorem int_map_smul {N P : Type*} [AddCommMonoid N] [AddCommMonoid P] [Module (ℤ ⊗[ℕ] A) N]
    [Module (ℤ ⊗[ℕ] A) P] (f : N →+ P)
    (hf : ∀ (a : A) (x : N), f ((1 ⊗ₜ[ℕ] a : ℤ ⊗[ℕ] A) • x) = (1 ⊗ₜ[ℕ] a : ℤ ⊗[ℕ] A) • f x)
    (r : ℤ ⊗[ℕ] A) (x : N) : f (r • x) = r • f x :=
  DFunLike.congr_fun (_root_.TensorProduct.int_addHom_ext
    (f := f.comp ((smulAddHom _ N).flip x))
    (g := (smulAddHom _ P).flip (f x)) fun a ↦ hf a x) r

variable [Ring R]

private theorem commute_intCast_toNatAlgHom (f : A →+* R) (n : ℤ) (a : A) :
    Commute ((Int.castRingHom R).toNatAlgHom n) (f.toNatAlgHom a) :=
  Int.cast_commute n (f a)

/-- The ring homomorphism `n ⊗ a ↦ n * f a` underlying `Algebra.TensorProduct.intLift`. -/
private def intLiftHom (f : A →+* R) : ℤ ⊗[ℕ] A →ₐ[ℕ] R :=
  lift (Int.castRingHom R).toNatAlgHom f.toNatAlgHom (commute_intCast_toNatAlgHom f)

private theorem intLiftHom_tmul (f : A →+* R) (n : ℤ) (a : A) :
    intLiftHom f (n ⊗ₜ a) = n * f a := by
  rw [intLiftHom, lift_tmul]
  simp

/-- **The universal property of `ℤ ⊗[ℕ] A` as the group completion of the semiring `A`**: a
semiring homomorphism from `A` to a ring `R` extends uniquely along `a ↦ 1 ⊗ a`. -/
def intLift : (A →+* R) ≃ (ℤ ⊗[ℕ] A →+* R) where
  toFun f := (intLiftHom f).toRingHom
  invFun g := g.comp (includeRight : A →ₐ[ℕ] ℤ ⊗[ℕ] A).toRingHom
  left_inv f := RingHom.ext fun a ↦ by simp [intLiftHom_tmul]
  right_inv g := int_ringHom_ext fun a ↦ by simp [intLiftHom_tmul]

@[simp]
theorem intLift_tmul (f : A →+* R) (n : ℤ) (a : A) : intLift f (n ⊗ₜ a) = n * f a :=
  intLiftHom_tmul f n a

@[simp]
theorem intLift_symm_apply (g : ℤ ⊗[ℕ] A →+* R) (a : A) : intLift.symm g a = g (1 ⊗ₜ a) :=
  (rfl)

/-- The extension `Algebra.TensorProduct.intLift` is natural in the semiring. -/
theorem intLift_comp {B : Type*} [Semiring B] (g : B →+* R) (f : A →+* B) :
    intLift (g.comp f) = (intLift g).comp (map (.id ℕ ℤ) f.toNatAlgHom).toRingHom :=
  int_ringHom_ext fun a ↦ by simp

/-- The restriction inverse to `Algebra.TensorProduct.intLift` is natural in the ring. -/
theorem intLift_symm_comp {S : Type*} [Ring S] (g : R →+* S) (f : ℤ ⊗[ℕ] A →+* R) :
    intLift.symm (g.comp f) = g.comp (intLift.symm f) :=
  (rfl)

end Algebra.TensorProduct

namespace Algebra.GrothendieckAddGroup

variable {A : Type*} [Semiring A]

/-- **The group completion of a semiring is its tensor product with `ℤ` over `ℕ`**: the
isomorphism of rings `ℤ ⊗[ℕ] A ≃+* GrothendieckAddGroup A`, `n ⊗ a ↦ n • of a`. -/
noncomputable def intTensorRingEquiv : ℤ ⊗[ℕ] A ≃+* GrothendieckAddGroup A :=
  RingEquiv.ofRingHom (Algebra.TensorProduct.intLift ofRingHom)
    (liftRingHom (Algebra.TensorProduct.includeRight : A →ₐ[ℕ] ℤ ⊗[ℕ] A).toRingHom)
    (ringHom_ext fun a ↦ by rw [RingHom.comp_apply, liftRingHom_apply_of]; simp)
    (Algebra.TensorProduct.int_ringHom_ext fun a ↦ by
      rw [RingHom.comp_apply, Algebra.TensorProduct.intLift_tmul, Int.cast_one, one_mul,
        ofRingHom_apply, liftRingHom_apply_of]
      simp)

@[simp]
theorem intTensorRingEquiv_tmul (n : ℤ) (a : A) : intTensorRingEquiv (n ⊗ₜ a) = n • of a := by
  rw [zsmul_eq_mul, ← ofRingHom_apply]
  exact Algebra.TensorProduct.intLift_tmul ofRingHom n a

-- Not `@[simp]`, like `Algebra.GrothendieckAddGroup.intTensorEquiv_symm_of`.
/-- The inverse of `Algebra.GrothendieckAddGroup.intTensorRingEquiv` sends `of a` to `1 ⊗ a`. -/
theorem intTensorRingEquiv_symm_of (a : A) : intTensorRingEquiv.symm (of a) = 1 ⊗ₜ a := by
  rw [RingEquiv.symm_apply_eq, intTensorRingEquiv_tmul, one_zsmul]

end Algebra.GrothendieckAddGroup

/-! ### Examples: idempotent addition and the rational numbers -/

namespace Algebra.TensorProduct

variable {A : Type*} [Semiring A]

/-- The group completion of a semiring is trivial exactly when `1 + c = c` for some `c`. -/
theorem subsingleton_int_iff : Subsingleton (ℤ ⊗[ℕ] A) ↔ ∃ c : A, 1 + c = c := by
  rw [← subsingleton_iff_zero_eq_one, eq_comm, one_def, ← _root_.TensorProduct.tmul_zero A 1,
    _root_.TensorProduct.int_one_tmul_eq_one_tmul_iff]
  simp only [zero_add]

end Algebra.TensorProduct

/-- **The group completion of the nonnegative rational numbers is `ℚ`**: the isomorphism of rings
`ℤ ⊗[ℕ] ℚ≥0 ≃+* ℚ`, `n ⊗ q ↦ n * q`. -/
noncomputable def NNRat.intTensorRingEquiv : ℤ ⊗[ℕ] ℚ≥0 ≃+* ℚ :=
  RingEquiv.ofBijective (Algebra.TensorProduct.intLift NNRat.coeHom) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun q ↦
      ⟨1 ⊗ₜ q.toNNRat - 1 ⊗ₜ (-q).toNNRat, ?_⟩⟩
    · obtain ⟨a, b, rfl⟩ := TensorProduct.int_exists_eq_one_tmul_sub x
      have hab : a = b := by simpa [sub_eq_zero] using hx
      rw [hab, sub_self]
    · rcases le_total 0 q with hq | hq
      · simp [Rat.coe_toNNRat q hq, Rat.toNNRat_eq_zero.mpr (neg_nonpos.mpr hq)]
      · simp [Rat.coe_toNNRat _ (neg_nonneg.mpr hq), Rat.toNNRat_eq_zero.mpr hq]

@[simp]
theorem NNRat.intTensorRingEquiv_tmul (n : ℤ) (q : ℚ≥0) :
    NNRat.intTensorRingEquiv (n ⊗ₜ q) = n * q :=
  Algebra.TensorProduct.intLift_tmul ..

/-- The inverse of `NNRat.intTensorRingEquiv` sends a nonnegative rational number `q` to
`1 ⊗ q`. -/
theorem NNRat.intTensorRingEquiv_symm_coe (q : ℚ≥0) :
    NNRat.intTensorRingEquiv.symm (q : ℚ) = 1 ⊗ₜ q := by
  rw [RingEquiv.symm_apply_eq, NNRat.intTensorRingEquiv_tmul, Int.cast_one, one_mul]

namespace Nat

/-- The number `2` is `1` in the Boolean semifield `ℕ ⧸ (1 ~ 2)`: its addition is idempotent. -/
private theorem one_add_one_quotient_ringConGen_one_two :
    (1 + 1 : (ringConGen fun m n : ℕ ↦ m = 1 ∧ n = 2).Quotient) = 1 := by
  have h : (ringConGen fun m n : ℕ ↦ m = 1 ∧ n = 2) 1 (1 + 1) :=
    RingCon.le_ringConGen _ _ ⟨rfl, rfl⟩
  rw [← RingCon.coe_one, ← RingCon.coe_add]
  exact ((RingCon.eq _).mpr h).symm

/-- The group completion of the Boolean semifield `ℕ ⧸ (1 ~ 2)` is trivial. -/
instance subsingleton_int_tensorProduct_quotient_ringConGen_one_two :
    Subsingleton (ℤ ⊗[ℕ] (ringConGen fun m n : ℕ ↦ m = 1 ∧ n = 2).Quotient) :=
  Algebra.TensorProduct.subsingleton_int_iff.mpr ⟨1, one_add_one_quotient_ringConGen_one_two⟩

variable {A : Type*} [Semiring A]

/-- The congruence on a semiring relating two elements when each of them, plus some element, is a
multiple of the other. Its quotient has idempotent addition, and the elements related to `0` are
those with an additive inverse. -/
private def archimedeanRingCon (A : Type*) [Semiring A] : RingCon A where
  r a b := (∃ (n : ℕ) (c : A), a + c = n • b) ∧ ∃ (n : ℕ) (c : A), b + c = n • a
  iseqv := by
    have trans {a b c : A} : (∃ (n : ℕ) (x : A), a + x = n • b) →
        (∃ (n : ℕ) (x : A), b + x = n • c) → ∃ (n : ℕ) (x : A), a + x = n • c := by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩
      exact ⟨n * m, x + n • y, by rw [← add_assoc, hx, ← nsmul_add, hy, mul_nsmul']⟩
    exact ⟨fun a ↦ ⟨⟨1, 0, by simp⟩, ⟨1, 0, by simp⟩⟩, And.symm,
      fun h h' ↦ ⟨trans h.1 h'.1, trans h'.2 h.2⟩⟩
  add' := by
    have add {a b c d : A} : (∃ (n : ℕ) (x : A), a + x = n • b) →
        (∃ (n : ℕ) (x : A), c + x = n • d) → ∃ (n : ℕ) (x : A), a + c + x = n • (b + d) := by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩
      refine ⟨n + m, x + y + (m • b + n • d), ?_⟩
      calc a + c + (x + y + (m • b + n • d))
        _ = (a + x) + (c + y) + (m • b + n • d) := by abel
        _ = (n + m) • (b + d) := by rw [hx, hy]; simp only [nsmul_add, add_nsmul]; abel
    intro _ _ _ _ h h'
    exact ⟨add h.1 h'.1, add h.2 h'.2⟩
  mul' := by
    have mul {a b c d : A} : (∃ (n : ℕ) (x : A), a + x = n • b) →
        (∃ (n : ℕ) (x : A), c + x = n • d) → ∃ (n : ℕ) (x : A), a * c + x = n • (b * d) := by
      rintro ⟨n, x, hx⟩ ⟨m, y, hy⟩
      refine ⟨n * m, a * y + x * (m • d), ?_⟩
      rw [← add_assoc, ← mul_add, hy, ← add_mul, hx, smul_mul_smul_comm]
    intro _ _ _ _ h h'
    exact ⟨mul h.1 h'.1, mul h.2 h'.2⟩

/-- **The Boolean semifield detects the semirings that are not rings**: its tensor product with a
semiring `A` is trivial exactly when every element of `A` has an additive inverse. -/
theorem subsingleton_quotient_ringConGen_one_two_tensorProduct_iff :
    Subsingleton ((ringConGen fun m n : ℕ ↦ m = 1 ∧ n = 2).Quotient ⊗[ℕ] A) ↔
      ∀ a : A, IsAddUnit a := by
  set c := ringConGen fun m n : ℕ ↦ m = 1 ∧ n = 2
  constructor
  · -- `A` maps to its quotient `D` by `archimedeanRingCon`, and so does `𝔹`, because `1 + 1 = 1`
    -- in `D`. So `D` is trivial and `1` is related to `0`.
    intro h a
    let D := (archimedeanRingCon A).Quotient
    have hD : c ≤ RingCon.ker (Nat.castRingHom D) := by
      refine RingCon.ringConGen_le.mpr ?_
      rintro _ _ ⟨rfl, rfl⟩
      have h12 : archimedeanRingCon A 1 (1 + 1) :=
        ⟨⟨1, 1, by simp⟩, ⟨2, 0, by simp [one_add_one_eq_two]⟩⟩
      simpa [RingCon.ker_apply, D, ← one_add_one_eq_two] using (RingCon.eq _).mpr h12
    have : Subsingleton D := (Algebra.TensorProduct.lift (c.lift _ hD).toNatAlgHom
      (archimedeanRingCon A).mk'.toNatAlgHom fun x y ↦ by
        obtain ⟨n, rfl⟩ := RingCon.mk'_surjective c x
        exact (Nat.cast_commute n _)).toRingHom.codomain_trivial
    obtain ⟨⟨n, x, hx⟩, -⟩ : archimedeanRingCon A 1 0 :=
      (RingCon.eq _).mp (Subsingleton.elim _ _)
    have h1 : IsAddUnit (1 : A) := .of_add_eq_zero x (by simpa using hx)
    simpa using h1.smul_left a
  · intro h
    have h1 : (1 : c.Quotient) ⊗ₜ[ℕ] (1 : A) + 1 ⊗ₜ 1 = 1 ⊗ₜ 1 := by
      rw [← TensorProduct.add_tmul, one_add_one_quotient_ringConGen_one_two]
    exact subsingleton_iff_zero_eq_one.mp (((h 1).tmul_left ℕ 1).add_eq_left.mp h1).symm

end Nat
