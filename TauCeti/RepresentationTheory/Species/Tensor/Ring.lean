/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Idempotents
public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Embedding
public import TauCeti.RepresentationTheory.Species.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Ring.Pi

/-!
# The tensor ring of a species

For a species `S`, take the direct sum of its arrows as a bimodule over the product
of the vertex rings. The target acts on the left and the source on the right, so a
left module over the tensor ring has arrows acting from source to target.

We use `TauCeti.RelativeTensorAlgebra` over the integers. This requires neither a
common field nor a choice of ordering. For finitely many vertices the vertex
idempotents form a complete orthogonal family. Ring maps are then determined by
their values on each vertex and each arrow. For any vertex set, `TensorRing.induction_on`
reduces elementwise proofs to the full coefficient product, the individual arrows,
addition and multiplication. The map `TensorRing.lift` extends a ring map on that
product and a compatible additive map for each arrow.

## Reference

J. Lemay, *Valued Graphs and the Representation Theory of Lie Algebras*,
Definition 4.5 (arXiv:1109.2107v1, Definition 3.5), in source–target order.
-/

public noncomputable section

open DirectSum MulOpposite

namespace TauCeti.Species

universe u v w

variable {ι : Type v} (S : Species.{u} ι)

/-- The total arrow bimodule, indexed by source and target. -/
abbrev ArrowSum := ⨁ p : ι × ι, S.M p.1 p.2

-- As for `PiBimodule.vertexComponent`, pull the actions back along the two projections.
/-- The vertex ring acts on the left through evaluation at the target. -/
instance (i j : ι) : Module (∀ i, S.D i) (S.M i j) :=
  Module.compHom (S.M i j) (Pi.evalRingHom S.D j)

/-- The vertex ring acts on the right through evaluation at the source. -/
instance (i j : ι) : Module (∀ i, S.D i)ᵐᵒᵖ (S.M i j) :=
  Module.compHom (S.M i j) (Pi.evalRingHom S.D i).op

/-- The vertex ring actions commute by the bimodule law on each arrow. -/
instance (i j : ι) : SMulCommClass (∀ i, S.D i) (∀ i, S.D i)ᵐᵒᵖ (S.M i j) where
  smul_comm a b x := smul_comm (a j) (op (b.unop i)) x

@[simp]
theorem smul_arrowComponent (i j : ι) (s : ∀ i, S.D i) (x : S.M i j) :
    s • x = s j • x := (rfl)

@[simp]
theorem op_smul_arrowComponent (i j : ι) (s : (∀ i, S.D i)ᵐᵒᵖ) (x : S.M i j) :
    s • x = op (s.unop i) • x := (rfl)

/-- The relative tensor algebra of the total arrow bimodule over the vertex ring. -/
abbrev TensorRing := RelativeTensorAlgebra ℤ (∀ i, S.D i) S.ArrowSum

/-- All vertex coefficients together give a unital map. -/
def base : (∀ i, S.D i) →+* S.TensorRing :=
  (RelativeTensorAlgebra.base ℤ (∀ i, S.D i) S.ArrowSum).toRingHom

/-- Inclusion of the coefficients at a single vertex. Its unit maps to the vertex idempotent. -/
def coefficient (i : ι) : S.D i →ₙ+* S.TensorRing := by
  classical
  exact S.base.toNonUnitalRingHom.comp (NonUnitalRingHom.single S.D i)

/-- The additive inclusion of the arrow from `i` to `j` in tensor length one. -/
def arrow (i j : ι) : S.M i j →+ S.TensorRing := by
  classical
  exact (RelativeTensorAlgebra.ι ℤ (∀ i, S.D i) S.ArrowSum).toAddMonoidHom.comp
    (DirectSum.of (fun p : ι × ι ↦ S.M p.1 p.2) (i, j))

/-- The structural map of the relative tensor algebra is the vertex ring map. -/
@[simp]
theorem relativeBase_apply (s : ∀ i, S.D i) :
    RelativeTensorAlgebra.base ℤ (∀ i, S.D i) S.ArrowSum s = S.base s := (rfl)

-- Matching on the dependent summand can miss concrete pairs in the simp index.
/-- A generator supported on one summand is the corresponding arrow. -/
@[simp]
theorem ι_of [DecidableEq (ι × ι)] (i j : ι) (x : S.M i j) :
    RelativeTensorAlgebra.ι ℤ (∀ i, S.D i) S.ArrowSum
      (no_index (DirectSum.of (fun p : ι × ι ↦ S.M p.1 p.2) (i, j) x)) = S.arrow i j x := by
  simp only [arrow, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  congr!

/-- The entire product of vertex rings embeds in the tensor ring. -/
theorem base_injective : Function.Injective S.base :=
  RelativeTensorAlgebra.base_injective ℤ (∀ i, S.D i) S.ArrowSum

@[simp]
theorem base_single [DecidableEq ι] (i : ι) (d : S.D i) :
    S.base (Pi.single i d) = S.coefficient i d := by
  unfold coefficient
  simp only [NonUnitalRingHom.comp_apply, NonUnitalRingHom.coe_single]
  congr!

/-- Each vertex ring embeds in the corresponding corner. -/
theorem coefficient_injective (i : ι) : Function.Injective (S.coefficient i) := by
  classical
  intro x y h
  rw [← base_single, ← base_single] at h
  exact Pi.single_injective i (S.base_injective h)

/-- Each arrow bimodule embeds in tensor length one. -/
theorem arrow_injective (i j : ι) : Function.Injective (S.arrow i j) := by
  classical
  exact (RelativeTensorAlgebra.ι_injective ℤ (∀ i, S.D i) S.ArrowSum).comp
    (DirectSum.of_injective (β := fun p : ι × ι ↦ S.M p.1 p.2) (i, j))

/-- Multiplication on the left reads the coefficient at the target. -/
@[simp]
theorem base_mul_arrow (s : ∀ i, S.D i) (i j : ι) (x : S.M i j) :
    S.base s * S.arrow i j x = S.arrow i j (s j • x) := by
  classical
  rw [← relativeBase_apply, ← ι_of, ← RelativeTensorAlgebra.ι_smul, ← DirectSum.of_smul,
    smul_arrowComponent, ι_of]

/-- Multiplication on the right reads the coefficient at the source. -/
@[simp]
theorem arrow_mul_base (s : ∀ i, S.D i) (i j : ι) (x : S.M i j) :
    S.arrow i j x * S.base s = S.arrow i j (op (s i) • x) := by
  classical
  rw [← relativeBase_apply, ← ι_of, ← RelativeTensorAlgebra.ι_op_smul, ← DirectSum.of_smul,
    op_smul_arrowComponent, unop_op, ι_of]

@[simp]
theorem base_mul_coefficient (s : ∀ i, S.D i) (i : ι) (d : S.D i) :
    S.base s * S.coefficient i d = S.coefficient i (s i * d) := by
  classical
  rw [← base_single, ← map_mul, ← Pi.single_mul_right, base_single]

@[simp]
theorem coefficient_mul_base (s : ∀ i, S.D i) (i : ι) (d : S.D i) :
    S.coefficient i d * S.base s = S.coefficient i (d * s i) := by
  classical
  rw [← base_single, ← map_mul, ← Pi.single_mul_left, base_single]

@[simp]
theorem coefficient_mul_coefficient_of_ne {i j : ι} (h : i ≠ j) (d : S.D i) (e : S.D j) :
    S.coefficient i d * S.coefficient j e = 0 := by
  classical
  rw [← base_single, ← base_single, ← map_mul, Pi.single_mul_single_of_ne h, map_zero]

@[simp]
theorem coefficient_mul_arrow (i j : ι) (d : S.D j) (x : S.M i j) :
    S.coefficient j d * S.arrow i j x = S.arrow i j (d • x) := by
  classical
  rw [← base_single, base_mul_arrow, Pi.single_eq_same]

@[simp]
theorem arrow_mul_coefficient (i j : ι) (d : S.D i) (x : S.M i j) :
    S.arrow i j x * S.coefficient i d = S.arrow i j (op d • x) := by
  classical
  rw [← base_single, arrow_mul_base, Pi.single_eq_same]

@[simp]
theorem coefficient_mul_arrow_of_ne {i j k : ι} (h : k ≠ j) (d : S.D k) (x : S.M i j) :
    S.coefficient k d * S.arrow i j x = 0 := by
  classical
  rw [← base_single, base_mul_arrow, Pi.single_eq_of_ne h.symm, zero_smul, map_zero]

@[simp]
theorem arrow_mul_coefficient_of_ne {i j k : ι} (h : k ≠ i) (d : S.D k) (x : S.M i j) :
    S.arrow i j x * S.coefficient k d = 0 := by
  classical
  rw [← base_single, arrow_mul_base, Pi.single_eq_of_ne h.symm, op_zero, zero_smul, map_zero]

/-- Products vanish unless the target on the right is the source on the left. -/
@[simp]
theorem arrow_mul_arrow_of_ne {i j k l : ι} (h : i ≠ l) (x : S.M i j) (y : S.M k l) :
    S.arrow i j x * S.arrow k l y = 0 := by
  have hx : S.arrow i j x * S.coefficient i 1 = S.arrow i j x := by simp
  rw [← hx, mul_assoc, coefficient_mul_arrow_of_ne S h, mul_zero]

/-- Decompose the coefficient of a finite species into its vertex terms. -/
theorem sum_coefficient [Fintype ι] (s : ∀ i, S.D i) :
    ∑ i, S.coefficient i (s i) = S.base s := by
  classical
  simpa only [map_sum, base_single] using congrArg S.base (Finset.univ_sum_single s)

/-- The vertex units form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents [Fintype ι] :
    CompleteOrthogonalIdempotents (fun i ↦ S.coefficient i 1) := by
  classical
  simpa only [Function.comp_def, base_single] using
    (CompleteOrthogonalIdempotents.single S.D).map S.base

/-- The vertex idempotents of a finite species sum to the identity. -/
@[simp]
theorem sum_coefficient_one [Fintype ι] : ∑ i, S.coefficient i 1 = 1 :=
  S.completeOrthogonalIdempotents.complete

namespace TensorRing

/-- To prove a property of all elements of the tensor ring, check it on the full
coefficient product and each arrow and show it is preserved by addition and
multiplication. No finiteness assumption on the vertex set is required. -/
@[elab_as_elim]
theorem induction_on {motive : S.TensorRing → Prop} (x : S.TensorRing)
    (base : ∀ s, motive (S.base s)) (arrow : ∀ i j y, motive (S.arrow i j y))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (mul : ∀ a b, motive a → motive b → motive (a * b)) : motive x := by
  classical
  have h := RelativeTensorAlgebra.adjoin_range_base_union_range_ι ℤ (∀ i, S.D i) S.ArrowSum
  refine Algebra.adjoin_induction (p := fun y _ ↦ motive y) ?_ ?_
    (fun a b _ _ ↦ add a b) (fun a b _ _ ↦ mul a b) (h.ge (Algebra.mem_top (x := x)))
  · rintro _ (⟨s, rfl⟩ | ⟨v, rfl⟩)
    · rw [relativeBase_apply]
      exact base s
    induction v using DirectSum.induction_on with
    | zero => simpa only [map_zero] using base 0
    | of p y =>
      obtain ⟨i, j⟩ := p
      rw [ι_of]
      exact arrow i j y
    | add a b ha hb =>
      rw [map_add]
      exact add _ _ ha hb
  · intro r
    rw [← (RelativeTensorAlgebra.base ℤ (∀ i, S.D i) S.ArrowSum).commutes, relativeBase_apply]
    exact base _

/-- An additive map of modules is linear over the tensor ring if it commutes with the vertex
coefficients and with every arrow. -/
theorem map_smul_of_generators {N N' : Type*} [AddCommMonoid N] [Module S.TensorRing N]
    [AddCommMonoid N'] [Module S.TensorRing N'] (f : N →+ N')
    (hb : ∀ s x, f (S.base s • x) = S.base s • f x)
    (ha : ∀ i j m x, f (S.arrow i j m • x) = S.arrow i j m • f x) (r : S.TensorRing) (x : N) :
    f (r • x) = r • f x := by
  induction r using induction_on S generalizing x with
  | base s => exact hb s x
  | arrow i j m => exact ha i j m x
  | add a b iha ihb => rw [add_smul, map_add, iha, ihb, add_smul]
  | mul a b iha ihb => rw [mul_smul, iha, ihb, mul_smul]

variable {R : Type w}

section

variable [NonAssocSemiring R]

/-- A map out of the tensor ring is determined by the vertex ring and the individual arrows. -/
@[ext]
theorem hom_ext {f g : S.TensorRing →+* R}
    (hb : ∀ s, f (S.base s) = g (S.base s))
    (ha : ∀ i j x, f (S.arrow i j x) = g (S.arrow i j x)) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  induction x using induction_on S with
  | base s => exact hb s
  | arrow i j y => exact ha i j y
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-- For finite species one may instead compare the maps on each vertex separately. -/
theorem hom_ext_of_finite [Finite ι] {f g : S.TensorRing →+* R}
    (hc : ∀ i d, f (S.coefficient i d) = g (S.coefficient i d))
    (ha : ∀ i j x, f (S.arrow i j x) = g (S.arrow i j x)) : f = g := by
  let := Fintype.ofFinite ι
  refine hom_ext S (fun s ↦ ?_) ha
  rw [← sum_coefficient, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hc i (s i)

end

variable [Ring R]

variable (f : (∀ i, S.D i) →+* R) (g : ∀ i j, S.M i j →+ R)
  (hl : ∀ (s : ∀ i, S.D i) i j x, g i j (s j • x) = f s * g i j x)
  (hr : ∀ (s : ∀ i, S.D i) i j x, g i j (op (s i) • x) = g i j x * f s)

/-- Extend a map on the vertex ring and additive maps on the arrows respecting both
endpoint actions to a unital ring map. -/
def lift : S.TensorRing →+* R := by
  classical
  -- Use the pointwise algebra structure on the product of the vertex rings.
  refine (RelativeTensorAlgebra.lift (V := S.ArrowSum) f.toIntAlgHom'
    (DirectSum.toAddMonoid fun p : ι × ι ↦ g p.1 p.2).toIntLinearMap ?_ ?_).toRingHom
  all_goals
    intro s x
    rw [RingHom.toIntAlgHom'_apply]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p x =>
      rw [← DirectSum.of_smul]
      simp only [smul_arrowComponent, op_smul_arrowComponent, unop_op,
        AddMonoidHom.coe_toIntLinearMap, DirectSum.toAddMonoid_of, hl, hr]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add, add_mul]

@[simp]
theorem lift_base (s : ∀ i, S.D i) : lift S f g hl hr (S.base s) = f s := by
  rw [← relativeBase_apply, lift, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RelativeTensorAlgebra.lift_base, RingHom.toIntAlgHom'_apply]

@[simp]
theorem lift_arrow (i j : ι) (x : S.M i j) :
    lift S f g hl hr (S.arrow i j x) = g i j x := by
  classical
  rw [← ι_of, lift, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RelativeTensorAlgebra.lift_ι_apply, AddMonoidHom.coe_toIntLinearMap, DirectSum.toAddMonoid_of]

@[simp]
theorem lift_coefficient [DecidableEq ι] (i : ι) (d : S.D i) :
    lift S f g hl hr (S.coefficient i d) = f (Pi.single i d) := by
  rw [← base_single, lift_base]

include hl hr in
/-- The extension is unique with its prescribed values on coefficients and arrows. -/
theorem existsUnique_lift :
    ∃! F : S.TensorRing →+* R,
      (∀ s, F (S.base s) = f s) ∧ ∀ i j x, F (S.arrow i j x) = g i j x := by
  refine ⟨lift S f g hl hr, ⟨lift_base S f g hl hr, lift_arrow S f g hl hr⟩, ?_⟩
  rintro F ⟨hb, ha⟩
  apply hom_ext S
  · intro s
    rw [hb, lift_base]
  · intro i j x
    rw [ha, lift_arrow]

/-- The augmentation projects to the vertex ring by killing all arrows. -/
def augmentation : S.TensorRing →+* ∀ i, S.D i :=
  (RelativeTensorAlgebra.augmentation ℤ (∀ i, S.D i) S.ArrowSum).toRingHom

@[simp]
theorem augmentation_base (s : ∀ i, S.D i) : augmentation S (S.base s) = s := by
  rw [← relativeBase_apply, augmentation, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RelativeTensorAlgebra.augmentation_base]

@[simp]
theorem augmentation_arrow (i j : ι) (x : S.M i j) :
    augmentation S (S.arrow i j x) = 0 := by
  classical
  rw [← ι_of, augmentation, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RelativeTensorAlgebra.augmentation_ι]

@[simp]
theorem augmentation_coefficient [DecidableEq ι] (i : ι) (d : S.D i) :
    augmentation S (S.coefficient i d) = Pi.single i d := by
  rw [← base_single, augmentation_base]

section

variable [∀ i j, Subsingleton (S.M i j)]

/-- If all arrow bimodules vanish, augmentation identifies the tensor ring with
the product of the vertex rings. The inverse is `S.base`. -/
def equivOfZeroArrows : S.TensorRing ≃+* ∀ i, S.D i :=
  (RelativeTensorAlgebra.equivOfSubsingleton ℤ (∀ i, S.D i) S.ArrowSum).toRingEquiv

@[simp]
theorem equivOfZeroArrows_apply (x : S.TensorRing) :
    equivOfZeroArrows S x = augmentation S x := by
  rw [equivOfZeroArrows, AlgEquiv.coe_toRingEquiv, RelativeTensorAlgebra.equivOfSubsingleton_apply,
    augmentation, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

@[simp]
theorem equivOfZeroArrows_symm_apply (s : ∀ i, S.D i) :
    (equivOfZeroArrows S).symm s = S.base s := by
  rw [equivOfZeroArrows, AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv,
    RelativeTensorAlgebra.equivOfSubsingleton_symm_apply, relativeBase_apply]

@[simp]
theorem base_augmentation (x : S.TensorRing) : S.base (augmentation S x) = x := by
  simpa only [equivOfZeroArrows_apply, equivOfZeroArrows_symm_apply] using
    (equivOfZeroArrows S).symm_apply_apply x

end

end TensorRing

end TauCeti.Species
