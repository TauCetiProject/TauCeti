/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
public import TauCeti.RingTheory.Idempotents.Combination
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.Algebra.Group.Pi.Lemmas

/-
Adapted from stages 09 and 12 of the unpublished DGAInfinity-11.1-remaining-milestones
formalisation by The Tau Ceti contributors.
-/

/-!
# The path algebra as a tensor algebra over the vertex algebra

The coordinate bimodule of arrows has the target vertex on the left and the source
on the right. The universal properties of the relative tensor algebra and the path
algebra give inverse maps fixing each arrow and vertex idempotent.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.PathAlgebra

universe w u v

variable (k : Type w) (Q : Type u) [Quiver.{v} Q]

/-- The coordinate vectors on the arrows, with vertex actions through the two endpoints. -/
def ArrowBimodule := (Σ a b : Q, a ⟶ b) → k

namespace ArrowBimodule

local notation "J" => Σ a b : Q, a ⟶ b
local notation "S" => Q → k
local notation "V" => ArrowBimodule k Q

/-- Coordinates of any arrow vector. -/
def coord (x : V) (a : J) : k := x a

/-- The arrow vector with the given coordinates. -/
def ofCoord (f : J → k) : V := f

/-- Reading a coordinate of the constructed vector recovers the given coordinate. -/
@[simp] theorem coord_ofCoord (f : J → k) (a : J) : coord k Q (ofCoord k Q f) a = f a := (rfl)

/-- Constructing a vector from its coordinates recovers the original vector. -/
@[simp] theorem ofCoord_coord (x : V) : ofCoord k Q (coord k Q x) = x := (rfl)

instance [AddCommMonoid k] : AddCommMonoid V where
  __ := (inferInstanceAs (AddCommMonoid (J → k)) : AddCommMonoid V)
  nsmul := fun n x ↦ ofCoord k Q (fun a ↦ n • coord k Q x a)
  nsmul_zero := by intro x; funext a; exact zero_nsmul (x a)
  nsmul_succ := by intro n x; funext a; exact succ_nsmul (x a) n

instance [AddCommGroup k] : AddCommGroup V where
  __ := (inferInstanceAs (AddCommGroup (J → k)) : AddCommGroup V)
  zsmul := fun n x ↦ ofCoord k Q (fun a ↦ n • coord k Q x a)
  zsmul_zero' := by intro x; funext a; exact zero_zsmul (x a)
  zsmul_succ' := by
    intro n x
    funext a
    -- Write the successor cast as a sum to use scalar laws in k.
    change ((n : ℤ) + 1) • x a = (n : ℤ) • x a + x a
    rw [add_smul, one_smul]
  zsmul_neg' := by intro n x; funext a; exact neg_zsmul (x a) (Int.ofNat (n + 1))

local notation "P" => pathAlgebra k Q
local notation "ε" => (fun i : Q ↦ (Pi.single i (1 : k) : S))

/-- Classical equality for vertices. -/
local instance tensorDecidableEqVertices : DecidableEq Q := Classical.decEq Q
/-- Classical equality for arrows. -/
local instance tensorDecidableEqArrows : DecidableEq J := Classical.decEq J
/-- A finite enumeration of all arrows. -/
local instance tensorFintypeArrows [Finite (Σ a b : Q, a ⟶ b)] : Fintype J := Fintype.ofFinite J

/-- A finite enumeration for vertices. -/
local instance tensorFintypeVertices [Finite Q] : Fintype Q := Fintype.ofFinite Q

local notation "vertices" =>
  (CompleteOrthogonalIdempotents.linearCombinationAlgHom (R := k)
    (completeOrthogonalIdempotents_vertexIdempotent k Q))

variable {k Q} in
/-- Arrow vectors are equal when their coordinates agree on every arrow. -/
@[ext] theorem ext {x y : V} (h : ∀ a, coord k Q x a = coord k Q y a) : x = y :=
  funext h

/-- The zero arrow vector has every coordinate equal to zero. -/
@[simp] theorem coord_zero [AddCommMonoid k] (a : J) : coord k Q 0 a = 0 := (rfl)

/-- Addition of arrow vectors adds corresponding coordinates. -/
@[simp] theorem coord_add [AddCommMonoid k] (x y : V) (a : J) :
    coord k Q (x + y) a = coord k Q x a + coord k Q y a := (rfl)

/-- The coordinate of a finite sum is the sum of the corresponding coordinates. -/
@[simp] theorem coord_sum [AddCommMonoid k] {ι : Type*} (s : Finset ι) (f : ι → V) (a : J) :
    coord k Q (∑ i ∈ s, f i) a = ∑ i ∈ s, coord k Q (f i) a := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, coord_zero]
  | cons i s hi ih => simp only [Finset.sum_cons, coord_add, ih]

/-- Negation of an arrow vector negates each coordinate. -/
@[simp] theorem coord_neg [AddCommGroup k] (x : V) (a : J) :
    coord k Q (-x) a = -coord k Q x a := (rfl)

/-- Subtraction of arrow vectors subtracts corresponding coordinates. -/
@[simp] theorem coord_sub [AddCommGroup k] (x y : V) (a : J) :
    coord k Q (x - y) a = coord k Q x a - coord k Q y a := (rfl)

/-- The unit vector at a single arrow. -/
def arrow [Zero k] [One k] (a : J) : V :=
  letI := Classical.decEq J
  Pi.single a 1

/-- Each arrow vector has exactly its indicated coordinate equal to one. -/
@[simp] theorem coord_arrow [Zero k] [One k] [DecidableEq (Σ a b : Q, a ⟶ b)] (a b : J) :
    coord k Q (arrow k Q a) b = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [coord, arrow, h]

section Semiring

variable [Semiring k]

-- Use the same coordinatewise formula as the canonical natural and integer actions.
instance (priority := 1100) : Module k V where
  smul := fun r x ↦ ofCoord k Q (fun a ↦ r • coord k Q x a)
  one_smul := by intro x; funext a; exact one_smul k (x a)
  mul_smul := by intro r s x; funext a; exact mul_smul r s (x a)
  smul_zero := by intro r; funext _; exact smul_zero r
  smul_add := by intro r x y; funext a; exact smul_add r (x a) (y a)
  zero_smul := by intro x; funext a; exact zero_smul k (x a)
  add_smul := by intro r s x; funext a; exact add_smul r s (x a)

/-- The linear equivalence between the arrow bimodule and its coordinate functions. -/
def coordEquiv : V ≃ₗ[k] (J → k) := LinearEquiv.refl k (J → k)

/-- The forward coordinate equivalence evaluates to the corresponding coordinate. -/
@[simp] theorem coordEquiv_apply (x : V) (a : J) :
    coordEquiv k Q x a = coord k Q x a := (rfl)

/-- The inverse coordinate equivalence gives a vector with the specified coordinates. -/
@[simp] theorem coord_coordEquiv_symm (f : J → k) (a : J) :
    coord k Q ((coordEquiv k Q).symm f) a = f a := (rfl)

/-- The ground-semiring action scales each arrow coordinate. -/
@[simp] theorem coord_ground_smul (c : k) (x : V) (a : J) :
    coord k Q (c • x) a = c * coord k Q x a := (rfl)

/-- Each arrow vector is reconstructed by summing its coordinates along the arrow generators. -/
theorem sum_coord_smul_arrow [Fintype (Σ a b : Q, a ⟶ b)] (x : V) :
    ∑ a : J, coord k Q x a • arrow k Q a = x := by
  apply ArrowBimodule.ext
  intro b
  simp only [coord_sum, coord_ground_smul, coord_arrow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

instance : Module S V :=
  letI : Module S (J → k) := Module.compHom (J → k) <|
    RingHom.pi fun a : J ↦ Pi.evalRingHom (fun _ : Q ↦ k) a.2.1
  inferInstanceAs (Module S (J → k))

instance : IsScalarTower k S V := ⟨fun c s x ↦ funext fun a ↦ mul_assoc c (s a.2.1) (x a)⟩

/-- Left vertex scalars act on coordinates through the target vertex. -/
@[simp] theorem coord_smul (s : S) (x : V) (a : J) :
    coord k Q (s • x) a = s a.2.1 * coord k Q x a := (rfl)

/-- The left vertex action uses the arrow's target. -/
@[simp] theorem smul_arrow (s : S) (a : J) : s • arrow k Q a = s a.2.1 • arrow k Q a := by
  refine ArrowBimodule.ext fun b ↦ ?_
  calc
    coord k Q (s • arrow k Q a) b = s b.2.1 * coord k Q (arrow k Q a) b := coord_smul k Q _ _ _
    _ = s a.2.1 * coord k Q (arrow k Q a) b := by
      by_cases h : b = a
      · subst b
        rfl
      · simp [h]
    _ = coord k Q (s a.2.1 • arrow k Q a) b := (coord_ground_smul k Q _ _ _).symm

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- Map a coordinate vector to the corresponding linear combination of native arrows. -/
def arrowToPathAlgebra : V →ₗ[k] P :=
  (Fintype.linearCombination k (fun a : J ↦ (ofArrow a.2.2 : P))).comp
    (coordEquiv k Q).toLinearMap

/-- The arrow-to-path linear map sums the arrow terms using any finite enumeration. -/
theorem arrowToPathAlgebra_apply [Fintype (Σ a b : Q, a ⟶ b)] (x : V) :
    arrowToPathAlgebra k Q x = ∑ a : J, coord k Q x a • (ofArrow a.2.2 : P) := by
  let _ : Fintype J := tensorFintypeArrows Q
  simp only [arrowToPathAlgebra, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Fintype.linearCombination_apply, coordEquiv_apply]
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- The arrow-to-path linear map sends a unit vector to its native arrow. -/
@[simp] theorem arrowToPathAlgebra_arrow (a : J) :
    arrowToPathAlgebra k Q (arrow k Q a) = ofArrow a.2.2 := by
  have h : coordEquiv k Q (arrow k Q a) = Pi.single a 1 := by
    funext b
    by_cases hb : b = a <;> simp [hb]
  rw [arrowToPathAlgebra, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Fintype.linearCombination_apply_single, one_smul]

end Semiring

section CommSemiring

variable [CommSemiring k]

instance : Module Sᵐᵒᵖ V :=
  letI : Module Sᵐᵒᵖ (J → k) := Module.compHom (J → k) <|
    RingHom.pi fun a : J ↦ (Pi.evalRingHom (fun _ : Q ↦ k) a.1).comp
      (RingEquiv.toOpposite S).symm.toRingHom
  inferInstanceAs (Module Sᵐᵒᵖ (J → k))

instance : IsScalarTower k Sᵐᵒᵖ V :=
  ⟨fun c s x ↦ funext fun a ↦ mul_assoc c (s.unop a.1) (x a)⟩
instance : SMulCommClass S Sᵐᵒᵖ V :=
  ⟨fun s r x ↦ funext fun a ↦ mul_left_comm (s a.2.1) (r.unop a.1) (x a)⟩

/-- Right vertex scalars act on coordinates through the source vertex. -/
@[simp] theorem coord_op_smul (s : Sᵐᵒᵖ) (x : V) (a : J) :
    coord k Q (s • x) a = s.unop a.1 * coord k Q x a := (rfl)

/-- The right vertex action uses the arrow's source. -/
@[simp] theorem op_smul_arrow (s : S) (a : J) : op s • arrow k Q a = s a.1 • arrow k Q a := by
  refine ArrowBimodule.ext fun b ↦ ?_
  calc
    coord k Q (op s • arrow k Q a) b = s b.1 * coord k Q (arrow k Q a) b :=
      coord_op_smul k Q (op s) _ _
    _ = s a.1 * coord k Q (arrow k Q a) b := by
      by_cases h : b = a <;> simp [h]
    _ = coord k Q (s a.1 • arrow k Q a) b := (coord_ground_smul k Q _ _ _).symm

variable [Finite Q]

private theorem vertices_mul_arrow (s : S) (a : J) :
    vertices s * ofArrow a.2.2 = s a.2.1 • ofArrow a.2.2 := by
  rw [CompleteOrthogonalIdempotents.linearCombinationAlgHom_apply]
  rw [Finset.sum_mul, Finset.sum_eq_single a.2.1]
  · rw [smul_mul_assoc, vertexIdempotent_mul_ofArrow_self]
  · intro j _ hj
    rw [smul_mul_assoc, ofArrow_eq_ofPath,
      vertexIdempotent_mul_ofPath_of_ne ⟨a.1, a.2.1, a.2.2.toPath⟩ hj, smul_zero]
  · simp

private theorem arrow_mul_vertices (s : S) (a : J) :
    ofArrow a.2.2 * vertices s = s a.1 • ofArrow a.2.2 := by
  rw [CompleteOrthogonalIdempotents.linearCombinationAlgHom_apply]
  rw [Finset.mul_sum, Finset.sum_eq_single a.1]
  · rw [mul_smul_comm, ofArrow_mul_vertexIdempotent_self]
  · intro j _ hj
    rw [mul_smul_comm, ofArrow_eq_ofPath,
      ofPath_mul_vertexIdempotent_of_ne ⟨a.1, a.2.1, a.2.2.toPath⟩ hj, smul_zero]
  · simp

end CommSemiring

section Ring

variable [CommRing k]

local notation "A" => RelativeTensorAlgebra k S V

section FiniteArrows

variable [Finite Q] [Finite (Σ a b : Q, a ⟶ b)]

/-- Map a relative word to the product of its arrows in path multiplication order. -/
private def toPathAlgebra : A →ₐ[k] P := by
  refine RelativeTensorAlgebra.lift vertices (arrowToPathAlgebra k Q) ?_ ?_
  · intro s x
    rw [arrowToPathAlgebra_apply, arrowToPathAlgebra_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coord_smul, mul_smul_comm, vertices_mul_arrow, ← mul_smul, mul_comm]
  · intro s x
    rw [arrowToPathAlgebra_apply, arrowToPathAlgebra_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coord_op_smul, unop_op, smul_mul_assoc, arrow_mul_vertices, ← mul_smul, mul_comm]

/-- The map to the native path algebra sends any degree-one element to its arrow combination. -/
@[simp] private theorem toPathAlgebra_ι_apply (x : V) :
    toPathAlgebra k Q (RelativeTensorAlgebra.ι k S V x) = arrowToPathAlgebra k Q x := by
  rw [toPathAlgebra, RelativeTensorAlgebra.lift_ι_apply]

/-- The map to the native path algebra sends each generator to its arrow. -/
private theorem toPathAlgebra_ι (a : J) :
    toPathAlgebra k Q (RelativeTensorAlgebra.ι k S V (arrow k Q a)) = ofArrow a.2.2 := by
  rw [toPathAlgebra_ι_apply, arrowToPathAlgebra_arrow]

end FiniteArrows

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- The map to the native path algebra sums the vertex coefficients against the idempotents. -/
@[simp] private theorem toPathAlgebra_base [Fintype Q] (s : S) :
    toPathAlgebra k Q (RelativeTensorAlgebra.base k S V s) =
      ∑ i : Q, s i • vertexIdempotent k i := by
  rw [toPathAlgebra, RelativeTensorAlgebra.lift_base]
  let _ : Fintype Q := tensorFintypeVertices Q
  rw [CompleteOrthogonalIdempotents.linearCombinationAlgHom_apply]
  exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

local notation "b₀" => RelativeTensorAlgebra.base k S V
local notation "gen" => RelativeTensorAlgebra.ι k S V

local notation "vertexFamily" =>
  (CompleteOrthogonalIdempotents.map (AlgHom.toRingHom b₀)
    (CompleteOrthogonalIdempotents.single (R := fun _ : Q ↦ k)))

private theorem target_gen {i j : Q} (a : i ⟶ j) :
    b₀ (ε j) * gen (arrow k Q ⟨i, j, a⟩) = gen (arrow k Q ⟨i, j, a⟩) := by
  rw [← RelativeTensorAlgebra.ι_smul, smul_arrow]
  simp

private theorem gen_source {i j : Q} (a : i ⟶ j) :
    gen (arrow k Q ⟨i, j, a⟩) * b₀ (ε i) = gen (arrow k Q ⟨i, j, a⟩) := by
  rw [← RelativeTensorAlgebra.ι_op_smul, op_smul_arrow]
  simp

section FiniteVertices

variable [Finite Q]

/-- Send each arrow and each vertex of the path algebra to its tensor-algebra generator. -/
private def fromPathAlgebra : P →ₐ[k] A :=
  liftAlgHomOfArrows k (fun i ↦ b₀ (ε i)) vertexFamily
    (fun {i j} a ↦ gen (arrow k Q ⟨i, j, a⟩)) (target_gen k Q) (gen_source k Q)

/-- The stationary path at a vertex maps to the corresponding base idempotent. -/
@[simp] private theorem fromPathAlgebra_vertex [d : DecidableEq Q] (i : Q) :
    fromPathAlgebra k Q (vertexIdempotent k i) = b₀ (ε i) := by
  simp only [Pi.single_decidableEq]
  exact liftAlgHomOfArrows_vertexIdempotent k _ _ _ (target_gen k Q) (gen_source k Q) i

/-- An arrow maps to the corresponding free generator. -/
private theorem fromPathAlgebra_arrow {i j : Q} (a : i ⟶ j) :
    fromPathAlgebra k Q (ofArrow a) = gen (arrow k Q ⟨i, j, a⟩) := by
  rw [ofArrow_eq_ofPath]
  exact liftAlgHomOfArrows_ofPath_toPath k _ _ _ (target_gen k Q) (gen_source k Q) a

variable [Finite (Σ a b : Q, a ⟶ b)]

/-- The actual finite-quiver path algebra is the relative tensor algebra of its arrows. -/
def pathAlgebraEquiv : A ≃ₐ[k] P := by
  apply AlgEquiv.ofAlgHom (toPathAlgebra k Q) (fromPathAlgebra k Q)
  · apply algHom_ext_vertexIdempotent_ofArrow k
    · intro i
      simp
    · intro i j a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPathAlgebra_arrow, toPathAlgebra_ι]
  · apply RelativeTensorAlgebra.hom_ext
    · apply AlgHom.ext
      intro s
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toPathAlgebra_base]
      rw [map_sum]
      simp only [map_smul, fromPathAlgebra_vertex]
      simp_rw [← map_smul]
      rw [← map_sum]
      apply congrArg
      exact (pi_eq_sum_univ' s).symm
    · apply LinearMap.ext
      intro x
      rw [← sum_coord_smul_arrow k Q x]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_sum, map_smul,
        AlgHom.comp_apply, AlgHom.id_apply, toPathAlgebra_ι, fromPathAlgebra_arrow]

/-- The equivalence sends any degree-one element to its native arrow combination. -/
@[simp] theorem pathAlgebraEquiv_ι_apply (x : V) :
    pathAlgebraEquiv k Q (gen x) = arrowToPathAlgebra k Q x := toPathAlgebra_ι_apply k Q x

/-- The equivalence sends each relative generator to its native arrow. -/
theorem pathAlgebraEquiv_ι (a : J) :
    pathAlgebraEquiv k Q (gen (arrow k Q a)) = ofArrow a.2.2 := toPathAlgebra_ι k Q a

-- Simplify before ofArrow_eq_ofPath expands a native arrow.
/-- The inverse equivalence sends each native arrow to its relative generator. -/
@[simp↓] theorem pathAlgebraEquiv_symm_ofArrow {i j : Q} (a : i ⟶ j) :
    (pathAlgebraEquiv k Q).symm (ofArrow a) = gen (arrow k Q ⟨i, j, a⟩) :=
  fromPathAlgebra_arrow k Q a

/-- The inverse equivalence sends a native vertex idempotent to its base idempotent. -/
@[simp] theorem pathAlgebraEquiv_symm_vertexIdempotent [DecidableEq Q] (i : Q) :
    (pathAlgebraEquiv k Q).symm (vertexIdempotent k i) = b₀ (ε i) :=
  fromPathAlgebra_vertex k Q i

/-- The equivalence sends a single base coefficient to its native vertex idempotent. -/
@[simp↓] theorem pathAlgebraEquiv_base_single [DecidableEq Q] (i : Q) :
    pathAlgebraEquiv k Q (b₀ (ε i)) = vertexIdempotent k i := by
  rw [← pathAlgebraEquiv_symm_vertexIdempotent k Q i, AlgEquiv.apply_symm_apply]

end FiniteVertices

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- The equivalence sends a base element to the corresponding sum of vertex idempotents. -/
@[simp] theorem pathAlgebraEquiv_base [Fintype Q] (s : S) :
    pathAlgebraEquiv k Q (b₀ s) = ∑ i : Q, s i • vertexIdempotent k i :=
  toPathAlgebra_base k Q s

end Ring

end ArrowBimodule

end TauCeti.PathAlgebra
