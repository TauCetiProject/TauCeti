/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.Relative
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
public import TauCeti.RingTheory.Idempotents.Combination
import Mathlib.Algebra.BigOperators.Pi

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
@[expose] def ArrowBimodule := (Σ a b : Q, a ⟶ b) → k

namespace ArrowBimodule

local notation "J" => Σ a b : Q, a ⟶ b
local notation "S" => Q → k
local notation "V" => ArrowBimodule k Q

instance [AddCommMonoid k] : AddCommMonoid V := inferInstanceAs (AddCommMonoid (J → k))
instance [AddCommGroup k] : AddCommGroup V := inferInstanceAs (AddCommGroup (J → k))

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

section Semiring

variable [CommSemiring k]

-- Tensor constructions use the coordinate module even over ℕ and ℤ.
instance (priority := 1100) : Module k V := inferInstanceAs (Module k (J → k))

-- Scalar notation uses the same action ahead of generic natural and integer scalar actions.
instance (priority := 1100) : SMul k V := (instModule k Q).toSMul

/-- Evaluate a vertex scalar at the target of every arrow. -/
def targetMap : S →+* (J → k) :=
  RingHom.pi fun a ↦ Pi.evalRingHom (fun _ : Q ↦ k) a.2.1

/-- Evaluate an opposite vertex scalar at the source of every arrow. -/
def sourceMap : Sᵐᵒᵖ →+* (J → k) :=
  RingHom.pi fun a ↦ (Pi.evalRingHom (fun _ : Q ↦ k) a.1).comp
    (RingEquiv.toOpposite S).symm.toRingHom

instance : Module S V := Module.compHom (J → k) (targetMap k Q)
instance : Module Sᵐᵒᵖ V := Module.compHom (J → k) (sourceMap k Q)
instance : IsScalarTower k S V := ⟨fun c s x ↦ funext fun a ↦ mul_assoc c (s a.2.1) (x a)⟩
instance : IsScalarTower k Sᵐᵒᵖ V :=
  ⟨fun c s x ↦ funext fun a ↦ mul_assoc c (s.unop a.1) (x a)⟩
instance : SMulCommClass S Sᵐᵒᵖ V :=
  ⟨fun s r x ↦ funext fun a ↦ mul_left_comm (s a.2.1) (r.unop a.1) (x a)⟩

/-- Coordinates of any arrow vector. -/
abbrev coord (x : V) (a : J) : k := x a

/-- The ground-semiring action scales each arrow coordinate. -/
@[simp] theorem coord_ground_smul (c : k) (x : V) (a : J) :
    coord k Q (c • x) a = c * coord k Q x a := (rfl)

/-- Left vertex scalars act on coordinates through the target vertex. -/
@[simp] theorem coord_smul (s : S) (x : V) (a : J) :
    coord k Q (s • x) a = s a.2.1 * coord k Q x a := (rfl)

/-- Right vertex scalars act on coordinates through the source vertex. -/
@[simp] theorem coord_op_smul (s : Sᵐᵒᵖ) (x : V) (a : J) :
    coord k Q (s • x) a = s.unop a.1 * coord k Q x a := (rfl)

/-- The unit vector at a single arrow. -/
def arrow (a : J) : V :=
  letI := Classical.decEq J
  Pi.single a 1

/-- Each arrow vector has exactly its indicated coordinate equal to one. -/
@[simp] theorem coord_arrow [DecidableEq (Σ a b : Q, a ⟶ b)] (a b : J) :
    coord k Q (arrow k Q a) b = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [coord, arrow, h]

/-- The left vertex action uses the arrow's target. -/
theorem smul_arrow (s : S) (a : J) : s • arrow k Q a = s a.2.1 • arrow k Q a := by
  refine funext fun b ↦ ?_
  calc
    coord k Q (s • arrow k Q a) b = s b.2.1 * coord k Q (arrow k Q a) b := coord_smul k Q _ _ _
    _ = s a.2.1 * coord k Q (arrow k Q a) b := by
      by_cases h : b = a
      · subst b
        rfl
      · simp [h]
    _ = coord k Q (s a.2.1 • arrow k Q a) b := (coord_ground_smul k Q _ _ _).symm

/-- The right vertex action uses the arrow's source. -/
theorem op_smul_arrow (s : S) (a : J) : op s • arrow k Q a = s a.1 • arrow k Q a := by
  refine funext fun b ↦ ?_
  calc
    coord k Q (op s • arrow k Q a) b = s b.1 * coord k Q (arrow k Q a) b :=
      coord_op_smul k Q (op s) _ _
    _ = s a.1 * coord k Q (arrow k Q a) b := by
      by_cases h : b = a <;> simp [h]
    _ = coord k Q (s a.1 • arrow k Q a) b := (coord_ground_smul k Q _ _ _).symm

/-- Each arrow vector is reconstructed by summing its coordinates along the arrow generators. -/
theorem sum_coord_smul_arrow [Fintype (Σ a b : Q, a ⟶ b)] (x : V) :
    ∑ a : J, coord k Q x a • arrow k Q a = x :=
  (pi_eq_sum_univ' (x : J → k)).symm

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

end Semiring

section Ring

variable [CommRing k]

local notation "A" => RelativeTensorAlgebra k S V

section FiniteArrows

variable [Finite Q] [Finite (Σ a b : Q, a ⟶ b)]

local notation "arrowMap" =>
  (Fintype.linearCombination k (fun a : J ↦ (ofArrow (Sigma.snd (Sigma.snd a)) : P)) : V →ₗ[k] P)

/-- Map a relative word to the product of its arrows in path multiplication order. -/
def toPathAlgebra : A →ₐ[k] P := by
  let f : V →ₗ[k] P := arrowMap
  have hf (x : V) : f x = ∑ a : J, coord k Q x a • (ofArrow a.2.2 : P) :=
    Fintype.linearCombination_apply k _ (x : J → k)
  refine RelativeTensorAlgebra.lift vertices f ?_ ?_
  · intro s x
    rw [hf, hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coord_smul, mul_smul_comm, vertices_mul_arrow, ← mul_smul, mul_comm]
  · intro s x
    rw [hf, hf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coord_op_smul, unop_op, smul_mul_assoc, arrow_mul_vertices, ← mul_smul, mul_comm]

/-- The map to the native path algebra sends generators to their arrows. -/
@[simp] theorem toPathAlgebra_ι (a : J) :
    toPathAlgebra k Q (RelativeTensorAlgebra.ι k S V (arrow k Q a)) = ofArrow a.2.2 := by
  unfold toPathAlgebra
  -- The lift's linear map is the finite coordinate combination, typed on the arrow bimodule.
  erw [RelativeTensorAlgebra.lift_ι_apply]
  rw [arrow]
  exact (Fintype.linearCombination_apply_single k (fun b : J ↦ (ofArrow b.2.2 : P)) a 1).trans
    (one_smul k _)

end FiniteArrows

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- The map to the native path algebra sums the vertex coefficients against the idempotents. -/
@[simp] theorem toPathAlgebra_base [Fintype Q] (s : S) :
    toPathAlgebra k Q (RelativeTensorAlgebra.base k S V s) =
      ∑ i : Q, s i • vertexIdempotent k i := by
  unfold toPathAlgebra
  -- The lift's linear map is the finite coordinate combination, typed on the arrow bimodule.
  erw [RelativeTensorAlgebra.lift_base]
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
def fromPathAlgebra : P →ₐ[k] A :=
  liftAlgHomOfArrows k (fun i ↦ b₀ (ε i)) vertexFamily
    (fun {i j} a ↦ gen (arrow k Q ⟨i, j, a⟩)) (target_gen k Q) (gen_source k Q)

/-- The stationary path at a vertex maps to the corresponding base idempotent. -/
@[simp] theorem fromPathAlgebra_vertex [d : DecidableEq Q] (i : Q) :
    fromPathAlgebra k Q (vertexIdempotent k i) = b₀ (ε i) := by
  have hd : d = Classical.decEq Q := Subsingleton.elim _ _
  subst d
  exact liftAlgHomOfArrows_vertexIdempotent k _ _ _ (target_gen k Q) (gen_source k Q) i

/-- An arrow maps to the corresponding free generator. -/
theorem fromPathAlgebra_arrow {i j : Q} (a : i ⟶ j) :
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

/-- The equivalence sends each relative generator to its native arrow. -/
@[simp] theorem pathAlgebraEquiv_ι (a : J) :
    pathAlgebraEquiv k Q (gen (arrow k Q a)) = ofArrow a.2.2 := toPathAlgebra_ι k Q a

end FiniteVertices

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- The equivalence sends a base element to the corresponding sum of vertex idempotents. -/
@[simp] theorem pathAlgebraEquiv_base [Fintype Q] (s : S) :
    pathAlgebraEquiv k Q (b₀ s) = ∑ i : Q, s i • vertexIdempotent k i :=
  toPathAlgebra_base k Q s

end Ring

end ArrowBimodule

end TauCeti.PathAlgebra
