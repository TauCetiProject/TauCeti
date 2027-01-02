/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.Unique
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Continuous equivalences of unitary matrices

Over any star semiring `α` with a topology:
* reindexing rows and columns along an equivalence `e : m ≃ n` induces a multiplicative
  homeomorphism `Matrix.unitaryReindexContinuousMulEquiv` between `unitary (Matrix m m α)` and
  `unitary (Matrix n n α)`, which restricts over a commutative star ring to the multiplicative
  homeomorphism `Matrix.specialUnitaryReindexContinuousMulEquiv` between the special unitary groups;
* for a singleton index type `m` (`[Unique m]`), reading off the unique entry via
  `Matrix.uniqueStarRingEquiv` induces a multiplicative homeomorphism
  `Matrix.unitaryUniqueContinuousMulEquiv` between `unitary (Matrix m m α)` and `unitary α`.

No compatibility of the topology with the operations of `α` is assumed. When addition,
multiplication and star are continuous, these groups are topological groups and the maps are
isomorphisms of topological groups.

Over a commutative star semiring with continuous addition and multiplication, conjugation by a fixed
unitary matrix and by its inverse are continuous for the entrywise topology, giving a continuous
linear equivalence on the matrix space. With a continuous star, conjugation is also
jointly continuous in the unitary and the matrix
(`Matrix.UnitaryGroup.continuous_conjStarAlgAut`).

Over a Hausdorff topological semiring with continuous star, commutative or not, the unitary group
`Matrix.unitaryGroupOf A` of a Gram matrix `A`, the invertible matrices `g` with
`star g * A * g = A`, is a closed subgroup of the general linear group with the topology of units
(`Matrix.isClosed_unitaryGroupOf`). Over a Hausdorff commutative topological ring with continuous
star and for invertible `A`, it is also a closed subset of the matrices, with the subspace topology
(`Matrix.unitaryGroupOf.isClosedEmbedding_val`): its inverse `A⁻¹ * star g * A` is a continuous
function of `g`, and every matrix preserving the form is invertible.

## Main definitions

* `Matrix.unitaryReindexContinuousMulEquiv`: the multiplicative homeomorphism
  `unitary (Matrix m m α) ≃ₜ* unitary (Matrix n n α)` induced by `e : m ≃ n`.
* `Matrix.specialUnitaryReindexContinuousMulEquiv`: the multiplicative homeomorphism
  `specialUnitaryGroup m α ≃ₜ* specialUnitaryGroup n α` induced by `e : m ≃ n`.
* `Matrix.unitaryUniqueContinuousMulEquiv`: the multiplicative homeomorphism
  `unitary (Matrix m m α) ≃ₜ* unitary α` for `[Unique m]`.
* `Matrix.UnitaryGroup.conjStarAlgAutCLE`: the continuous linear equivalence induced by
  unitary conjugation on the matrix space.
* `Matrix.unitaryGroupOf.frameContinuousMulEquiv`: the change of frame `g ↦ b⁻¹ g b` between the
  unitary groups of congruent forms, as a multiplicative homeomorphism.

## Main results

* `Matrix.isClosed_unitaryGroupOf`: over a Hausdorff topological semiring with continuous star,
  `unitaryGroupOf A` is closed in `GL n R`.
* `Matrix.unitaryGroupOf.continuous_val`: the coercion of `unitaryGroupOf A` to matrices is
  continuous.
* `Matrix.unitaryGroupOf.continuous_frameEquiv`: the change-of-frame isomorphism `g ↦ b⁻¹ g b`
  between unitary groups of congruent forms is continuous.
* `Matrix.unitaryGroupOf.isClosedEmbedding_val`: over a Hausdorff commutative topological ring
  with continuous star and for invertible `A`, the coercion of `unitaryGroupOf A` to the matrices
  is a closed embedding.
-/

public section

namespace Matrix

section Reindex

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (α : Type*) [Semiring α] [StarRing α] [TopologicalSpace α]

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` induces a multiplicative
homeomorphism between `unitary (Matrix m m α)` and `unitary (Matrix n n α)`. It is an isomorphism of
topological groups when addition, multiplication and star are continuous on `α`. -/
def unitaryReindexContinuousMulEquiv (e : m ≃ n) :
    unitary (Matrix m m α) ≃ₜ* unitary (Matrix n n α) where
  __ := (Unitary.mapEquiv (.ofClass (reindexStarAlgEquiv ℕ α e))).toMulEquiv
  continuous_toFun := continuous_induced_rng.2 <|
    (continuous_subtypeVal.matrix_reindex e e).congr fun _ ↦ by
      simp
  continuous_invFun := continuous_induced_rng.2 <|
    (continuous_subtypeVal.matrix_reindex e.symm e.symm).congr fun _ ↦ by
      simp [← StarMulEquiv.toMulEquiv_symm]

variable {α} in
@[simp]
theorem coe_unitaryReindexContinuousMulEquiv_apply (e : m ≃ n) (A : unitary (Matrix m m α)) :
    (unitaryReindexContinuousMulEquiv α e A : Matrix n n α) = reindex e e A.val := by
  simp [unitaryReindexContinuousMulEquiv]

variable {α} in
@[simp]
theorem symm_unitaryReindexContinuousMulEquiv (e : m ≃ n) :
    (unitaryReindexContinuousMulEquiv α e).symm = unitaryReindexContinuousMulEquiv α e.symm :=
  ContinuousMulEquiv.ext fun _ ↦ (ContinuousMulEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))

variable {α} in
@[simp]
theorem unitaryReindexContinuousMulEquiv_refl :
    unitaryReindexContinuousMulEquiv α (.refl m) = .refl _ :=
  ContinuousMulEquiv.ext fun _ ↦ Subtype.ext (by simp)

variable {α} in
@[simp]
theorem unitaryReindexContinuousMulEquiv_trans_unitaryReindexContinuousMulEquiv
    {o : Type*} [Fintype o] [DecidableEq o] (e : m ≃ n) (e' : n ≃ o) :
    (unitaryReindexContinuousMulEquiv α e).trans (unitaryReindexContinuousMulEquiv α e') =
      unitaryReindexContinuousMulEquiv α (e.trans e') :=
  ContinuousMulEquiv.ext fun _ ↦ Subtype.ext (by simp)

end Reindex

section SpecialUnitaryReindex

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (α : Type*) [CommRing α] [StarRing α] [TopologicalSpace α]

/-- Reindexing rows and columns along an equivalence `e : m ≃ n` induces a multiplicative
homeomorphism between `specialUnitaryGroup m α` and `specialUnitaryGroup n α`: reindexing preserves
unitarity and the determinant. It is an isomorphism of topological groups when addition,
multiplication and star are continuous on `α`. -/
def specialUnitaryReindexContinuousMulEquiv (e : m ≃ n) :
    specialUnitaryGroup m α ≃ₜ* specialUnitaryGroup n α where
  toEquiv := (reindex e e).subtypeEquiv fun A ↦ by
    simp [mem_specialUnitaryGroup_iff, reindex_apply]
  map_mul' A B := Subtype.ext <| by
    simp [reindex_apply, submatrix_mul_equiv]
  continuous_toFun := (continuous_subtypeVal.matrix_reindex e e).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.matrix_reindex e.symm e.symm).subtype_mk _

variable {α} in
@[simp]
theorem coe_specialUnitaryReindexContinuousMulEquiv_apply (e : m ≃ n)
    (A : specialUnitaryGroup m α) :
    (specialUnitaryReindexContinuousMulEquiv α e A : Matrix n n α) = reindex e e A.val :=
  (rfl)

variable {α} in
@[simp]
theorem symm_specialUnitaryReindexContinuousMulEquiv (e : m ≃ n) :
    (specialUnitaryReindexContinuousMulEquiv α e).symm =
      specialUnitaryReindexContinuousMulEquiv α e.symm :=
  ContinuousMulEquiv.ext fun _ ↦ (ContinuousMulEquiv.symm_apply_eq _).2 (Subtype.ext (by simp))

variable {α} in
@[simp]
theorem specialUnitaryReindexContinuousMulEquiv_refl :
    specialUnitaryReindexContinuousMulEquiv α (.refl m) = .refl _ :=
  ContinuousMulEquiv.ext fun _ ↦ Subtype.ext (by simp)

variable {α} in
@[simp]
theorem specialUnitaryReindexContinuousMulEquiv_trans_specialUnitaryReindexContinuousMulEquiv
    {o : Type*} [Fintype o] [DecidableEq o] (e : m ≃ n) (e' : n ≃ o) :
    (specialUnitaryReindexContinuousMulEquiv α e).trans
        (specialUnitaryReindexContinuousMulEquiv α e') =
      specialUnitaryReindexContinuousMulEquiv α (e.trans e') :=
  ContinuousMulEquiv.ext fun _ ↦ Subtype.ext (by simp)

end SpecialUnitaryReindex

section Unique

variable (m α : Type*) [Fintype m] [DecidableEq m] [Unique m]
  [Semiring α] [StarRing α] [TopologicalSpace α]

/-- Reading off the unique entry is a multiplicative homeomorphism from the `1 × 1` unitary matrices
over `α` to `unitary α`. It is an isomorphism of topological groups when addition, multiplication
and star are continuous on `α`. -/
def unitaryUniqueContinuousMulEquiv : unitary (Matrix m m α) ≃ₜ* unitary α where
  __ := (Unitary.mapEquiv (.ofClass (uniqueStarRingEquiv (m := m) (A := α)))).toMulEquiv
  continuous_toFun := continuous_induced_rng.2 <| by
    have h : Continuous fun A : unitary (Matrix m m α) ↦ A.val default default :=
      (continuous_apply default).comp ((continuous_apply default).comp continuous_subtypeVal)
    exact h.congr fun _ ↦ by simp
  continuous_invFun := continuous_induced_rng.2 <| by
    have h : Continuous fun u : unitary α ↦ Matrix.of fun _ _ : m ↦ (u : α) :=
      continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_subtypeVal
    exact h.congr fun _ ↦ by simp [← StarMulEquiv.toMulEquiv_symm]

variable {m α} in
@[simp]
theorem coe_unitaryUniqueContinuousMulEquiv_apply (A : unitary (Matrix m m α)) :
    (unitaryUniqueContinuousMulEquiv m α A : α) = A.val default default := by
  simp [unitaryUniqueContinuousMulEquiv]

variable {m α} in
@[simp]
theorem coe_unitaryUniqueContinuousMulEquiv_symm_apply (u : unitary α) :
    ((unitaryUniqueContinuousMulEquiv m α).symm u : Matrix m m α) =
      Matrix.of fun _ _ ↦ (u : α) := by
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default,
    ← coe_unitaryUniqueContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply,
    Matrix.of_apply]

end Unique

end Matrix

namespace Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {R : Type*} [CommSemiring R] [StarRing R] [TopologicalSpace R]
  [ContinuousAdd R] [ContinuousMul R]

/-- Conjugation by a unitary matrix, as a continuous linear equivalence of the matrix space. -/
def conjStarAlgAutCLE (U : unitary (Matrix n n R)) :
    Matrix n n R ≃L[R] Matrix n n R where
  toLinearEquiv := (Unitary.conjStarAlgAut R _ U).toAlgEquiv.toLinearEquiv
  continuous_toFun := by
    -- The forgetful maps to a linear equivalence preserve the forward function.
    change Continuous fun A ↦ Unitary.conjStarAlgAut R _ U A
    simp only [Unitary.conjStarAlgAut_apply]
    exact (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := by
    -- The forgetful maps also preserve the inverse function.
    change Continuous fun A ↦ (Unitary.conjStarAlgAut R _ U).symm A
    simp only [Unitary.conjStarAlgAut_symm_apply]
    exact (continuous_const.mul continuous_id).mul continuous_const

/-- The linear part of the continuous equivalence is the unitary conjugation automorphism. -/
theorem conjStarAlgAutCLE_toLinearEquiv (U : unitary (Matrix n n R)) :
    (conjStarAlgAutCLE U).toLinearEquiv = (Unitary.conjStarAlgAut R _ U).toAlgEquiv.toLinearEquiv :=
  (rfl)

/-- The continuous linear equivalence acts by unitary conjugation. -/
@[simp] theorem conjStarAlgAutCLE_apply (U : unitary (Matrix n n R))
    (A : Matrix n n R) : conjStarAlgAutCLE U A = Unitary.conjStarAlgAut R _ U A :=
  (rfl)

/-- Conjugation by the identity unitary is the identity continuous linear equivalence. -/
@[simp] theorem conjStarAlgAutCLE_one :
    conjStarAlgAutCLE (1 : unitary (Matrix n n R)) = ContinuousLinearEquiv.refl R _ := by
  apply ContinuousLinearEquiv.ext
  funext A
  simp only [conjStarAlgAutCLE_apply, map_one, StarAlgEquiv.one_apply,
    ContinuousLinearEquiv.refl_apply]

/-- Conjugating first by `U` and then by `V` is conjugation by `V * U`. -/
theorem conjStarAlgAutCLE_trans (U V : unitary (Matrix n n R)) :
    (conjStarAlgAutCLE U).trans (conjStarAlgAutCLE V) = conjStarAlgAutCLE (V * U) := by
  apply ContinuousLinearEquiv.ext
  funext A
  simp only [ContinuousLinearEquiv.trans_apply, conjStarAlgAutCLE_apply,
    Unitary.conjStarAlgAut_mul_apply]

/-- The inverse continuous linear equivalence is conjugation by the inverse unitary. -/
@[simp] theorem conjStarAlgAutCLE_symm (U : unitary (Matrix n n R)) :
    (conjStarAlgAutCLE U).symm = conjStarAlgAutCLE U⁻¹ := by
  apply ContinuousLinearEquiv.toLinearEquiv_injective
  simp only [ContinuousLinearEquiv.toLinearEquiv_symm, conjStarAlgAutCLE_toLinearEquiv,
    ← AlgEquiv.toLinearEquiv_symm, ← StarAlgEquiv.toAlgEquiv_symm, Unitary.conjStarAlgAut_symm,
    Unitary.star_eq_inv]

/-- Unitary conjugation of matrices is jointly continuous in the unitary and the matrix. -/
theorem continuous_conjStarAlgAut [ContinuousStar R] :
    Continuous fun p : unitary (Matrix n n R) × Matrix n n R ↦
      Unitary.conjStarAlgAut R _ p.1 p.2 := by
  simp only [Unitary.conjStarAlgAut_apply]
  fun_prop

end Matrix.UnitaryGroup

namespace Matrix

section UnitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a Hausdorff topological semiring with continuous star, `unitaryGroupOf A` is a closed
subgroup of `GL n R`: it is cut out by the continuous equation `star g * A * g = A`. -/
theorem isClosed_unitaryGroupOf {R : Type*} [Semiring R] [StarRing R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [ContinuousStar R] [T2Space R] (A : Matrix n n R) :
    IsClosed (unitaryGroupOf A : Set (GL n R)) := by
  have h : (unitaryGroupOf A : Set (GL n R)) =
      {g : GL n R | star (g : Matrix n n R) * A * g = A} :=
    Set.ext fun _ => mem_unitaryGroupOf_iff
  rw [h]
  exact isClosed_eq (((Units.continuous_val.star).matrix_mul continuous_const).matrix_mul
    Units.continuous_val) continuous_const

/-- The coercion of `unitaryGroupOf A` to matrices is continuous. -/
theorem unitaryGroupOf.continuous_val {R : Type*} [Semiring R] [StarRing R] [TopologicalSpace R]
    {A : Matrix n n R} : Continuous fun g : unitaryGroupOf A => ((g : GL n R) : Matrix n n R) :=
  Units.continuous_val.comp continuous_subtypeVal

/-- The change-of-frame isomorphism `g ↦ b⁻¹ g b` (`Matrix.unitaryGroupOf.frameEquiv`) between
unitary groups of congruent forms is continuous. -/
@[fun_prop]
theorem unitaryGroupOf.continuous_frameEquiv {R : Type*} [Semiring R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {A A' : Matrix n n R} {b : GL n R}
    (hx : star (b : Matrix n n R) * A * b = A') : Continuous (frameEquiv hx) :=
  (((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk
    fun g ↦ inv_mul_mul_mem_unitaryGroupOf hx g.property).congr fun g ↦
    Subtype.ext (coe_frameEquiv hx g).symm

/-- The change of frame `g ↦ b⁻¹ g b` (`Matrix.unitaryGroupOf.frameEquiv`) between unitary groups
of congruent forms, as an isomorphism of topological groups. -/
def unitaryGroupOf.frameContinuousMulEquiv {R : Type*} [Semiring R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {A A' : Matrix n n R} {b : GL n R}
    (hx : star (b : Matrix n n R) * A * b = A') : unitaryGroupOf A ≃ₜ* unitaryGroupOf A' where
  __ := frameEquiv hx
  continuous_toFun := continuous_frameEquiv hx
  continuous_invFun := continuous_induced_rng.2 <|
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).congr fun g ↦
      (coe_frameEquiv_symm hx g).symm

/-- `frameContinuousMulEquiv` acts as `frameEquiv`. -/
@[simp]
theorem unitaryGroupOf.frameContinuousMulEquiv_apply {R : Type*} [Semiring R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {A A' : Matrix n n R} {b : GL n R}
    (hx : star (b : Matrix n n R) * A * b = A') (g : unitaryGroupOf A) :
    frameContinuousMulEquiv hx g = frameEquiv hx g :=
  (rfl)

/-- The inverse of `frameContinuousMulEquiv` acts as the inverse of `frameEquiv`. -/
@[simp]
theorem unitaryGroupOf.frameContinuousMulEquiv_symm_apply {R : Type*} [Semiring R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {A A' : Matrix n n R} {b : GL n R}
    (hx : star (b : Matrix n n R) * A * b = A') (g : unitaryGroupOf A') :
    (frameContinuousMulEquiv hx).symm g = (frameEquiv hx).symm g :=
  (rfl)

/-- The topology of `unitaryGroupOf A` is induced by its matrix entries: for an invertible
form matrix `A`, the inverse is the continuous function `g ↦ A⁻¹ * star g * A`. -/
theorem unitaryGroupOf.isInducing_val {R : Type*} [CommRing R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] {A : Matrix n n R}
    (hA : IsUnit A) :
    Topology.IsInducing fun g : unitaryGroupOf A => ((g : GL n R) : Matrix n n R) := by
  refine Topology.IsInducing.of_comp continuous_val
    (g := fun M : Matrix n n R => (M, MulOpposite.op (A⁻¹ * star M * A)))
    (continuous_id.prodMk (MulOpposite.continuous_op.comp
      ((continuous_const.matrix_mul continuous_id.star).matrix_mul continuous_const))) ?_
  -- The composite is `g ↦ (g, g⁻¹)`, the inducing map defining the topology of `GL n R`.
  convert Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal using 1
  funext g
  simp [Units.embedProduct_apply, val_inv_of_mem_unitaryGroupOf hA g.property]

/-- **`unitaryGroupOf A` is a closed subset of the matrices**, over a Hausdorff commutative
topological ring with continuous star and for invertible `A`: the coercion to matrices is a closed
embedding. The topology of `GL n R` is that of the pair `(g, g⁻¹)`, and on `unitaryGroupOf A` the
inverse `A⁻¹ * star g * A` is a continuous function of `g`. Over a commutative ring every solution
of `star M * A * M = A` is invertible, so the image is cut out by that continuous equation. -/
theorem unitaryGroupOf.isClosedEmbedding_val {R : Type*} [CommRing R] [StarRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] [T2Space R] {A : Matrix n n R}
    (hA : IsUnit A) :
    Topology.IsClosedEmbedding fun g : unitaryGroupOf A => ((g : GL n R) : Matrix n n R) := by
  have hrange : Set.range (fun g : unitaryGroupOf A => ((g : GL n R) : Matrix n n R)) =
      {M | star M * A * M = A} :=
    Set.ext fun M => ⟨fun ⟨g, hg⟩ => hg ▸ mem_unitaryGroupOf_iff.mp g.property,
      fun hM => ⟨ofMatrix hA M hM, val_ofMatrix hA M hM⟩⟩
  refine ⟨⟨isInducing_val hA, fun g h hgh => unitaryGroupOf.ext hgh⟩, ?_⟩
  rw [hrange]
  exact isClosed_eq ((continuous_id.star.matrix_mul continuous_const).matrix_mul continuous_id)
    continuous_const

end UnitaryGroupOf

end Matrix
