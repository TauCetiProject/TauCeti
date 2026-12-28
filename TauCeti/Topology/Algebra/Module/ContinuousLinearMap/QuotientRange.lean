/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Quotient coordinates from a complementary parametrization

If `A.coprod B` is invertible, every ambient vector has a unique decomposition
`A u + B w`. The second coordinate identifies the quotient by `range A` with the
fixed parameter space of `B`. In particular, when `A` varies and `B` stays fixed,
the quotient coordinates are read off from the inverse of a family of operators
between fixed spaces. Ambient maps carrying one range into another induce coordinate
changes satisfying the cocycle law; ambient equivalences preserving the ranges give
invertible changes. This is useful for local coordinates on normal bundles.

The construction uses Mathlib's total continuous-linear inverse and continuous
quotient lift. No norm, completeness, or choice of an inner product is required. The
coordinates and their coordinate changes only need a semiring; the identification with
the quotient needs a ring.

The related `ContinuousLinearMap.isInvertible_prod_mkQL` starts from an operator whose
restriction to a submodule `S` is invertible: pairing the operator with the quotient map
identifies the ambient space with the product of the operator codomain and the quotient by `S`.
Its inverse is described by `ContinuousLinearMap.inverse_prod_mkQL_apply`.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition,
the normal-bundle construction preceding Theorem 6.24.
-/

public section

namespace ContinuousLinearMap

section Semiring

variable {R E F G : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F] [ContinuousAdd F]
  [TopologicalSpace G] [AddCommMonoid G] [Module R G]
  {A : E →L[R] F} {B : G →L[R] F}

/-- The complementary coordinate of an ambient vector in the decomposition `A u + B w`.
It is zero when the coproduct is not invertible. -/
noncomputable def quotientRangeCoordinate (A : E →L[R] F) (B : G →L[R] F) : F →L[R] G :=
  snd R E G ∘L (A.coprod B).inverse

/-- The coordinate operator is the second component of the inverse coproduct. -/
theorem quotientRangeCoordinate_def (A : E →L[R] F) (B : G →L[R] F) :
    A.quotientRangeCoordinate B = snd R E G ∘L (A.coprod B).inverse :=
  (rfl)

/-- Without an invertible coproduct, the complementary coordinate is zero. -/
@[simp] theorem quotientRangeCoordinate_of_not_isInvertible
    (h : ¬(A.coprod B).IsInvertible) : A.quotientRangeCoordinate B = 0 := by
  simp [quotientRangeCoordinate_def, h]

/-- Tangent representatives have zero complementary coordinate. Without an invertible
coproduct this holds because the coordinate is zero. -/
@[simp] theorem quotientRangeCoordinate_apply_left (u : E) :
    A.quotientRangeCoordinate B (A u) = 0 := by
  by_cases h : (A.coprod B).IsInvertible
  · simpa [quotientRangeCoordinate] using congrArg Prod.snd (h.inverse_apply_self (u, 0))
  · simp [quotientRangeCoordinate_of_not_isInvertible h]

/-- A vector parametrized by the complement has its original complementary coordinate. -/
@[simp] theorem quotientRangeCoordinate_apply_right (h : (A.coprod B).IsInvertible) (w : G) :
    A.quotientRangeCoordinate B (B w) = w := by
  simpa [quotientRangeCoordinate] using congrArg Prod.snd (h.inverse_apply_self (0, w))

/-- Every ambient vector is a range vector plus the complementary representative of its
coordinate. -/
theorem exists_apply_add_apply_quotientRangeCoordinate_eq (h : (A.coprod B).IsInvertible)
    (y : F) : ∃ u, A u + B (A.quotientRangeCoordinate B y) = y :=
  ⟨((A.coprod B).inverse y).1, by simpa [quotientRangeCoordinate] using h.self_apply_inverse y⟩

/-- The kernel of the complementary coordinate is exactly the range being quotiented out. -/
@[simp] theorem ker_quotientRangeCoordinate (h : (A.coprod B).IsInvertible) :
    (A.quotientRangeCoordinate B).ker = A.range := by
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨u, hu⟩ := exists_apply_add_apply_quotientRangeCoordinate_eq h y
    have hy0 : A.quotientRangeCoordinate B y = 0 := LinearMap.mem_ker.mp hy
    exact ⟨u, by simpa [hy0] using hu⟩
  · rintro y ⟨u, rfl⟩
    exact quotientRangeCoordinate_apply_left u

end Semiring

section Ring

variable {R E F G : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [ContinuousAdd F]
  [TopologicalSpace G] [AddCommGroup G] [Module R G]
  {A : E →L[R] F} {B : G →L[R] F}

/-- The complementary representative differs from the original vector by an element of
the range being quotiented out. -/
theorem sub_apply_quotientRangeCoordinate_mem_range (h : (A.coprod B).IsInvertible) (y : F) :
    y - B (A.quotientRangeCoordinate B y) ∈ A.range := by
  obtain ⟨u, hu⟩ := exists_apply_add_apply_quotientRangeCoordinate_eq h y
  exact ⟨u, eq_sub_of_add_eq hu⟩

/-- The quotient of the ambient space by `range A`, parametrized by a fixed complementary
map `B`. The forward map takes complementary coordinates and the inverse takes the class
of `B w`. -/
noncomputable def quotientRangeEquiv (A : E →L[R] F) (B : G →L[R] F)
    (h : (A.coprod B).IsInvertible) : (F ⧸ A.range) ≃L[R] G :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (A.range.liftQL (A.quotientRangeCoordinate B)
      (ker_quotientRangeCoordinate h).ge)
    (A.range.mkQL ∘L B)
    (ContinuousLinearMap.ext fun w => by simp [quotientRangeCoordinate_apply_right h])
    (ContinuousLinearMap.ext fun z => by
      obtain ⟨y, rfl⟩ := A.range.mkQ_surjective z
      simp only [comp_apply, Submodule.liftQL_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        id_apply]
      exact ((Submodule.Quotient.eq _).mpr (sub_apply_quotientRangeCoordinate_mem_range h y)).symm)

/-- On an ambient representative, the quotient equivalence reads the second inverse
coordinate. -/
@[simp] theorem quotientRangeEquiv_apply_mk (h : (A.coprod B).IsInvertible) (y : F) :
    A.quotientRangeEquiv B h (Submodule.Quotient.mk y) = A.quotientRangeCoordinate B y :=
  (rfl)

/-- The inverse quotient equivalence takes the class of the fixed complementary map. -/
@[simp] theorem quotientRangeEquiv_symm_apply (h : (A.coprod B).IsInvertible) (w : G) :
    (A.quotientRangeEquiv B h).symm w = Submodule.Quotient.mk (B w) :=
  (rfl)

end Ring

section OperatorQuotient

variable {𝕜 : Type*} [Ring 𝕜]
  {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
  {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]
  {S : Submodule 𝕜 X} {L : X →L[𝕜] Y}

omit [IsTopologicalAddGroup X] in
/-- Adding an element of the submodule changes only the operator coordinate of the product
with the quotient map. -/
theorem prod_mkQL_add_of_mem {w : X} (hw : w ∈ S) (φ : X) :
    L.prod S.mkQL (φ + w) = (L φ + L w, S.mkQL φ) := by
  simp [prod_apply, map_add, Submodule.mkQL_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero S).2 hw]

/-- If a continuous linear map restricts to a continuous linear isomorphism from a submodule
`S` onto its codomain, its product with the quotient map by `S` is invertible. -/
theorem isInvertible_prod_mkQL (hL : (L ∘L S.subtypeL).IsInvertible) :
    (L.prod S.mkQL).IsInvertible := by
  let B : Y →L[𝕜] X := S.subtypeL ∘L (L ∘L S.subtypeL).inverse
  let P : X →L[𝕜] X := .id 𝕜 X - B ∘L L
  have hP : S ≤ P.ker := by
    intro x hx
    simp only [LinearMap.mem_ker, coe_coe, P, B, sub_apply, id_apply, comp_apply,
      Submodule.subtypeL_apply]
    have h := hL.inverse_apply_self (⟨x, hx⟩ : S)
    exact sub_eq_zero.2 (congrArg Subtype.val h).symm
  let Q : X ⧸ S →L[𝕜] X := S.liftQL P hP
  let G : Y × X ⧸ S →L[𝕜] X := B ∘L .fst 𝕜 Y (X ⧸ S) + Q ∘L .snd 𝕜 Y (X ⧸ S)
  have hleft : G ∘L L.prod S.mkQL = .id 𝕜 X := by
    ext x
    simp [G, Q, P, Submodule.liftQL_apply, Submodule.mkQL_apply, Submodule.liftQ_apply]
  have hsurj : Function.Surjective (L.prod S.mkQL) := by
    rintro ⟨f, b⟩
    obtain ⟨φ, rfl⟩ := S.mkQ_surjective b
    obtain ⟨w, hw⟩ := hL.surjective (f - L φ)
    refine ⟨φ + w, ?_⟩
    have hw' : L w = f - L φ := by simpa only [comp_apply, Submodule.subtypeL_apply] using hw
    simp [prod_mkQL_add_of_mem w.property, hw']
  refine IsInvertible.of_inverse ?_ hleft
  -- A left inverse of a surjection is also a right inverse.
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have h := congrArg (fun A : X →L[𝕜] X ↦ A x) hleft
  exact congrArg (L.prod S.mkQL) h

/-- The inverse of `v ↦ (L v, [v])` sends `(f, [φ])` to `φ + w`, where `w ∈ S` is the solution of
`L w = f - L φ`. -/
theorem inverse_prod_mkQL_apply (hL : (L ∘L S.subtypeL).IsInvertible) (f : Y) (φ : X) :
    (L.prod S.mkQL).inverse (f, S.mkQL φ) = φ + ((L ∘L S.subtypeL).inverse (f - L φ) : X) := by
  rw [(isInvertible_prod_mkQL hL).inverse_apply_eq]
  have hw : L ((L ∘L S.subtypeL).inverse (f - L φ) : X) = f - L φ := by
    simpa only [comp_apply, Submodule.subtypeL_apply] using hL.self_apply_inverse (f - L φ)
  rw [prod_mkQL_add_of_mem (Subtype.property _), hw]
  simp

end OperatorQuotient

section CoordinateChange

variable {R E F G G' E' F' E'' F'' G'' : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F] [ContinuousAdd F]
  [TopologicalSpace G] [AddCommMonoid G] [Module R G]
  [TopologicalSpace G'] [AddCommMonoid G'] [Module R G']
  [TopologicalSpace E'] [AddCommMonoid E'] [Module R E']
  [TopologicalSpace F'] [AddCommMonoid F'] [Module R F'] [ContinuousAdd F']
  [TopologicalSpace E''] [AddCommMonoid E''] [Module R E'']
  [TopologicalSpace F''] [AddCommMonoid F''] [Module R F''] [ContinuousAdd F'']
  [TopologicalSpace G''] [AddCommMonoid G''] [Module R G'']
  {A : E →L[R] F} {B : G →L[R] F} {C : G' →L[R] F}
  {A' : E' →L[R] F'} {B' : G' →L[R] F'}
  {A'' : E'' →L[R] F''} {B'' : G'' →L[R] F''}

/-- Replacing an ambient representative by its complementary representative does not
change its coordinates after an ambient map carrying the first tangent range into the second. -/
@[simp] theorem quotientRangeCoordinate_comp_of_map_range_le
    (hB : (A.coprod B).IsInvertible) (T : F →L[R] F')
    (hT : A.range.map T.toLinearMap ≤ A'.range) :
    (A'.quotientRangeCoordinate B' ∘L T ∘L B) ∘L A.quotientRangeCoordinate B =
      A'.quotientRangeCoordinate B' ∘L T := by
  by_cases hB' : (A'.coprod B').IsInvertible
  · ext y
    obtain ⟨u, hu⟩ := exists_apply_add_apply_quotientRangeCoordinate_eq hB y
    have hTu : A'.quotientRangeCoordinate B' (T (A u)) = 0 := LinearMap.mem_ker.mp <| by
      rw [ker_quotientRangeCoordinate hB']
      exact hT (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ u))
    simpa [hTu] using congrArg (A'.quotientRangeCoordinate B' ∘L T) hu
  · simp [quotientRangeCoordinate_of_not_isInvertible hB']

/-- Changing complementary representatives preserves all quotient coordinates.
This identifies the transition from the `B` coordinates to the `C` coordinates. -/
@[simp] theorem quotientRangeCoordinate_comp_quotientRangeCoordinate
    (hB : (A.coprod B).IsInvertible) :
    (A.quotientRangeCoordinate C ∘L B) ∘L A.quotientRangeCoordinate B =
      A.quotientRangeCoordinate C := by
  simpa using quotientRangeCoordinate_comp_of_map_range_le (B' := C) hB (.id R F) (by simp)

omit [ContinuousAdd F] in
/-- Complementary coordinate changes satisfy the cocycle law, including changes of
ambient coordinates. Range containment suffices; the ambient maps need not be invertible. -/
@[simp] theorem quotientRangeCoordinate_comp_cocycle
    (hB' : (A'.coprod B').IsInvertible) (T : F →L[R] F') (U : F' →L[R] F'')
    (hU : A'.range.map U.toLinearMap ≤ A''.range) :
    (A''.quotientRangeCoordinate B'' ∘L U ∘L B') ∘L
      (A'.quotientRangeCoordinate B' ∘L T ∘L B) =
        A''.quotientRangeCoordinate B'' ∘L (U ∘L T) ∘L B := by
  rw [← comp_assoc, quotientRangeCoordinate_comp_of_map_range_le hB' U hU]
  simp only [comp_assoc]

/-- An ambient equivalence carrying one tangent range onto another induces an invertible
change between any valid complementary coordinates. -/
theorem isInvertible_quotientRangeCoordinate_comp_of_map_range_eq
    (hB : (A.coprod B).IsInvertible) (hB' : (A'.coprod B').IsInvertible)
    (T : F ≃L[R] F') (hT : A.range.map T.toLinearMap = A'.range) :
    (A'.quotientRangeCoordinate B' ∘L T.toContinuousLinearMap ∘L B).IsInvertible := by
  have hT' : A'.range.map T.symm.toLinearMap = A.range :=
    (Submodule.map_symm_eq_iff T.toLinearEquiv).mpr hT
  refine .of_inverse
    (g := A.quotientRangeCoordinate B ∘L T.symm.toContinuousLinearMap ∘L B') ?_ ?_
  · rw [quotientRangeCoordinate_comp_cocycle hB T.symm.toContinuousLinearMap
      T.toContinuousLinearMap hT.le]
    ext w
    simp [quotientRangeCoordinate_apply_right hB']
  · rw [quotientRangeCoordinate_comp_cocycle hB' T.toContinuousLinearMap
      T.symm.toContinuousLinearMap hT'.le]
    ext w
    simp [quotientRangeCoordinate_apply_right hB]

/-- Transitions between two valid complementary parametrizations are invertible. -/
theorem isInvertible_quotientRangeCoordinate_comp
    (hB : (A.coprod B).IsInvertible) (hC : (A.coprod C).IsInvertible) :
    (A.quotientRangeCoordinate C ∘L B).IsInvertible := by
  simpa using isInvertible_quotientRangeCoordinate_comp_of_map_range_eq hB hC
    (.refl R F) (Submodule.map_id _)

end CoordinateChange

end ContinuousLinearMap
