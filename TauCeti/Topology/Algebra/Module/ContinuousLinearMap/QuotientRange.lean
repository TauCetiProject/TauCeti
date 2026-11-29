/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Quotient coordinates from a complementary parametrization

If `A.coprod B` is invertible, every ambient vector has a unique decomposition
`A u + B w`. The second coordinate identifies the quotient by `range A` with the
fixed parameter space of `B`. In particular, when `A` varies and `B` stays fixed,
the quotient coordinates are read off from the inverse of a family of operators
between fixed spaces. Ambient maps carrying one range into another induce coordinate
changes satisfying the cocycle law; ambient equivalences preserving the ranges give
invertible changes. This is useful for local coordinates on normal bundles.

When `A = T ∘L V.subtypeL` and `B = W.subtypeL` for submodules `V ≤ E` and `W ≤ F`,
invertibility of `(T ∘L V.subtypeL).coprod W.subtypeL` yields pointwise transversality
(`ContinuousLinearMap.disjoint_ker_of_isInvertible_comp_subtypeL_coprod`), a topological
splitting `(V.map T).IsTopCompl W`
(`ContinuousLinearMap.isTopCompl_map_of_isInvertible_comp_subtypeL_coprod`), the canonical
continuous linear equivalence `ContinuousLinearMap.restrictMapEquiv : V ≃L[R] V.map T`, and
the canonical quotient identification
`ContinuousLinearMap.quotientMapEquiv : (F ⧸ V.map T) ≃L[R] W`.

The construction uses Mathlib's total continuous-linear inverse and continuous
quotient lift. No norm, completeness, or choice of an inner product is required. The
coordinates, their coordinate changes, `disjoint_ker_of_isInvertible_comp_subtypeL_coprod`, and
`restrictMapEquiv` only need a semiring; the identification with the quotient and
`isTopCompl_map_of_isInvertible_comp_subtypeL_coprod` need a ring.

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

section SubmoduleCoprod

section Semiring

variable {R E F : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F] [ContinuousAdd F]

private theorem quotientRangeCoordinate_apply_comp_subtypeL {T : E →L[R] F}
    {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) (v : V) :
    W.subtypeL.quotientRangeCoordinate (T ∘L V.subtypeL) (T v) = v :=
  quotientRangeCoordinate_apply_right ((isInvertible_coprod_comm _ _).mp hΦ) v

/-- If `(T ∘L V.subtypeL).coprod W.subtypeL` is invertible, then `V` meets `ker T` trivially. -/
theorem disjoint_ker_of_isInvertible_comp_subtypeL_coprod {T : E →L[R] F} {V : Submodule R E}
    {W : Submodule R F} (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) :
    Disjoint V T.ker := by
  rw [Submodule.disjoint_def]
  intro v hv hTv
  have hv0 : T v = 0 := hTv
  have h := quotientRangeCoordinate_apply_comp_subtypeL hΦ ⟨v, hv⟩
  rw [hv0, map_zero] at h
  exact congrArg Subtype.val h.symm

/-- If `(T ∘L V.subtypeL).coprod W.subtypeL` is invertible, `T` restricts to a continuous linear
equivalence `V ≃L[R] V.map T`. -/
noncomputable def restrictMapEquiv {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) :
    V ≃L[R] V.map (T : E →ₗ[R] F) :=
  ({ __ := LinearEquiv.ofLeftInverse
        (f := ((T ∘L V.subtypeL : V →L[R] F) : V →ₗ[R] F))
        (quotientRangeCoordinate_apply_comp_subtypeL hΦ)
     continuous_toFun := (T ∘L V.subtypeL).continuous.subtype_mk _
     continuous_invFun :=
       (W.subtypeL.quotientRangeCoordinate (T ∘L V.subtypeL)).continuous.comp
         continuous_subtypeVal } :
    V ≃L[R] LinearMap.range ((T ∘L V.subtypeL : V →L[R] F) : V →ₗ[R] F)).trans
    (ContinuousLinearEquiv.ofEq _ _ (by simp [LinearMap.range_comp]))

/-- `restrictMapEquiv` acts on `V` by `T`. -/
@[simp]
theorem coe_restrictMapEquiv_apply {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) (u : V) :
    (restrictMapEquiv hΦ u : F) = T u := by
  rw [restrictMapEquiv, ContinuousLinearEquiv.trans_apply]
  refine (LinearEquiv.coe_ofEq_apply (by simp [LinearMap.range_comp]) _).trans ?_
  exact (LinearEquiv.ofLeftInverse_apply
    (f := ((T ∘L V.subtypeL : V →L[R] F) : V →ₗ[R] F))
    (quotientRangeCoordinate_apply_comp_subtypeL hΦ) u).trans (by simp)

/-- As a continuous linear map, `restrictMapEquiv` is the restriction of `T` to `V`. -/
theorem toContinuousLinearMap_restrictMapEquiv {T : E →L[R] F} {V : Submodule R E}
    {W : Submodule R F} (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) :
    (restrictMapEquiv hΦ : V →L[R] V.map (T : E →ₗ[R] F)) =
      T.restrict (q := V.map (T : E →ₗ[R] F)) fun _ ↦ Submodule.mem_map_of_mem := by
  refine ContinuousLinearMap.ext fun u ↦ Subtype.ext ?_
  rw [ContinuousLinearEquiv.coe_coe, coe_restrictMapEquiv_apply,
    ContinuousLinearMap.coe_restrict_apply]

/-- Explicit formula for the inverse of `restrictMapEquiv`. -/
theorem restrictMapEquiv_symm_apply {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) (y : V.map (T : E →ₗ[R] F)) :
    (restrictMapEquiv hΦ).symm y =
      (((T ∘L V.subtypeL).coprod W.subtypeL).inverse (y : F)).1 := by
  obtain ⟨v, hv, hvT⟩ := y.property
  have hy : y = restrictMapEquiv hΦ ⟨v, hv⟩ := Subtype.ext hvT.symm
  rw [hy, ContinuousLinearEquiv.symm_apply_apply, coe_restrictMapEquiv_apply]
  simpa using congrArg Prod.fst (hΦ.inverse_apply_self (⟨v, hv⟩, 0)).symm

/-- Applying `T` to `(restrictMapEquiv hΦ).symm y` recovers `y`. -/
@[simp]
theorem apply_restrictMapEquiv_symm {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) (y : V.map (T : E →ₗ[R] F)) :
    T ((restrictMapEquiv hΦ).symm y) = (y : F) := by
  rw [← coe_restrictMapEquiv_apply hΦ, (restrictMapEquiv hΦ).apply_symm_apply]

end Semiring

section Ring

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [ContinuousAdd F]

/-- If `(T ∘L V.subtypeL).coprod W.subtypeL` is invertible, then `W` is a topological complement
of `V.map T` in `F`. -/
theorem isTopCompl_map_of_isInvertible_comp_subtypeL_coprod {T : E →L[R] F} {V : Submodule R E}
    {W : Submodule R F} (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) :
    (V.map (T : E →ₗ[R] F)).IsTopCompl W := by
  have hBA := (isInvertible_coprod_comm _ _).mp hΦ
  have hrange : (T ∘L V.subtypeL).range = V.map (T : E →ₗ[R] F) := by
    simp [LinearMap.range_comp]
  have hker : (W.subtypeL.quotientRangeCoordinate (T ∘L V.subtypeL)).ker = W := by
    simp [ker_quotientRangeCoordinate hBA]
  exact hrange ▸ hker ▸ (T ∘L V.subtypeL).isTopCompl_range_ker_of_leftInverse
    (W.subtypeL.quotientRangeCoordinate (T ∘L V.subtypeL))
    (quotientRangeCoordinate_apply_comp_subtypeL hΦ)

/-- The canonical continuous linear equivalence `(F ⧸ V.map T) ≃L[R] W` when
`(T ∘L V.subtypeL).coprod W.subtypeL` is invertible. -/
noncomputable def quotientMapEquiv {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) :
    (F ⧸ V.map (T : E →ₗ[R] F)) ≃L[R] W :=
  ((ContinuousLinearEquiv.refl R F).quotientEquiv (V.map (T : E →ₗ[R] F))
    (T ∘L V.subtypeL).range
    (by
      rw [← ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
        ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id, Submodule.map_id]
      simp [LinearMap.range_comp])).trans
    ((T ∘L V.subtypeL).quotientRangeEquiv W.subtypeL hΦ)

/-- On an ambient representative, `quotientMapEquiv` reads the complementary coordinate along
`W`. -/
@[simp]
theorem quotientMapEquiv_apply_mk {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) (y : F) :
    quotientMapEquiv hΦ (Submodule.Quotient.mk y) =
      (T ∘L V.subtypeL).quotientRangeCoordinate W.subtypeL y := by
  rw [quotientMapEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.quotientEquiv_mk, ContinuousLinearEquiv.refl_apply,
    quotientRangeEquiv_apply_mk]

/-- The inverse of `quotientMapEquiv` sends `w : W` to the quotient class of `(w : F)`. -/
@[simp]
theorem quotientMapEquiv_symm_apply {T : E →L[R] F} {V : Submodule R E} {W : Submodule R F}
    (hΦ : ((T ∘L V.subtypeL).coprod W.subtypeL).IsInvertible) (w : W) :
    (quotientMapEquiv hΦ).symm w = Submodule.Quotient.mk (w : F) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, quotientMapEquiv_apply_mk]
  exact (quotientRangeCoordinate_apply_right hΦ w).symm

end Ring

end SubmoduleCoprod

end ContinuousLinearMap
