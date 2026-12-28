/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Comm
public import TauCeti.Analysis.Fourier.AddCircle.FourierUnit
public import TauCeti.Analysis.Fourier.Winding.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.Topology.ComplexProjectiveSpace.AffineFrame
public import TauCeti.Topology.ComplexProjectiveSpace.Line.DiscPushout
public import TauCeti.Topology.VectorBundle.Pushout.MilnorBoundary

/-!
# The boundary of the degree-one clutching function is the Bott class

The projective line `CP¹` is glued from the closed discs `D₀ = {[z : 1] | ‖z‖ ≤ 1}` and
`D∞ = {[1 : w] | ‖w‖ ≤ 1}` along the circle `‖z‖ = 1`
(`TauCeti.ComplexProjectiveSpace.discPushoutHomeomorph`). The rings of continuous functions form a
Milnor square, whose boundary homomorphism is

`δ : K₁(C(S¹, ℂ)) → K₀(C(CP¹, ℂ))`

(`TauCeti.ComplexProjectiveSpace.clutchingBoundary`). The tautological line `L = O(-1)` has the
frames `(z, 1)` over `D₀` and `(1, w)` over `D∞`, which satisfy `(z, 1) = z (1, z⁻¹)` on the circle.
So `L` is clutched along the function `z`, of degree one, and `δ [z]` is the **Bott class**
`β = [L] - 1` (`TauCeti.ComplexProjectiveSpace.clutchingBoundary_ofUnits_fourierUnit_one`).

The signs depend on the conventions: the clutching function carries coordinates in the first frame
to coordinates in the second, and the discs are ordered, `D₀` first. Then `δ [z⁻¹] = -β`, and
exchanging the two discs replaces `δ` by `-δ`
(`TauCeti.ComplexProjectiveSpace.map_milnorBoundary_discBoundaryRight_discBoundaryLeft`).

For a function `v : S¹ → ℂˣ` the boundary is `δ [v] = n β`, where `n` is the winding number of `v`:
a function of winding number zero extends to a function without zeros on the disc, on which `δ`
vanishes. Conversely, a class with `δ x = 0` is a quotient of classes that extend to the discs, so
its determinant has winding number zero. Hence `β` has infinite order.

Here `β` is a class in the algebraic `K₀` of the ring `C(CP¹, ℂ)`; no comparison with the
topological K-theory of `CP¹` is made. The relation `β² = 0` and the ring `K₀(C(CP¹, ℂ))` are in
`TauCeti.Topology.ComplexProjectiveSpace.Line.KZero`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.tautologicalLineClutchingFrames T`: the frames of `L` over the two
  discs, which present it as the bundle clutched along `z`.
* `TauCeti.ComplexProjectiveSpace.bottClass`: the class `β = [L] - 1`.
* `TauCeti.ComplexProjectiveSpace.clutchingBoundary T`: the boundary `δ`.

## Main results

* `TauCeti.ComplexProjectiveSpace.clutchingBoundary_ofUnits_fourierUnit_one`: `δ [z] = β`, and
  `TauCeti.ComplexProjectiveSpace.clutchingBoundary_ofUnits_fourierUnit`: `δ [zⁿ] = n β`.
* `TauCeti.ComplexProjectiveSpace.map_milnorBoundary_discBoundaryRight_discBoundaryLeft`: exchanging
  the discs changes the sign of the boundary.
* `TauCeti.ComplexProjectiveSpace.clutchingBoundary_ofUnits`: `δ [v]` is the winding number of `v`
  times `β`.
* `TauCeti.ComplexProjectiveSpace.zsmul_bottClass_eq_zero_iff`: `β` has infinite order.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.2, Example 1.10 (the canonical
  line bundle over `CP¹` and its clutching function) and §2.1 (the class `H - 1`).
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Clutching Construction 4.7,
  and Chapter II, §2, the Mayer–Vietoris paragraph before Theorem 2.9.
-/

public section

noncomputable section

open Bundle CategoryTheory CompHaus Limits Matrix Metric

namespace TauCeti.ComplexProjectiveSpace

/-! ### The tautological line as a clutched bundle -/

variable (T : ℝ) [hT : Fact (0 < T)]

/-- **The tautological line over `CP¹` is clutched along `z`.** Over the first disc its frame at
`[z : 1]` is the vector `(z, 1)`, over the second its frame at `[1 : w]` is `(1, w)`. On the circle
`(z, 1) = z (1, z⁻¹)`, so the coordinate `v` in the first frame is the coordinate `z v` in the
second. -/
def tautologicalLineClutchingFrames :
    ClutchingFrames (discBoundaryLeft T) (discBoundaryRight T)
      (GeneralLinearGroup.scalar (Fin 1) (AddCircle.fourierUnit ℂ 1))
      ((discPushoutHomeomorph T).toContinuousMap *ᵖ (tautologicalLine 1)) where
  inl z := affineFrame 1 (fun _ ↦ z) (discPushoutHomeomorph_inl T z).symm
  inr w := affineFrame 0 (fun _ ↦ w) (discPushoutHomeomorph_inr T w).symm
  continuous_inl := continuous_mk_affineFrame 1 (continuous_pi fun _ ↦ continuous_subtypeVal)
    (ConcreteCategory.hom (pushout.inl (discBoundaryLeft T) (discBoundaryRight T))).continuous
    fun z ↦ (discPushoutHomeomorph_inl T z).symm
  continuous_inr := continuous_mk_affineFrame 0 (continuous_pi fun _ ↦ continuous_subtypeVal)
    (ConcreteCategory.hom (pushout.inr (discBoundaryLeft T) (discBoundaryRight T))).continuous
    fun w ↦ (discPushoutHomeomorph_inr T w).symm
  mk_inl_eq_mk_inr s v := by
    refine mk_affineFrame_eq_mk_affineFrame _ _
      congr($(pushout.condition (f := discBoundaryLeft T) (g := discBoundaryRight T)) s) ?_
    -- By definition `(1 : Fin 2).succAbove 0` is `0`, and `(0 : Fin 2).succAbove 0` is `1`.
    have h₁ (z : ℂ) : affineVector (1 : Fin 2) (fun _ ↦ z) 0 = z :=
      affineVector_apply_succAbove 1 _ 0
    have h₀ (w : ℂ) : affineVector (0 : Fin 2) (fun _ ↦ w) 1 = w :=
      affineVector_apply_succAbove 0 _ 0
    have hs₁ := coe_discBoundaryLeft_apply (T := T) s
    have hs₀ := coe_discBoundaryRight_apply (T := T) s
    ext j
    fin_cases j
    · simp [h₁, hs₁, mul_comm]
    · simp [h₀, hs₀, mul_right_comm _ (v 0)]

-- The two lemmas below are for `rw`. They are not `@[simp]`: the fibre of the pulled back line is a
-- subspace of `ℂ²` only after unfolding `Bundle.Pullback`, so `simp` does not match them. For the
-- same reason the ambient type is given to `Subtype.val`.
/-- As a vector of `ℂ²`, the frame over the first disc sends `v` to `v 0 • (z, 1)`. -/
theorem coe_tautologicalLineClutchingFrames_inl_apply (z : closedBall (0 : ℂ) 1) (v : Fin 1 → ℂ) :
    Subtype.val (α := EuclideanSpace ℂ (Fin 2)) ((tautologicalLineClutchingFrames T).inl z v) =
      v 0 • affineVector 1 fun _ ↦ (z : ℂ) :=
  coe_affineFrame_apply ..

/-- As a vector of `ℂ²`, the frame over the second disc sends `v` to `v 0 • (1, w)`. -/
theorem coe_tautologicalLineClutchingFrames_inr_apply (w : closedBall (0 : ℂ) 1) (v : Fin 1 → ℂ) :
    Subtype.val (α := EuclideanSpace ℂ (Fin 2)) ((tautologicalLineClutchingFrames T).inr w v) =
      v 0 • affineVector 0 fun _ ↦ (w : ℂ) :=
  coe_affineFrame_apply ..

/-! ### The Bott class -/

/-- The continuous sections of the tautological line over `CP¹` form a finitely generated module
over the continuous functions. -/
instance : Module.Finite C(ComplexProjectiveSpace 1, ℂ)
    (ContinuousSection ℂ (Fin 1 → ℂ) (tautologicalLine 1)) :=
  (tautologicalLineClutchingFrames (T := 1)).finite_continuousSection_of_homeomorph
    (.inl (compRightRingHom_discBoundaryLeft_surjective (T := 1)))

/-- The continuous sections of the tautological line over `CP¹` form a projective module over the
continuous functions. -/
instance : Module.Projective C(ComplexProjectiveSpace 1, ℂ)
    (ContinuousSection ℂ (Fin 1 → ℂ) (tautologicalLine 1)) :=
  (tautologicalLineClutchingFrames (T := 1)).projective_continuousSection_of_homeomorph
    (.inl (compRightRingHom_discBoundaryLeft_surjective (T := 1)))

/-- **The Bott class** `β = [L] - 1` of the tautological line `L = O(-1)` over `CP¹`, in the `K₀` of
the ring of continuous functions on `CP¹`: the class of the module of continuous sections of `L`
minus the class of the ring. -/
def bottClass : KZero C(ComplexProjectiveSpace 1, ℂ) :=
  (KZero.splitK0Equiv _).symm (FiniteProjectiveModules.classOf _
    (ContinuousSection ℂ (Fin 1 → ℂ) (tautologicalLine 1)) 1)

/-- The defining formula of the Bott class. -/
theorem bottClass_def : bottClass = (KZero.splitK0Equiv _).symm (FiniteProjectiveModules.classOf _
    (ContinuousSection ℂ (Fin 1 → ℂ) (tautologicalLine 1)) 1) :=
  (rfl)

/-- Read through left modules, the Bott class is `[L] - 1`. -/
theorem splitK0Equiv_bottClass :
    KZero.splitK0Equiv _ bottClass = FiniteProjectiveModules.classOf _
      (ContinuousSection ℂ (Fin 1 → ℂ) (tautologicalLine 1)) 1 := by
  rw [bottClass_def, AddEquiv.apply_symm_apply]

/-! ### The boundary homomorphism of the two discs -/

/-- **The Milnor boundary of the two discs** `δ : K₁(C(S¹, ℂ)) → K₀(C(CP¹, ℂ))`, for the
decomposition of `CP¹` into the ordered discs `D₀` and `D∞` that meet in the circle. -/
def clutchingBoundary :
    Additive (AlgebraicK1 C(AddCircle T, ℂ)) →+ KZero C(ComplexProjectiveSpace 1, ℂ) :=
  (KZero.map (pullbackRingEquivOfHomeomorph ℂ (discPushoutHomeomorph T) :
    ↥((compRightRingHom ℂ (discBoundaryLeft T)).pullback
      (compRightRingHom ℂ (discBoundaryRight T))) →+*
      C(ComplexProjectiveSpace 1, ℂ))).comp
    (RingHom.milnorBoundary _ _ (.inl (compRightRingHom_discBoundaryLeft_surjective T)))

/-- The boundary of the two discs is the boundary of the Milnor square of their rings of functions,
read in the functions on `CP¹`. -/
theorem clutchingBoundary_apply (x : Additive (AlgebraicK1 C(AddCircle T, ℂ))) :
    clutchingBoundary T x = KZero.map (pullbackRingEquivOfHomeomorph ℂ (discPushoutHomeomorph T) :
      ↥((compRightRingHom ℂ (discBoundaryLeft T)).pullback
      (compRightRingHom ℂ (discBoundaryRight T))) →+*
        C(ComplexProjectiveSpace 1, ℂ))
      (RingHom.milnorBoundary _ _ (.inl (compRightRingHom_discBoundaryLeft_surjective T)) x) :=
  (rfl)

/-- **The boundary of the degree-one clutching function `z` is the Bott class.** -/
theorem clutchingBoundary_ofUnits_fourierUnit_one :
    clutchingBoundary T (.ofMul (AlgebraicK1.ofUnits _ (AddCircle.fourierUnit ℂ 1))) =
      bottClass := by
  rw [AlgebraicK1.ofUnits_apply, clutchingBoundary_apply, bottClass_def]
  exact (tautologicalLineClutchingFrames T).map_milnorBoundary_mk_of_homeomorph
    (.inl (compRightRingHom_discBoundaryLeft_surjective T))

/-- The boundary of the clutching function `zⁿ` is `n β`. In particular the boundary of the
conjugate `z⁻¹` of `z` is `-β`. -/
theorem clutchingBoundary_ofUnits_fourierUnit (n : ℤ) :
    clutchingBoundary T (.ofMul (AlgebraicK1.ofUnits _ (AddCircle.fourierUnit ℂ n))) =
      n • bottClass := by
  rw [← AddCircle.fourierUnit_one_zpow, map_zpow, ofMul_zpow, map_zsmul,
    clutchingBoundary_ofUnits_fourierUnit_one]

/-- **Exchanging the two discs changes the sign**: for the decomposition of `CP¹` into the ordered
discs `D∞` and `D₀`, the boundary is `-δ`, so that of `z` is `-β`. -/
theorem map_milnorBoundary_discBoundaryRight_discBoundaryLeft
    (x : Additive (AlgebraicK1 C(AddCircle T, ℂ))) :
    KZero.map (((compRightRingHom ℂ (discBoundaryRight T)).pullbackComm
        (compRightRingHom ℂ (discBoundaryLeft T))).trans
          (pullbackRingEquivOfHomeomorph ℂ (discPushoutHomeomorph T)) :
      ↥((compRightRingHom ℂ (discBoundaryRight T)).pullback
      (compRightRingHom ℂ (discBoundaryLeft T))) →+*
        C(ComplexProjectiveSpace 1, ℂ))
      (RingHom.milnorBoundary _ _ (.inr (compRightRingHom_discBoundaryLeft_surjective T)) x) =
      -clutchingBoundary T x := by
  rw [RingEquiv.toRingHom_trans, ← KZero.map_map, KZero.map_pullbackComm_milnorBoundary, map_neg,
    clutchingBoundary_apply]

/-! ### The winding number -/

variable {T} in
/-- The restriction to the circle of a unit on a space where the circle is nullhomotopic has winding
number zero. -/
private theorem windingNumberHom_map_compRightRingHom {X : CompHaus}
    {i : CompHaus.of (AddCircle T) ⟶ X}
    (hi : (ConcreteCategory.hom (C := CompHaus) i).Nullhomotopic) (u : C(X, ℂ)ˣ) :
    ContinuousMap.windingNumberHom T (Units.map (compRightRingHom ℂ i) u) = 1 :=
  ContinuousMap.windingNumberHom_eq_one_of_nullhomotopic hi (u := u) <| by
    rw [Units.coe_map, MonoidHom.coe_ofClass, coe_compRightRingHom]

/-- The boundary vanishes on the clutching functions that extend to a unit on the first disc. -/
theorem clutchingBoundary_ofUnits_map_compRightRingHom (u : C(closedBall (0 : ℂ) 1, ℂ)ˣ) :
    clutchingBoundary T (.ofMul (AlgebraicK1.ofUnits _
      (Units.map (compRightRingHom ℂ (discBoundaryLeft T)) u))) = 0 := by
  rw [← AlgebraicK1.map_ofUnits, clutchingBoundary_apply, RingHom.milnorBoundary_map_fst, map_zero]

/-- **The boundary of a clutching function is its winding number times the Bott class.** -/
@[simp]
theorem clutchingBoundary_ofUnits (v : C(AddCircle T, ℂ)ˣ) :
    clutchingBoundary T (.ofMul (AlgebraicK1.ofUnits _ v)) =
      (ContinuousMap.windingNumberHom T v).toAdd • bottClass := by
  set n := (ContinuousMap.windingNumberHom T v).toAdd
  -- `v z⁻ⁿ` has winding number zero, so it extends to a unit on the first disc.
  have h : ContinuousMap.windingNumberHom T (v / AddCircle.fourierUnit ℂ n) = 1 := by
    rw [map_div, ContinuousMap.windingNumberHom_fourierUnit, ofAdd_toAdd, div_self']
  obtain ⟨u, hu⟩ := ContinuousMap.exists_comp_eq_of_windingNumberHom_eq_one ((ConcreteCategory.hom
    (C := CompHaus) (discBoundaryLeft T)).continuous.isClosedEmbedding
      (discBoundaryLeft_injective T)) h
  have hv : v =
      Units.map (compRightRingHom ℂ (discBoundaryLeft T)) u * AddCircle.fourierUnit ℂ n := by
    rw [← div_eq_iff_eq_mul]
    ext1
    rw [← hu, Units.coe_map, MonoidHom.coe_ofClass, coe_compRightRingHom]
  rw [hv, map_mul, ofMul_mul, map_add, clutchingBoundary_ofUnits_map_compRightRingHom,
    clutchingBoundary_ofUnits_fourierUnit, zero_add]

/-- If `δ x = 0` then the determinant of `x` has winding number zero: `x` is a quotient of classes
that extend to the two discs. -/
theorem windingNumberHom_det_eq_one_of_clutchingBoundary_eq_zero
    {x : AlgebraicK1 C(AddCircle T, ℂ)} (hx : clutchingBoundary T (.ofMul x) = 0) :
    ContinuousMap.windingNumberHom T (AlgebraicK1.det _ x) = 1 := by
  rw [clutchingBoundary_apply] at hx
  have h₀ := (map_eq_zero_iff _ (KZero.mapEquiv _).injective).1
    ((KZero.mapEquiv_apply _ _).trans hx)
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (RingHom.milnorBoundary_ofMul_eq_zero_iff
    (.inl (compRightRingHom_discBoundaryLeft_surjective T)) x).1 h₀
  simp only [div_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd,
    map_div, AlgebraicK1.det_map]
  rw [windingNumberHom_map_compRightRingHom (nullhomotopic_discBoundaryLeft T),
    windingNumberHom_map_compRightRingHom (nullhomotopic_discBoundaryRight T), div_self']

/-- The boundary of a clutching function vanishes exactly when its winding number does. -/
theorem clutchingBoundary_ofUnits_eq_zero_iff (v : C(AddCircle T, ℂ)ˣ) :
    clutchingBoundary T (.ofMul (AlgebraicK1.ofUnits _ v)) = 0 ↔
      ContinuousMap.windingNumberHom T v = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [clutchingBoundary_ofUnits, h, toAdd_one, zero_zsmul]⟩
  simpa using windingNumberHom_det_eq_one_of_clutchingBoundary_eq_zero T h

-- Not a `simp` lemma: where the ring structure of `K₀` is imported, `zsmul_eq_mul` rewrites the
-- left-hand side.
/-- **The Bott class has infinite order** in `K₀(C(CP¹, ℂ))`. -/
theorem zsmul_bottClass_eq_zero_iff {n : ℤ} : n • bottClass = 0 ↔ n = 0 := by
  rw [← clutchingBoundary_ofUnits_fourierUnit (T := 1), clutchingBoundary_ofUnits_eq_zero_iff,
    ContinuousMap.windingNumberHom_fourierUnit, ofAdd_eq_one]

end TauCeti.ComplexProjectiveSpace
