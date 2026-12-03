/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Algebra.MulAction.LeftToRight
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
public import TauCeti.Topology.FiberBundle.MapFiber
public import TauCeti.Topology.FiberBundle.Principal.Projection

/-!
# The finite models `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` of the universal torus bundle

Let `T = (S¹)^ι` be the torus of a finite type `ι`, written `ι → sphere (0 : ℂ) 1`. It acts on the
product `ETₙ = (S²ⁿ⁺¹)^ι` of unit spheres of `ℂⁿ⁺¹` coordinatewise by complex scalars, and the
product of Hopf fibrations

`ETₙ → BTₙ = (CPⁿ)^ι`, `(v_i)_i ↦ ([v_i])_i`

(`TauCeti.ComplexProjectiveSpace.hopfTorusProj`) is the orbit projection of this action: two points
have the same image exactly when one is a torus multiple of the other
(`TauCeti.ComplexProjectiveSpace.hopfTorusProj_eq_hopfTorusProj_iff`), and the action is free
(`TauCeti.ComplexProjectiveSpace.eq_one_of_op_smul_eq_self`). This file makes it a principal
`T`-bundle (`TauCeti.ComplexProjectiveSpace.principalBundle_hopfTorus`). As for every principal
bundle in Tau Ceti, `T` acts on the right, by `x · t = t⁻¹ • x`: the total space is the type copy
`TauCeti.LeftToRightAction T ETₙ` of `ETₙ`, and the bundle is the family of fibres
`TauCeti.MapFiber (hopfTorusProj ι n)` of the projection.

The charts are indexed by a choice `k : ι → Fin (n + 1)` of a homogeneous coordinate for every
factor. Over the product `U_k = ∏ᵢ {X_{k i} ≠ 0}` of affine opens, the unit vectors whose
coordinate `k i` is real and positive form a continuous section of the projection, and every point
`x` over `U_k` is the image of that section under the torus element with coordinates
`(v_i)_{k i} / |(v_i)_{k i}|`. So the chart is

`x ↦ ([v_i]_i, (|(v_i)_{k i}| / (v_i)_{k i})_i)`

(`TauCeti.ComplexProjectiveSpace.hopfTorusTrivialization_apply`), the inverse of the coordinates of
the Hopf charts `TauCeti.ComplexProjectiveSpace.hopfTrivialization`, which accounts for the inverse
in the right action. It is built by the passage from local sections to equivariant trivializations,
`Continuous.actionTrivializationOfSection`.

The total space `(S²ⁿ⁺¹)^ι` is `2n`-connected
(`TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_hopfTorus_of_lt`), since each sphere
`S²ⁿ⁺¹` is. The models are compatible as `n` grows: appending a zero coordinate,
`TauCeti.ComplexProjectiveSpace.sphereInclusion`, embeds `ETₙ` into `ETₙ₊₁` equivariantly
(`TauCeti.ComplexProjectiveSpace.hopfTorusInclusion_op_smul`), over the coordinatewise inclusion
`(CPⁿ)^ι → (CPⁿ⁺¹)^ι` (`TauCeti.ComplexProjectiveSpace.hopfTorusProj_hopfTorusInclusion`). For one
factor the model is the Hopf fibration `S²ⁿ⁺¹ → CPⁿ` itself. The union over `n` of these models is
the universal torus bundle `ET → BT = (CP^∞)^ι`, which is not constructed here; the models are the
finite stages through which the Borel constructions `ETₙ ×_T M` of a `T`-space `M`, and so its
equivariant cohomology, are approached.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.hopfTorusProj ι n`: the projection `ETₙ → (CPⁿ)^ι`.
* `TauCeti.ComplexProjectiveSpace.hopfTorusTrivialization k`: the equivariant chart over the
  product of the affine opens `{X_{k i} ≠ 0}`.
* `TauCeti.ComplexProjectiveSpace.hopfTorusAtlas ι n`: an atlas of such charts.
* `TauCeti.ComplexProjectiveSpace.hopfTorusBundle ι n`: the resulting fibre bundle structure on the
  fibres of `hopfTorusProj ι n`, with model fibre the torus.
* `TauCeti.ComplexProjectiveSpace.hopfTorusInclusion ι n`: the inclusion `ETₙ → ETₙ₊₁`.

## Main results

* `TauCeti.ComplexProjectiveSpace.hopfTorusProj_eq_hopfTorusProj_iff`: the fibres of the projection
  are the torus orbits.
* `TauCeti.ComplexProjectiveSpace.eq_one_of_op_smul_eq_self`: the torus acts freely.
* `TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_hopfTorusProj`: the projection is an open
  quotient map, so `(CPⁿ)^ι` carries the quotient topology of the orbit space.
* `TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_hopfTorus_of_lt`: the total space
  `(S²ⁿ⁺¹)^ι` is `2n`-connected.
* `TauCeti.ComplexProjectiveSpace.principalBundle_hopfTorus`: the projection is a principal
  `T`-bundle.
* `TauCeti.ComplexProjectiveSpace.hopfTorusInclusion_op_smul`,
  `TauCeti.ComplexProjectiveSpace.hopfTorusProj_hopfTorusInclusion`: the inclusions
  `ETₙ → ETₙ₊₁` are equivariant and cover the inclusions `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  §4.2, Example 4.45 (the Hopf fibration `S¹ → S²ⁿ⁺¹ → CPⁿ`).
-/

public section

noncomputable section

open Metric MulOpposite Set

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model, with the right action of the torus. -/
local notation "ET" ι:max n:max => LeftToRightAction (ι → sphere (0 : ℂ) 1)
  (ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

variable (ι : Type*) (n : ℕ)

/-- The **projection of the finite torus model** `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`: the product of Hopf
fibrations, read on the type copy of `(S²ⁿ⁺¹)^ι` carrying the right action `x · t = t⁻¹ • x` of
the torus `(S¹)^ι`. -/
def hopfTorusProj : ET ι n → ι → ComplexProjectiveSpace n :=
  fun x i ↦ mk n ((LeftToRightAction.equiv _ _).symm x i)

variable {ι n}

@[simp]
theorem hopfTorusProj_equiv (v : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    hopfTorusProj ι n (LeftToRightAction.equiv _ _ v) = fun i ↦ mk n (v i) :=
  (rfl)

theorem hopfTorusProj_apply (x : ET ι n) (i : ι) :
    hopfTorusProj ι n x i = mk n ((LeftToRightAction.equiv _ _).symm x i) :=
  (rfl)

variable (ι n) in
/-- The projection of the finite torus model is continuous. -/
@[fun_prop]
theorem continuous_hopfTorusProj : Continuous (hopfTorusProj ι n) :=
  continuous_pi fun i ↦ (continuous_mk n).comp ((continuous_apply i).comp
    LeftToRightAction.continuous_equiv_symm)

/-- The projection of the finite torus model is invariant under the right action of the torus. -/
@[simp]
theorem hopfTorusProj_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) :
    hopfTorusProj ι n (op t • x) = hopfTorusProj ι n x := by
  ext i
  simp [hopfTorusProj_apply, LeftToRightAction.equiv_symm_op_smul]

/-- **The fibres of the finite torus model are the torus orbits**: two points of `(S²ⁿ⁺¹)^ι` have
the same image in `(CPⁿ)^ι` exactly when one is carried to the other by the torus. -/
theorem hopfTorusProj_eq_hopfTorusProj_iff (x y : ET ι n) :
    hopfTorusProj ι n x = hopfTorusProj ι n y ↔ ∃ t : ι → sphere (0 : ℂ) 1, op t • x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hi (i : ι) : ∃ c : sphere (0 : ℂ) 1,
        c • (LeftToRightAction.equiv _ _).symm y i = (LeftToRightAction.equiv _ _).symm x i :=
      (mk_eq_mk_iff n _ _).1 (congrFun h i)
    choose c hc using hi
    refine ⟨c, (LeftToRightAction.equiv _ _).symm.injective ?_⟩
    ext1 i
    rw [LeftToRightAction.equiv_symm_op_smul, Pi.smul_apply', Pi.inv_apply, ← hc i, inv_smul_smul]
  · rintro ⟨t, rfl⟩
    exact (hopfTorusProj_op_smul t x).symm

/-- **The torus acts freely** on `(S²ⁿ⁺¹)^ι`: a unit complex scalar fixing a unit vector is `1`. -/
theorem eq_one_of_op_smul_eq_self {t : ι → sphere (0 : ℂ) 1} {x : ET ι n} (h : op t • x = x) :
    t = 1 := by
  have h' : t⁻¹ • (LeftToRightAction.equiv _ _).symm x = (LeftToRightAction.equiv _ _).symm x := by
    rw [← LeftToRightAction.equiv_symm_op_smul, h]
  ext1 i
  rw [Pi.one_apply, ← inv_eq_one]
  exact IsCancelSMul.eq_one_of_smul (by simpa using congrFun h' i)

/-- **The total space of the finite torus model is `2n`-connected**: the homotopy groups of
`(S²ⁿ⁺¹)^ι` vanish in degrees at most `2n`, as do those of each sphere `S²ⁿ⁺¹`, whose real
dimension is `2n + 1`. These are the finite-stage bounds from which the contractibility of the
union of the models follows. -/
theorem subsingleton_homotopyGroup_hopfTorus_of_lt {N : Type*} (hN : Nat.card N < 2 * n + 1)
    (x : ET ι n) : Subsingleton (HomotopyGroup N (ET ι n) x) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    ring
  have := fun i ↦ subsingleton_homotopyGroup_sphere_of_lt hE hN
    ((LeftToRightAction.equiv _ _).symm x i)
  -- `ET ι n` is the type copy `LeftToRightAction` of the product `(S²ⁿ⁺¹)^ι`, with the product
  -- topology (`LeftToRightAction.instTopologicalSpace`), so its homotopy groups are those of the
  -- product, computed factorwise by `HomotopyGroup.piEquiv`.
  exact (HomotopyGroup.piEquiv (N := N) ((LeftToRightAction.equiv _ _).symm x)).subsingleton

variable (ι n) in
/-- The projection of the finite torus model is an open quotient map: `(CPⁿ)^ι` carries the
quotient topology of `(S²ⁿ⁺¹)^ι`. -/
theorem isOpenQuotientMap_hopfTorusProj : IsOpenQuotientMap (hopfTorusProj ι n) := by
  have h := (IsOpenQuotientMap.piMap fun _ : ι ↦ isOpenQuotientMap_mk n).comp
    (LeftToRightAction.homeomorph (ι → sphere (0 : ℂ) 1)
      (ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)).symm.isOpenQuotientMap
  rw [LeftToRightAction.coe_homeomorph_symm] at h
  exact h

/-! ### The charts -/

section Charts

variable (k : ι → Fin (n + 1))

variable (n) in
/-- The base set of the chart of index `k`: the product of the affine opens `{X_{k i} ≠ 0}`. -/
def hopfTorusBaseSet : Set (ι → ComplexProjectiveSpace n) :=
  univ.pi fun i ↦ affineOpen (k i)

theorem mem_hopfTorusBaseSet_iff {b : ι → ComplexProjectiveSpace n} :
    b ∈ hopfTorusBaseSet n k ↔ ∀ i, b i ∈ affineOpen (k i) := by
  simp [hopfTorusBaseSet]

theorem isOpen_hopfTorusBaseSet [Finite ι] : IsOpen (hopfTorusBaseSet n k) :=
  isOpen_set_pi finite_univ fun i _ ↦ isOpen_affineOpen (k i)

private theorem mem_target_hopfTrivialization {b : ι → ComplexProjectiveSpace n}
    (hb : b ∈ hopfTorusBaseSet n k) (i : ι) (u : sphere (0 : ℂ) 1) :
    (b i, u) ∈ (hopfTrivialization (k i)).target :=
  (hopfTrivialization (k i)).mem_target.2 (by
    rw [hopfTrivialization_baseSet]
    exact (mem_hopfTorusBaseSet_iff k).1 hb i)

/-- The local section of the finite torus model over the chart of index `k`: in every factor, the
unit vector of the point with real positive coordinate `k i`, the point of coordinate `1` in the
Hopf chart. -/
private def hopfTorusSection (b : ι → ComplexProjectiveSpace n) : ET ι n :=
  LeftToRightAction.equiv _ _ fun i ↦
    (hopfTrivialization (k i)).toOpenPartialHomeomorph.symm (b i, 1)

private theorem hopfTorusSection_proj :
    ∀ b ∈ hopfTorusBaseSet n k, hopfTorusProj ι n (hopfTorusSection k b) = b := by
  intro b hb
  ext i
  rw [hopfTorusSection, hopfTorusProj_equiv]
  exact (hopfTrivialization (k i)).proj_symm_apply (mem_target_hopfTrivialization k hb i 1)

/-- The torus coordinate of the chart of index `k`: the inverses of the coordinates of the Hopf
charts. -/
private def hopfTorusCoord (x : ET ι n) : ι → sphere (0 : ℂ) 1 :=
  fun i ↦ (hopfTrivialization (k i) ((LeftToRightAction.equiv _ _).symm x i)).2⁻¹

/-- Every point over the chart of index `k` is the image of the section under its coordinate. -/
private theorem op_hopfTorusCoord_smul_hopfTorusSection {x : ET ι n}
    (hx : hopfTorusProj ι n x ∈ hopfTorusBaseSet n k) :
    op (hopfTorusCoord k x) • hopfTorusSection k (hopfTorusProj ι n x) = x := by
  apply (LeftToRightAction.equiv _ _).symm.injective
  ext1 i
  have hi : mk n ((LeftToRightAction.equiv _ _).symm x i) ∈ affineOpen (k i) :=
    (mem_hopfTorusBaseSet_iff k).1 hx i
  rw [LeftToRightAction.equiv_symm_op_smul, Pi.smul_apply', Pi.inv_apply, hopfTorusCoord, inv_inv,
    hopfTorusSection, Equiv.symm_apply_apply, hopfTorusProj_apply, hopfTrivialization_apply,
    hopfTrivialization_symm_apply_mk hi]
  simp

private theorem hopfTorusOrbit (x y : ET ι n) :
    hopfTorusProj ι n x = hopfTorusProj ι n y ↔ ∃ t : ι → sphere (0 : ℂ) 1, op t • x = y :=
  hopfTorusProj_eq_hopfTorusProj_iff x y

private theorem hopfTorusSection_free : ∀ b ∈ hopfTorusBaseSet n k, ∀ t : ι → sphere (0 : ℂ) 1,
    op t • hopfTorusSection k b = hopfTorusSection k b → t = 1 :=
  fun _ _ _ ↦ eq_one_of_op_smul_eq_self

/-- The section coordinate of the section of index `k` is the torus coordinate of the chart. -/
private theorem sectionCoord_hopfTorusSection {x : ET ι n}
    (hx : hopfTorusProj ι n x ∈ hopfTorusBaseSet n k) :
    PrincipalBundle.sectionCoord hopfTorusOrbit (hopfTorusSection_proj k) x =
      hopfTorusCoord k x := by
  rw [PrincipalBundle.sectionCoord_of_mem _ _ hx,
    PrincipalBundle.actionDivision_eq_iff _ (hopfTorusSection_free k _ hx)]
  exact op_hopfTorusCoord_smul_hopfTorusSection k hx

private theorem continuousOn_sectionCoord_hopfTorusSection :
    ContinuousOn (PrincipalBundle.sectionCoord hopfTorusOrbit (hopfTorusSection_proj k))
      (hopfTorusProj ι n ⁻¹' hopfTorusBaseSet n k) := by
  refine ContinuousOn.congr (f := hopfTorusCoord k) ?_
    fun x hx ↦ sectionCoord_hopfTorusSection k hx
  refine continuousOn_pi.2 fun i ↦ ?_
  have he := (hopfTrivialization (k i)).toOpenPartialHomeomorph.continuousOn
  rw [Bundle.Trivialization.source_eq, hopfTrivialization_baseSet] at he
  refine (continuous_snd.comp_continuousOn he).inv.comp
    ((continuous_apply i).comp LeftToRightAction.continuous_equiv_symm).continuousOn
    fun x hx ↦ ?_
  exact (mem_hopfTorusBaseSet_iff k).1 hx i

private theorem continuousOn_op_smul_hopfTorusSection :
    ContinuousOn (fun q : (ι → ComplexProjectiveSpace n) × (ι → sphere (0 : ℂ) 1) ↦
      op q.2 • hopfTorusSection k q.1) (hopfTorusBaseSet n k ×ˢ univ) := by
  have h : ContinuousOn (fun q : (ι → ComplexProjectiveSpace n) × (ι → sphere (0 : ℂ) 1) ↦
      fun i ↦ (q.2 i)⁻¹ • (hopfTrivialization (k i)).toOpenPartialHomeomorph.symm (q.1 i, 1))
      (hopfTorusBaseSet n k ×ˢ univ) := continuousOn_pi.2 fun i ↦
    ((continuous_apply i).comp continuous_snd).inv.continuousOn.smul
      ((hopfTrivialization (k i)).toOpenPartialHomeomorph.continuousOn_symm.comp
        (((continuous_apply i).comp continuous_fst).prodMk continuous_const).continuousOn
        fun q hq ↦ mem_target_hopfTrivialization k hq.1 i 1)
  refine (LeftToRightAction.continuous_equiv.comp_continuousOn h).congr fun q _ ↦ ?_
  apply (LeftToRightAction.equiv _ _).symm.injective
  ext1 i
  simp [hopfTorusSection]

variable [Finite ι]

/-- **The chart of the finite torus model** over the product of the affine opens
`{X_{k i} ≠ 0}`: the trivialization of `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` with fibre the torus determined by
the section of unit vectors with real positive coordinates `k i`. -/
def hopfTorusTrivialization :
    Bundle.Trivialization (ι → sphere (0 : ℂ) 1) (hopfTorusProj ι n) :=
  (continuous_hopfTorusProj ι n).actionTrivializationOfSection hopfTorusOrbit
    (isOpen_hopfTorusBaseSet k) (hopfTorusSection_free k) (hopfTorusSection_proj k)
    (continuousOn_sectionCoord_hopfTorusSection k) (continuousOn_op_smul_hopfTorusSection k)

@[simp]
theorem hopfTorusTrivialization_baseSet :
    (hopfTorusTrivialization (n := n) k).baseSet = hopfTorusBaseSet n k :=
  Continuous.baseSet_actionTrivializationOfSection ..

/-- The torus coordinates of the chart of index `k` are the inverses of the coordinates of the
Hopf charts. -/
theorem hopfTorusTrivialization_apply {x : ET ι n}
    (hx : hopfTorusProj ι n x ∈ hopfTorusBaseSet n k) :
    hopfTorusTrivialization k x = (hopfTorusProj ι n x,
      fun i ↦ (hopfTrivialization (k i) ((LeftToRightAction.equiv _ _).symm x i)).2⁻¹) := by
  rw [hopfTorusTrivialization, Continuous.actionTrivializationOfSection_apply]
  exact Prod.ext rfl (sectionCoord_hopfTorusSection k hx)

/-- The chart of index `k` sends a point `(v_i)_i` over its base set to
`([v_i]_i, (|(v_i)_{k i}| / (v_i)_{k i})_i)`. -/
theorem hopfTorusTrivialization_equiv (v : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hv : ∀ i, mk n (v i) ∈ affineOpen (k i)) :
    hopfTorusTrivialization k (LeftToRightAction.equiv _ _ v) =
      (fun i ↦ mk n (v i), fun i ↦ (sphereDirection 1 ((v i : EuclideanSpace ℂ _) (k i)))⁻¹) := by
  rw [hopfTorusTrivialization_apply k (x := LeftToRightAction.equiv _ _ v)
    ((mem_hopfTorusBaseSet_iff k).2 hv)]
  simp

/-- The chart of index `k` intertwines the right action of the torus with right multiplication. -/
theorem hopfTorusTrivialization_apply_op_smul {x : ET ι n}
    (hx : hopfTorusProj ι n x ∈ (hopfTorusTrivialization k).baseSet) (t : ι → sphere (0 : ℂ) 1) :
    (hopfTorusTrivialization k (op t • x)).2 = (hopfTorusTrivialization k x).2 * t := by
  rw [hopfTorusTrivialization, Continuous.actionTrivializationOfSection_apply,
    Continuous.actionTrivializationOfSection_apply]
  exact PrincipalBundle.sectionCoord_op_smul hopfTorusOrbit (hopfTorusSection_free k)
    (hopfTorusSection_proj k) (by rwa [hopfTorusTrivialization_baseSet] at hx) t

end Charts

/-! ### The principal bundle -/

section Principal

variable (ι n) [Finite ι]

/-- A choice of the index of a homogeneous coordinate which does not vanish, at every factor of a
point of `(CPⁿ)^ι`. -/
private def hopfTorusIndex (b : ι → ComplexProjectiveSpace n) : ι → Fin (n + 1) :=
  fun i ↦ (exists_mem_affineOpen (b i)).choose

private theorem mem_hopfTorusBaseSet_hopfTorusIndex (b : ι → ComplexProjectiveSpace n) :
    b ∈ (hopfTorusTrivialization (hopfTorusIndex ι n b)).baseSet := by
  rw [hopfTorusTrivialization_baseSet, mem_hopfTorusBaseSet_iff]
  exact fun i ↦ (exists_mem_affineOpen (b i)).choose_spec

/-- An atlas of the finite torus model: at every point of `(CPⁿ)^ι`, the chart of a choice of
nonvanishing homogeneous coordinates. -/
def hopfTorusAtlas : MapFiber.Atlas (ι → sphere (0 : ℂ) 1) (hopfTorusProj ι n) :=
  MapFiber.Atlas.ofTrivAt (fun b ↦ hopfTorusTrivialization (hopfTorusIndex ι n b))
    (mem_hopfTorusBaseSet_hopfTorusIndex ι n)

/-- **The finite torus model as a fibre bundle.** The fibres of `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` form a fibre
bundle over `(CPⁿ)^ι` with model fibre the torus `(S¹)^ι`, whose total space is `(S²ⁿ⁺¹)^ι`. -/
@[instance_reducible]
def hopfTorusBundle : FiberBundle (ι → sphere (0 : ℂ) 1) (MapFiber (hopfTorusProj ι n)) :=
  (hopfTorusAtlas ι n).fiberBundle

/-- The right action of the torus on the fibres of the finite torus model. -/
@[instance_reducible]
def hopfTorusMulAction (b : ι → ComplexProjectiveSpace n) :
    MulAction (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ (MapFiber (hopfTorusProj ι n) b) :=
  MapFiber.mulAction (fun t x ↦ hopfTorusProj_op_smul t.unop x) b

/-- **The finite torus model is a principal bundle**: `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` is a principal bundle
for the torus `(S¹)^ι`, acting on the right by `x · t = t⁻¹ • x`. -/
theorem principalBundle_hopfTorus :
    letI := hopfTorusBundle ι n
    letI := hopfTorusMulAction ι n
    PrincipalBundle (ι → sphere (0 : ℂ) 1) (MapFiber (hopfTorusProj ι n)) :=
  (hopfTorusAtlas ι n).principalBundle (fun t x ↦ hopfTorusProj_op_smul t.unop x) (by
    rw [hopfTorusAtlas, MapFiber.Atlas.charts_ofTrivAt]
    rintro _ ⟨b, rfl⟩ x hx t
    exact hopfTorusTrivialization_apply_op_smul _ hx t)

end Principal

/-! ### Inclusions -/

variable (ι n)

/-- The **inclusion of finite torus models** `(S²ⁿ⁺¹)^ι → (S²ⁿ⁺³)^ι`, appending a zero
coordinate in every factor. -/
def hopfTorusInclusion : ET ι n → ET ι (n + 1) :=
  fun x ↦ LeftToRightAction.equiv _ _ fun i ↦
    sphereInclusion n ((LeftToRightAction.equiv _ _).symm x i)

@[simp]
theorem hopfTorusInclusion_equiv (v : ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    hopfTorusInclusion ι n (LeftToRightAction.equiv _ _ v) =
      LeftToRightAction.equiv _ _ fun i ↦ sphereInclusion n (v i) :=
  (rfl)

theorem continuous_hopfTorusInclusion : Continuous (hopfTorusInclusion ι n) :=
  LeftToRightAction.continuous_equiv.comp <| continuous_pi fun i ↦
    (continuous_sphereInclusion n).comp ((continuous_apply i).comp
      LeftToRightAction.continuous_equiv_symm)

theorem hopfTorusInclusion_injective : Function.Injective (hopfTorusInclusion ι n) := by
  intro x y h
  apply (LeftToRightAction.equiv _ _).symm.injective
  ext1 i
  exact sphereInclusion_injective n (congrFun ((LeftToRightAction.equiv _ _).injective h) i)

variable {ι n}

/-- The inclusion of finite torus models is equivariant for the torus. -/
theorem hopfTorusInclusion_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) :
    hopfTorusInclusion ι n (op t • x) = op t • hopfTorusInclusion ι n x := by
  apply (LeftToRightAction.equiv _ _).symm.injective
  ext1 i
  simp [hopfTorusInclusion, LeftToRightAction.equiv_symm_op_smul, sphereInclusion_smul]

/-- The inclusion of finite torus models covers the coordinatewise inclusion
`(CPⁿ)^ι → (CPⁿ⁺¹)^ι`. -/
theorem hopfTorusProj_hopfTorusInclusion (x : ET ι n) :
    hopfTorusProj ι (n + 1) (hopfTorusInclusion ι n x) =
      fun i ↦ inclusion n (hopfTorusProj ι n x i) := by
  ext i
  simp [hopfTorusInclusion, hopfTorusProj_apply, inclusion_mk]

end TauCeti.ComplexProjectiveSpace
