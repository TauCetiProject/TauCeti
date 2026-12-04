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
(`TauCeti.ComplexProjectiveSpace.eq_one_of_op_smul_eq_self_hopfTorus`). This file makes it a
principal `T`-bundle (`TauCeti.ComplexProjectiveSpace.hopfTorusPrincipalBundle`). As for every
principal bundle in Tau Ceti, `T` acts on the right, by `x · t = t⁻¹ • x`: the total space is the
type copy `TauCeti.LeftToRightAction T ETₙ` of `ETₙ`, and the bundle is the family of fibres
`TauCeti.MapFiber (hopfTorusProj ι n)` of the projection. As for the Hopf bundle, the bundle and
action instances are scoped: open `TauCeti.ComplexProjectiveSpace` to use them.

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
* `TauCeti.ComplexProjectiveSpace.hopfTorusSection k`: the local section of unit vectors with real
  positive coordinates `k i`, the Hopf section `hopfSection (k i)` in every factor.
* `TauCeti.ComplexProjectiveSpace.hopfTorusTrivialization k`: the equivariant chart over the
  product of the affine opens `{X_{k i} ≠ 0}`.
* `TauCeti.ComplexProjectiveSpace.hopfTorusAtlas ι n`: the atlas of all such charts.
* `TauCeti.ComplexProjectiveSpace.hopfTorusFiberBundle`: the resulting fibre bundle structure on
  the fibres of `hopfTorusProj ι n`, with model fibre the torus, a scoped instance.
* `TauCeti.ComplexProjectiveSpace.hopfTorusInclusion ι n`: the inclusion `ETₙ → ETₙ₊₁`.

## Main results

* `TauCeti.ComplexProjectiveSpace.hopfTorusProj_eq_hopfTorusProj_iff`: the fibres of the projection
  are the torus orbits.
* `TauCeti.ComplexProjectiveSpace.eq_one_of_op_smul_eq_self_hopfTorus`: the torus acts freely.
* `TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_hopfTorusProj`: the projection is an open
  quotient map, so `(CPⁿ)^ι` carries the quotient topology of the orbit space.
* `TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_hopfTorus_of_lt`: the total space
  `(S²ⁿ⁺¹)^ι` is `2n`-connected.
* `TauCeti.ComplexProjectiveSpace.hopfTorusPrincipalBundle`: the projection is a principal
  `T`-bundle, a scoped instance.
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
    simp [LeftToRightAction.equiv_symm_op_smul, ← hc i]
  · rintro ⟨t, rfl⟩
    exact (hopfTorusProj_op_smul t x).symm

/-- **The torus acts freely** on `(S²ⁿ⁺¹)^ι`: a unit complex scalar fixing a unit vector is `1`. -/
theorem eq_one_of_op_smul_eq_self_hopfTorus {t : ι → sphere (0 : ℂ) 1} {x : ET ι n}
    (h : op t • x = x) : t = 1 := by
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
  have hp : hopfTorusProj ι n = Pi.map (fun _ ↦ mk n) ∘ (LeftToRightAction.equiv _ _).symm :=
    funext fun x ↦ funext (hopfTorusProj_apply x)
  rw [hp, ← LeftToRightAction.coe_homeomorph_symm]
  exact (IsOpenQuotientMap.piMap fun _ ↦ isOpenQuotientMap_mk n).comp
    (LeftToRightAction.homeomorph _ _).symm.isOpenQuotientMap

/-! ### The charts -/

section Charts

variable (k : ι → Fin (n + 1))

variable (n) in
/-- The base set of the chart of index `k`: the product of the affine opens `{X_{k i} ≠ 0}`. -/
def hopfTorusBaseSet : Set (ι → ComplexProjectiveSpace n) :=
  univ.pi fun i ↦ affineOpen (k i)

@[simp]
theorem mem_hopfTorusBaseSet_iff {b : ι → ComplexProjectiveSpace n} :
    b ∈ hopfTorusBaseSet n k ↔ ∀ i, b i ∈ affineOpen (k i) := by
  simp [hopfTorusBaseSet]

theorem isOpen_hopfTorusBaseSet [Finite ι] : IsOpen (hopfTorusBaseSet n k) :=
  isOpen_set_pi finite_univ fun i _ ↦ isOpen_affineOpen (k i)

/-- The Hopf section over `{X_k ≠ 0}` is the inverse Hopf chart at fibre coordinate `1`. -/
private theorem hopfSection_eq_symm {k : Fin (n + 1)} {b : ComplexProjectiveSpace n}
    (hb : b ∈ affineOpen k) :
    hopfSection k b = (hopfTrivialization k).toOpenPartialHomeomorph.symm (b, 1) :=
  ((hopfTrivialization k).toOpenPartialHomeomorph.eq_symm_apply (hopfSection_mem_source hb hb)
    ((hopfTrivialization k).mem_target.2 (by simpa using hb))).2 (hopfTrivialization_hopfSection hb)

/-- The local section of the finite torus model over the chart of index `k`: in every factor, the
Hopf section `hopfSection (k i)`, the unit vector with real positive coordinate `k i`. -/
def hopfTorusSection (b : ι → ComplexProjectiveSpace n) : ET ι n :=
  LeftToRightAction.equiv _ _ fun i ↦ hopfSection (k i) (b i)

/-- The factors of the section of index `k` are the Hopf sections `hopfSection (k i)`. -/
@[simp]
theorem equiv_symm_hopfTorusSection (b : ι → ComplexProjectiveSpace n) :
    (LeftToRightAction.equiv _ _).symm (hopfTorusSection k b) = fun i ↦ hopfSection (k i) (b i) :=
  Equiv.symm_apply_apply _ _

/-- The section of index `k` is a section of the projection over the chart's base set. -/
theorem hopfTorusProj_hopfTorusSection (b : ι → ComplexProjectiveSpace n)
    (hb : b ∈ hopfTorusBaseSet n k) : hopfTorusProj ι n (hopfTorusSection k b) = b := by
  ext i
  exact mk_hopfSection ((mem_hopfTorusBaseSet_iff k).1 hb i)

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
  simp [hopfTorusCoord, hopfTorusProj_apply, LeftToRightAction.equiv_symm_op_smul,
    hopfSection_eq_symm hi, hopfTrivialization_symm_apply_mk hi]

private theorem hopfTorusSection_free : ∀ b ∈ hopfTorusBaseSet n k, ∀ t : ι → sphere (0 : ℂ) 1,
    op t • hopfTorusSection k b = hopfTorusSection k b → t = 1 :=
  fun _ _ _ ↦ eq_one_of_op_smul_eq_self_hopfTorus

/-- The section coordinate of the section of index `k` is the torus coordinate of the chart. -/
private theorem sectionCoord_hopfTorusSection {x : ET ι n}
    (hx : hopfTorusProj ι n x ∈ hopfTorusBaseSet n k) :
    PrincipalBundle.sectionCoord hopfTorusProj_eq_hopfTorusProj_iff
      (hopfTorusProj_hopfTorusSection k) x = hopfTorusCoord k x := by
  rw [PrincipalBundle.sectionCoord_of_mem _ _ hx,
    PrincipalBundle.actionDivision_eq_iff _ (hopfTorusSection_free k _ hx)]
  exact op_hopfTorusCoord_smul_hopfTorusSection k hx

private theorem continuousOn_sectionCoord_hopfTorusSection :
    ContinuousOn
      (PrincipalBundle.sectionCoord hopfTorusProj_eq_hopfTorusProj_iff
        (hopfTorusProj_hopfTorusSection k))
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
        fun q hq ↦ (hopfTrivialization (k i)).mem_target.2
          (by simpa using (mem_hopfTorusBaseSet_iff k).1 hq.1 i))
  refine (LeftToRightAction.continuous_equiv.comp_continuousOn h).congr fun q hq ↦ ?_
  apply (LeftToRightAction.equiv _ _).symm.injective
  ext1 i
  simp [LeftToRightAction.equiv_symm_op_smul,
    hopfSection_eq_symm ((mem_hopfTorusBaseSet_iff k).1 hq.1 i)]

variable [Finite ι]

/-- **The chart of the finite torus model** over the product of the affine opens
`{X_{k i} ≠ 0}`: the trivialization of `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` with fibre the torus determined by
the section of unit vectors with real positive coordinates `k i`. -/
def hopfTorusTrivialization :
    Bundle.Trivialization (ι → sphere (0 : ℂ) 1) (hopfTorusProj ι n) :=
  (continuous_hopfTorusProj ι n).actionTrivializationOfSection hopfTorusProj_eq_hopfTorusProj_iff
    (isOpen_hopfTorusBaseSet k) (hopfTorusSection_free k) (hopfTorusProj_hopfTorusSection k)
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

/-- The inverse of the chart of index `k` sends `(b, t)` over its base set to the image of the
section `hopfTorusSection k b` under the right action of `t`. -/
@[simp]
theorem hopfTorusTrivialization_symm_apply {b : ι → ComplexProjectiveSpace n}
    (hb : b ∈ hopfTorusBaseSet n k) (t : ι → sphere (0 : ℂ) 1) :
    (hopfTorusTrivialization k).toOpenPartialHomeomorph.symm (b, t) =
      op t • hopfTorusSection k b :=
  Continuous.actionTrivializationOfSection_symm_apply _ _ _ _ _ _ _ hb

/-- The chart of index `k` intertwines the right action of the torus with right multiplication. -/
theorem hopfTorusTrivialization_snd_op_smul {x : ET ι n}
    (hx : hopfTorusProj ι n x ∈ (hopfTorusTrivialization k).baseSet) (t : ι → sphere (0 : ℂ) 1) :
    (hopfTorusTrivialization k (op t • x)).2 = (hopfTorusTrivialization k x).2 * t := by
  rw [hopfTorusTrivialization, Continuous.actionTrivializationOfSection_apply,
    Continuous.actionTrivializationOfSection_apply]
  exact PrincipalBundle.sectionCoord_op_smul hopfTorusProj_eq_hopfTorusProj_iff
    (hopfTorusSection_free k) (hopfTorusProj_hopfTorusSection k)
    (by rwa [hopfTorusTrivialization_baseSet] at hx) t

end Charts

/-! ### The principal bundle -/

section Principal

variable (ι n) [Finite ι]

/-- The atlas of the finite torus model consists of the charts over all products of affine
opens. -/
def hopfTorusAtlas : MapFiber.Atlas (ι → sphere (0 : ℂ) 1) (hopfTorusProj ι n) :=
  MapFiber.Atlas.ofSet (range fun k : ι → Fin (n + 1) ↦ hopfTorusTrivialization k) fun b ↦ by
    choose k hk using fun i ↦ exists_mem_affineOpen (b i)
    exact ⟨hopfTorusTrivialization k, mem_range_self k, by simpa using hk⟩

/-- The atlas of the finite torus model consists precisely of the charts
`hopfTorusTrivialization k`. -/
@[simp]
theorem hopfTorusAtlas_charts :
    (hopfTorusAtlas ι n).charts = range fun k : ι → Fin (n + 1) ↦ hopfTorusTrivialization k :=
  MapFiber.Atlas.charts_ofSet _ _

variable {ι n}

/-- **The finite torus model as a fibre bundle.** The fibres of `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` form a fibre
bundle over `(CPⁿ)^ι` with model fibre the torus `(S¹)^ι`, whose total space is `(S²ⁿ⁺¹)^ι`. -/
scoped instance hopfTorusFiberBundle :
    FiberBundle (ι → sphere (0 : ℂ) 1) (MapFiber (hopfTorusProj ι n)) :=
  (hopfTorusAtlas ι n).fiberBundle

/-- Each chart `hopfTorusTrivialization k` belongs to the atlas on the fibres of the finite torus
model. -/
theorem hopfTorusTrivialization_mem_trivializationAtlas (k : ι → Fin (n + 1)) :
    (hopfTorusTrivialization k).toMapFiber ∈
      trivializationAtlas (ι → sphere (0 : ℂ) 1) (MapFiber (hopfTorusProj ι n)) :=
  ((hopfTorusAtlas ι n).mem_trivializationAtlas_iff _).2
    ⟨hopfTorusTrivialization k, hopfTorusAtlas_charts ι n ▸ mem_range_self k, rfl⟩

/-- The right action of the torus on the fibres of the finite torus model. -/
scoped instance hopfTorusFiberAction (b : ι → ComplexProjectiveSpace n) :
    MulAction (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ (MapFiber (hopfTorusProj ι n) b) :=
  MapFiber.mulAction (fun t x ↦ hopfTorusProj_op_smul t.unop x) b

/-- **The finite torus model is a principal bundle**: `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` is a principal bundle
for the torus `(S¹)^ι`, acting on the right by `x · t = t⁻¹ • x`. -/
scoped instance hopfTorusPrincipalBundle :
    PrincipalBundle (ι → sphere (0 : ℂ) 1) (MapFiber (hopfTorusProj ι n)) :=
  (hopfTorusAtlas ι n).principalBundle (fun t x ↦ hopfTorusProj_op_smul t.unop x)
    fun _ ht x hx t ↦ by
      obtain ⟨k, rfl⟩ := hopfTorusAtlas_charts ι n ▸ ht
      exact hopfTorusTrivialization_snd_op_smul k hx t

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

@[fun_prop]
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
