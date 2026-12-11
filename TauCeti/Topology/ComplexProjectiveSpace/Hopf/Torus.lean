/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Inclusion
public import TauCeti.Topology.FiberBundle.MapFiber
public import TauCeti.Topology.FiberBundle.Principal.Projection
import TauCeti.Topology.ContinuousMap.Pi

/-!
# The finite models `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` of the universal torus bundle

Let `T = (S¹)^ι` be the torus of a finite type `ι`, written `ι → sphere (0 : ℂ) 1`. It acts on the
product `ETₙ = (S²ⁿ⁺¹)^ι` of unit spheres of `ℂⁿ⁺¹` coordinatewise by complex scalars, and the
product of Hopf fibrations

`ETₙ → BTₙ = (CPⁿ)^ι`, `(v_i)_i ↦ ([v_i])_i`

(`TauCeti.ComplexProjectiveSpace.torusModelProj`) is the orbit projection of this action: two points
have the same image exactly when one is a torus multiple of the other
(`TauCeti.ComplexProjectiveSpace.torusModelProj_eq_torusModelProj_iff`), and the action is free
(`TauCeti.ComplexProjectiveSpace.eq_one_of_op_smul_eq_self_torusModel`). This file makes it a
principal `T`-bundle (`TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`). Principal bundles
in Tau Ceti carry a right action. Since `T` is commutative, its coordinatewise action is itself a
right action, `x · t = t • x` (`TauCeti.ComplexProjectiveSpace.torusModelRightAction`), the action
of the circle on the Hopf bundle (`TauCeti.ComplexProjectiveSpace.hopfPrincipalBundle`) in every
factor. The bundle is the family of fibres `TauCeti.MapFiber (torusModelProj ι n)` of the
projection. As for the Hopf bundle, the action, bundle and principal bundle instances are scoped:
open `TauCeti.ComplexProjectiveSpace` to use them.

The direction of the action fixes the sign of the characteristic classes of the model. For a
character `χ` of `T`, the associated line `ETₙ ×_χ ℂ` identifies `[x · t, z]` with `[x, χ t • z]`.
For the coordinate character `χ_i t = t_i`, the map `[x, z] ↦ z x_i` is then well defined: it
identifies this line with the pullback of the tautological line of `CPⁿ` along the `i`-th
projection, whose first Chern class is minus the hyperplane class. This is the convention
`u_i = -h_i` for the generators of the cohomology of `BT`. The opposite action `x · t = t⁻¹ • x`
would give instead the dual of the tautological line, of class `+h_i`. The first identification,
at the level of first Chern classes, is made in
`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Tautological`.

The charts are indexed by a choice `k : ι → Fin (n + 1)` of a homogeneous coordinate for every
factor. Over the product `U_k = ∏ᵢ {X_{k i} ≠ 0}` of affine opens, the unit vectors whose
coordinate `k i` is real and positive form a continuous section of the projection, and every point
`x` over `U_k` is the image of that section under the torus element with coordinates
`(v_i)_{k i} / |(v_i)_{k i}|`. So the chart is

`x ↦ ([v_i]_i, ((v_i)_{k i} / |(v_i)_{k i}|)_i)`

(`TauCeti.ComplexProjectiveSpace.torusModelTrivialization_apply_eq_sphereDirection`), the product of
the Hopf charts `TauCeti.ComplexProjectiveSpace.hopfTrivialization`. It is built by the passage from
local sections to equivariant trivializations, `Continuous.actionTrivializationOfSection`.

The total space `(S²ⁿ⁺¹)^ι` is path connected, since each sphere `S²ⁿ⁺¹` is, and `2n`-connected
(`TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_torusModel_of_lt`). The models are
compatible as `n` grows: appending a zero coordinate,
`TauCeti.ComplexProjectiveSpace.sphereInclusion`, is a closed embedding of `ETₙ` into `ETₙ₊₁`
(`TauCeti.ComplexProjectiveSpace.isClosedEmbedding_torusModelInclusion`). It is equivariant
(`TauCeti.ComplexProjectiveSpace.torusModelInclusion_op_smul`) and lies over the coordinatewise
inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`
(`TauCeti.ComplexProjectiveSpace.torusModelProj_torusModelInclusion`). For one factor the model is
the Hopf fibration `S²ⁿ⁺¹ → CPⁿ` itself. The union over `n` of these models is the universal torus
bundle `ET → BT = (CP^∞)^ι`, which is not constructed here; the models are the
finite stages through which the Borel constructions `ETₙ ×_T M` of a `T`-space `M`, and so its
equivariant cohomology, are approached.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.torusModelRightAction`: the right action `x · t = t • x` of the
  torus on `(S²ⁿ⁺¹)^ι`, a scoped instance, continuous by
  `TauCeti.ComplexProjectiveSpace.torusModelContinuousSMul`.
* `TauCeti.ComplexProjectiveSpace.torusModelProj ι n`: the projection `ETₙ → (CPⁿ)^ι`.
* `TauCeti.ComplexProjectiveSpace.torusModelSection k`: the local section of unit vectors with real
  positive coordinates `k i`, the Hopf section `hopfSection (k i)` in every factor.
* `TauCeti.ComplexProjectiveSpace.torusModelTrivialization k`: the equivariant chart over the
  product of the affine opens `{X_{k i} ≠ 0}`.
* `TauCeti.ComplexProjectiveSpace.torusModelAtlas ι n`: the atlas of all such charts.
* `TauCeti.ComplexProjectiveSpace.torusModelFiberBundle`: the resulting fibre bundle structure on
  the fibres of `torusModelProj ι n`, with model fibre the torus, a scoped instance.
* `TauCeti.ComplexProjectiveSpace.torusModelInclusion ι n`: the inclusion `ETₙ → ETₙ₊₁`.
* `TauCeti.ComplexProjectiveSpace.torusModelInclusionFiber`: the same inclusion on the fibres, a
  map of principal bundles over the coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`.

## Main results

* `TauCeti.ComplexProjectiveSpace.torusModelProj_eq_torusModelProj_iff`: the fibres of the
  projection are the torus orbits.
* `TauCeti.ComplexProjectiveSpace.eq_one_of_op_smul_eq_self_torusModel`: the torus acts freely.
* `TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_torusModelProj`: the projection is an open
  quotient map, so `(CPⁿ)^ι` carries the quotient topology of the orbit space.
* `TauCeti.ComplexProjectiveSpace.instPathConnectedSpaceTotalSpaceTorusModel`: the total space of
  the fibres, homeomorphic to `(S²ⁿ⁺¹)^ι`, is path connected.
* `TauCeti.ComplexProjectiveSpace.subsingleton_homotopyGroup_torusModel_of_lt`: the total space
  `(S²ⁿ⁺¹)^ι` is `2n`-connected.
* `TauCeti.ComplexProjectiveSpace.torusModelPrincipalBundle`: the projection is a principal
  `T`-bundle, a scoped instance.
* `TauCeti.ComplexProjectiveSpace.torusModelInclusion_op_smul`,
  `TauCeti.ComplexProjectiveSpace.torusModelProj_torusModelInclusion`: the inclusions
  `ETₙ → ETₙ₊₁` are equivariant and cover the inclusions `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  §4.2, Example 4.45 (the Hopf fibration `S¹ → S²ⁿ⁺¹ → CPⁿ`).
-/

public section

noncomputable section

open Metric MulOpposite Set Topology

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable (ι : Type*) (n : ℕ)

/-- The **right action of the torus** `(S¹)^ι` on the finite torus model `(S²ⁿ⁺¹)^ι`,
`x · t = t • x`: the torus is commutative, so its coordinatewise action by complex scalars is also a
right action. In each factor it is the right action of the circle on the Hopf bundle. -/
scoped instance torusModelRightAction : MulAction (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ (ET ι n) :=
  MulAction.compHom _ opMulEquiv.symm.toMonoidHom

variable {ι n}

/-- The right action of the torus on the finite torus model is its coordinatewise action. It is not
a `simp` lemma: the lemmas about the principal bundle are stated for the right action. -/
theorem torusModelRightAction_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) :
    op t • x = t • x :=
  (rfl)

variable (ι n) in
/-- The right action of the torus on the finite torus model `(S²ⁿ⁺¹)^ι` is continuous. -/
scoped instance torusModelContinuousSMul : ContinuousSMul (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ (ET ι n) :=
  MulAction.continuousSMul_compHom continuous_unop

variable (ι n) in
/-- The **projection of the finite torus model** `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`: the product of Hopf
fibrations. -/
def torusModelProj : ET ι n → ι → ComplexProjectiveSpace n :=
  fun x i ↦ mk n (x i)

@[simp]
theorem torusModelProj_apply (x : ET ι n) (i : ι) : torusModelProj ι n x i = mk n (x i) :=
  (rfl)

variable (ι n) in
/-- The projection of the finite torus model is continuous. -/
@[fun_prop]
theorem continuous_torusModelProj : Continuous (torusModelProj ι n) :=
  continuous_pi fun i ↦ (continuous_mk n).comp (continuous_apply i)

/-- The projection of the finite torus model is invariant under the right action of the torus. -/
@[simp]
theorem torusModelProj_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) :
    torusModelProj ι n (op t • x) = torusModelProj ι n x := by
  ext i
  simp [torusModelRightAction_op_smul, mk_smul]

/-- **The fibres of the finite torus model are the torus orbits**: two points of `(S²ⁿ⁺¹)^ι` have
the same image in `(CPⁿ)^ι` exactly when one is carried to the other by the torus. -/
theorem torusModelProj_eq_torusModelProj_iff (x y : ET ι n) :
    torusModelProj ι n x = torusModelProj ι n y ↔ ∃ t : ι → sphere (0 : ℂ) 1, op t • x = y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hi (i : ι) : ∃ c : sphere (0 : ℂ) 1, c • x i = y i :=
      (mk_eq_mk_iff n _ _).1 (congrFun h i).symm
    choose c hc using hi
    exact ⟨c, by rw [torusModelRightAction_op_smul]; exact funext hc⟩
  · rintro ⟨t, rfl⟩
    exact (torusModelProj_op_smul t x).symm

/-- **The torus acts freely** on `(S²ⁿ⁺¹)^ι`: a unit complex scalar fixing a unit vector is `1`. -/
theorem eq_one_of_op_smul_eq_self_torusModel {t : ι → sphere (0 : ℂ) 1} {x : ET ι n}
    (h : op t • x = x) : t = 1 := by
  rw [torusModelRightAction_op_smul] at h
  ext1 i
  exact IsCancelSMul.eq_one_of_smul (congrFun h i)

/-- **The total space of the finite torus model is `2n`-connected**: the homotopy groups of
`(S²ⁿ⁺¹)^ι` vanish in degrees at most `2n`, as do those of each sphere `S²ⁿ⁺¹`, whose real
dimension is `2n + 1`. These are the finite-stage bounds from which the contractibility of the
union of the models follows. -/
theorem subsingleton_homotopyGroup_torusModel_of_lt {N : Type*} (hN : Nat.card N < 2 * n + 1)
    (x : ET ι n) : Subsingleton (HomotopyGroup N (ET ι n) x) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 1 + 1 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    ring
  have := fun i ↦ subsingleton_homotopyGroup_sphere_of_lt hE hN (x i)
  exact (HomotopyGroup.piEquiv (N := N) x).subsingleton

/-- The total space of the fibres of the finite torus model, homeomorphic to `(S²ⁿ⁺¹)^ι`, is path
connected, as each sphere `S²ⁿ⁺¹` is
(`TauCeti.ComplexProjectiveSpace.instPathConnectedSpaceSphere`). -/
instance instPathConnectedSpaceTotalSpaceTorusModel :
    PathConnectedSpace (Bundle.TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n))) :=
  (MapFiber.totalSpaceHomeomorph _ (torusModelProj ι n)).symm.pathConnectedSpace

variable (ι n) in
/-- The projection of the finite torus model is an open quotient map: `(CPⁿ)^ι` carries the
quotient topology of `(S²ⁿ⁺¹)^ι`. -/
theorem isOpenQuotientMap_torusModelProj : IsOpenQuotientMap (torusModelProj ι n) :=
  IsOpenQuotientMap.piMap fun _ ↦ isOpenQuotientMap_mk n

/-! ### The charts -/

section Charts

variable (k : ι → Fin (n + 1))

variable (n) in
/-- The base set of the chart of index `k`: the product of the affine opens `{X_{k i} ≠ 0}`. -/
def torusModelBaseSet : Set (ι → ComplexProjectiveSpace n) :=
  univ.pi fun i ↦ affineOpen (k i)

@[simp]
theorem mem_torusModelBaseSet_iff {b : ι → ComplexProjectiveSpace n} :
    b ∈ torusModelBaseSet n k ↔ ∀ i, b i ∈ affineOpen (k i) := by
  simp [torusModelBaseSet]

theorem isOpen_torusModelBaseSet [Finite ι] : IsOpen (torusModelBaseSet n k) :=
  isOpen_set_pi finite_univ fun i _ ↦ isOpen_affineOpen (k i)

/-- The local section of the finite torus model over the chart of index `k`: in every factor, the
Hopf section `hopfSection (k i)`, the unit vector with real positive coordinate `k i`. -/
def torusModelSection (b : ι → ComplexProjectiveSpace n) : ET ι n :=
  fun i ↦ hopfSection (k i) (b i)

/-- The factors of the section of index `k` are the Hopf sections `hopfSection (k i)`. -/
@[simp]
theorem torusModelSection_apply (b : ι → ComplexProjectiveSpace n) (i : ι) :
    torusModelSection k b i = hopfSection (k i) (b i) :=
  (rfl)

/-- The section of index `k` is a section of the projection over the chart's base set. -/
@[simp]
theorem torusModelProj_torusModelSection (b : ι → ComplexProjectiveSpace n)
    (hb : b ∈ torusModelBaseSet n k) : torusModelProj ι n (torusModelSection k b) = b := by
  ext i
  exact mk_hopfSection ((mem_torusModelBaseSet_iff k).1 hb i)

/-- The torus coordinate of the chart of index `k`: the coordinates of the Hopf charts. -/
private def torusModelCoord (x : ET ι n) : ι → sphere (0 : ℂ) 1 :=
  fun i ↦ (hopfTrivialization (k i) (x i)).2

/-- Every point over the chart of index `k` is the image of the section under its coordinate. -/
private theorem op_torusModelCoord_smul_torusModelSection {x : ET ι n}
    (hx : torusModelProj ι n x ∈ torusModelBaseSet n k) :
    op (torusModelCoord k x) • torusModelSection k (torusModelProj ι n x) = x := by
  ext1 i
  have hi : mk n (x i) ∈ affineOpen (k i) := (mem_torusModelBaseSet_iff k).1 hx i
  -- The Hopf section is the inverse Hopf chart at fibre coordinate `1`.
  have hs : hopfSection (k i) (mk n (x i)) =
      (hopfTrivialization (k i)).toOpenPartialHomeomorph.symm (mk n (x i), 1) :=
    ((hopfTrivialization_symm_apply hi 1).trans (one_smul _ _)).symm
  simp [torusModelCoord, torusModelRightAction_op_smul, hs, hopfTrivialization_symm_apply_mk hi]

private theorem torusModelSection_free : ∀ b ∈ torusModelBaseSet n k, ∀ t : ι → sphere (0 : ℂ) 1,
    op t • torusModelSection k b = torusModelSection k b → t = 1 :=
  fun _ _ _ ↦ eq_one_of_op_smul_eq_self_torusModel

/-- The section coordinate of the section of index `k` is the torus coordinate of the chart. -/
private theorem sectionCoord_torusModelSection {x : ET ι n}
    (hx : torusModelProj ι n x ∈ torusModelBaseSet n k) :
    PrincipalBundle.sectionCoord torusModelProj_eq_torusModelProj_iff
      (torusModelProj_torusModelSection k) x = torusModelCoord k x := by
  rw [PrincipalBundle.sectionCoord_of_mem _ _ hx,
    PrincipalBundle.actionDivision_eq_iff _ (torusModelSection_free k _ hx)]
  exact op_torusModelCoord_smul_torusModelSection k hx

private theorem continuousOn_sectionCoord_torusModelSection :
    ContinuousOn
      (PrincipalBundle.sectionCoord torusModelProj_eq_torusModelProj_iff
        (torusModelProj_torusModelSection k))
      (torusModelProj ι n ⁻¹' torusModelBaseSet n k) := by
  refine ContinuousOn.congr (f := torusModelCoord k) ?_
    fun x hx ↦ sectionCoord_torusModelSection k hx
  refine continuousOn_pi.2 fun i ↦ ?_
  have he := (hopfTrivialization (k i)).toOpenPartialHomeomorph.continuousOn
  rw [Bundle.Trivialization.source_eq, hopfTrivialization_baseSet] at he
  refine (continuous_snd.comp_continuousOn he).comp (continuous_apply i).continuousOn
    fun x hx ↦ ?_
  exact (mem_torusModelBaseSet_iff k).1 hx i

private theorem continuousOn_op_smul_torusModelSection :
    ContinuousOn (fun q : (ι → ComplexProjectiveSpace n) × (ι → sphere (0 : ℂ) 1) ↦
      op q.2 • torusModelSection k q.1) (torusModelBaseSet n k ×ˢ univ) := by
  have h : ContinuousOn (fun q : (ι → ComplexProjectiveSpace n) × (ι → sphere (0 : ℂ) 1) ↦
      fun i ↦ q.2 i • (hopfTrivialization (k i)).toOpenPartialHomeomorph.symm (q.1 i, 1))
      (torusModelBaseSet n k ×ˢ univ) := continuousOn_pi.2 fun i ↦
    ((continuous_apply i).comp continuous_snd).continuousOn.smul
      ((hopfTrivialization (k i)).toOpenPartialHomeomorph.continuousOn_symm.comp
        (((continuous_apply i).comp continuous_fst).prodMk continuous_const).continuousOn
        fun q hq ↦ (hopfTrivialization (k i)).mem_target.2
          (by simpa using (mem_torusModelBaseSet_iff k).1 hq.1 i))
  refine h.congr fun q hq ↦ ?_
  ext1 i
  simp only [torusModelRightAction_op_smul, Pi.smul_apply', torusModelSection_apply]
  -- The Hopf section is the inverse Hopf chart at fibre coordinate `1`.
  exact congrArg _ ((hopfTrivialization_symm_apply ((mem_torusModelBaseSet_iff k).1 hq.1 i) 1).trans
    (one_smul _ _)).symm

variable [Finite ι]

/-- **The chart of the finite torus model** over the product of the affine opens
`{X_{k i} ≠ 0}`: the trivialization of `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` with fibre the torus determined by
the section of unit vectors with real positive coordinates `k i`. -/
def torusModelTrivialization :
    Bundle.Trivialization (ι → sphere (0 : ℂ) 1) (torusModelProj ι n) :=
  (continuous_torusModelProj ι n).actionTrivializationOfSection torusModelProj_eq_torusModelProj_iff
    (isOpen_torusModelBaseSet k) (torusModelSection_free k) (torusModelProj_torusModelSection k)
    (continuousOn_sectionCoord_torusModelSection k) (continuousOn_op_smul_torusModelSection k)

@[simp]
theorem torusModelTrivialization_baseSet :
    (torusModelTrivialization (n := n) k).baseSet = torusModelBaseSet n k :=
  Continuous.baseSet_actionTrivializationOfSection ..

/-- The torus coordinates of the chart of index `k` are the coordinates of the Hopf charts. -/
theorem torusModelTrivialization_apply {x : ET ι n}
    (hx : torusModelProj ι n x ∈ torusModelBaseSet n k) :
    torusModelTrivialization k x =
      (torusModelProj ι n x, fun i ↦ (hopfTrivialization (k i) (x i)).2) := by
  rw [torusModelTrivialization, Continuous.actionTrivializationOfSection_apply]
  exact Prod.ext rfl (sectionCoord_torusModelSection k hx)

/-- The chart of index `k` sends a point `(v_i)_i` over its base set to
`([v_i]_i, ((v_i)_{k i} / |(v_i)_{k i}|)_i)`. -/
theorem torusModelTrivialization_apply_eq_sphereDirection (v : ET ι n)
    (hv : ∀ i, mk n (v i) ∈ affineOpen (k i)) :
    torusModelTrivialization k v =
      (fun i ↦ mk n (v i), fun i ↦ sphereDirection 1 ((v i : EuclideanSpace ℂ _) (k i))) := by
  rw [torusModelTrivialization_apply k ((mem_torusModelBaseSet_iff k).2 hv)]
  exact Prod.ext rfl (funext fun i ↦ by simp)

/-- The inverse of the chart of index `k` sends `(b, t)` over its base set to the image of the
section `torusModelSection k b` under the right action of `t`. -/
@[simp]
theorem torusModelTrivialization_symm_apply {b : ι → ComplexProjectiveSpace n}
    (hb : b ∈ torusModelBaseSet n k) (t : ι → sphere (0 : ℂ) 1) :
    (torusModelTrivialization k).toOpenPartialHomeomorph.symm (b, t) =
      op t • torusModelSection k b :=
  Continuous.actionTrivializationOfSection_symm_apply _ _ _ _ _ _ _ hb

/-- The chart of index `k` intertwines the right action of the torus with right multiplication. -/
theorem torusModelTrivialization_snd_op_smul {x : ET ι n}
    (hx : torusModelProj ι n x ∈ (torusModelTrivialization k).baseSet) (t : ι → sphere (0 : ℂ) 1) :
    (torusModelTrivialization k (op t • x)).2 = (torusModelTrivialization k x).2 * t := by
  rw [torusModelTrivialization, Continuous.actionTrivializationOfSection_apply,
    Continuous.actionTrivializationOfSection_apply]
  exact PrincipalBundle.sectionCoord_op_smul torusModelProj_eq_torusModelProj_iff
    (torusModelSection_free k) (torusModelProj_torusModelSection k)
    (by rwa [torusModelTrivialization_baseSet] at hx) t

end Charts

/-! ### The principal bundle -/

section Principal

variable (ι n) [Finite ι]

/-- The atlas of the finite torus model consists of the charts over all products of affine
opens. -/
def torusModelAtlas : MapFiber.Atlas (ι → sphere (0 : ℂ) 1) (torusModelProj ι n) :=
  MapFiber.Atlas.ofSet (range fun k : ι → Fin (n + 1) ↦ torusModelTrivialization k) fun b ↦ by
    choose k hk using fun i ↦ exists_mem_affineOpen (b i)
    exact ⟨torusModelTrivialization k, mem_range_self k, by simpa using hk⟩

/-- The atlas of the finite torus model consists precisely of the charts
`torusModelTrivialization k`. -/
@[simp]
theorem torusModelAtlas_charts :
    (torusModelAtlas ι n).charts = range fun k : ι → Fin (n + 1) ↦ torusModelTrivialization k :=
  MapFiber.Atlas.charts_ofSet _ _

variable {ι n}

/-- **The finite torus model as a fibre bundle.** The fibres of `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` form a fibre
bundle over `(CPⁿ)^ι` with model fibre the torus `(S¹)^ι`, whose total space is `(S²ⁿ⁺¹)^ι`. -/
scoped instance torusModelFiberBundle :
    FiberBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) :=
  (torusModelAtlas ι n).fiberBundle

/-- Each chart `torusModelTrivialization k` belongs to the atlas on the fibres of the finite torus
model. -/
theorem torusModelTrivialization_mem_trivializationAtlas (k : ι → Fin (n + 1)) :
    (torusModelTrivialization k).toMapFiber ∈
      trivializationAtlas (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) :=
  ((torusModelAtlas ι n).mem_trivializationAtlas_iff _).2
    ⟨torusModelTrivialization k, torusModelAtlas_charts ι n ▸ mem_range_self k, rfl⟩

/-- The right action of the torus on the fibres of the finite torus model. -/
scoped instance torusModelFiberAction (b : ι → ComplexProjectiveSpace n) :
    MulAction (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ (MapFiber (torusModelProj ι n) b) :=
  MapFiber.mulAction (fun t x ↦ torusModelProj_op_smul t.unop x) b

omit [Finite ι] in
/-- The right action of the torus on a fibre of the finite torus model is the action on
`(S²ⁿ⁺¹)^ι`, read on points of the fibre. -/
theorem coe_torusModelFiberAction_smul {b : ι → ComplexProjectiveSpace n}
    (t : (ι → sphere (0 : ℂ) 1)ᵐᵒᵖ) (x : MapFiber (torusModelProj ι n) b) :
    (t • x).val = t • x.val :=
  MapFiber.coe_smul (fun t x ↦ torusModelProj_op_smul t.unop x) t x

/-- **The finite torus model is a principal bundle**: `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` is a principal bundle
for the torus `(S¹)^ι`, acting on the right by `x · t = t • x`. -/
scoped instance torusModelPrincipalBundle :
    PrincipalBundle (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) :=
  (torusModelAtlas ι n).principalBundle (fun t x ↦ torusModelProj_op_smul t.unop x)
    fun _ ht x hx t ↦ by
      obtain ⟨k, rfl⟩ := torusModelAtlas_charts ι n ▸ ht
      exact torusModelTrivialization_snd_op_smul k hx t

end Principal

/-! ### Inclusions -/

variable (ι n)

/-- The **inclusion of finite torus models** `(S²ⁿ⁺¹)^ι → (S²ⁿ⁺³)^ι`, appending a zero
coordinate in every factor. -/
def torusModelInclusion : ET ι n → ET ι (n + 1) :=
  fun x i ↦ sphereInclusion n (x i)

/-- The factors of the inclusion of finite torus models are the sphere inclusions. -/
@[simp]
theorem torusModelInclusion_apply (x : ET ι n) (i : ι) :
    torusModelInclusion ι n x i = sphereInclusion n (x i) :=
  (rfl)

/-- The inclusion of finite torus models is a closed embedding. -/
theorem isClosedEmbedding_torusModelInclusion : IsClosedEmbedding (torusModelInclusion ι n) :=
  IsClosedEmbedding.piMap fun _ ↦ isClosedEmbedding_sphereInclusion n

@[fun_prop]
theorem continuous_torusModelInclusion : Continuous (torusModelInclusion ι n) :=
  (isClosedEmbedding_torusModelInclusion ι n).continuous

theorem torusModelInclusion_injective : Function.Injective (torusModelInclusion ι n) :=
  (isClosedEmbedding_torusModelInclusion ι n).injective

variable {ι n}

/-- The inclusion of finite torus models is equivariant for the torus. -/
theorem torusModelInclusion_op_smul (t : ι → sphere (0 : ℂ) 1) (x : ET ι n) :
    torusModelInclusion ι n (op t • x) = op t • torusModelInclusion ι n x := by
  ext1 i
  simp [torusModelRightAction_op_smul, sphereInclusion_smul]

/-- The inclusion of finite torus models covers the coordinatewise inclusion
`(CPⁿ)^ι → (CPⁿ⁺¹)^ι`. -/
theorem torusModelProj_torusModelInclusion (x : ET ι n) :
    torusModelProj ι (n + 1) (torusModelInclusion ι n x) =
      fun i ↦ inclusion n (torusModelProj ι n x i) := by
  ext i
  simp [inclusion_mk]

/-- The inclusion of finite torus models, as a map of principal bundles over the coordinatewise
inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι`: it sends the fibre over `b` to the fibre over the image of `b`. -/
def torusModelInclusionFiber (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) :
    MapFiber (torusModelProj ι (n + 1)) (ContinuousMap.piMap (fun _ : ι ↦ inclusion n) b) :=
  ⟨torusModelInclusion ι n x.val, by
    rw [torusModelProj_torusModelInclusion, x.property, ContinuousMap.coe_piMap]
    ext i
    rw [Pi.map_apply]⟩

/-- The inclusion of finite torus models on the fibres is `torusModelInclusion`. -/
@[simp]
theorem coe_torusModelInclusionFiber (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) :
    (torusModelInclusionFiber b x : ET ι (n + 1)) = torusModelInclusion ι n x.val :=
  (rfl)

/-- The inclusion of finite torus models is equivariant on the fibres. -/
theorem torusModelInclusionFiber_op_smul (b : ι → ComplexProjectiveSpace n)
    (x : MapFiber (torusModelProj ι n) b) (t : ι → sphere (0 : ℂ) 1) :
    torusModelInclusionFiber b (op t • x) = op t • torusModelInclusionFiber b x :=
  Subtype.ext <| by
    simp only [coe_torusModelInclusionFiber, coe_torusModelFiberAction_smul,
      torusModelInclusion_op_smul]

/-- The inclusion of finite torus models is continuous as a map of the total spaces of their
fibres. -/
theorem continuous_torusModelInclusionFiber :
    Continuous fun x : Bundle.TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦
      Bundle.TotalSpace.mk' (ι → sphere (0 : ℂ) 1)
        (ContinuousMap.piMap (fun _ : ι ↦ inclusion n) x.proj)
        (torusModelInclusionFiber x.proj x.snd) := by
  have h : (fun x : Bundle.TotalSpace (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) ↦
      Bundle.TotalSpace.mk' (ι → sphere (0 : ℂ) 1)
        (ContinuousMap.piMap (fun _ : ι ↦ inclusion n) x.proj)
        (torusModelInclusionFiber x.proj x.snd)) =
      (MapFiber.totalSpaceHomeomorph _ (torusModelProj ι (n + 1))).symm ∘
        torusModelInclusion ι n ∘ MapFiber.totalSpaceHomeomorph _ (torusModelProj ι n) := by
    funext x
    apply (MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1)
      (torusModelProj ι (n + 1))).injective
    simp
  rw [h]
  fun_prop

end TauCeti.ComplexProjectiveSpace
