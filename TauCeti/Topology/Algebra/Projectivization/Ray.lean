/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.LinearAlgebra.Projectivization.UnitSphere
public import TauCeti.LinearAlgebra.Ray
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Algebra.Projectivization.Action

/-!
# The sphere of rays

This file gives the sphere of rays `S(V) = Module.Ray ℝ V` of a real vector space `V` the
quotient topology of `V ∖ {0}` along `v ↦ [v]₊`, following
`HigherTeichmullerTheoryDictionary` §1.1. The space of rays is compact and Hausdorff in finite
dimension and is homeomorphic to the unit sphere. The projection `π : S(V) → ℙ(V)` identifies
antipodal rays, is a two-sheeted covering map, and restricts to homeomorphisms from the open
hemispheres `S_f` and `S_{-f}` onto the affine chart `A_f` of a continuous linear form `f`.

We also record the actions of `GL(V)` on rays and lines, the transport of affine charts and
hemispheres, and the antipodal involution.

## Main results

* `Module.Ray.instTopologicalSpace`: the quotient topology on `Module.Ray ℝ V`.
* `Module.Ray.unitSphereHomeomorph`: the unit sphere is homeomorphic to `S(V)`.
* `Module.Ray.instCompactSpace`, `Module.Ray.instT2Space`: compactness and Hausdorffness.
* `Projectivization.rayProjection`: the projection `π : S(V) → ℙ(V)`.
* `Projectivization.rayProjection_eq_iff`: two rays have the same image exactly when they are
  equal or antipodal.
* `Projectivization.isCoveringMap_rayProjection`: `π` is a covering map.
* `Projectivization.hemisphereHomeomorph`: `S_f ≃ₜ A_f` and `S_{-f} ≃ₜ A_f`.
* `Module.Ray.negHomeomorph`: the antipodal involution, with no fixed point.
* `Module.Ray.mapHomeomorph`: a linear equivalence acts on rays by a homeomorphism.
* `Module.Ray.continuousSMul`: `GL(V)` acts jointly continuously on rays.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Module.Ray

section Topology

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]

/-- The quotient topology on the sphere of rays `S(V) = Module.Ray ℝ V`: a set of rays is open
when its preimage in `V ∖ {0}` under `v ↦ [v]₊` is open. -/
instance instTopologicalSpace : TopologicalSpace (Module.Ray ℝ V) :=
  TopologicalSpace.coinduced
    (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) inferInstance

/-- The map `v ↦ [v]₊` from `V ∖ {0}` to `S(V)` is a quotient map. -/
theorem isQuotientMap_rayOfNeZero :
    IsQuotientMap (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro x
  exact ⟨⟨x.someVector, x.someVector_ne_zero⟩, by simp⟩

/-- The map `v ↦ [v]₊` from `V ∖ {0}` to `S(V)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_rayOfNeZero :
    Continuous (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) :=
  isQuotientMap_rayOfNeZero.continuous

/-- The map `v ↦ [v]₊` from `V ∖ {0}` to `S(V)` is an open quotient map: the saturation of an
open set is a union of positive scalar multiples of it. -/
theorem isOpenQuotientMap_rayOfNeZero [ContinuousSMul ℝ V] :
    IsOpenQuotientMap (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) := by
  refine ⟨isQuotientMap_rayOfNeZero.surjective, isQuotientMap_rayOfNeZero.continuous, ?_⟩
  intro U hU
  rw [← isQuotientMap_rayOfNeZero.isOpen_preimage]
  have hpre : (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) ⁻¹'
      ((fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) '' U) =
      {w : {v : V // v ≠ 0} | ∃ v ∈ U, SameRay ℝ (w : V) (v : V)} := by
    ext w
    simp only [mem_preimage, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨v, hvU, hvw⟩
      exact ⟨v, hvU, ((ray_eq_iff v.property w.property).mp hvw).symm⟩
    · rintro ⟨v, hvU, hsame⟩
      exact ⟨v, hvU, (ray_eq_iff v.property w.property).mpr hsame.symm⟩
  rw [hpre]
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨v, hvU, hsame⟩ := hw
  obtain ⟨r, hr, hw⟩ := hsame.exists_pos_right w.property v.property
  obtain ⟨O, hO, hUO⟩ := isOpen_induced_iff.mp hU
  have hvO : (v : V) ∈ O := by
    rw [← hUO] at hvU
    exact hvU
  have hopen : IsOpen ((fun x : V => r • x) '' O) :=
    isOpenMap_smul₀ (ne_of_gt hr) O hO
  have hsub : (fun x : V => r • x) '' O ⊆
      {x : V | ∃ v ∈ U, SameRay ℝ x (v : V)} := by
    rintro _ ⟨y, hyO, rfl⟩
    by_cases hy0 : y = 0
    · refine ⟨v, hvU, ?_⟩
      rw [hy0]
      simp
    · refine ⟨⟨y, hy0⟩, ?_, SameRay.sameRay_pos_smul_left y hr⟩
      rw [← hUO]
      exact hyO
  have hnhds : {x : V | ∃ v ∈ U, SameRay ℝ x (v : V)} ∈ 𝓝 (w : V) :=
    hw ▸ Filter.mem_of_superset (hopen.mem_nhds (show r • (v : V) ∈ (fun x : V => r • x) '' O from
      ⟨(v : V), hvO, rfl⟩)) hsub
  rw [nhds_induced, Filter.mem_comap]
  exact ⟨_, hnhds, fun _ hx => hx⟩

end Topology

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The sphere of rays is Hausdorff** for a real normed space: the quotient relation is that the
normalized representatives agree. -/
instance instT2Space : T2Space (Module.Ray ℝ V) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_rayOfNeZero]
  have hrel : {q : {v : V // v ≠ 0} × {v : V // v ≠ 0} |
      rayOfNeZero ℝ q.1.val q.1.property = rayOfNeZero ℝ q.2.val q.2.property} =
      {q : {v : V // v ≠ 0} × {v : V // v ≠ 0} |
        ‖(q.1 : V)‖⁻¹ • (q.1 : V) = ‖(q.2 : V)‖⁻¹ • (q.2 : V)} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    rw [ray_eq_iff q.1.property q.2.property,
      sameRay_iff_inv_norm_smul_eq_of_ne q.1.property q.2.property]
  rw [hrel]
  have h1 : Continuous fun q : {v : V // v ≠ 0} × {v : V // v ≠ 0} =>
      ‖(q.1 : V)‖⁻¹ • (q.1 : V) :=
    ((continuous_norm.comp (continuous_subtypeVal.comp continuous_fst)).inv₀
      fun q => norm_ne_zero_iff.2 q.1.property).smul (continuous_subtypeVal.comp continuous_fst)
  have h2 : Continuous fun q : {v : V // v ≠ 0} × {v : V // v ≠ 0} =>
      ‖(q.2 : V)‖⁻¹ • (q.2 : V) :=
    ((continuous_norm.comp (continuous_subtypeVal.comp continuous_snd)).inv₀
      fun q => norm_ne_zero_iff.2 q.2.property).smul (continuous_subtypeVal.comp continuous_snd)
  exact isClosed_eq h1 h2

/-- The equivalence between the unit sphere and the sphere of rays, as a map. -/
private noncomputable def unitSphereEquiv : Metric.sphere (0 : V) 1 ≃ Module.Ray ℝ V where
  toFun u := rayOfNeZero ℝ (u : V) (ne_zero_of_mem_sphere one_ne_zero u)
  invFun x := ⟨NormedSpace.normalize x.someVector, by
    rw [mem_sphere_zero_iff_norm]
    have hnorm : ‖x.someVector‖ ≠ 0 := norm_ne_zero_iff.2 x.someVector_ne_zero
    simp [NormedSpace.normalize, norm_smul, hnorm]⟩
  left_inv u := by
    apply Subtype.ext
    set x : Module.Ray ℝ V := rayOfNeZero ℝ (u : V) (ne_zero_of_mem_sphere one_ne_zero u)
    obtain ⟨r, hr, hrv⟩ := Module.Ray.exists_pos_someVector_eq_smul
      (x := x) (v := (u : V)) (ne_zero_of_mem_sphere one_ne_zero u) rfl
    change NormedSpace.normalize x.someVector = (u : V)
    rw [hrv, NormedSpace.normalize_smul_of_pos hr,
      NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)]
  right_inv x := by
    have hpos : 0 < ‖x.someVector‖ := norm_pos_iff.2 x.someVector_ne_zero
    have hsame : SameRay ℝ (NormedSpace.normalize x.someVector) x.someVector := by
      have h := SameRay.sameRay_pos_smul_left (R := ℝ)
        (NormedSpace.normalize x.someVector) hpos
      have hnorm : ‖x.someVector‖ • NormedSpace.normalize x.someVector = x.someVector :=
        NormedSpace.norm_smul_normalize x.someVector
      rw [hnorm] at h
      exact h.symm
    conv_rhs => rw [← Module.Ray.someVector_ray x]
    rw [ray_eq_iff]
    exact hsame

/-- **The unit sphere is the sphere of rays.** In a finite-dimensional real normed space, the map
 ↦ [v]₊ is a homeomorphism from the unit sphere onto S(V), with inverse [v]₊ ↦ v / ‖v‖. -/
noncomputable def unitSphereHomeomorph [FiniteDimensional ℝ V] :
    Metric.sphere (0 : V) 1 ≃ₜ Module.Ray ℝ V := by
  have : CompactSpace (Metric.sphere (0 : V) 1) := by
    have : ProperSpace V := FiniteDimensional.proper_rclike ℝ V
    exact isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  exact Continuous.homeoOfEquivCompactToT2 (f := unitSphereEquiv)
    (by
      change Continuous fun u : Metric.sphere (0 : V) 1 =>
        rayOfNeZero ℝ (u : V) (ne_zero_of_mem_sphere one_ne_zero u)
      have hval : Continuous fun u : Metric.sphere (0 : V) 1 => (u : V) :=
        continuous_subtypeVal
      have hsub : Continuous fun u : Metric.sphere (0 : V) 1 =>
          (⟨(u : V), ne_zero_of_mem_sphere one_ne_zero u⟩ : {v : V // v ≠ 0}) :=
        Continuous.subtype_mk hval fun u => ne_zero_of_mem_sphere one_ne_zero u
      simpa only [Function.comp_def] using
        (Module.Ray.continuous_rayOfNeZero (V := V)).comp hsub)

/-- **The sphere of rays is compact** for a finite-dimensional real normed space: it is a
continuous image of the compact unit sphere. -/
instance instCompactSpace [FiniteDimensional ℝ V] : CompactSpace (Module.Ray ℝ V) := by
  have : ProperSpace V := FiniteDimensional.proper_rclike ℝ V
  have : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  exact Function.Surjective.compactSpace (f := unitSphereHomeomorph)
    unitSphereHomeomorph.continuous unitSphereHomeomorph.surjective

/-- The antipodal map `[v]₊ ↦ [-v]₊` as a homeomorphism of the sphere of rays. -/
@[expose]
noncomputable def negHomeomorph : Module.Ray ℝ V ≃ₜ Module.Ray ℝ V where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := by
    rw [(Module.Ray.isQuotientMap_rayOfNeZero (V := V)).continuous_iff]
    have h : (fun x : Module.Ray ℝ V => -x) ∘
        (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) =
        fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ (-v.val) (neg_ne_zero.2 v.property) := by
      funext v
      simp
    rw [h]
    exact continuous_rayOfNeZero.comp
      (Continuous.subtype_mk continuous_subtypeVal.neg fun v => neg_ne_zero.2 v.property)
  continuous_invFun := by
    rw [isQuotientMap_rayOfNeZero.continuous_iff]
    have h : (fun x : Module.Ray ℝ V => -x) ∘
        (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) =
        fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ (-v.val) (neg_ne_zero.2 v.property) := by
      funext v
      simp
    rw [h]
    exact continuous_rayOfNeZero.comp
      (Continuous.subtype_mk continuous_subtypeVal.neg fun v => neg_ne_zero.2 v.property)

/-- The antipodal homeomorphism has no fixed point. -/
theorem negHomeomorph_ne_self (x : Module.Ray ℝ V) : negHomeomorph x ≠ x :=
  by
    change -x ≠ x
    exact (Module.Ray.ne_neg_self x).symm

end Normed

end Module.Ray

namespace TauCeti

section GeneralLinearGroupAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Joint continuity of the action of `GL(V)` on `V`.** In a finite-dimensional normed real
vector space, evaluation `(g, v) ↦ g v` is jointly continuous for the forward-and-inverse
topology on `LinearMap.GeneralLinearGroup ℝ V`. -/
instance instContinuousSMulGeneralLinearGroup :
    ContinuousSMul (LinearMap.GeneralLinearGroup ℝ V) V where
  continuous_smul := by
    let _ : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
    let e := TauCeti.generalLinearContinuousMulEquiv (K := ℝ) (V := V)
    have h : Continuous fun p : LinearMap.GeneralLinearGroup ℝ V × V =>
        ((e p.1 : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) p.2 :=
      (TauCeti.continuous_linearEquiv_apply (K := ℝ) (V := V)).comp
        ((e.continuous.comp continuous_fst).prodMk continuous_snd)
    refine h.congr fun p => ?_
    have hp : ((e p.1 : V ≃ₗ[ℝ] V) : Module.End ℝ V) = p.1 :=
      TauCeti.coe_generalLinearContinuousMulEquiv_apply (K := ℝ) (V := V) p.1
    exact congrArg (fun f : Module.End ℝ V => f p.2) hp |>.trans (by rfl)

end GeneralLinearGroupAction

end TauCeti

namespace Module.Ray

section GeneralLinearGroupAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear equivalence acts on the sphere of rays by a homeomorphism. -/
@[expose]
noncomputable def mapHomeomorph (e : V ≃ₗ[ℝ] V) : Module.Ray ℝ V ≃ₜ Module.Ray ℝ V where
  toFun := Module.Ray.map e
  invFun := Module.Ray.map e.symm
  left_inv x := by
    rw [← Module.Ray.map_trans e e.symm]
    simp
  right_inv x := by
    rw [← Module.Ray.map_trans e.symm e]
    simp
  continuous_toFun := by
    rw [isQuotientMap_rayOfNeZero.continuous_iff]
    have h : (Module.Ray.map e) ∘ (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) =
        fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ (e v.val) (e.map_ne_zero_iff.2 v.property) := by
      funext v
      simp
    rw [h]
    have hsub : Continuous fun v : {v : V // v ≠ 0} =>
        (⟨e v.val, e.map_ne_zero_iff.2 v.property⟩ : {v : V // v ≠ 0}) :=
      Continuous.subtype_mk
        (e.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtypeVal)
        fun v => e.map_ne_zero_iff.2 v.property
    exact (Module.Ray.continuous_rayOfNeZero (V := V)).comp hsub
  continuous_invFun := by
    rw [(Module.Ray.isQuotientMap_rayOfNeZero (V := V)).continuous_iff]
    have h : (Module.Ray.map e.symm) ∘
        (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) =
        fun v : {v : V // v ≠ 0} =>
          rayOfNeZero ℝ (e.symm v.val) (e.symm.map_ne_zero_iff.2 v.property) := by
      funext v
      simp
    rw [h]
    have hsub : Continuous fun v : {v : V // v ≠ 0} =>
        (⟨e.symm v.val, e.symm.map_ne_zero_iff.2 v.property⟩ : {v : V // v ≠ 0}) :=
      Continuous.subtype_mk
        (e.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtypeVal)
        fun v => e.symm.map_ne_zero_iff.2 v.property
    exact (Module.Ray.continuous_rayOfNeZero (V := V)).comp hsub

/-- Each element of `GL(V)` acts on the sphere of rays by a homeomorphism. -/
@[expose]
noncomputable def smulHomeomorph (g : LinearMap.GeneralLinearGroup ℝ V) :
    Module.Ray ℝ V ≃ₜ Module.Ray ℝ V :=
  mapHomeomorph g.toLinearEquiv

/-- The homeomorphism `smulHomeomorph g` is the action of `g`. -/
@[simp]
theorem smulHomeomorph_apply (g : LinearMap.GeneralLinearGroup ℝ V) (x : Module.Ray ℝ V) :
    smulHomeomorph g x = g • x := by
  have _ : FiniteDimensional ℝ V := inferInstance
  induction x using Module.Ray.ind with
  | h v hv =>
    change Module.Ray.map (g.toLinearEquiv) (rayOfNeZero ℝ v hv) = g • rayOfNeZero ℝ v hv
    rw [Module.Ray.map_apply, smul_rayOfNeZero]
    have hgv : (g.toLinearEquiv : V → V) v = g • v := by
      change (g : V → V) v = (g : Module.End ℝ V) v
      rfl
    rw [ray_eq_iff]
    rw [hgv]

/-- **Joint continuity of the action of `GL(V)` on the sphere of rays.** -/
instance instContinuousSMulRay :
    ContinuousSMul (LinearMap.GeneralLinearGroup ℝ V) (Module.Ray ℝ V) where
  continuous_smul := by
    rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_rayOfNeZero).isQuotientMap.continuous_iff]
    have hcont : Continuous fun p : LinearMap.GeneralLinearGroup ℝ V × {v : V // v ≠ 0} =>
        (⟨p.1 • (p.2 : V), (smul_ne_zero_iff_ne p.1).2 p.2.property⟩ :
          {v : V // v ≠ 0}) :=
      Continuous.subtype_mk
        (continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
        fun p => (smul_ne_zero_iff_ne p.1).2 p.2.property
    refine (continuous_rayOfNeZero.comp hcont).congr fun p => ?_
    exact (smul_rayOfNeZero p.1 (p.2 : V) p.2.property).symm

end GeneralLinearGroupAction

end Module.Ray

namespace Projectivization

section Projection

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The projection `π : S(V) → ℙ(V)`, `[v]₊ ↦ [v]`, from the sphere of rays to projective
space. It identifies a ray with its negative. -/
@[expose]
noncomputable def rayProjection : Module.Ray ℝ V → ℙ ℝ V :=
  Quotient.lift (fun v : RayVector ℝ V => mk ℝ (v : V) v.property) fun v w h => by
    rw [mk_eq_mk_iff' ℝ (v : V) (w : V) v.property w.property]
    obtain ⟨r, _, hvw⟩ := h.exists_pos_right v.property w.property
    exact ⟨r, hvw.symm⟩

/-- On a nonzero vector, the projection is `[v]₊ ↦ [v]`. -/
@[simp]
theorem rayProjection_rayOfNeZero (v : V) (hv : v ≠ 0) :
    rayProjection (rayOfNeZero ℝ v hv) = mk ℝ v hv :=
  rfl

/-- The projection sends the antipodal ray to the same projective point. -/
@[simp]
theorem rayProjection_neg (x : Module.Ray ℝ V) : rayProjection (-x) = rayProjection x := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [neg_rayOfNeZero, rayProjection_rayOfNeZero, rayProjection_rayOfNeZero,
      mk_eq_mk_iff' ℝ (-v) v (neg_ne_zero.2 hv) hv]
    exact ⟨-1, by simp⟩

/-- **The projection `π : S(V) → ℙ(V)` is continuous.** -/
@[continuity, fun_prop]
theorem continuous_rayProjection [TopologicalSpace V] :
    Continuous (rayProjection (V := V)) := by
  rw [Module.Ray.isQuotientMap_rayOfNeZero.continuous_iff]
  exact continuous_mk continuous_subtypeVal fun v => v.property

/-- **The projection `π : S(V) → ℙ(V)` is surjective.** -/
theorem rayProjection_surjective : Function.Surjective (rayProjection (V := V)) := by
  intro x
  exact ⟨rayOfNeZero ℝ x.rep x.rep_ne_zero, by simp⟩

/-- The projection of a ray is the projective point of its chosen representative. -/
@[simp]
theorem rayProjection_someVector (x : Module.Ray ℝ V) :
    rayProjection x = mk ℝ x.someVector x.someVector_ne_zero := by
  conv_lhs => rw [← Module.Ray.someVector_ray x]
  rw [rayProjection_rayOfNeZero]

/-- **The fibres of `π` are the antipodal pairs.** Two rays have the same image in `ℙ(V)` exactly
when they are equal or antipodal. -/
theorem rayProjection_eq_iff {x y : Module.Ray ℝ V} :
    rayProjection x = rayProjection y ↔ y = x ∨ y = -x := by
  induction x using Module.Ray.ind with
  | h v hv =>
    induction y using Module.Ray.ind with
    | h w hw =>
      rw [rayProjection_rayOfNeZero, rayProjection_rayOfNeZero, mk_eq_mk_iff' ℝ v w hv hw]
      constructor
      · rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact hv (by simpa using ha.symm)
        rcases lt_or_gt_of_ne ha0 with hneg | hpos
        · right
          rw [neg_rayOfNeZero, ray_eq_iff]
          have h' : SameRay ℝ w ((-a) • w) := SameRay.sameRay_pos_smul_right w (by linarith)
          have hneg' : (-a) • w = -v := by rw [neg_smul, ha]
          rwa [hneg'] at h'
        · left
          rw [ray_eq_iff]
          have h' : SameRay ℝ w (a • w) := SameRay.sameRay_pos_smul_right w hpos
          rwa [ha] at h'
      · rintro (h | h)
        · rw [ray_eq_iff] at h
          obtain ⟨r, _, hwr⟩ := h.exists_pos_left hw hv
          exact ⟨r, hwr⟩
        · rw [neg_rayOfNeZero, ray_eq_iff] at h
          obtain ⟨r, _, hwr⟩ := h.exists_pos_left hw (neg_ne_zero.2 hv)
          refine ⟨-r, ?_⟩
          rw [neg_smul, hwr, neg_neg]

end Projection

section Hemisphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The open hemisphere `S_f = {[v]₊ : f v > 0}` of a linear form `f` in the sphere of rays. -/
@[expose]
noncomputable def hemisphere (f : V →ₗ[ℝ] ℝ) : Set (Module.Ray ℝ V) :=
  {x | 0 < f x.someVector}

/-- On a representative, membership in the hemisphere is positivity of `f`. -/
theorem mem_hemisphere_iff {f : V →ₗ[ℝ] ℝ} {v : V} (hv : v ≠ 0) :
    rayOfNeZero ℝ v hv ∈ hemisphere f ↔ 0 < f v := by
  obtain ⟨r, hr, hrv⟩ := Module.Ray.exists_pos_someVector_eq_smul
    (x := rayOfNeZero ℝ v hv) hv rfl
  change 0 < f (rayOfNeZero ℝ v hv).someVector ↔ 0 < f v
  rw [hrv, map_smul, smul_eq_mul]
  exact mul_pos_iff_of_pos_left hr

/-- The open hemisphere is open. -/
theorem isOpen_hemisphere {f : V →ₗ[ℝ] ℝ} (hf : Continuous f) : IsOpen (hemisphere f) := by
  rw [← Module.Ray.isQuotientMap_rayOfNeZero.isOpen_preimage]
  have hpre : (fun v : {v : V // v ≠ 0} => rayOfNeZero ℝ v.val v.property) ⁻¹' hemisphere f =
      {v : {v : V // v ≠ 0} | 0 < f v.val} := by
    ext v
    exact mem_hemisphere_iff v.property
  rw [hpre]
  exact isOpen_lt continuous_const (hf.comp continuous_subtypeVal)

/-- The antipodal map exchanges the hemispheres `S_f` and `S_{-f}`. -/
theorem neg_mem_hemisphere_iff {f : V →ₗ[ℝ] ℝ} (x : Module.Ray ℝ V) :
    -x ∈ hemisphere f ↔ x ∈ hemisphere (-f) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [neg_rayOfNeZero, mem_hemisphere_iff (neg_ne_zero.2 hv), mem_hemisphere_iff hv]
    simp [LinearMap.neg_apply]

/-- A projective point lies in the affine chart `A_f` exactly when its ray lies in one of the two
hemispheres `S_f` or `S_{-f}`. -/
theorem rayProjection_mem_linearProjectionDomain_iff {f : V →ₗ[ℝ] ℝ} {x : Module.Ray ℝ V} :
    rayProjection x ∈ linearProjectionDomain f ↔ x ∈ hemisphere f ∨ x ∈ hemisphere (-f) := by
  induction x using Module.Ray.ind with
  | h v hv =>
    rw [rayProjection_rayOfNeZero, mk_mem_linearProjectionDomain_iff, mem_hemisphere_iff hv,
      mem_hemisphere_iff hv]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · right
        simpa [LinearMap.neg_apply] using hlt
      · left
        exact hgt
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt (by simpa [LinearMap.neg_apply] using h)

/-- The preimage of the affine chart `A_f` under `π` is the union of the two open hemispheres. -/
theorem rayProjection_preimage_linearProjectionDomain (f : V →ₗ[ℝ] ℝ) :
    rayProjection ⁻¹' linearProjectionDomain f = hemisphere f ∪ hemisphere (-f) := by
  ext x
  exact rayProjection_mem_linearProjectionDomain_iff

/-- The affine chart of `-f` is the affine chart of `f`. -/
theorem linearProjectionDomain_neg (f : V →ₗ[ℝ] ℝ) :
    linearProjectionDomain (-f) = linearProjectionDomain f := by
  ext x
  simp [mem_linearProjectionDomain_iff]

/-- The two hemispheres are disjoint. -/
theorem disjoint_hemisphere (f : V →ₗ[ℝ] ℝ) :
    Disjoint (hemisphere f) (hemisphere (-f)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  change 0 < f x.someVector at hx
  change 0 < (-f) x.someVector at hx'
  have hlt : f x.someVector < 0 := by simpa [LinearMap.neg_apply] using hx'
  linarith

/-- **The projection restricts to a homeomorphism from an open hemisphere `S_f` onto the affine
chart `A_f`.** -/
@[expose]
noncomputable def hemisphereHomeomorph (f : V →ₗ[ℝ] ℝ) (hf : Continuous f) :
    {x : Module.Ray ℝ V // x ∈ hemisphere f} ≃ₜ
      {x : ℙ ℝ V // x ∈ linearProjectionDomain f} where
  toFun x := ⟨rayProjection x.val,
    rayProjection_mem_linearProjectionDomain_iff.mpr (Or.inl x.property)⟩
  invFun y := ⟨rayOfNeZero ℝ (normalizedRep f y.val) (normalizedRep_ne_zero y.property), by
    rw [mem_hemisphere_iff (normalizedRep_ne_zero y.property), apply_normalizedRep y.property]
    norm_num⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    set v : V := x.val.someVector
    have hv : v ≠ 0 := x.val.someVector_ne_zero
    have hfpos : 0 < f v := x.property
    have hπ : rayProjection x.val = mk ℝ v hv := rayProjection_someVector x.val
    have hnr : normalizedRep f (rayProjection x.val) = (f v)⁻¹ • v := by
      rw [hπ, normalizedRep_mk]
    have hpos : 0 < (f v)⁻¹ := inv_pos.mpr hfpos
    have hsame : SameRay ℝ (normalizedRep f (rayProjection x.val)) x.val.someVector := by
      rw [hnr]
      exact SameRay.sameRay_pos_smul_left v hpos
    conv_rhs => rw [← Module.Ray.someVector_ray x.val]
    rw [ray_eq_iff]
    exact hsame
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [rayProjection_rayOfNeZero, mk_normalizedRep y.property]
  continuous_toFun := by
    have h : Continuous fun x : {x : Module.Ray ℝ V // x ∈ hemisphere f} =>
        rayProjection (x : Module.Ray ℝ V) := by
      simpa only [Function.comp_def] using
        continuous_rayProjection.comp continuous_subtypeVal
    exact Continuous.subtype_mk
      (p := fun y : ℙ ℝ V => y ∈ linearProjectionDomain f) h
      fun x => rayProjection_mem_linearProjectionDomain_iff.mpr (Or.inl x.property)
  continuous_invFun := by
    have hnorm : Continuous fun y : {y : ℙ ℝ V // y ∈ linearProjectionDomain f} =>
        (⟨normalizedRep f y.val, normalizedRep_ne_zero y.property⟩ : {v : V // v ≠ 0}) :=
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_normalizedRep hf)).subtype_mk _
    have h : Continuous fun y : {y : ℙ ℝ V // y ∈ linearProjectionDomain f} =>
        rayOfNeZero ℝ (normalizedRep f y.val) (normalizedRep_ne_zero y.property) := by
      simpa only [Function.comp_def] using
        (Module.Ray.continuous_rayOfNeZero (V := V)).comp hnorm
    exact Continuous.subtype_mk
      (p := fun z : Module.Ray ℝ V => z ∈ hemisphere f) h fun y => by
        rw [mem_hemisphere_iff (normalizedRep_ne_zero y.property),
          apply_normalizedRep y.property]
        norm_num

/-- The homeomorphism `hemisphereHomeomorph f hf` is the projection `π`. -/
@[simp]
theorem hemisphereHomeomorph_apply (f : V →ₗ[ℝ] ℝ) (hf : Continuous f)
    (x : {x : Module.Ray ℝ V // x ∈ hemisphere f}) :
    ((hemisphereHomeomorph f hf x : {y : ℙ ℝ V // y ∈ linearProjectionDomain f}) : ℙ ℝ V) =
      rayProjection x.val :=
  by simp [hemisphereHomeomorph]

/-- The homeomorphism from `S_{-f}` onto `A_f`: the projection `π` restricted to the other
hemisphere. -/
@[expose]
noncomputable def negHemisphereHomeomorph (f : V →ₗ[ℝ] ℝ) (hf : Continuous f) :
    {x : Module.Ray ℝ V // x ∈ hemisphere (-f)} ≃ₜ
      {x : ℙ ℝ V // x ∈ linearProjectionDomain f} :=
  (hemisphereHomeomorph (-f) hf.neg).trans
    (Homeomorph.setCongr (linearProjectionDomain_neg f))

/-- The homeomorphism `negHemisphereHomeomorph f hf` is also the projection `π`. -/
@[simp]
theorem negHemisphereHomeomorph_apply (f : V →ₗ[ℝ] ℝ) (hf : Continuous f)
    (x : {x : Module.Ray ℝ V // x ∈ hemisphere (-f)}) :
    ((negHemisphereHomeomorph f hf x : {y : ℙ ℝ V // y ∈ linearProjectionDomain f}) : ℙ ℝ V) =
      rayProjection x.val :=
  by
    change ((hemisphereHomeomorph (-f) hf.neg x :
        {y : ℙ ℝ V // y ∈ linearProjectionDomain (-f)}) : ℙ ℝ V) = rayProjection x.val
    rw [hemisphereHomeomorph_apply]

end Hemisphere

section Covering

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The open chart of `π` on the hemisphere `S_f`, with open source `S_f` and open target
`A_f`. -/
@[expose]
noncomputable def hemisphereOpenPartialHomeomorph (f : V →ₗ[ℝ] ℝ) (hf : Continuous f)
    (h : Nonempty (Module.Ray ℝ V)) :
    OpenPartialHomeomorph (Module.Ray ℝ V) (ℙ ℝ V) :=
  let e : PartialEquiv (Module.Ray ℝ V) (ℙ ℝ V) :=
    { toFun := rayProjection
      invFun := fun y => by
        classical
        exact if hy : y ∈ linearProjectionDomain f then
          rayOfNeZero ℝ (normalizedRep f y) (normalizedRep_ne_zero hy)
        else Classical.choice h
      source := hemisphere f
      target := linearProjectionDomain f
      map_source' := fun x hx => rayProjection_mem_linearProjectionDomain_iff.mpr (Or.inl hx)
      map_target' := fun y hy => by
        rw [dite_eq_left hy, mem_hemisphere_iff (normalizedRep_ne_zero hy)]
        rw [apply_normalizedRep hy]
        norm_num
      left_inv' := fun x hx => by
        rw [dite_eq_left (rayProjection_mem_linearProjectionDomain_iff.mpr (Or.inl hx))]
        set v : V := x.someVector
        have hv : v ≠ 0 := x.someVector_ne_zero
        have hfpos : 0 < f v := hx
        have hπ : rayProjection x = mk ℝ v hv := rayProjection_someVector x
        have hnr : normalizedRep f (rayProjection x) = (f v)⁻¹ • v := by
          rw [hπ, normalizedRep_mk]
        have hpos : 0 < (f v)⁻¹ := inv_pos.mpr hfpos
        have hsame : SameRay ℝ (normalizedRep f (rayProjection x)) x.someVector := by
          rw [hnr]
          exact SameRay.sameRay_pos_smul_left v hpos
        conv_rhs => rw [← Module.Ray.someVector_ray x]
        rw [ray_eq_iff]
        exact hsame
      right_inv' := fun y hy => by
        rw [dite_eq_left hy]
        rw [rayProjection_rayOfNeZero, mk_normalizedRep hy] }
  OpenPartialHomeomorph.ofContinuousOpenRestrict e
    (continuous_rayProjection.continuousOn)
    (by
      have hrestrict : (hemisphere f).domRestrict (rayProjection (V := V)) =
          (Subtype.val : ↥(linearProjectionDomain f) → ℙ ℝ V) ∘
            (hemisphereHomeomorph f hf) := by
        funext x
        exact (hemisphereHomeomorph_apply f hf x).symm
      rw [hrestrict]
      exact (isOpen_linearProjectionDomain hf).isOpenEmbedding_subtypeVal.isOpenMap.comp
        (hemisphereHomeomorph f hf).isOpenMap)
    (isOpen_hemisphere hf)

/-- The projection `π : S(V) → ℙ(V)` is a local homeomorphism. -/
theorem isLocalHomeomorph_rayProjection :
    IsLocalHomeomorph (rayProjection (V := V)) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  by_cases h : Nonempty (Module.Ray ℝ V)
  · refine IsLocalHomeomorphOn.mk _ _ fun x _ => ?_
    obtain ⟨f₀, hf₀⟩ := SeparatingDual.exists_ne_zero (R := ℝ) x.someVector_ne_zero
    let f : V →ₗ[ℝ] ℝ := (f₀ : V →L[ℝ] ℝ)
    have hf : Continuous f := f₀.continuous
    have hsign : x ∈ hemisphere f ∨ x ∈ hemisphere (-f) := by
      change 0 < f x.someVector ∨ 0 < (-f) x.someVector
      rcases lt_or_gt_of_ne hf₀ with hneg | hpos
      · right
        change 0 < -f₀ x.someVector
        linarith
      · left
        simpa [f] using hpos
    rcases hsign with hx | hx
    · refine ⟨hemisphereOpenPartialHomeomorph f hf h, hx, ?_⟩
      intro _ _; rfl
    · refine ⟨hemisphereOpenPartialHomeomorph (-f) hf.neg h, hx, ?_⟩
      intro _ _; rfl
  · rw [not_nonempty_iff] at h
    exact fun x => (h.false x).elim

/-- **The projection `π : S(V) → ℙ(V)` is a covering map** for a finite-dimensional real normed
space: it is a local homeomorphism from the compact space `S(V)` to the Hausdorff space `ℙ(V)`. -/
theorem isCoveringMap_rayProjection [FiniteDimensional ℝ V] :
    IsCoveringMap (rayProjection (V := V)) := by
  rw [← isLocalHomeomorph_iff_isCoveringMap]
  exact isLocalHomeomorph_rayProjection

end Covering

end Projectivization

end
