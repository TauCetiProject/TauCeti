/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.Topology.Homotopy.Path

/-!
# The source projection of a mapping-path fibre

For `f : C(B, K)` and `k : K`, the mapping-path fibre `MappingPathFiber f k` consists of a point
`b` of `B` and a path in `K` from `f b` to `k`. Its projection to `B` is a Hurewicz fibration with
an explicit lifting function: the lift of a path `β` from `(b, γ)` at time `s` is `β s` together
with `f ∘ β` run backwards on `[0, s]` followed by `γ`, at speed `1 + s`. At `s = 1` this is the
concatenation `(f ∘ β)⁻¹ * γ`, so transport in this fibration prepends the reversed image path.

For `f = id` the projection is the fixed-end path fibration of `K`, sending a path ending at `k`
to its starting point. The fibre projection for a general `f` is its base change along `f`, by an
explicit homeomorphism over `B`. The fibre of the projection over `b` is the native path space
`Path (f b) k`; it may be empty.

Base change along the source projection gives a second family of fibrations. For a Hurewicz
fibration `q : E → B` and a map `g : B → K`, the map `hofib(g ∘ q, k) → hofib(g, k)`,
`(e, γ) ↦ (q e, γ)`, induced by `q` is the base change of `q` along the source projection of
`hofib(g, k)`, so it is again a Hurewicz fibration, and its fibre over `(b, γ)` is the fibre of `q`
over `b`. Applied to the endpoint fibration of the mapping-path replacement of a map `f`, this
exhibits the homotopy fibres of `f` as the fibres of a fibration over each homotopy fibre of a map
`g` out of the target of `f`, the comparison behind the homotopy fibres of a composite `g ∘ f`.

The path-prepending construction below adapts
`MappingPathSpace.endpointLiftingFunction` from `MappingPath/LiftingFunction.lean`, reversing the
attachment direction so that the new segment is prepended rather than appended.

## Main definitions

* `TauCeti.MappingPathFiber.proj f k`: the source projection `MappingPathFiber f k → B`.
* `TauCeti.MappingPathFiber.projLiftingFunction f k`: its path-prepending lifting function.
* `TauCeti.MappingPathFiber.pullbackHomeomorph f k`: the identification of
  `MappingPathFiber f k` with the base change along `f` of the fixed-end path fibration.
* `TauCeti.MappingPathFiber.projFiberHomeomorphPath f k b`: the fibre of the projection over `b`
  is `Path (f b) k`.
* `TauCeti.MappingPathFiber.mapFiberHomeomorph q g x`: the fibre of the map
  `hofib(g ∘ q, k) → hofib(g, k)` induced by `q` over `x` is the fibre of `q` over the source point
  of `x`.

## Main results

* `TauCeti.MappingPathFiber.isHurewiczFibration_proj`: the source projection is a Hurewicz
  fibration, for test spaces in every universe.
* `TauCeti.MappingPathFiber.projLiftingFunction_lift_one_val_snd`: the lift at time `1` carries
  the concatenation `(f ∘ β)⁻¹ * γ`.
* `TauCeti.MappingPathFiber.joined_mk_iff`: the path components of the mapping-path fibre.
* `TauCeti.MappingPathFiber.isHurewiczFibration_map`: for a Hurewicz fibration `q`, the map
  `hofib(g ∘ q, k) → hofib(g, k)` induced by `q` is a Hurewicz fibration.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public section

open Set unitInterval

universe w u v

namespace TauCeti

namespace MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K]
variable (f : C(B, K)) (k : K)

/-- The path `δ` run backwards on `[0, s]`, followed by `γ`, at speed `1 + s`. When
`δ 0 = γ 0` this is a continuous path from `δ s` to `γ 1`, equal to `γ` at `s = 0`. -/
private noncomputable def prependPath (δ γ : C(I, K)) (s u : I) : K :=
  if (1 + (s : ℝ)) * u ≤ s then IccExtend zero_le_one δ (s - (1 + (s : ℝ)) * u)
  else IccExtend zero_le_one γ ((1 + (s : ℝ)) * u - s)

private theorem continuous_prependPath {Y : Type*} [TopologicalSpace Y] {δ γ : Y → C(I, K)}
    (hδ : Continuous δ) (hγ : Continuous γ) (h : ∀ y, δ y 0 = γ y 0) {s u : Y → I}
    (hs : Continuous s) (hu : Continuous u) :
    Continuous fun y ↦ prependPath (δ y) (γ y) (s y) (u y) := by
  have hδ' : Continuous fun q : Y × I ↦ δ q.1 q.2 := by fun_prop
  have hγ' : Continuous fun q : Y × I ↦ γ q.1 q.2 := by fun_prop
  refine Continuous.if_le (Continuous.IccExtend hδ' (by fun_prop))
    (Continuous.IccExtend hγ' (by fun_prop)) (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  rw [hy, sub_self, IccExtend_left, IccExtend_left]
  exact h y

private theorem prependPath_zero_left {δ γ : C(I, K)} (h : δ 0 = γ 0) (u : I) :
    prependPath δ γ 0 u = γ u := by
  by_cases hu : (u : ℝ) ≤ 0
  · have hu : u = 0 := Subtype.ext (le_antisymm hu u.property.1)
    simp [prependPath, hu, IccExtend_left, h]
  · simp [prependPath, hu]

private theorem prependPath_zero_right (δ γ : C(I, K)) (s : I) : prependPath δ γ s 0 = δ s := by
  simp [prependPath, s.property.1]

private theorem prependPath_one_right (δ γ : C(I, K)) (s : I) : prependPath δ γ s 1 = γ 1 := by
  simp [prependPath, IccExtend_right]

private theorem path_zero_eq (x : MappingPathSpace (proj f k)) :
    f.comp x.val.2 0 = x.val.1.val.2 0 := by
  rw [ContinuousMap.comp_apply, x.property, proj_apply, x.val.1.property.1]

/-- The lifting function of the source projection of `MappingPathFiber f k`: the lift of a path
`β` from `(b, γ)` at time `s` is `β s` together with `f ∘ β` run backwards on `[0, s]` followed by
`γ`, at speed `1 + s`. -/
noncomputable def projLiftingFunction : LiftingFunction (proj f k) where
  toContinuousMap := ContinuousMap.curry
    { toFun q := ⟨(q.1.val.2 q.2,
        ⟨prependPath (f.comp q.1.val.2) q.1.val.1.val.2 q.2, continuous_prependPath
          continuous_const continuous_const (fun _ ↦ path_zero_eq f k q.1) continuous_const
          continuous_id⟩),
        by simp [prependPath_zero_right], by simpa [prependPath_one_right] using
          q.1.val.1.property.2⟩
      continuous_toFun := by
        refine (by fun_prop : Continuous fun q : MappingPathSpace (proj f k) × I ↦
          q.1.val.2 q.2).prodMk ?_ |>.subtype_mk _
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_prependPath (by fun_prop) (by fun_prop)
          (fun q : (MappingPathSpace (proj f k) × I) × I ↦ path_zero_eq f k q.1.1)
          (by fun_prop) (by fun_prop) }
  apply_zero' x := by
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun u ↦ ?_))
    · simpa using x.property
    · simpa using prependPath_zero_left (path_zero_eq f k x) u
  comp_apply' x := by
    ext s
    simp

/-- The lifts of the source projection lie over the given path. -/
@[simp]
theorem projLiftingFunction_lift_val_fst (x : MappingPathFiber f k) (β : C(I, B))
    (h : β 0 = proj f k x) (s : I) :
    ((projLiftingFunction f k).lift x β h s).val.1 = β s := by
  simp [LiftingFunction.lift_def, projLiftingFunction]

/-- The path of a lift of the source projection: at time `s`, the image path `f ∘ β` run
backwards on `[0, s]` and followed by the original path `γ`, at speed `1 + s`. -/
theorem projLiftingFunction_lift_val_snd (x : MappingPathFiber f k) (β : C(I, B))
    (h : β 0 = proj f k x) (s u : I) :
    ((projLiftingFunction f k).lift x β h s).val.2 u =
      if (1 + (s : ℝ)) * u ≤ s then IccExtend zero_le_one (f.comp β) (s - (1 + (s : ℝ)) * u)
      else IccExtend zero_le_one x.val.2 ((1 + (s : ℝ)) * u - s) := by
  simp [LiftingFunction.lift_def, projLiftingFunction, prependPath]

/-- At time `1`, the lift of `β` from `(b, γ)` carries the concatenation `(f ∘ β)⁻¹ * γ`. -/
theorem projLiftingFunction_lift_one_val_snd (x : MappingPathFiber f k) (β : C(I, B))
    (h : β 0 = proj f k x) :
    ((projLiftingFunction f k).lift x β h 1).val.2 =
      ((⟨f.comp β, rfl, rfl⟩ : Path (f (β 0)) (f (β 1))).symm.trans
        (⟨x.val.2, x.property.1.trans (congrArg f (h.trans (proj_apply f k x))).symm,
          x.property.2⟩ :
          Path (f (β 0)) k)).toContinuousMap := by
  ext u
  rw [projLiftingFunction_lift_val_snd, Path.coe_toContinuousMap, Path.trans_apply]
  simp only [Set.Icc.coe_one]
  split_ifs with h₁ h₂ h₂
  · rw [IccExtend_of_mem _ _ ⟨by linarith, by linarith [u.property.1]⟩, Path.symm_apply,
      Path.coe_mk']
    exact congrArg _ (Subtype.ext (by rw [coe_symm_eq]; ring))
  · exact absurd (by linarith) h₂
  · exact absurd (by linarith) h₁
  · rw [IccExtend_of_mem _ _ ⟨by linarith, by linarith [u.property.2]⟩, Path.coe_mk']
    exact congrArg _ (Subtype.ext (by ring))

variable {k} in
/-- **Path components of the homotopy fibre.** Two points `(x, γ)` and `(x', γ')` are joined by a
path exactly when `γ` is homotopic to the image of some path from `x` to `x'` followed by `γ'`. -/
theorem joined_mk_iff {x x' : B} (γ : Path (f x) k) (γ' : Path (f x') k) :
    Joined (⟨(x, γ.toContinuousMap), γ.source, γ.target⟩ : MappingPathFiber f k)
        ⟨(x', γ'.toContinuousMap), γ'.source, γ'.target⟩ ↔
      ∃ ρ : Path x x', γ.Homotopic ((ρ.map f.continuous).trans γ') := by
  constructor
  · rintro ⟨P⟩
    -- The paths of the points of `P` form a square with left and right edges `γ` and `γ'`, bottom
    -- edge the image of the track of the source point, and constant top edge.
    let S : (f.comp ((proj f k).comp P.toContinuousMap)).Homotopy (.const I k) :=
      { toFun z := (P z.2).val.2 z.1
        continuous_toFun := by fun_prop
        map_zero_left s := by simpa using (P s).property.1
        map_one_left s := by simpa using (P s).property.2 }
    have hS (s t : I) : S.evalAt s t = (P s).val.2 t := rfl -- the definition of `S`
    let e : Path (0 : I) 1 := ⟨.id I, rfl, rfl⟩
    have he (t : I) : e t = t := rfl -- the definition of `e`
    refine ⟨P.map (f := fun z : MappingPathFiber f k ↦ z.val.1) (by fun_prop), ?_⟩
    refine (Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩).trans <|
      .of_coe_eq (funext fun t ↦ ?_) (funext fun t ↦ ?_)
        (Path.Homotopic.map_trans_evalAt S e).symm
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact Eq.trans (by simp) (hS 0 _).symm
      · rfl -- both sides are values of constant maps to `k`
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · simp [he]
      · exact Eq.trans (by simp) (hS 1 _).symm
  · rintro ⟨ρ, ⟨F⟩⟩
    let m : MappingPathFiber f k :=
      ⟨(x, ((ρ.map f.continuous).trans γ').toContinuousMap), Path.source _, Path.target _⟩
    -- Deform the path `γ`, keeping the source point `x`.
    have h₁ : Joined (⟨(x, γ.toContinuousMap), γ.source, γ.target⟩ : MappingPathFiber f k) m := ⟨{
      toFun t := ⟨(x, (F.eval t).toContinuousMap), Path.source _, Path.target _⟩
      continuous_toFun := by
        refine (continuous_const.prodMk ?_).subtype_mk _
        exact ContinuousMap.continuous_of_continuous_uncurry _ F.continuous
      source' := by simp
      target' := by simp [m] }⟩
    -- Lift `ρ` backwards from `(x', γ')`, prepending its image to `γ'`.
    let q' : MappingPathFiber f k := ⟨(x', γ'.toContinuousMap), γ'.source, γ'.target⟩
    have h₀ : ρ.symm.toContinuousMap 0 = proj f k q' := by simp [q']
    have h₂ : Joined q' m := ⟨{
      toContinuousMap := (projLiftingFunction f k).lift q' ρ.symm.toContinuousMap h₀
      source' := LiftingFunction.lift_zero _ _ _ _
      target' := by
        refine Subtype.ext (Prod.ext (by simp [m]) (ContinuousMap.ext fun t ↦ ?_))
        refine (DFunLike.congr_fun (projLiftingFunction_lift_one_val_snd f k q' _ h₀) t).trans ?_
        simp [m, q', Path.trans_apply] }⟩
    exact h₁.trans h₂.symm

/-- The source projection of a mapping-path fibre is a Hurewicz fibration, for test spaces in
every universe. -/
theorem isHurewiczFibration_proj : IsHurewiczFibration.{w} (proj f k) :=
  (projLiftingFunction f k).isHurewiczFibration

/-! ### Maps of homotopy fibres induced by fibrations -/

section Map

variable {E : Type*} [TopologicalSpace E] (q : C(E, B)) (g : C(B, K))

variable {k} in
/-- The mapping-path fibre of `g ∘ q` over `k` is the base change of `q` along the source
projection of the mapping-path fibre of `g` over `k`: a point `(e, γ)` corresponds to the pair of
`(q e, γ)` and `e`. -/
private def mapPullbackHomeomorph :
    MappingPathFiber (g.comp q) k ≃ₜ {x : MappingPathFiber g k × E // proj g k x.1 = q x.2} where
  toFun x := ⟨(⟨(q x.val.1, x.val.2), x.property⟩, x.val.1), proj_apply _ _ _⟩
  invFun x := ⟨(x.val.2, x.val.1.val.2),
    x.val.1.property.1.trans (congrArg g ((proj_apply g k _).symm.trans x.property)),
    x.val.1.property.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext <| Prod.ext
    (Subtype.ext (Prod.ext ((proj_apply g k _).symm.trans x.property).symm rfl)) rfl
  continuous_toFun :=
    ((((q.continuous.comp continuous_subtypeVal.fst).prodMk continuous_subtypeVal.snd).subtype_mk
      _).prodMk continuous_subtypeVal.fst).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.snd.prodMk
    (continuous_subtypeVal.comp continuous_subtypeVal.fst).snd).subtype_mk _

variable {q} in
/-- **The map of homotopy fibres induced by a fibration is a fibration.** For a Hurewicz fibration
`q : E → B` and a map `g : B → K`, the map `hofib(g ∘ q, k) → hofib(g, k)`, `(e, γ) ↦ (q e, γ)`,
is a Hurewicz fibration: it is the base change of `q` along the source projection of
`hofib(g, k)`. -/
theorem isHurewiczFibration_map (hq : IsHurewiczFibration.{w} q) :
    IsHurewiczFibration.{w}
      (map q (.id K) (ContinuousMap.id_comp (g.comp q)) (ContinuousMap.id_apply k) :
        C(MappingPathFiber (g.comp q) k, MappingPathFiber g k)) := by
  have h : ⇑(map q (.id K) (ContinuousMap.id_comp (g.comp q)) (ContinuousMap.id_apply k) :
      C(MappingPathFiber (g.comp q) k, MappingPathFiber g k)) =
      (fun x ↦ x.val.1) ∘ mapPullbackHomeomorph q g := by
    funext x
    apply Subtype.ext
    rw [map_val, ContinuousMap.id_comp]
    rfl -- the definition of `mapPullbackHomeomorph`
  rw [h]
  exact (hq.pullback (proj g k)).comp_homeomorph _

variable {k} in
/-- The fibre over `x` of the map `hofib(g ∘ q, k) → hofib(g, k)` induced by `q` is the fibre of
`q` over the source point of `x`: a point `(e, γ)` of the fibre is determined by `e`, and `γ` is
the path of `x`. -/
def mapFiberHomeomorph (x : MappingPathFiber g k) :
    {y : MappingPathFiber (g.comp q) k //
      map q (.id K) (ContinuousMap.id_comp (g.comp q)) (ContinuousMap.id_apply k) y = x} ≃ₜ
      {e : E // q e = proj g k x} where
  toFun y := ⟨y.val.val.1, ((congrArg Prod.fst (map_val _ _ _ _ y.val)).symm.trans
    (congrArg (fun z : MappingPathFiber g k ↦ z.val.1) y.property)).trans (proj_apply g k x).symm⟩
  invFun e := ⟨⟨(e.val, x.val.2),
    x.property.1.trans (congrArg g ((proj_apply g k x).symm.trans e.property.symm)),
    x.property.2⟩, by
      apply Subtype.ext
      rw [map_val, ContinuousMap.id_comp]
      exact Prod.ext (e.property.trans (proj_apply g k x)) rfl⟩
  left_inv y := Subtype.ext <| Subtype.ext <| Prod.ext rfl <|
    (congrArg (fun z : MappingPathFiber g k ↦ z.val.2) y.property).symm.trans
      ((congrArg Prod.snd (map_val _ _ _ _ y.val)).trans (ContinuousMap.id_comp _))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {k} in
@[simp]
theorem coe_mapFiberHomeomorph (x : MappingPathFiber g k)
    (y : {y : MappingPathFiber (g.comp q) k //
      map q (.id K) (ContinuousMap.id_comp (g.comp q)) (ContinuousMap.id_apply k) y = x}) :
    (mapFiberHomeomorph q g x y : E) = y.val.val.1 :=
  (rfl)

variable {k} in
@[simp]
theorem mapFiberHomeomorph_symm_val (x : MappingPathFiber g k) (e : {e : E // q e = proj g k x}) :
    ((mapFiberHomeomorph q g x).symm e).val.val = (e.val, x.val.2) :=
  (rfl)

end Map

end MappingPathFiber

end TauCeti
