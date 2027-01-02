/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.PathSpace.Moore.Lifting
public import TauCeti.Topology.PathSpace.Moore.Truncate

/-!
# The Moore-path replacement of a map

For a continuous map `p : E → B`, the **Moore-path replacement** is the space
`E' = MooreReplacement p` of pairs `(e, γ)` of a point `e ∈ E` and a Moore path `γ` in `B` starting
at `p e`, with the endpoint map `p' (e, γ) = γ.target`.

* `p'` has a transitive lifting function, given by concatenation: a path `δ` starting at
  `γ.target` lifts to `s ↦ (e, γ · δ|[0, s])`.  So `p'` is a Hurewicz fibration, whatever `p` is
  (`TauCeti.MooreReplacement.isHurewiczFibration_endpoint`).
* The inclusion `E → E'`, `e ↦ (e, const)`, is a map over `B` and a homotopy equivalence, with
  homotopy inverse the projection `(e, γ) ↦ e`: shrinking each path to its start is a strong
  deformation retraction of `E'` onto the image of the inclusion
  (`TauCeti.MooreReplacement.shrinkHomotopy`, `TauCeti.MooreReplacement.homotopyEquiv`).
  Moving the point `p e` along `γ` joins `p ∘ proj` to the endpoint map
  (`TauCeti.MooreReplacement.homotopic_comp_proj_endpoint`).
* The fibre `F'` of `p'` over `b` carries the **strict** right action `(e, γ) · ω = (e, γ · ω)` of
  the Moore loops at `b`, continuous in both variables.  No choice of lifting function for `p` is
  involved.

When `p` itself has a lifting function `Φ`, **transport** `F' → F`, `(e, γ) ↦ Φ (e, γ)(end)`, to
the fibre `F` of `p` over `b` is a homotopy equivalence, with homotopy inverse `f ↦ (f, const)`
(`TauCeti.MooreLiftingFunction.transportHomotopyEquiv`).  When `Φ` is transitive, the Moore loops
act strictly on `F` by `f · ω = Φ (f, ω)(end)`, and transport is strictly equivariant
(`TauCeti.MooreLiftingFunction.IsTransitive.transport_act`).

## Main definitions

* `TauCeti.MooreReplacement.endpoint p`: the endpoint map `p' : E' → B`.
* `TauCeti.MooreReplacement.endpointLiftingFunction p`: the transitive lifting function of `p'`.
* `TauCeti.MooreReplacement.Fiber p b`: the fibre `F'` of `p'` over `b`, with its right action of
  `MooreLoopSpace B b`.
* `TauCeti.MooreReplacement.Fiber.actLoop ω`: the action of a Moore loop `ω` on `F'`, as a
  continuous self-map.
* `TauCeti.MooreReplacement.Fiber.homeomorphEndpointFiber p b`: `F'` is the fibre of `p'` over
  `b`.
* `TauCeti.MooreReplacement.mapOver h hh`: the map `(e, γ) ↦ (h e, γ)` of replacements induced by a
  map `h` over `B`.
* `TauCeti.MooreReplacement.Fiber.map h hh`: the equivariant map of fibres induced by a map `h`
  over `B`, the restriction of `TauCeti.MooreReplacement.mapOver h hh`.
* `TauCeti.MooreReplacement.Fiber.preimagePathComponentHomeomorph p b`: `F'` is the fibre of the
  restriction of `p` to the part `p ⁻¹' pathComponent b` of `E` over the path component of `b`,
  since every point of `F'` lies over that component
  (`TauCeti.MooreReplacement.Fiber.mem_pathComponent_point`).
* `TauCeti.MooreReplacement.squareMap h g hsq`: the map `(e, γ) ↦ (h e, g ∘ γ)` of replacements
  induced by a map `h` covering a map `g` of the bases.
* `TauCeti.MooreReplacement.Fiber.squareMap h g hsq hg`: the map of fibres it restricts to, which
  intertwines the actions through `Ω g`.
* `TauCeti.MooreLiftingFunction.transport`: transport `F' → F` along a lifting function.

## Main results

* `TauCeti.MooreReplacement.isHurewiczFibration_endpoint`: `p'` is a Hurewicz fibration.
* `TauCeti.MooreReplacement.homotopyEquiv`: `E ≃ₕ E'`, by the inclusion over `B`.
* `TauCeti.MooreReplacement.isWeakHomotopyEquivalence_proj`: the projection `E' → E` is a weak
  homotopy equivalence.
* `TauCeti.MooreReplacement.isWeakHomotopyEquivalence_squareMap`: the map of replacements induced by
  a commutative square is a weak homotopy equivalence if its map of total spaces is one.
* `TauCeti.MooreReplacement.Fiber.isEmbedding_val`, `TauCeti.MooreReplacement.Fiber.range_val`:
  `F'` is embedded in `E'` as the preimage of `b` under `p'`.
* `TauCeti.MooreLiftingFunction.transportHomotopyEquiv`: transport is a homotopy equivalence.
* `TauCeti.MooreLiftingFunction.IsTransitive.transport_act`: transport is strictly equivariant.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 (after Dold and Kamps).
-/

public noncomputable section

open scoped NNReal
open unitInterval MulOpposite

universe w u v

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

namespace MooreReplacement

/-! ### The endpoint map and its lifting function -/

/-- The **endpoint map** `p' : E' → B` of the Moore-path replacement, `(e, γ) ↦ γ.target`. -/
def endpoint (p : C(E, B)) : C(MooreReplacement p, B) :=
  ⟨fun x ↦ x.path.target, by fun_prop⟩

@[simp]
theorem endpoint_apply {p : C(E, B)} (x : MooreReplacement p) : endpoint p x = x.path.target :=
  (rfl)

/-- The path of a point `(e, γ)` of the Moore-path replacement joins `p e` to its end point. -/
theorem joined_endpoint {p : C(E, B)} (x : MooreReplacement p) :
    Joined (p x.point) (endpoint p x) := by
  rw [endpoint_apply, ← source_path]
  exact ⟨x.path.toPath⟩

private theorem source_trans_path {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : x.path.target = δ.source) : (x.path.trans δ h).source = p x.point := by
  rw [MoorePath.source_trans, source_path]

private theorem source_truncate_path {p : C(E, B)} (x : MooreReplacement p) (t : ℝ≥0) :
    (x.path.truncate t).source = p x.point := by
  rw [MoorePath.source_truncate, source_path]

private theorem target_eq_source_truncate {p : C(E, B)} (x : MooreReplacement p) {δ : MoorePath B}
    (h : δ.source = endpoint p x) (s : ℝ≥0) : x.path.target = (δ.truncate s).source := by
  rw [MoorePath.source_truncate, h, endpoint_apply]

/-- The lift of a path `δ` starting at the end point of `(e, γ)`: the Moore path
`s ↦ (e, γ · δ|[0, s])` in the replacement, of the length of `δ`. -/
def liftPath {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : δ.source = endpoint p x) : MoorePath (MooreReplacement p) where
  toFun s := mk x.point (x.path.trans (δ.truncate s) (x.target_eq_source_truncate h s))
    (x.source_trans_path _ _)
  continuous_toFun := continuous_mk continuous_const
    (continuous_const.moorePath_trans (continuous_const.moorePath_truncate continuous_id) _) _
  length := δ.length
  apply_of_length_le' s hs := by
    have h' : δ.truncate s = δ.truncate δ.length := by
      rw [δ.truncate_of_length_le hs, MoorePath.truncate_length]
    refine ext (by simp) ?_
    simp only [path_mk]
    congr 1

@[simp]
theorem liftPath_apply {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : δ.source = endpoint p x) (s : ℝ≥0) :
    liftPath x δ h s = mk x.point (x.path.trans (δ.truncate s)
      (by rw [MoorePath.source_truncate, h, endpoint_apply]))
      (by rw [MoorePath.source_trans, source_path]) :=
  (rfl)

@[simp]
theorem length_liftPath {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : δ.source = endpoint p x) : (liftPath x δ h).length = δ.length :=
  (rfl)

@[simp]
theorem source_liftPath {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : δ.source = endpoint p x) : (liftPath x δ h).source = x := by
  rw [MoorePath.source_def, liftPath_apply]
  exact ext (by simp) (by simp)

@[simp]
theorem map_liftPath {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : δ.source = endpoint p x) : (liftPath x δ h).map (endpoint p) = δ :=
  MoorePath.ext (by simp) fun s ↦ by
    rw [MoorePath.map_apply, liftPath_apply]
    simp

/-- The **transitive lifting function** of the endpoint map of the Moore-path replacement:
concatenation, `((e, γ), δ) ↦ (s ↦ (e, γ · δ|[0, s]))`. -/
def endpointLiftingFunction (p : C(E, B)) : MooreLiftingFunction (endpoint p) where
  toContinuousMap := ⟨fun y ↦ liftPath y.point y.path y.source_path, by
    refine MoorePath.continuous_iff.2 ⟨?_, ?_⟩
    · simp only [length_liftPath]
      exact MoorePath.continuous_length.comp continuous_path
    simp only [liftPath_apply]
    exact continuous_mk (continuous_point.comp (continuous_point.comp continuous_fst))
      ((continuous_path.comp (continuous_point.comp continuous_fst)).moorePath_trans
        ((continuous_path.comp continuous_fst).moorePath_truncate continuous_snd) _) _⟩
  source_apply' y := source_liftPath _ _ y.source_path
  map_apply' y := map_liftPath _ _ y.source_path

@[simp]
theorem endpointLiftingFunction_lift {p : C(E, B)} (x : MooreReplacement p) (δ : MoorePath B)
    (h : δ.source = endpoint p x) : (endpointLiftingFunction p).lift x δ h = liftPath x δ h := by
  simp [MooreLiftingFunction.lift_def, endpointLiftingFunction]

/-- The lifting function of the endpoint map is transitive. -/
theorem isTransitive_endpointLiftingFunction (p : C(E, B)) :
    (endpointLiftingFunction p).IsTransitive where
  lift_trans x γ δ hγ h := by
    refine MoorePath.ext (by simp) fun s ↦ ?_
    simp only [endpointLiftingFunction_lift]
    rcases le_total s γ.length with hs | hs
    · rw [MoorePath.trans_apply_of_le _ _ _ (by simpa using hs), liftPath_apply, liftPath_apply]
      refine ext (by simp) ?_
      simp only [path_mk]
      congr 1
      exact MoorePath.truncate_trans_of_le _ _ _ hs
    · obtain ⟨u, rfl⟩ := exists_add_of_le hs
      have ht : (liftPath x γ hγ).target = mk x.point (x.path.trans γ (by rw [hγ, endpoint_apply]))
          (x.source_trans_path _ _) := by
        rw [MoorePath.target_def, length_liftPath, liftPath_apply]
        refine ext (by simp) ?_
        simp only [path_mk]
        congr 1
        exact MoorePath.truncate_length γ
      have hl : γ.length + u = (liftPath x γ hγ).length + u := by rw [length_liftPath]
      rw [hl, MoorePath.trans_apply_length_add, liftPath_apply, liftPath_apply]
      refine ext ?_ ?_
      · simp only [point_mk, ht]
      · simp only [path_mk, ht, length_liftPath, MoorePath.truncate_trans_length_add]
        exact (MoorePath.trans_assoc x.path γ (δ.truncate u) _ _).symm

/-- The endpoint map of the Moore-path replacement is a Hurewicz fibration, whatever `p` is. -/
theorem isHurewiczFibration_endpoint (p : C(E, B)) : IsHurewiczFibration.{w} (endpoint p) :=
  (endpointLiftingFunction p).isHurewiczFibration

/-! ### The inclusion and the projection -/

/-- The inclusion `E → E'`, `e ↦ (e, const)`, a map over `B`. -/
def incl (p : C(E, B)) : C(E, MooreReplacement p) :=
  ⟨fun e ↦ mk e (.refl (p e)) (MoorePath.source_refl _),
    continuous_mk continuous_id (MoorePath.continuous_refl.comp p.continuous) _⟩

@[simp]
theorem point_incl {p : C(E, B)} (e : E) : (incl p e).point = e := by
  simp [incl]

@[simp]
theorem path_incl {p : C(E, B)} (e : E) : (incl p e).path = .refl (p e) := by
  simp [incl]

theorem endpoint_incl {p : C(E, B)} (e : E) : endpoint p (incl p e) = p e := by
  simp

/-- The inclusion `E → E'` is a map over `B`. -/
@[simp]
theorem endpoint_comp_incl (p : C(E, B)) : (endpoint p).comp (incl p) = p :=
  ContinuousMap.ext endpoint_incl

/-- The projection `E' → E`, `(e, γ) ↦ e`. -/
def proj (p : C(E, B)) : C(MooreReplacement p, E) :=
  ⟨point, continuous_point⟩

@[simp]
theorem proj_apply {p : C(E, B)} (x : MooreReplacement p) : proj p x = x.point :=
  (rfl)

@[simp]
theorem proj_comp_incl (p : C(E, B)) : (proj p).comp (incl p) = .id E := by
  ext e
  simp

/-- The homotopy from `incl ∘ proj` to the identity of `E'`, shrinking each path to its start:
`(s, (e, γ)) ↦ (e, γ|[0, s · γ.length])`.  It fixes the constant paths of length zero throughout,
so it is a strong deformation retraction onto the image of `incl p`. -/
def shrinkHomotopy (p : C(E, B)) :
    ContinuousMap.HomotopyRel ((incl p).comp (proj p)) (.id _) (Set.range (incl p)) where
  toFun y := mk y.2.point (y.2.path.truncate (toNNReal y.1 * y.2.path.length))
    (y.2.source_truncate_path _)
  continuous_toFun := continuous_mk (continuous_point.comp continuous_snd)
    ((continuous_path.comp continuous_snd).moorePath_truncate
      ((toNNReal_continuous.comp continuous_fst).mul
        (MoorePath.continuous_length.comp (continuous_path.comp continuous_snd)))) _
  map_zero_left x := ext (by simp) (by simp)
  map_one_left x := ext (by simp) (by simp)
  prop' s := by
    rintro _ ⟨e, rfl⟩
    exact ext (by simp) (by simp)

@[simp]
theorem point_shrinkHomotopy (p : C(E, B)) (y : I × MooreReplacement p) :
    (shrinkHomotopy p y).point = y.2.point :=
  point_mk _ _ _

@[simp]
theorem path_shrinkHomotopy (p : C(E, B)) (y : I × MooreReplacement p) :
    (shrinkHomotopy p y).path = y.2.path.truncate (toNNReal y.1 * y.2.path.length) :=
  path_mk _ _ _

/-- The inclusion `E → E'` is a homotopy equivalence, with homotopy inverse the projection. -/
def homotopyEquiv (p : C(E, B)) : ContinuousMap.HomotopyEquiv E (MooreReplacement p) where
  toFun := incl p
  invFun := proj p
  left_inv := by rw [proj_comp_incl]
  right_inv := ⟨(shrinkHomotopy p).toHomotopy⟩

@[simp]
theorem coe_homotopyEquiv (p : C(E, B)) : ⇑(homotopyEquiv p) = incl p :=
  (rfl)

theorem homotopyEquiv_toFun (p : C(E, B)) : (homotopyEquiv p).toFun = incl p :=
  (rfl)

@[simp]
theorem coe_homotopyEquiv_symm (p : C(E, B)) : ⇑(homotopyEquiv p).symm = proj p :=
  (rfl)

/-- The projection `E' → E` of the Moore-path replacement is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_proj (p : C(E, B)) : (proj p).IsWeakHomotopyEquivalence :=
  (homotopyEquiv p).symm.isWeakHomotopyEquivalence

/-- **The end point of the Moore-path replacement is homotopic to `p ∘ proj`**: moving the point
`p e` along the path `γ`, through the end points `γ(s ℓ)` of the truncations of `γ`, joins
`(e, γ) ↦ p e` to `(e, γ) ↦ γ(ℓ)`. -/
theorem homotopic_comp_proj_endpoint (p : C(E, B)) :
    (p.comp (proj p)).Homotopic (endpoint p) := by
  have h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (endpoint p))
    ⟨(shrinkHomotopy p).toHomotopy⟩
  rwa [← ContinuousMap.comp_assoc, endpoint_comp_incl, ContinuousMap.comp_id] at h

/-! ### The fibre and the action of the Moore loops -/

/-- The fibre `F'` of the endpoint map over `b`: the pairs `(e, γ)` with `γ` ending at `b`. -/
@[expose] def Fiber (p : C(E, B)) (b : B) : Type (max u v) :=
  {x : MooreReplacement p // x.path.target = b}

namespace Fiber

variable {p : C(E, B)} {b : B}

instance : TopologicalSpace (Fiber p b) :=
  inferInstanceAs (TopologicalSpace {x : MooreReplacement p // x.path.target = b})

/-- The underlying pair of a point of the fibre. -/
def val (x : Fiber p b) : MooreReplacement p :=
  Subtype.val x

/-- The underlying pair of a point of the fibre is its value as an element of the subtype. -/
theorem val_eq_subtypeVal (x : Fiber p b) : x.val = Subtype.val x :=
  (rfl)

@[simp]
theorem target_path_val (x : Fiber p b) : x.val.path.target = b :=
  x.property

/-- A point `(e, γ)` of the fibre over `b` of the Moore-path replacement of `p` has `γ` joining
`p e` to `b`. -/
theorem joined_point (x : Fiber p b) : Joined (p x.val.point) b := by
  simpa using joined_endpoint x.val

@[ext]
theorem ext {x y : Fiber p b} (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[fun_prop]
theorem continuous_val : Continuous (val : Fiber p b → MooreReplacement p) :=
  continuous_subtypeVal

/-- The fibre `F'` over `b` is embedded in the total space of the replacement. -/
theorem isEmbedding_val : Topology.IsEmbedding (val : Fiber p b → MooreReplacement p) :=
  Topology.IsEmbedding.subtypeVal

/-- The fibre `F'` over `b` is the preimage of `b` under the endpoint map. -/
@[simp]
theorem range_val : Set.range (val : Fiber p b → MooreReplacement p) = endpoint p ⁻¹' {b} :=
  Set.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact y.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

variable (p b) in
/-- The projection of the Moore fibre to `E`, `(e, γ) ↦ e`. -/
def proj : C(Fiber p b, E) :=
  ⟨fun x ↦ x.val.point, continuous_point.comp continuous_val⟩

@[simp]
theorem proj_apply (x : Fiber p b) : proj p b x = x.val.point :=
  (rfl)

/-- The point `(e, γ)` of the fibre, for a pair whose path ends at `b`. -/
def mk' (x : MooreReplacement p) (h : x.path.target = b) : Fiber p b :=
  ⟨x, h⟩

@[simp]
theorem val_mk' (x : MooreReplacement p) (h : x.path.target = b) : (mk' x h).val = x :=
  (rfl)

/-- A family of points of the fibre is continuous when the family of underlying pairs is. -/
@[fun_prop]
theorem continuous_mk' {Y : Type*} [TopologicalSpace Y] {f : Y → MooreReplacement p}
    (hf : Continuous f) (h : ∀ y, (f y).path.target = b) : Continuous fun y ↦ mk' (f y) (h y) :=
  hf.subtype_mk _

/-- The fibre `F'` is the fibre of the endpoint map `p'` over `b`: a point of `F'` is sent to its
underlying pair. -/
def homeomorphEndpointFiber (p : C(E, B)) (b : B) : Fiber p b ≃ₜ {x // endpoint p x = b} :=
  (Homeomorph.refl (MooreReplacement p)).subtype fun x ↦ by
    rw [endpoint_apply, Homeomorph.refl_apply, id_eq]

@[simp]
theorem coe_homeomorphEndpointFiber_apply (p : C(E, B)) (b : B) (x : Fiber p b) :
    (homeomorphEndpointFiber p b x : MooreReplacement p) = x.val :=
  (rfl)

@[simp]
theorem val_homeomorphEndpointFiber_symm_apply (p : C(E, B)) (b : B)
    (x : {x // endpoint p x = b}) : ((homeomorphEndpointFiber p b).symm x).val = x :=
  (rfl)

/-- The right action of a Moore loop `ω` at `b` on the fibre: `(e, γ) · ω = (e, γ · ω)`. -/
def act (x : Fiber p b) (ω : MooreLoopSpace B b) : Fiber p b :=
  mk' (MooreReplacement.mk x.val.point (x.val.path.trans ω.toMoorePath (by simp))
    (by rw [MoorePath.source_trans, source_path])) (by simp)

@[simp]
theorem point_act (x : Fiber p b) (ω : MooreLoopSpace B b) :
    (x.act ω).val.point = x.val.point := by
  simp [act]

@[simp]
theorem path_act (x : Fiber p b) (ω : MooreLoopSpace B b) :
    (x.act ω).val.path = x.val.path.trans ω.toMoorePath (by simp) := by
  simp [act]

/-- The constant loop of length zero acts as the identity on the fibre. -/
@[simp]
theorem act_one (x : Fiber p b) : x.act 1 = x :=
  ext (MooreReplacement.ext (by simp) (by simp))

/-- The action is a right action: acting by `ω * ω'` is acting by `ω`, then by `ω'`. -/
@[simp]
theorem act_mul (x : Fiber p b) (ω ω' : MooreLoopSpace B b) :
    x.act (ω * ω') = (x.act ω).act ω' :=
  ext (MooreReplacement.ext (by simp) (by simp [MoorePath.trans_assoc]))

/-- The action is continuous in both variables. -/
theorem continuous_act :
    Continuous fun q : Fiber p b × MooreLoopSpace B b ↦ q.1.act q.2 :=
  (continuous_mk (continuous_point.comp (continuous_val.comp continuous_fst))
    ((continuous_path.comp (continuous_val.comp continuous_fst)).moorePath_trans
      (MooreLoopSpace.continuous_toMoorePath.comp continuous_snd) _) _).subtype_mk _

/-- The right action of a fixed Moore loop `ω` at `b` on the fibre `F'`, `x ↦ x · ω`, as a
continuous self-map. -/
def actLoop (ω : MooreLoopSpace B b) : C(Fiber p b, Fiber p b) :=
  ⟨fun x ↦ x.act ω, continuous_act.comp (continuous_id.prodMk continuous_const)⟩

@[simp]
theorem actLoop_apply (ω : MooreLoopSpace B b) (x : Fiber p b) : actLoop ω x = x.act ω :=
  (rfl)

/-- The **strict right action** of the Moore loops at `b` on the fibre `F'`, as a left action of
the opposite monoid. -/
instance : MulAction (MooreLoopSpace B b)ᵐᵒᵖ (Fiber p b) where
  smul ω x := x.act ω.unop
  one_smul := act_one
  mul_smul ω ω' x := act_mul x ω'.unop ω.unop

@[simp]
theorem op_smul_eq_act (x : Fiber p b) (ω : MooreLoopSpace B b) : op ω • x = x.act ω :=
  (rfl)

instance : ContinuousSMul (MooreLoopSpace B b)ᵐᵒᵖ (Fiber p b) :=
  ⟨continuous_act.comp (continuous_snd.prodMk (continuous_unop.comp continuous_fst))⟩

end Fiber

end MooreReplacement

/-! ### Transport along a lifting function -/

namespace MooreLiftingFunction

open MooreReplacement

/-- The action of a Moore loop `ω` at `b` on the fibre of `p` over `b` through a lifting function:
`f · ω = Φ (f, ω)(end)`.  It is a strict action when `Φ` is transitive. -/
def fiberAct {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) (f : {e // p e = b})
    (ω : MooreLoopSpace B b) : {e // p e = b} :=
  ⟨(Φ.lift f ω.toMoorePath (by rw [ω.source_eq, f.property])).target, by rw [target_lift,
      ω.target_eq]⟩

@[simp]
theorem coe_fiberAct {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) (f : {e // p e = b})
    (ω : MooreLoopSpace B b) :
    (Φ.fiberAct b f ω : E) = (Φ.lift f ω.toMoorePath (by rw [ω.source_eq, f.property])).target :=
  (rfl)

/-- The action through a lifting function is continuous in both variables. -/
theorem continuous_fiberAct {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    Continuous fun q : {e // p e = b} × MooreLoopSpace B b ↦ Φ.fiberAct b q.1 q.2 :=
  (MoorePath.continuous_target.comp (Φ.continuous_lift (continuous_subtypeVal.comp continuous_fst)
    (MooreLoopSpace.continuous_toMoorePath.comp continuous_snd) _)).subtype_mk _

/-- The unit loop acts trivially, for any lifting function: the lift of a path of length zero is
constant. -/
@[simp]
theorem fiberAct_one {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) (f : {e // p e = b}) :
    Φ.fiberAct b f 1 = f :=
  Subtype.ext <| by
    rw [coe_fiberAct, Φ.lift_eq_refl_of_length_eq_zero _ _ _ (by simp), MoorePath.target_refl]

/-- **The Moore loops act trivially on the fibre of a product projection**: lifting a loop at `b`
from `(b, f)` through the lifting function of `B × F → B` pairs it with the constant path at `f`,
so it ends at `(b, f)`. -/
@[simp]
theorem fiberAct_fst {F : Type*} [TopologicalSpace F] (b : B)
    (f : {e // (ContinuousMap.fst : C(B × F, B)) e = b}) (ω : MooreLoopSpace B b) :
    (fst F).fiberAct b f ω = f := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact ((fst F).target_lift _ _ _).trans (ω.target_eq.trans f.property.symm)
  · rw [coe_fiberAct, MoorePath.target_def, fst_lift_apply]

/-- For a transitive lifting function, the action of the Moore loops on the fibre is a right
action: acting by `ω * ω'` is acting by `ω`, then by `ω'`. -/
theorem IsTransitive.fiberAct_mul {p : C(E, B)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    (b : B) (f : {e // p e = b}) (ω ω' : MooreLoopSpace B b) :
    Φ.fiberAct b f (ω * ω') = Φ.fiberAct b (Φ.fiberAct b f ω) ω' := by
  refine Subtype.ext ?_
  simp only [coe_fiberAct, MooreLoopSpace.toMoorePath_mul]
  rw [hΦ.lift_trans, MoorePath.target_trans]

/-- The strict right action of the Moore loops at `b` on the fibre of `p` over `b`, through a
transitive lifting function. -/
abbrev IsTransitive.mulAction {p : C(E, B)} {Φ : MooreLiftingFunction p} (hΦ : Φ.IsTransitive)
    (b : B) : MulAction (MooreLoopSpace B b)ᵐᵒᵖ {e // p e = b} where
  smul ω f := Φ.fiberAct b f ω.unop
  one_smul := Φ.fiberAct_one b
  mul_smul ω ω' f := hΦ.fiberAct_mul b f ω'.unop ω.unop

/-- A Moore loop `ω` acts on the fibre, through a transitive lifting function, by `fiberAct`. -/
@[simp]
theorem IsTransitive.op_smul_eq_fiberAct {p : C(E, B)} {Φ : MooreLiftingFunction p}
    (hΦ : Φ.IsTransitive) (b : B) (f : {e // p e = b}) (ω : MooreLoopSpace B b) :
    letI := hΦ.mulAction b
    op ω • f = Φ.fiberAct b f ω :=
  (rfl)

/-- The action through a transitive lifting function is continuous. -/
theorem IsTransitive.continuousSMul {p : C(E, B)} {Φ : MooreLiftingFunction p}
    (hΦ : Φ.IsTransitive) (b : B) :
    letI := hΦ.mulAction b
    ContinuousSMul (MooreLoopSpace B b)ᵐᵒᵖ {e // p e = b} :=
  letI := hΦ.mulAction b
  ⟨(Φ.continuous_fiberAct b).comp (continuous_snd.prodMk (continuous_unop.comp continuous_fst))⟩

private theorem target_lift_val {p : C(E, B)} (Φ : MooreLiftingFunction p) {b : B} (x : Fiber p b) :
    p (Φ.lift x.val.point x.val.path x.val.source_path).target = b := by
  rw [target_lift, Fiber.target_path_val]

/-- **Transport** along a lifting function, from the fibre `F'` of the Moore-path replacement to
the fibre `F` of `p` over `b`: `(e, γ) ↦ Φ (e, γ)(end)`. -/
def transport {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    C(Fiber p b, {e // p e = b}) :=
  ⟨fun x ↦ ⟨(Φ.lift x.val.point x.val.path x.val.source_path).target, Φ.target_lift_val x⟩,
    (MoorePath.continuous_target.comp (Φ.continuous_lift
      (continuous_point.comp Fiber.continuous_val) (continuous_path.comp Fiber.continuous_val)
      _)).subtype_mk _⟩

@[simp]
theorem coe_transport {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) (x : Fiber p b) :
    (Φ.transport b x : E) = (Φ.lift x.val.point x.val.path x.val.source_path).target :=
  (rfl)

/-- Transport is strictly equivariant for the actions of the Moore loops, when the lifting function
is transitive. -/
theorem IsTransitive.transport_act {p : C(E, B)} {Φ : MooreLiftingFunction p}
    (hΦ : Φ.IsTransitive) (b : B) (x : Fiber p b) (ω : MooreLoopSpace B b) :
    Φ.transport b (x.act ω) = Φ.fiberAct b (Φ.transport b x) ω := by
  refine Subtype.ext ?_
  simp only [coe_transport, coe_fiberAct]
  simp only [Fiber.path_act, Fiber.point_act]
  rw [hΦ.lift_trans, MoorePath.target_trans]

private theorem target_path_incl_val {p : C(E, B)} {b : B} (f : {e // p e = b}) :
    (incl p f).path.target = b := by
  simp [f.property]

/-- The inclusion of the fibre of `p` into the fibre `F'`, `f ↦ (f, const)`. -/
def fiberIncl (p : C(E, B)) (b : B) : C({e // p e = b}, Fiber p b) :=
  ⟨fun f ↦ Fiber.mk' (incl p f) (target_path_incl_val f),
    ((incl p).continuous.comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
theorem val_fiberIncl {p : C(E, B)} (b : B) (f : {e // p e = b}) :
    (fiberIncl p b f).val = incl p f :=
  (rfl)

/-- The inclusion `f ↦ (f, const)` of the fibre of `p`, read as the preimage `p ⁻¹' {b}`, into the
fibre `F'`. This is `fiberIncl` on the same points, for maps such as transport whose domain is the
preimage rather than the subtype `{e // p e = b}`. -/
def preimageFiberIncl (p : C(E, B)) (b : B) : C(p ⁻¹' {b}, Fiber p b) :=
  (fiberIncl p b).comp ⟨fun f ↦ ⟨f, f.property⟩, continuous_subtypeVal.subtype_mk _⟩

@[simp]
theorem val_preimageFiberIncl {p : C(E, B)} (b : B) (f : p ⁻¹' {b}) :
    (preimageFiberIncl p b f).val = incl p f :=
  (rfl)

@[simp]
theorem transport_comp_fiberIncl {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    (Φ.transport b).comp (fiberIncl p b) = .id _ :=
  ContinuousMap.ext fun f ↦ Subtype.ext <| by
    rw [ContinuousMap.comp_apply, coe_transport,
      Φ.lift_eq_refl_of_length_eq_zero _ _ _ (by simp)]
    simp

private theorem source_drop_eq {p : C(E, B)} (Φ : MooreLiftingFunction p) (x : MooreReplacement p)
    (u : ℝ≥0) :
    (x.path.drop u).source =
      p (Φ.lift x.point (x.path.truncate u) (x.source_truncate_path u)).target := by
  rw [MoorePath.source_drop, target_lift, MoorePath.target_truncate]

/-- The homotopy from the identity of `F'` to `fiberIncl ∘ transport`: at time `s`, lift the first
part `γ|[0, u]` of the path, `u = s · γ.length`, and keep the rest `γ|[u, γ.length]`. -/
def transportHomotopy {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    ContinuousMap.Homotopy (.id (Fiber p b)) ((fiberIncl p b).comp (Φ.transport b)) where
  toFun y := Fiber.mk' (MooreReplacement.mk
      (Φ.lift y.2.val.point (y.2.val.path.truncate (toNNReal y.1 * y.2.val.path.length))
        (y.2.val.source_truncate_path _)).target
      (y.2.val.path.drop (toNNReal y.1 * y.2.val.path.length))
      (Φ.source_drop_eq _ _))
    (by rw [path_mk, MoorePath.target_drop, Fiber.target_path_val])
  continuous_toFun := by
    have hL : Continuous fun y : I × Fiber p b ↦ toNNReal y.1 * y.2.val.path.length :=
      (toNNReal_continuous.comp continuous_fst).mul (MoorePath.continuous_length.comp
        (continuous_path.comp (Fiber.continuous_val.comp continuous_snd)))
    have hγ : Continuous fun y : I × Fiber p b ↦ y.2.val.path :=
      continuous_path.comp (Fiber.continuous_val.comp continuous_snd)
    exact (continuous_mk (MoorePath.continuous_target.comp (Φ.continuous_lift
      (continuous_point.comp (Fiber.continuous_val.comp continuous_snd))
      (hγ.moorePath_truncate hL) _)) (hγ.moorePath_drop hL) _).subtype_mk _
  map_zero_left x := by
    refine Fiber.ext (MooreReplacement.ext ?_ ?_)
    · simp only [Fiber.val_mk', point_mk, toNNReal_zero, zero_mul, ContinuousMap.id_apply]
      rw [Φ.lift_eq_refl_of_length_eq_zero _ _ _ (by simp), MoorePath.target_refl]
    · simp
  map_one_left x := by
    refine Fiber.ext (MooreReplacement.ext ?_ ?_)
    · simp
    · simp only [Fiber.val_mk', path_mk, toNNReal_one, one_mul, MoorePath.drop_length,
        ContinuousMap.comp_apply, val_fiberIncl, path_incl, coe_transport]
      rw [target_lift, Fiber.target_path_val]


@[simp]
theorem point_val_transportHomotopy {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B)
    (y : I × Fiber p b) :
    (Φ.transportHomotopy b y).val.point =
      (Φ.lift y.2.val.point (y.2.val.path.truncate (toNNReal y.1 * y.2.val.path.length))
        (by rw [MoorePath.source_truncate, source_path])).target :=
  point_mk _ _ _

@[simp]
theorem path_val_transportHomotopy {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B)
    (y : I × Fiber p b) :
    (Φ.transportHomotopy b y).val.path = y.2.val.path.drop (toNNReal y.1 * y.2.val.path.length) :=
  path_mk _ _ _

/-- **Transport is a homotopy equivalence** from the fibre `F'` of the Moore-path replacement to
the fibre of `p`, with homotopy inverse `f ↦ (f, const)`. -/
def transportHomotopyEquiv {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    ContinuousMap.HomotopyEquiv (Fiber p b) {e // p e = b} where
  toFun := Φ.transport b
  invFun := fiberIncl p b
  left_inv := ⟨(Φ.transportHomotopy b).symm⟩
  right_inv := by rw [transport_comp_fiberIncl]

@[simp]
theorem coe_transportHomotopyEquiv {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    ⇑(Φ.transportHomotopyEquiv b) = Φ.transport b :=
  (rfl)

@[simp]
theorem coe_transportHomotopyEquiv_symm {p : C(E, B)} (Φ : MooreLiftingFunction p) (b : B) :
    ⇑(Φ.transportHomotopyEquiv b).symm = fiberIncl p b :=
  (rfl)

end MooreLiftingFunction

/-! ### Naturality of the replacement in maps over the base -/

namespace MooreReplacement

variable {E E' E'' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E'']
  [TopologicalSpace B] {p : C(E, B)} {p' : C(E', B)} {p'' : C(E'', B)}

/-- The map of Moore-path replacements induced by a map `h : E → E'` over `B`:
`(e, γ) ↦ (h e, γ)`. -/
def mapOver (h : C(E, E')) (hh : p'.comp h = p) : C(MooreReplacement p, MooreReplacement p') :=
  ⟨fun x ↦ mk (h x.point) x.path ((source_path x).trans (DFunLike.congr_fun hh _).symm),
    continuous_mk (h.continuous.comp continuous_point) continuous_path _⟩

@[simp]
theorem point_mapOver (h : C(E, E')) (hh : p'.comp h = p) (x : MooreReplacement p) :
    (mapOver h hh x).point = h x.point :=
  point_mk _ _ _

@[simp]
theorem path_mapOver (h : C(E, E')) (hh : p'.comp h = p) (x : MooreReplacement p) :
    (mapOver h hh x).path = x.path :=
  path_mk _ _ _

/-- The induced map of replacements is a map over `B` for the endpoint maps. -/
@[simp]
theorem endpoint_comp_mapOver (h : C(E, E')) (hh : p'.comp h = p) :
    (endpoint p').comp (mapOver h hh) = endpoint p :=
  ContinuousMap.ext fun _ ↦ by simp

/-- The induced map of replacements extends `h` along the inclusions. -/
@[simp]
theorem mapOver_comp_incl (h : C(E, E')) (hh : p'.comp h = p) :
    (mapOver h hh).comp (incl p) = (incl p').comp h := by
  subst hh
  ext e <;> simp

/-- The induced map of replacements covers `h` along the projections. -/
@[simp]
theorem proj_comp_mapOver (h : C(E, E')) (hh : p'.comp h = p) :
    (proj p').comp (mapOver h hh) = h.comp (proj p) :=
  ContinuousMap.ext fun _ ↦ by simp

/-- The identity induces the identity of replacements. -/
@[simp]
theorem mapOver_id : mapOver (ContinuousMap.id E) (ContinuousMap.comp_id p) = ContinuousMap.id _ :=
  ContinuousMap.ext fun _ ↦ MooreReplacement.ext (by simp) (by simp)

/-- A composite of maps over `B` induces the composite of the maps of replacements. -/
theorem mapOver_comp (h : C(E, E')) (h' : C(E', E'')) (hh : p'.comp h = p)
    (hh' : p''.comp h' = p') :
    mapOver (h'.comp h) (by rw [← ContinuousMap.comp_assoc, hh', hh]) =
      (mapOver h' hh').comp (mapOver h hh) :=
  ContinuousMap.ext fun _ ↦ MooreReplacement.ext (by simp) (by simp)

end MooreReplacement

/-! ### Naturality of the fibre in maps over the base -/

namespace MooreReplacement.Fiber

variable {E E' E'' B : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E'']
  [TopologicalSpace B] {p : C(E, B)} {p' : C(E', B)} {p'' : C(E'', B)} {b : B}

/-- The map of fibres of the Moore-path replacements induced by a map `h : E → E'` over `B`:
`(e, γ) ↦ (h e, γ)`. -/
def map (h : C(E, E')) (hh : p'.comp h = p) : C(Fiber p b, Fiber p' b) :=
  ⟨fun x ↦ mk' (MooreReplacement.mapOver h hh x.val)
      ((congrArg MoorePath.target (MooreReplacement.path_mapOver h hh _)).trans
        (target_path_val x)),
    ((MooreReplacement.mapOver h hh).continuous.comp continuous_val).subtype_mk _⟩

/-- The map of fibres is the restriction of the map of replacements. -/
theorem val_map (h : C(E, E')) (hh : p'.comp h = p) (x : Fiber p b) :
    (map h hh x).val = MooreReplacement.mapOver h hh x.val :=
  (rfl)

@[simp]
theorem point_map (h : C(E, E')) (hh : p'.comp h = p) (x : Fiber p b) :
    (map h hh x).val.point = h x.val.point := by
  rw [val_map, MooreReplacement.point_mapOver]

@[simp]
theorem path_map (h : C(E, E')) (hh : p'.comp h = p) (x : Fiber p b) :
    (map h hh x).val.path = x.val.path := by
  rw [val_map, MooreReplacement.path_mapOver]

/-- The induced map of fibres commutes with the action of the Moore loops. -/
theorem map_act (h : C(E, E')) (hh : p'.comp h = p) (x : Fiber p b) (ω : MooreLoopSpace B b) :
    map h hh (x.act ω) = (map h hh x).act ω :=
  ext (MooreReplacement.ext (by simp) (by simp))

/-- The identity induces the identity of fibres. -/
@[simp]
theorem map_id :
    map (b := b) (ContinuousMap.id E) (ContinuousMap.comp_id p) = ContinuousMap.id _ :=
  ContinuousMap.ext fun _ ↦ ext (MooreReplacement.ext (by simp) (by simp))

/-- A composite of maps over `B` induces the composite of the maps of fibres. -/
theorem map_comp (h : C(E, E')) (h' : C(E', E'')) (hh : p'.comp h = p) (hh' : p''.comp h' = p') :
    map (b := b) (h'.comp h) (by rw [← ContinuousMap.comp_assoc, hh', hh]) =
      (map h' hh').comp (map h hh) :=
  ContinuousMap.ext fun _ ↦ ext (MooreReplacement.ext (by simp) (by simp))

/-- Transport along the lifting function of the endpoint map, after the map of fibres induced by
the inclusion `E → E'`, is the identity of the underlying pairs: `(e, γ) ↦ (e, const · γ) = (e, γ)`.
So the fibre `F'` of `p` is identified with the fibre over `b` of its replacement `p'`. -/
theorem coe_transport_map_incl (x : Fiber p b) :
    ((endpointLiftingFunction p).transport b (map (incl p) (endpoint_comp_incl p) x) :
      MooreReplacement p) = x.val := by
  rw [MooreLiftingFunction.coe_transport, endpointLiftingFunction_lift, MoorePath.target_def]
  refine MooreReplacement.ext (by simp) ?_
  simp [MoorePath.truncate_length, MoorePath.refl_trans]

/-- A point `(e, γ)` of the fibre `F'` of `p` over `b` lies over the path component of `b`: the
Moore path `γ` joins `p e` to `b`. -/
theorem mem_pathComponent_point (x : Fiber p b) : p x.val.point ∈ pathComponent b := by
  have h : Joined x.val.path.source x.val.path.target := ⟨x.val.path.toPath⟩
  rw [source_path, target_path_val] at h
  exact mem_pathComponent_iff.2 h.symm

variable (p b) in
/-- The fibre `F'` of `p` over `b` is the fibre of the restriction of `p` to the part
`p ⁻¹' pathComponent b` of `E` over the path component of `b`: every point of `F'` lies over that
component, so the map of fibres induced by the inclusion is a homeomorphism. -/
def preimagePathComponentHomeomorph :
    Fiber (p.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' pathComponent b, E))) b ≃ₜ
      Fiber p b where
  toFun := map ⟨Subtype.val, continuous_subtypeVal⟩ rfl
  invFun x := mk' (MooreReplacement.mk ⟨x.val.point, mem_pathComponent_point x⟩ x.val.path
    (source_path _)) (by rw [path_mk]; exact target_path_val x)
  left_inv _ := ext (MooreReplacement.ext (Subtype.ext (by simp)) (by simp))
  right_inv _ := ext (MooreReplacement.ext (by simp) (by simp))
  continuous_toFun := (map _ rfl).continuous
  continuous_invFun := by fun_prop

@[simp]
theorem preimagePathComponentHomeomorph_apply
    (x : Fiber (p.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' pathComponent b, E))) b) :
    preimagePathComponentHomeomorph p b x = map ⟨Subtype.val, continuous_subtypeVal⟩ rfl x :=
  (rfl)

/-- As a continuous map, the homeomorphism of fibres is the map of fibres induced by the
inclusion. -/
theorem toContinuousMap_preimagePathComponentHomeomorph :
    (preimagePathComponentHomeomorph p b).toContinuousMap =
      map ⟨Subtype.val, continuous_subtypeVal⟩ rfl :=
  (rfl)

@[simp]
theorem point_preimagePathComponentHomeomorph_symm_apply (x : Fiber p b) :
    ((preimagePathComponentHomeomorph p b).symm x).val.point =
      ⟨x.val.point, mem_pathComponent_point x⟩ := by
  simp [preimagePathComponentHomeomorph]

@[simp]
theorem path_preimagePathComponentHomeomorph_symm_apply (x : Fiber p b) :
    ((preimagePathComponentHomeomorph p b).symm x).val.path = x.val.path := by
  simp [preimagePathComponentHomeomorph]

end MooreReplacement.Fiber

/-! ### Maps of fibres covering a map of the bases -/

namespace MooreReplacement

variable {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}

/-- The map of Moore-path replacements induced by a commutative square: a map `h : E → E'` covering
`g : B → B'`, that is with `p' ∘ h = g ∘ p`, sends `(e, γ)` to `(h e, g ∘ γ)`. -/
def squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p) :
    C(MooreReplacement p, MooreReplacement p') :=
  ⟨fun x ↦ mk (h x.point) (x.path.map g)
      (((MoorePath.source_map g _).trans (congrArg g (source_path _))).trans
        (DFunLike.congr_fun hsq _).symm),
    continuous_mk (h.continuous.comp continuous_point)
      ((MoorePath.continuous_map g).comp continuous_path) _⟩

@[simp]
theorem point_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (x : MooreReplacement p) : (squareMap h g hsq x).point = h x.point :=
  point_mk _ _ _

@[simp]
theorem path_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (x : MooreReplacement p) : (squareMap h g hsq x).path = x.path.map g :=
  path_mk _ _ _

/-- The induced map of replacements covers `g` along the endpoint maps. -/
@[simp]
theorem endpoint_comp_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p) :
    (endpoint p').comp (squareMap h g hsq) = g.comp (endpoint p) :=
  ContinuousMap.ext fun _ ↦ by simp

/-- The induced map of replacements covers `h` along the projections. -/
@[simp]
theorem proj_comp_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p) :
    (proj p').comp (squareMap h g hsq) = h.comp (proj p) :=
  ContinuousMap.ext fun _ ↦ by simp

/-- The map of replacements induced by a weak homotopy equivalence `h : E → E'` covering any map
`g : B → B'` is a weak homotopy equivalence, as the projections to `E` and `E'` are. -/
theorem isWeakHomotopyEquivalence_squareMap {h : C(E, E')} {g : C(B, B')}
    (hh : h.IsWeakHomotopyEquivalence) (hsq : p'.comp h = g.comp p) :
    (squareMap h g hsq).IsWeakHomotopyEquivalence :=
  (isWeakHomotopyEquivalence_proj p').of_postcomp
    (proj_comp_squareMap h g hsq ▸ hh.comp (isWeakHomotopyEquivalence_proj p))

end MooreReplacement

namespace MooreReplacement.Fiber

variable {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {p : C(E, B)} {p' : C(E', B')} {p'' : C(E'', B'')} {b : B} {b' : B'} {b'' : B''}

/-- The map of fibres of the Moore-path replacements induced by a commutative square: a map
`h : E → E'` covering `g : B → B'`, that is with `p' ∘ h = g ∘ p`, sends `(e, γ)` in the fibre over
`b` to `(h e, g ∘ γ)` in the fibre over `b' = g b`. -/
def squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p) (hg : g b = b') :
    C(Fiber p b, Fiber p' b') :=
  ⟨fun x ↦ mk' (MooreReplacement.squareMap h g hsq x.val)
      ((congrArg MoorePath.target (MooreReplacement.path_squareMap h g hsq _)).trans
        (((MoorePath.target_map g _).trans (congrArg g (target_path_val x))).trans hg)),
    ((MooreReplacement.squareMap h g hsq).continuous.comp continuous_val).subtype_mk _⟩

/-- The induced map of fibres is the restriction of the induced map of replacements. -/
theorem val_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (hg : g b = b') (x : Fiber p b) :
    (squareMap h g hsq hg x).val = MooreReplacement.squareMap h g hsq x.val :=
  val_mk' _ _

@[simp]
theorem point_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (hg : g b = b') (x : Fiber p b) :
    (squareMap h g hsq hg x).val.point = h x.val.point := by
  rw [val_squareMap, MooreReplacement.point_squareMap]

@[simp]
theorem path_squareMap (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (hg : g b = b') (x : Fiber p b) :
    (squareMap h g hsq hg x).val.path = x.val.path.map g := by
  rw [val_squareMap, MooreReplacement.path_squareMap]

/-- The induced map of fibres intertwines the actions of the Moore loops through the map
`Ω g : Ω_b B → Ω_{b'} B'`. -/
theorem squareMap_act (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (hg : g b = b') (x : Fiber p b) (ω : MooreLoopSpace B b) :
    squareMap h g hsq hg (x.act ω) = (squareMap h g hsq hg x).act (MooreLoopSpace.map g hg ω) :=
  ext (MooreReplacement.ext (by simp) (by simp [MoorePath.map_trans]))

/-- Over the identity of `B`, the induced map of fibres is the map `Fiber.map h` over `B`. -/
theorem squareMap_id (h : C(E, E')) {q : C(E', B)} (hh : q.comp h = p) :
    squareMap (b := b) h (.id B) (by rw [ContinuousMap.id_comp, hh]) (ContinuousMap.id_apply b) =
      map h hh :=
  ContinuousMap.ext fun _ ↦ ext (MooreReplacement.ext (by simp) (by simp [MoorePath.map_id]))

/-- Pasting two commutative squares induces the composite of the maps of fibres. -/
theorem squareMap_comp (h : C(E, E')) (g : C(B, B')) (h' : C(E', E'')) (g' : C(B', B''))
    (hsq : p'.comp h = g.comp p) (hsq' : p''.comp h' = g'.comp p') (hg : g b = b')
    (hg' : g' b' = b'') :
    squareMap (h'.comp h) (g'.comp g)
        (by rw [← ContinuousMap.comp_assoc, hsq', ContinuousMap.comp_assoc, hsq,
          ContinuousMap.comp_assoc])
        (by rw [ContinuousMap.comp_apply, hg, hg']) =
      (squareMap h' g' hsq' hg').comp (squareMap h g hsq hg) :=
  ContinuousMap.ext fun _ ↦ ext (MooreReplacement.ext (by simp) (by simp [MoorePath.map_map]))

/-- On the paths of length zero, the induced map of fibres is the map of the fibres of `p` and
`p'` induced by `h`: it sends `(e, const)` to `(h e, const)`. -/
theorem squareMap_fiberIncl (h : C(E, E')) (g : C(B, B')) (hsq : p'.comp h = g.comp p)
    (hg : g b = b') (f : {e // p e = b}) :
    squareMap h g hsq hg (MooreLiftingFunction.fiberIncl p b f) =
      MooreLiftingFunction.fiberIncl p' b' ⟨h f, by
        rw [← ContinuousMap.comp_apply p' h, hsq, ContinuousMap.comp_apply, f.property, hg]⟩ :=
  ext (MooreReplacement.ext (by simp) (by
    simp only [path_squareMap, MooreLiftingFunction.val_fiberIncl, path_incl, MoorePath.map_refl]
    exact congrArg MoorePath.refl (DFunLike.congr_fun hsq f.val).symm))

end MooreReplacement.Fiber

end TauCeti
