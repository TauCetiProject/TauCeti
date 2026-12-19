/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.BundleMap

import TauCeti.Topology.VectorBundle.Section

/-!
# Continuous linear group actions on vector bundles

Let a group `G` with a topology act on a space `M`, and on a vector bundle `E → M` by linear
isomorphisms of the fibres covering this action: an element `g` maps the fibre over `x` linearly
and isomorphically onto the fibre over `g • x`. Such an action (`TauCeti.LinearBundleAction`) is
recorded, as for `TauCeti.IsometricBundleAction`, through the maps
`Φ g y : E (g⁻¹ • y) ≃L[𝕜] E y` from the fibre over `g⁻¹ • y` to the fibre over `y`, so that `g`
moves a section `s` to `y ↦ Φ g y (s (g⁻¹ • y))`. Unlike an isometric action, the fibre maps need
not preserve any metric. The action is asked to be continuous on total spaces in the form: the map
`(g, v) ↦ g⁻¹ • v` on `G × E`, which sends a vector `v` over `y` to `(Φ g y)⁻¹ v` over `g⁻¹ • y`, is
continuous. When `G` is a topological group, inversion is a homeomorphism of `G`, so this is the
continuity of the action `G × E → E`.

The fibres are only asked to be topological vector spaces, as for a Mathlib `VectorBundle`, so the
notion applies to bundles whose fibres carry no preferred norm, such as fibrewise tensor products
(`TauCeti.Topology.VectorBundle.TensorProduct.Basic`). Continuity of the fibre maps in charts
(`TauCeti.LinearBundleAction.isContinuousBundleMap`) is stated for normed fibres, the setting of
`TauCeti.IsContinuousBundleMap`.

This is the notion of a `G`-vector bundle in equivariant K-theory. Averaging a metric over a
compact group acting in this way produces an invariant metric, for which the action becomes
isometric (`TauCeti.Topology.VectorBundle.Riemannian.HaarAverage`).

## Main definitions

* `TauCeti.LinearBundleAction`: an action of a group on a vector bundle by fibrewise linear
  isomorphisms covering an action on the base, with `(g, v) ↦ g⁻¹ • v` continuous.
* `TauCeti.LinearBundleAction.totalSpaceMulAction`: the induced action of the group on the total
  space, sending a vector `u` over `g⁻¹ • y` to `Φ g y u` over `y`.

## Main results

* `TauCeti.LinearBundleAction.map_map_inv`, `TauCeti.LinearBundleAction.map_inv_map`: moving a
  section by `g` and by `g⁻¹` gives it back.
* `TauCeti.LinearBundleAction.totalSpaceMk_symm_mul`: the inverse fibre maps of `g * h` are those
  of `g` followed by those of `h`, as points of the total space.
* `TauCeti.LinearBundleAction.apply_mul_of_totalSpaceMk_eq`: the fibre map of `g * h` is that of
  `h` followed by that of `g`, on a vector identified with a point of the total space.
* `TauCeti.LinearBundleAction.totalSpaceMk_apply`: the fibre map of `g` is the inverse fibre map of
  `g⁻¹`, as points of the total space.
* `TauCeti.LinearBundleAction.totalSpaceMk_apply_congr`: the fibre maps of an element over two
  equal points of the base agree, as points of the total space.
* `TauCeti.LinearBundleAction.continuous_inv_smul`: the map `(g, y) ↦ g⁻¹ • y` on the base is
  continuous.
* `TauCeti.LinearBundleAction.continuousSMul`: when inversion on `G` is continuous, so is the action
  on the base.
* `TauCeti.LinearBundleAction.continuousSMul_totalSpaceMulAction`: when inversion on `G` is
  continuous, so is the action on the total space.
* `TauCeti.LinearBundleAction.isContinuousBundleMap`: the fibre maps of each element are continuous
  in charts.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (`G`-vector bundles).
-/

public section

noncomputable section

open Bundle Set

namespace TauCeti

section Topological

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]

variable (𝕜 F E G) in
/-- An action of a group `G` with a topology on a vector bundle `E → M` by linear
isomorphisms of the fibres, covering an action of `G` on `M`. It is recorded through the maps
`toFun g y : E (g⁻¹ • y) ≃L[𝕜] E y` from the fibre over `g⁻¹ • y` to the fibre over `y`, so that
`g` moves a section `s` to `y ↦ toFun g y (s (g⁻¹ • y))`. The identity and composition laws are
stated for the moved sections, which avoids identifying the fibres over the equal points `1⁻¹ • y`
and `y`, or `(g * h)⁻¹ • y` and `h⁻¹ • g⁻¹ • y`. Continuity is asked of the map
`(g, v) ↦ g⁻¹ • v` on `G × E`, sending a vector `v` over `y` to `(toFun g y)⁻¹ v` over
`g⁻¹ • y`. -/
structure LinearBundleAction where
  /-- The action of `g` from the fibre over `g⁻¹ • y` to the fibre over `y`. -/
  toFun (g : G) (y : M) : E (g⁻¹ • y) ≃L[𝕜] E y
  map_one' (s : ∀ x, E x) (y : M) : toFun 1 y (s (1⁻¹ • y)) = s y
  map_mul' (g h : G) (s : ∀ x, E x) (y : M) :
    toFun (g * h) y (s ((g * h)⁻¹ • y)) = toFun g y (toFun h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y)))
  continuous_symm' : Continuous fun q : G × TotalSpace F E ↦
    TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((toFun q.1 q.2.proj).symm q.2.snd)

namespace LinearBundleAction

instance : CoeFun (LinearBundleAction 𝕜 F E G)
    fun _ ↦ ∀ (g : G) (y : M), E (g⁻¹ • y) ≃L[𝕜] E y :=
  ⟨toFun⟩

/-- Two actions agree when their fibre maps agree. -/
@[ext]
theorem ext {Φ Ψ : LinearBundleAction 𝕜 F E G} (h : ∀ g y, Φ g y = Ψ g y) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  funext g y
  exact h g y

variable (Φ : LinearBundleAction 𝕜 F E G)

/-- The identity moves every section to itself. -/
theorem map_one (s : ∀ x, E x) (y : M) : Φ 1 y (s (1⁻¹ • y)) = s y :=
  Φ.map_one' s y

/-- Moving a section by `g * h` is moving it by `h` and then by `g`. -/
theorem map_mul (g h : G) (s : ∀ x, E x) (y : M) :
    Φ (g * h) y (s ((g * h)⁻¹ • y)) = Φ g y (Φ h (g⁻¹ • y) (s (h⁻¹ • g⁻¹ • y))) :=
  Φ.map_mul' g h s y

/-- Moving a section by `g⁻¹` and then by `g` gives it back. -/
theorem map_map_inv (g : G) (s : ∀ x, E x) (y : M) :
    Φ g y (Φ g⁻¹ (g⁻¹ • y) (s (g⁻¹⁻¹ • g⁻¹ • y))) = s y := by
  rw [← Φ.map_mul, mul_inv_cancel, Φ.map_one]

/-- Moving a section by `g` and then by `g⁻¹` gives it back. -/
theorem map_inv_map (g : G) (s : ∀ x, E x) (y : M) :
    Φ g⁻¹ y (Φ g (g⁻¹⁻¹ • y) (s (g⁻¹ • g⁻¹⁻¹ • y))) = s y := by
  rw [← Φ.map_mul, inv_mul_cancel, Φ.map_one]

/-- On the values of a section, the fibre map of `g⁻¹` at `g⁻¹ • y` is the inverse of the fibre
map of `g` at `y`. -/
theorem map_inv_eq_symm (g : G) (s : ∀ x, E x) (y : M) :
    Φ g⁻¹ (g⁻¹ • y) (s (g⁻¹⁻¹ • g⁻¹ • y)) = (Φ g y).symm (s y) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, Φ.map_map_inv]

/-- **Continuity of the action on the total space.** The map `(g, v) ↦ g⁻¹ • v`, sending a vector
`v` over `y` to `(Φ g y)⁻¹ v` over `g⁻¹ • y`, is continuous. -/
theorem continuous_symm : Continuous fun q : G × TotalSpace F E ↦
    TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd) :=
  Φ.continuous_symm'

/-- The identity element acts trivially on vectors, as points of the total space. -/
theorem totalSpaceMk_symm_one (y : M) (u : E y) :
    TotalSpace.mk' F ((1 : G)⁻¹ • y) ((Φ 1 y).symm u) = TotalSpace.mk' F y u := by
  classical
  -- Extend `u` to a section `s` and use the identity law for `s`.
  let s : ∀ x, E x := Function.update (fun _ ↦ 0) y u
  have hs : (Φ 1 y).symm u = s ((1 : G)⁻¹ • y) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, Φ.map_one]
    simp [s]
  rw [hs]
  exact (congrArg (fun x ↦ TotalSpace.mk' F x (s x)) (by rw [inv_one, one_smul])).trans
    (by simp [s])

/-- **The cocycle law for the inverse fibre maps.** Moving a vector `u` over `y` back by `g * h`
is moving it back by `g` and then by `h`, as points of the total space. -/
theorem totalSpaceMk_symm_mul (g h : G) (y : M) (u : E y) :
    TotalSpace.mk' F ((g * h)⁻¹ • y) ((Φ (g * h) y).symm u) =
      TotalSpace.mk' F (h⁻¹ • g⁻¹ • y) ((Φ h (g⁻¹ • y)).symm ((Φ g y).symm u)) := by
  classical
  -- Extend the right-hand vector to a section `s` and use the composition law for `s`.
  let s : ∀ x, E x :=
    Function.update (fun _ ↦ 0) (h⁻¹ • g⁻¹ • y) ((Φ h (g⁻¹ • y)).symm ((Φ g y).symm u))
  have hs : (Φ (g * h) y).symm u = s ((g * h)⁻¹ • y) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, Φ.map_mul]
    simp [s]
  rw [hs]
  exact (congrArg (fun x ↦ TotalSpace.mk' F x (s x)) (by rw [mul_inv_rev, mul_smul])).trans
    (by simp [s])

/-- **The cocycle law for vectors.** If a vector `u` over `(g * h)⁻¹ • y` and a vector `u'` over
`h⁻¹ • g⁻¹ • y` are the same point of the total space, then `g * h` maps `u` to the image of `u'`
under `h` followed by `g`. -/
theorem apply_mul_of_totalSpaceMk_eq (g h : G) (y : M) {u : E ((g * h)⁻¹ • y)}
    {u' : E (h⁻¹ • g⁻¹ • y)} (hu : TotalSpace.mk' F _ u = TotalSpace.mk' F _ u') :
    Φ (g * h) y u = Φ g y (Φ h (g⁻¹ • y) u') := by
  classical
  -- Extend `u'` to a section `s`; its value at `(g * h)⁻¹ • y` is `u`.
  let s : ∀ x, E x := Function.update (fun _ ↦ 0) (h⁻¹ • g⁻¹ • y) u'
  have key {a b : M} {v : E a} {v' : E b} (hv : TotalSpace.mk' F a v = TotalSpace.mk' F b v')
      (hb : s b = v') : s a = v := by
    cases hv
    exact hb
  rw [← key hu (by simp [s]), Φ.map_mul]
  simp [s]

/-- **The identity law for vectors.** If a vector `u` over `1⁻¹ • y` and a vector `u'` over `y`
are the same point of the total space, then `1` maps `u` to `u'`. -/
theorem apply_one_of_totalSpaceMk_eq (y : M) {u : E ((1 : G)⁻¹ • y)} {u' : E y}
    (hu : TotalSpace.mk' F _ u = TotalSpace.mk' F y u') : Φ 1 y u = u' := by
  rw [TotalSpace.mk_inj.1 (hu.trans (Φ.totalSpaceMk_symm_one y u').symm),
    ContinuousLinearEquiv.apply_symm_apply]

/-- The fibre map of `g` is the inverse fibre map of `g⁻¹`, as points of the total space. -/
theorem totalSpaceMk_apply (g : G) (y : M) (u : E (g⁻¹ • y)) :
    TotalSpace.mk' F y (Φ g y u) =
      TotalSpace.mk' F (g⁻¹⁻¹ • g⁻¹ • y) ((Φ g⁻¹ (g⁻¹ • y)).symm u) := by
  have h := Φ.totalSpaceMk_symm_mul g g⁻¹ y (Φ g y u)
  rw [mul_inv_cancel, Φ.totalSpaceMk_symm_one, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- The fibre maps of `g` over two equal points `a = b` of the base agree: vectors over
`g⁻¹ • a` and `g⁻¹ • b` which are the same point of the total space have images which are the
same point of the total space. -/
theorem totalSpaceMk_apply_congr (g : G) {a b : M} (hab : a = b) {u : E (g⁻¹ • a)}
    {v : E (g⁻¹ • b)} (huv : TotalSpace.mk' F _ u = TotalSpace.mk' F _ v) :
    TotalSpace.mk' F a (Φ g a u) = TotalSpace.mk' F b (Φ g b v) := by
  subst hab
  rw [TotalSpace.mk_inj.1 huv]

/-- The **action on the total space** induced by `Φ`: `g` sends a vector `v` over `y` to the
vector `(Φ g⁻¹ y)⁻¹ v` over `g⁻¹⁻¹ • y = g • y`. So `g⁻¹` acts by `v ↦ (Φ g y)⁻¹ v`
(`TauCeti.LinearBundleAction.inv_smul_totalSpace`), and `g` sends a vector `u` over `g⁻¹ • y` to
`Φ g y u` (`TauCeti.LinearBundleAction.smul_totalSpaceMk`). It covers the action on the base
(`TauCeti.LinearBundleAction.proj_smul_totalSpace`). Install it with `letI`. -/
@[instance_reducible]
def totalSpaceMulAction : MulAction G (TotalSpace F E) where
  smul g v := TotalSpace.mk' F (g⁻¹⁻¹ • v.proj) ((Φ g⁻¹ v.proj).symm v.snd)
  one_smul v := by
    -- Unfold the action being defined, which `rw` cannot see through.
    change TotalSpace.mk' F ((1 : G)⁻¹⁻¹ • v.proj) ((Φ 1⁻¹ v.proj).symm v.snd) = v
    rw [inv_one]
    exact Φ.totalSpaceMk_symm_one v.proj v.snd
  mul_smul g h v := by
    -- Unfold the action being defined, which `rw` cannot see through.
    change TotalSpace.mk' F ((g * h)⁻¹⁻¹ • v.proj) ((Φ (g * h)⁻¹ v.proj).symm v.snd) =
      TotalSpace.mk' F (g⁻¹⁻¹ • h⁻¹⁻¹ • v.proj)
        ((Φ g⁻¹ (h⁻¹⁻¹ • v.proj)).symm ((Φ h⁻¹ v.proj).symm v.snd))
    rw [mul_inv_rev]
    exact Φ.totalSpaceMk_symm_mul h⁻¹ g⁻¹ v.proj v.snd

/-- On the total space, `g` sends a vector `v` over `y` to `(Φ g⁻¹ y)⁻¹ v` over `g⁻¹⁻¹ • y`. -/
theorem totalSpaceMulAction_smul_def (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    g • v = TotalSpace.mk' F (g⁻¹⁻¹ • v.proj) ((Φ g⁻¹ v.proj).symm v.snd) :=
  (rfl)

/-- On the total space, `g⁻¹` acts by the inverse fibre maps of `g`: it sends a vector `v` over `y`
to `(Φ g y)⁻¹ v` over `g⁻¹ • y`. -/
theorem inv_smul_totalSpace (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    g⁻¹ • v = TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd) := by
  rw [totalSpaceMulAction_smul_def, inv_inv g]

/-- On the total space, `g` sends a vector `u` over `g⁻¹ • y` to `Φ g y u` over `y`. -/
@[simp]
theorem smul_totalSpaceMk (g : G) (y : M) (u : E (g⁻¹ • y)) :
    letI := Φ.totalSpaceMulAction
    g • TotalSpace.mk' F (g⁻¹ • y) u = TotalSpace.mk' F y (Φ g y u) :=
  (Φ.totalSpaceMk_apply g y u).symm

/-- The action on the total space covers the action on the base. -/
@[simp]
theorem proj_smul_totalSpace (g : G) (v : TotalSpace F E) :
    letI := Φ.totalSpaceMulAction
    (g • v).proj = g • v.proj := by
  rw [totalSpaceMulAction_smul_def]
  exact congrArg (· • v.proj) (inv_inv g)

/-- The action on the total space sends the zero vector over `y` to the zero vector over
`g • y`. -/
@[simp]
theorem smul_zeroSection (g : G) (y : M) :
    letI := Φ.totalSpaceMulAction
    g • zeroSection F E y = zeroSection F E (g • y) := by
  rw [totalSpaceMulAction_smul_def]
  -- The fibre depends on the base point, so `zeroSection_proj` and `zeroSection_snd` cannot be
  -- rewritten; state the moved vector over `g⁻¹⁻¹ • y` directly.
  change TotalSpace.mk' F (g⁻¹⁻¹ • y) ((Φ g⁻¹ y).symm 0) = _
  rw [map_zero]
  exact congrArg (zeroSection F E) (congrArg (· • y) (inv_inv g))

/-- When inversion on `G` is continuous, the action on the total space is continuous: it is the
continuous map `(g, v) ↦ g⁻¹ • v` precomposed with inversion. -/
theorem continuousSMul_totalSpaceMulAction [ContinuousInv G] :
    letI := Φ.totalSpaceMulAction
    ContinuousSMul G (TotalSpace F E) :=
  letI := Φ.totalSpaceMulAction
  ⟨(Φ.continuous_symm.comp (continuous_fst.inv.prodMk continuous_snd)).congr fun q ↦
    (Φ.totalSpaceMulAction_smul_def q.1 q.2).symm⟩

variable [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiberBundle F E]
  [VectorBundle 𝕜 F E]

include Φ in
/-- The map `(g, y) ↦ g⁻¹ • y` on the base is continuous. -/
theorem continuous_inv_smul : Continuous fun q : G × M ↦ q.1⁻¹ • q.2 :=
  (FiberBundle.continuous_proj F E).comp <| Φ.continuous_symm.comp <|
    continuous_fst.prodMk
      ((Trivialization.continuous_zeroSection 𝕜 (F := F) (E := E)).comp continuous_snd)

include Φ in
/-- When inversion on `G` is continuous, the action of `G` on the base is continuous. -/
theorem continuousSMul [ContinuousInv G] : ContinuousSMul G M :=
  ⟨(Φ.continuous_inv_smul.comp (continuous_fst.inv.prodMk continuous_snd)).congr fun q ↦ by
    simp⟩

end LinearBundleAction

end Topological

section Normed

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M]
  (Φ : LinearBundleAction 𝕜 F E G)

namespace LinearBundleAction

/-- The fibre maps `Φ g y : E (g⁻¹ • y) → E y` of an element `g` are continuous in charts. -/
theorem isContinuousBundleMap (g : G) :
    IsContinuousBundleMap 𝕜 F F (g⁻¹ • ·) fun y ↦ (Φ g y : E (g⁻¹ • y) →L[𝕜] E y) := by
  refine isContinuousBundleMap_iff.2 fun e _ e' _ v ↦ ?_
  have hbase : Continuous fun y : M ↦ g⁻¹ • y :=
    Φ.continuous_inv_smul.comp (continuous_const.prodMk continuous_id)
  -- The vector with coordinates `v` in `e` over `g⁻¹ • y` depends continuously on `y`.
  have h₁ : ContinuousOn (fun y ↦ TotalSpace.mk' F (g⁻¹ • y) (e.symm (g⁻¹ • y) v))
      ((g⁻¹ • ·) ⁻¹' e.baseSet ∩ e'.baseSet) :=
    e.continuousOn_symm.comp (hbase.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy.1, mem_univ _⟩
  -- Its image under `Φ g` is its image under the inverse fibre map of `g⁻¹`.
  have h₂ : ContinuousOn (fun y ↦ TotalSpace.mk' F y (Φ g y (e.symm (g⁻¹ • y) v)))
      ((g⁻¹ • ·) ⁻¹' e.baseSet ∩ e'.baseSet) :=
    (Φ.continuous_symm.comp_continuousOn (continuousOn_const.prodMk h₁)).congr fun y _ ↦
      Φ.totalSpaceMk_apply g y _
  refine ((e'.continuousOn_section_iff inter_subset_right).1 h₂).congr fun y hy ↦ ?_
  simp [e'.continuousLinearMapAt_apply_of_mem 𝕜 hy.2, e.symmL_apply hy.1]

end LinearBundleAction

end Normed

end TauCeti
