/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GL2PlusCover
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Complex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod

/-!
# The universal cover of `GL⁺(2, ℝ)` as a topological group

`GL2PlusCover` carries the topology induced from `GL⁺(2, ℝ) × C(ℝ, ℝ)`, where `C(ℝ, ℝ)` has the
compact-open topology. The map `(λ, μ) ↦ ofComplex λ * beltrami μ` is a homeomorphism onto it from
`ℂ × 𝔻`, where `𝔻` stands for the open unit disc `Metric.ball (0 : ℂ) 1` (not Mathlib's
`Complex.UnitDisc`). `GL⁺(2, ℝ)` is homeomorphic to `ℂ^× × 𝔻`, where `ℂ^×` stands for the subtype
`{z : ℂ // z ≠ 0}`, through the coefficients of `T z = a (z + μ conj z)`
(`Matrix.GLPos.coeffHomeomorph`). Read through these two homeomorphisms, the projection `(T, f) ↦ T`
is `(λ, μ) ↦ (exp (-iπλ), μ)`, a covering map. So `GL2PlusCover` is a contractible topological group
covering `GL⁺(2, ℝ)`, and it is continuously isomorphic, over `GL⁺(2, ℝ)`, to the universal covering
group `TauCeti.UniversalCover (1 : GL⁺(2, ℝ))`.

## Main definitions

* `TauCeti.GL2PlusCover.toProd`: `(T, f)` as a point of `GL⁺(2, ℝ) × C(ℝ, ℝ)`; the topology of
  `GL2PlusCover` is induced by it.
* `TauCeti.GL2PlusCover.coordHomeomorph`: `ℂ × 𝔻 ≃ₜ GL2PlusCover`,
  `(λ, μ) ↦ ofComplex λ * beltrami μ`.
* `TauCeti.GL2PlusCover.projContinuousHom`: the projection as a continuous homomorphism.
* `TauCeti.GL2PlusCover.continuousMulEquivUniversalCover`: the isomorphism with the universal
  covering group of `GL⁺(2, ℝ)`.

## Main statements

* `TauCeti.GL2PlusCover.continuous_proj`, `TauCeti.GL2PlusCover.continuous_ofComplex`: the
  projection and the embedding of `ℂ` are continuous.
* `TauCeti.GL2PlusCover.continuous_of_continuous_proj_phaseMap`: a map into `GL2PlusCover` is
  continuous when its projection and its phase map, as a function of the point and the phase, are.
* `TauCeti.GL2PlusCover.tendstoUniformly_phaseMap`: the phase maps converge uniformly on `ℝ`.
* `TauCeti.GL2PlusCover.instIsTopologicalGroup`: `GL2PlusCover` is a topological group.
* `TauCeti.GL2PlusCover.isCoveringMap_projHom`: the projection is a covering map.
* `TauCeti.GL2PlusCover.instContractibleSpace`: `GL2PlusCover` is contractible, hence simply
  connected (`SimplyConnectedSpace.ofContractible`).
-/

public section

noncomputable section

open Complex Real Topology

namespace TauCeti.GL2PlusCover

/-! ### The topology -/

/-- `(T, f)` as a point of `GL⁺(2, ℝ) × C(ℝ, ℝ)`. -/
def toProd (g : GL2PlusCover) : Matrix.GLPos (Fin 2) ℝ × C(ℝ, ℝ) :=
  (g.proj, ⟨g.phaseMap, g.continuous_phaseMap⟩)

theorem toProd_def (g : GL2PlusCover) :
    toProd g = (g.proj, ⟨g.phaseMap, g.continuous_phaseMap⟩) :=
  (rfl)

theorem toProd_injective : Function.Injective toProd := fun _ _ e ↦ by
  simp only [toProd_def, Prod.mk.injEq, ContinuousMap.mk.injEq] at e
  exact GL2PlusCover.ext e.1 (DFunLike.coe_injective e.2)

/-- The topology induced from `GL⁺(2, ℝ) × C(ℝ, ℝ)`, with the compact-open topology on
`C(ℝ, ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace GL2PlusCover :=
  .induced toProd inferInstance

theorem isEmbedding_toProd : IsEmbedding toProd :=
  ⟨⟨rfl⟩, toProd_injective⟩

/-- The projection `(T, f) ↦ T` is continuous. -/
@[continuity, fun_prop]
theorem continuous_proj : Continuous proj := by
  simpa only [Function.comp_def, toProd_def] using
    continuous_fst.comp isEmbedding_toProd.continuous

/-- The phase map depends continuously on the element and the phase together. -/
@[continuity, fun_prop]
theorem continuous_phaseMap_apply : Continuous fun p : GL2PlusCover × ℝ ↦ p.1.phaseMap p.2 := by
  have h : Continuous fun p : GL2PlusCover × ℝ ↦ (toProd p.1).2 p.2 := by
    have := isEmbedding_toProd.continuous
    fun_prop
  simpa only [toProd_def, ContinuousMap.coe_mk] using h

/-- A map into the cover is continuous when its projection is, and its phase map depends
continuously on the point and the phase together; `continuous_proj` and
`continuous_phaseMap_apply` give the converse. -/
theorem continuous_of_continuous_proj_phaseMap {X : Type*} [TopologicalSpace X]
    {F : X → GL2PlusCover} (h₁ : Continuous fun x ↦ (F x).proj)
    (h₂ : Continuous fun p : X × ℝ ↦ (F p.1).phaseMap p.2) : Continuous F := by
  refine isEmbedding_toProd.continuous_iff.2 ?_
  simp only [Function.comp_def, toProd_def]
  refine h₁.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  simpa only [Function.uncurry_def, ContinuousMap.coe_mk] using h₂

/-- **The phase maps converge uniformly on `ℝ`**: as `h → g` in `GL2PlusCover`, `h.phaseMap`
converges to `g.phaseMap` uniformly. The topology of `GL2PlusCover` gives uniform convergence on
`[0, 1]`, and the difference of two phase maps is `1`-periodic. -/
theorem tendstoUniformly_phaseMap (g : GL2PlusCover) :
    TendstoUniformly (fun h : GL2PlusCover ↦ ⇑h.phaseMap) g.phaseMap (𝓝 g) := by
  let Φ : C(GL2PlusCover, C(ℝ, ℝ)) :=
    ContinuousMap.curry ⟨fun p : GL2PlusCover × ℝ ↦ p.1.phaseMap p.2, continuous_phaseMap_apply⟩
  have hK := Metric.tendstoUniformlyOn_iff.1 <|
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (Φ.continuous.tendsto g)
      (Set.Icc 0 1) isCompact_Icc
  -- the value at `x` is the value at `x - ⌊x⌋ ∈ [0, 1)`, shifted by `⌊x⌋`
  have e (k : GL2PlusCover) (x : ℝ) : k.phaseMap x = k.phaseMap (x - ⌊x⌋) + ⌊x⌋ := by
    rw [CircleDeg1Lift.map_sub_int, sub_add_cancel]
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ (hK ε hε).mono fun h hh x ↦ ?_
  rw [e g x, e h x, dist_add_right]
  exact hh _ ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩

/-- The projection as a continuous homomorphism. -/
def projContinuousHom : GL2PlusCover →ₜ* Matrix.GLPos (Fin 2) ℝ where
  toMonoidHom := projHom
  continuous_toFun := by simpa using continuous_proj

theorem projContinuousHom_toMonoidHom : projContinuousHom.toMonoidHom = projHom :=
  (rfl)

@[simp]
theorem coe_projContinuousHom : ⇑projContinuousHom = proj := by
  rw [← coe_projHom, ← projContinuousHom_toMonoidHom, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

/-! ### The parametrization by `ℂ` and the unit disc -/

/-- The matrix of `ofComplex λ * beltrami μ` has the coefficients `(exp (-iπλ), μ)`. -/
theorem proj_ofComplex_mul_beltrami (l : ℂ) (μ : Metric.ball (0 : ℂ) 1) :
    (ofComplex l * beltrami μ).proj =
      Matrix.GLPos.coeffHomeomorph.symm (⟨exp (-(π : ℂ) * l * I), Complex.exp_ne_zero _⟩, μ) := by
  refine Matrix.GLPos.toComplexEnd_injective ?_
  rw [toComplexEnd_proj_ofComplex_mul_beltrami, Matrix.GLPos.coeffHomeomorph_symm_apply,
    Matrix.GLPos.toComplexEnd_ofComplexEnd]

/-- **Coordinates on the cover.** `(λ, μ) ↦ ofComplex λ * beltrami μ` is a homeomorphism from
`ℂ` times the open unit disc onto the cover. -/
def coordHomeomorph : ℂ × Metric.ball (0 : ℂ) 1 ≃ₜ GL2PlusCover where
  toEquiv := coordEquiv
  continuous_toFun := by
    rw [Equiv.toFun_as_coe, funext coordEquiv_apply]
    refine continuous_of_continuous_proj_phaseMap ?_ ?_
    · simp_rw [proj_ofComplex_mul_beltrami]
      exact Matrix.GLPos.coeffHomeomorph.symm.continuous.comp
        ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd)
    · simp only [phaseMap_mul, CircleDeg1Lift.mul_apply, ofComplex_phaseMap,
        CircleDeg1Lift.translate_apply, beltrami_phaseMap]
      fun_prop
  continuous_invFun := by
    rw [Equiv.invFun_as_coe, funext coordEquiv_symm_apply, funext coords_def]
    have hμ := continuous_proj.beltramiCoeff_toComplexEnd
    have harg : Continuous fun g : GL2PlusCover ↦
        arg (1 + LinearMap.beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)) :=
      continuousOn_arg.comp_continuous (continuous_const.add (continuous_subtypeVal.comp hμ))
        fun g ↦ mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.1
          (LinearMap.beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)).property)
    have hlog : Continuous fun g : GL2PlusCover ↦
        Real.log ‖(Matrix.GLPos.toComplexEnd g.proj).complexCoeff‖ :=
      (continuous_norm.comp continuous_proj.complexCoeff_toComplexEnd).log fun g ↦
          norm_ne_zero_iff.2 (LinearMap.complexCoeff_ne_zero (Matrix.GLPos.det_toComplexEnd_pos _))
    have h0 : Continuous fun g : GL2PlusCover ↦ g.phaseMap 0 :=
      continuous_phaseMap_apply.comp (continuous_id.prodMk continuous_const)
    -- The components of `coords` are these maps, up to unfolding `Function.comp`.
    exact (continuous_ofReal.comp ((harg.div_const π).sub h0)).add
      ((continuous_ofReal.comp (hlog.div_const π)).mul continuous_const) |>.prodMk hμ

@[simp]
theorem coordHomeomorph_apply (p : ℂ × Metric.ball (0 : ℂ) 1) :
    coordHomeomorph p = ofComplex p.1 * beltrami p.2 :=
  -- `coordHomeomorph` has the underlying equivalence `coordEquiv`, by definition.
  coordEquiv_apply p

@[simp]
theorem coordHomeomorph_symm_apply (g : GL2PlusCover) : coordHomeomorph.symm g = coords g :=
  -- `coordHomeomorph` has the underlying equivalence `coordEquiv`, by definition.
  coordEquiv_symm_apply g

/-- The embedding of `ℂ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofComplex : Continuous ofComplex := by
  have h := coordHomeomorph.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (0 : Metric.ball (0 : ℂ) 1))))
  simpa [Function.comp_def, coordHomeomorph_apply, beltrami_zero] using h

/-! ### Topological properties -/

/-- The cover is locally equiconnected: it embeds openly in `ℂ × ℂ`, as `ℂ` times the open unit
disc. -/
instance instLocallyEquiconnectedSpace : LocallyEquiconnectedSpace GL2PlusCover :=
  ((IsOpenEmbedding.id.prodMap
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal).comp
      coordHomeomorph.symm.isOpenEmbedding).locallyEquiconnectedSpace

/-- The cover is contractible: it is homeomorphic to `ℂ` times the open unit disc, a product of
convex sets. -/
instance instContractibleSpace : ContractibleSpace GL2PlusCover :=
  haveI : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
  coordHomeomorph.symm.contractibleSpace

/-- **The projection is a covering map.** In coordinates it is `(λ, μ) ↦ (exp (-iπλ), μ)`. -/
theorem isCoveringMap_projHom : IsCoveringMap projHom := by
  set E : ℂ → {z : ℂ // z ≠ 0} := fun l ↦ ⟨exp (-(π : ℂ) * l * I), Complex.exp_ne_zero _⟩
  have hE : IsCoveringMap E := by
    have h := isCoveringMap_exp.comp_homeomorph
      (Homeomorph.mulRight₀ (-(π : ℂ) * I) (by simp [pi_ne_zero]))
    convert h using 1
    funext l
    refine Subtype.ext ?_
    simp only [E, Function.comp_apply, Homeomorph.coe_mulRight₀]
    congr 1
    ring
  have h := ((hE.prodMap IsCoveringMap.id).homeomorph_comp
    Matrix.GLPos.coeffHomeomorph.symm).comp_homeomorph coordHomeomorph.symm
  convert h using 1
  funext g
  obtain ⟨p, rfl⟩ := coordHomeomorph.surjective g
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  rw [coe_projHom, coordHomeomorph_apply, proj_ofComplex_mul_beltrami]
  simp [E]

private theorem continuous_mul_gl2PlusCover :
    Continuous fun p : GL2PlusCover × GL2PlusCover ↦ p.1 * p.2 := by
  refine continuous_of_continuous_proj_phaseMap ?_ ?_
  · simp only [proj_mul]
    fun_prop
  · simp only [phaseMap_mul, CircleDeg1Lift.mul_apply]
    fun_prop

instance : ContinuousMul GL2PlusCover :=
  ⟨continuous_mul_gl2PlusCover⟩

/-- The projection, as a continuous homomorphism, is a covering map. -/
theorem isCoveringMap_projContinuousHom : IsCoveringMap projContinuousHom := by
  rw [coe_projContinuousHom, ← coe_projHom]
  exact isCoveringMap_projHom

/-- The cover is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup GL2PlusCover where
  continuous_inv := isCoveringMap_projHom.isLocalHomeomorph.continuous_inv_of_monoidHom

/-! ### The universal covering group -/

/-- **`GL2PlusCover` is the universal covering group of `GL⁺(2, ℝ)`**: it is continuously
isomorphic to `TauCeti.UniversalCover (1 : GL⁺(2, ℝ))`, and the isomorphism commutes with the
projections (`TauCeti.GL2PlusCover.proj_continuousMulEquivUniversalCover`,
`TauCeti.GL2PlusCover.proj_continuousMulEquivUniversalCover_symm`). -/
def continuousMulEquivUniversalCover :
    GL2PlusCover ≃ₜ* UniversalCover (1 : Matrix.GLPos (Fin 2) ℝ) :=
  isCoveringMap_projContinuousHom.continuousMulEquivUniversalCover

theorem continuousMulEquivUniversalCover_def :
    continuousMulEquivUniversalCover =
      isCoveringMap_projContinuousHom.continuousMulEquivUniversalCover :=
  (rfl)

/-- The isomorphism with the universal covering group commutes with the projections. -/
@[simp]
theorem proj_continuousMulEquivUniversalCover (g : GL2PlusCover) :
    (continuousMulEquivUniversalCover g).proj = g.proj := by
  have h := isCoveringMap_projContinuousHom.continuousMulEquivUniversalCover_apply_proj g
  rw [UniversalCover.coe_projHom, coe_projContinuousHom] at h
  rw [continuousMulEquivUniversalCover_def]
  exact h

/-- The inverse isomorphism with the universal covering group commutes with the projections. -/
@[simp]
theorem proj_continuousMulEquivUniversalCover_symm
    (x : UniversalCover (1 : Matrix.GLPos (Fin 2) ℝ)) :
    (continuousMulEquivUniversalCover.symm x).proj = x.proj := by
  rw [← proj_continuousMulEquivUniversalCover, ContinuousMulEquiv.apply_symm_apply]

end TauCeti.GL2PlusCover
