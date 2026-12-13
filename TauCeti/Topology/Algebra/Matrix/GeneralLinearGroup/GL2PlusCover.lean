/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GL2PlusCover
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod

/-!
# The universal cover of `GL⁺(2, ℝ)` as a topological group

`GL2PlusCover` carries the topology induced from `GL⁺(2, ℝ) × C(ℝ, ℝ)`, where `C(ℝ, ℝ)` has the
compact-open topology. The map `(λ, μ) ↦ ofComplex λ * beltrami μ` is a homeomorphism onto it from
`ℂ × 𝔻`, where `𝔻` stands for the open unit disc `Metric.ball (0 : ℂ) 1` (not Mathlib's
`Complex.UnitDisc`). `GL⁺(2, ℝ)` is homeomorphic to `ℂ^× × 𝔻`, where `ℂ^×` stands for the
subtype `{z : ℂ // z ≠ 0}`, through the coefficients of `T z = a (z + μ conj z)`. Read through
these two homeomorphisms, the projection `(T, f) ↦ T` is `(λ, μ) ↦ (exp (-iπλ), μ)`, a covering
map. So `GL2PlusCover` is a contractible
topological group covering `GL⁺(2, ℝ)`, and it is continuously isomorphic, over `GL⁺(2, ℝ)`, to the
universal covering group `TauCeti.UniversalCover (1 : GL⁺(2, ℝ))`.

## Main definitions

* `TauCeti.GL2PlusCover.toProd`: `(T, f)` as a point of `GL⁺(2, ℝ) × C(ℝ, ℝ)`; the topology of
  `GL2PlusCover` is induced by it.
* `Matrix.GLPos.coeffHomeomorph`: `GL⁺(2, ℝ) ≃ₜ ℂ^× × 𝔻`, from the coefficients
  `LinearMap.complexCoeff` and `LinearMap.beltramiCoeff` of the action on `ℂ`.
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
* `TauCeti.GL2PlusCover.instIsTopologicalGroup`: `GL2PlusCover` is a topological group.
* `TauCeti.GL2PlusCover.isCoveringMap_projHom`: the projection is a covering map.
* `TauCeti.GL2PlusCover.instContractibleSpace`, `TauCeti.GL2PlusCover.instSimplyConnectedSpace`:
  `GL2PlusCover` is contractible, hence simply connected.
-/

public section

noncomputable section

open Complex Real Topology

namespace Matrix.GLPos

/-- The image of a fixed `z` under the action of `T ∈ GL⁺(2, ℝ)` on `ℂ` depends continuously on
`T`. -/
@[continuity, fun_prop]
theorem continuous_toComplexEnd_apply (z : ℂ) :
    Continuous fun T : GLPos (Fin 2) ℝ ↦ toComplexEnd T z := by
  simp_rw [toComplexEnd_def]
  exact ((LinearMap.applyₗ z).comp (toLin Complex.basisOneI Complex.basisOneI).toLinearMap
    |>.continuous_of_finiteDimensional).comp isOpenEmbedding_coe_matrix.continuous

/-- A map into `GL⁺(2, ℝ)` is continuous when the images of `1` and `i` under the action on `ℂ`
depend continuously on the point. -/
theorem continuous_of_continuous_toComplexEnd_apply {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (h1 : Continuous fun x ↦ toComplexEnd (f x) 1)
    (hI : Continuous fun x ↦ toComplexEnd (f x) I) : Continuous f := by
  refine isOpenEmbedding_coe_matrix.isEmbedding.continuous_iff.2 ?_
  have h (x : X) : ((f x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (toComplexEnd (f x)) := by
    rw [toComplexEnd_def, LinearMap.toMatrix_toLin]
  simp_rw [Function.comp_def, h]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  -- Entry `(i, j)` is coordinate `i` of the image of `![1, I] j`; `![x, y] k` reduces by `rfl`.
  fin_cases i <;> fin_cases j
  · exact continuous_re.comp' h1 -- entry `(0, 0)`: `(L 1).re`
  · exact continuous_re.comp' hI -- entry `(0, 1)`: `(L I).re`
  · exact continuous_im.comp' h1 -- entry `(1, 0)`: `(L 1).im`
  · exact continuous_im.comp' hI -- entry `(1, 1)`: `(L I).im`

/-- The coefficient `a` of `T z = a z + b conj z` depends continuously on `T`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.complexCoeff_toComplexEnd {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (hf : Continuous f) :
    Continuous fun x ↦ LinearMap.complexCoeff (toComplexEnd (f x)) := by
  simp_rw [LinearMap.complexCoeff_def]
  fun_prop

/-- The coefficient `b` of `T z = a z + b conj z` depends continuously on `T`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.conjCoeff_toComplexEnd {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (hf : Continuous f) :
    Continuous fun x ↦ LinearMap.conjCoeff (toComplexEnd (f x)) := by
  simp_rw [LinearMap.conjCoeff_def]
  fun_prop

/-- The Beltrami coefficient `b / a` of `T z = a z + b conj z` depends continuously on `T`. -/
@[continuity, fun_prop]
theorem _root_.Continuous.beltramiCoeff_toComplexEnd {X : Type*} [TopologicalSpace X]
    {f : X → GLPos (Fin 2) ℝ} (hf : Continuous f) :
    Continuous fun x ↦
      LinearMap.beltramiCoeff (toComplexEnd (f x)) (det_toComplexEnd_pos (f x)) := by
  refine continuous_induced_rng.2 ?_
  simp_rw [Function.comp_def, LinearMap.beltramiCoeff_def]
  exact hf.conjCoeff_toComplexEnd.div₀ hf.complexCoeff_toComplexEnd
    fun x ↦ LinearMap.complexCoeff_ne_zero (det_toComplexEnd_pos (f x))

/-- `GL⁺(2, ℝ)` through the coefficients `(a, μ)` of `T z = a (z + μ conj z)`: a homeomorphism
onto the pairs of a nonzero `a` and a `μ` in the open unit disc. -/
def coeffHomeomorph : GLPos (Fin 2) ℝ ≃ₜ {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1 where
  toFun T := (⟨LinearMap.complexCoeff (toComplexEnd T),
      LinearMap.complexCoeff_ne_zero (det_toComplexEnd_pos T)⟩,
    LinearMap.beltramiCoeff _ (det_toComplexEnd_pos T))
  invFun p := ofComplexEnd _
    (TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos p.1.property (mem_ball_zero_iff.1 p.2.property))
  left_inv T := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    -- The action of `(a, μ)` on `ℂ` is `z ↦ a z + a μ conj z`, continuous in `(a, μ)`.
    have h (z : ℂ) : Continuous fun p : {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1 ↦
        toComplexEnd (ofComplexEnd _ (TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos p.1.property
          (mem_ball_zero_iff.1 p.2.property))) z := by
      simp_rw [toComplexEnd_ofComplexEnd, LinearMap.mul_mul_wirtingerPartsCLM_one,
        ContinuousLinearMap.coe_coe]
      exact (Continuous.wirtingerPartsCLM (by fun_prop) (by fun_prop)).clm_apply continuous_const
    exact continuous_of_continuous_toComplexEnd_apply (h 1) (h I)

@[simp]
theorem coeffHomeomorph_apply (T : GLPos (Fin 2) ℝ) :
    coeffHomeomorph T =
      (⟨LinearMap.complexCoeff (toComplexEnd T),
          LinearMap.complexCoeff_ne_zero (det_toComplexEnd_pos T)⟩,
        LinearMap.beltramiCoeff _ (det_toComplexEnd_pos T)) :=
  (rfl)

@[simp]
theorem coeffHomeomorph_symm_apply (p : {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1) :
    coeffHomeomorph.symm p =
      ofComplexEnd _ (TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos p.1.property
        (mem_ball_zero_iff.1 p.2.property)) :=
  (rfl)

end Matrix.GLPos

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

/-- The cover is simply connected. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace GL2PlusCover :=
  SimplyConnectedSpace.ofContractible _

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
  continuous_inv := isCoveringMap_projHom.continuous_inv_of_monoidHom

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
