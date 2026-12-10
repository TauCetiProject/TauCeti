/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GL2PlusCover
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Instances.Matrix

/-!
# The universal cover of `GL⁺(2, ℝ)` as a topological group

`GL2PlusCover` carries the topology induced from `GL⁺(2, ℝ) × C(ℝ, ℝ)`, where `C(ℝ, ℝ)` has the
compact-open topology. The map `(λ, μ) ↦ ofComplex λ * beltrami μ` is a homeomorphism onto it from
`ℂ × 𝔻`, with `𝔻` the open unit disc, and `GL⁺(2, ℝ)` is homeomorphic to `ℂ^× × 𝔻` through the
coefficients of `T z = a (z + μ conj z)`. Read through these two homeomorphisms, the projection
`(T, f) ↦ T` is `(λ, μ) ↦ (exp (-iπλ), μ)`, a covering map. So `GL2PlusCover` is a contractible
topological group covering `GL⁺(2, ℝ)`, and it is continuously isomorphic, over `GL⁺(2, ℝ)`, to the
universal covering group `TauCeti.UniversalCover (1 : GL⁺(2, ℝ))`.

## Main definitions

* `TauCeti.GL2PlusCover.toProd`: `(T, f)` as a point of `GL⁺(2, ℝ) × C(ℝ, ℝ)`; the topology of
  `GL2PlusCover` is induced by it.
* `Matrix.GLPos.coeffHomeomorph`: `GL⁺(2, ℝ) ≃ₜ ℂ^× × 𝔻`, from the coefficients `complexCoeff` and
  `beltramiCoeff` of the action on `ℂ`.
* `TauCeti.GL2PlusCover.coordHomeomorph`: `ℂ × 𝔻 ≃ₜ GL2PlusCover`,
  `(λ, μ) ↦ ofComplex λ * beltrami μ`.
* `TauCeti.GL2PlusCover.projContinuousHom`: the projection as a continuous homomorphism.
* `TauCeti.GL2PlusCover.continuousMulEquivUniversalCover`: the isomorphism with the universal
  covering group of `GL⁺(2, ℝ)`.

## Main statements

* `TauCeti.GL2PlusCover.continuous_proj`, `TauCeti.GL2PlusCover.continuous_ofComplex`: the
  projection and the embedding of `ℂ` are continuous.
* `TauCeti.GL2PlusCover.instIsTopologicalGroup`: `GL2PlusCover` is a topological group.
* `TauCeti.GL2PlusCover.isCoveringMap_projHom`: the projection is a covering map.
* `TauCeti.GL2PlusCover.instContractibleSpace`, `TauCeti.GL2PlusCover.instSimplyConnectedSpace`:
  `GL2PlusCover` is contractible, hence simply connected.
-/

public section

noncomputable section

open Complex Real Topology

namespace Matrix.GLPos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of an element of `GL⁺(n, ℝ)` is an open embedding into the real matrices. -/
theorem isOpenEmbedding_coe_matrix :
    IsOpenEmbedding fun T : GLPos n ℝ ↦ ((T : GL n ℝ) : Matrix n n ℝ) :=
  -- The coercion is the composite `Units.val ∘ Subtype.val`.
  IsOpenUnits.isOpenEmbedding_unitsVal.comp (isOpen (n := n) (R := ℝ)).isOpenEmbedding_subtypeVal

/-- `GL⁺(n, ℝ)` is locally equiconnected, as an open subset of the real matrices. -/
instance instLocallyEquiconnectedSpace : TauCeti.LocallyEquiconnectedSpace (GLPos n ℝ) :=
  haveI := (isOpenEmbedding_coe_matrix (n := n)).isOpen_range.locallyEquiconnectedSpace
  (isOpenEmbedding_coe_matrix (n := n)).isEmbedding.toHomeomorph.symm.locallyEquiconnectedSpace

/-- The image of a fixed `z` under the action of `T ∈ GL⁺(2, ℝ)` on `ℂ` depends continuously on
`T`. -/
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

theorem continuous_complexCoeff_toComplexEnd :
    Continuous fun T : GLPos (Fin 2) ℝ ↦ TauCeti.complexCoeff (toComplexEnd T) := by
  simp_rw [TauCeti.complexCoeff_def]
  -- The combinators produce the same function up to beta reduction.
  exact ((continuous_toComplexEnd_apply 1).sub
    (continuous_const.mul (continuous_toComplexEnd_apply I))).div_const 2

theorem continuous_beltramiCoeff_toComplexEnd :
    Continuous fun T : GLPos (Fin 2) ℝ ↦
      TauCeti.beltramiCoeff (toComplexEnd T) (det_toComplexEnd_pos T) := by
  refine continuous_induced_rng.2 ?_
  simp_rw [Function.comp_def, TauCeti.beltramiCoeff_def]
  -- The combinators produce the same function up to beta reduction.
  exact (((continuous_toComplexEnd_apply 1).add
    (continuous_const.mul (continuous_toComplexEnd_apply I))).div_const 2).div
      continuous_complexCoeff_toComplexEnd
        fun T ↦ TauCeti.complexCoeff_ne_zero (det_toComplexEnd_pos T)

/-- `GL⁺(2, ℝ)` through the coefficients `(a, μ)` of `T z = a (z + μ conj z)`: a homeomorphism
onto `ℂ^× × 𝔻`. -/
@[expose, simps]
def coeffHomeomorph : GLPos (Fin 2) ℝ ≃ₜ {z : ℂ // z ≠ 0} × Metric.ball (0 : ℂ) 1 where
  toFun T := (⟨TauCeti.complexCoeff (toComplexEnd T),
      TauCeti.complexCoeff_ne_zero (det_toComplexEnd_pos T)⟩,
    TauCeti.beltramiCoeff _ (det_toComplexEnd_pos T))
  invFun p := ofComplexEnd _ (TauCeti.det_lmul_mul_beltramiMap_pos p.1.property p.2)
  left_inv T := toComplexEnd_injective <| by
    rw [toComplexEnd_ofComplexEnd, ← TauCeti.eq_lmul_mul_beltramiMap]
  right_inv p := by
    obtain ⟨ha, hμ⟩ := TauCeti.complexCoeff_eq_and_beltramiCoeff_eq
      (det_toComplexEnd_pos _) (toComplexEnd_ofComplexEnd _
        (TauCeti.det_lmul_mul_beltramiMap_pos p.1.property p.2))
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hμ)
  continuous_toFun :=
    (continuous_complexCoeff_toComplexEnd.subtype_mk _).prodMk
      continuous_beltramiCoeff_toComplexEnd
  continuous_invFun := continuous_of_continuous_toComplexEnd_apply
    (by
      simp only [toComplexEnd_ofComplexEnd, mul_apply_eq_comp, TauCeti.beltramiMap_apply,
        Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', map_one]
      fun_prop)
    (by
      simp only [toComplexEnd_ofComplexEnd, mul_apply_eq_comp, TauCeti.beltramiMap_apply,
        Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', conj_I]
      fun_prop)

end Matrix.GLPos

namespace TauCeti.GL2PlusCover

/-! ### The topology -/

/-- `(T, f)` as a point of `GL⁺(2, ℝ) × C(ℝ, ℝ)`. -/
@[expose, simps]
def toProd (g : GL2PlusCover) : Matrix.GLPos (Fin 2) ℝ × C(ℝ, ℝ) :=
  (g.proj, ⟨g.phaseMap, g.continuous_phaseMap⟩)

theorem toProd_injective : Function.Injective toProd := fun _ _ e ↦
  GL2PlusCover.ext (congrArg Prod.fst e)
    (CircleDeg1Lift.ext fun φ ↦ DFunLike.congr_fun (congrArg Prod.snd e) φ)

/-- The topology induced from `GL⁺(2, ℝ) × C(ℝ, ℝ)`, with the compact-open topology on
`C(ℝ, ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace GL2PlusCover :=
  .induced toProd inferInstance

theorem isEmbedding_toProd : IsEmbedding toProd :=
  ⟨⟨rfl⟩, toProd_injective⟩

/-- The projection `(T, f) ↦ T` is continuous. -/
theorem continuous_proj : Continuous proj :=
  continuous_fst.comp isEmbedding_toProd.continuous

/-- The phase map depends continuously on the element and the phase together. -/
theorem continuous_phaseMap_apply : Continuous fun p : GL2PlusCover × ℝ ↦ p.1.phaseMap p.2 :=
  continuous_eval.comp ((continuous_snd.comp isEmbedding_toProd.continuous).prodMap continuous_id)

/-- The projection as a continuous homomorphism. -/
@[expose, simps]
def projContinuousHom : GL2PlusCover →ₜ* Matrix.GLPos (Fin 2) ℝ where
  toFun := proj
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_proj

/-! ### The parametrization by `ℂ` and the unit disc -/

@[simp]
theorem beltrami_zero : beltrami ⟨0, Metric.mem_ball_self one_pos⟩ = 1 :=
  GL2PlusCover.ext (Matrix.GLPos.toComplexEnd_injective (LinearMap.ext fun z ↦ by simp))
    (CircleDeg1Lift.ext fun φ ↦ by simp [beltramiLift_def])

/-- The coordinates of `g`: the unique `(λ, μ)` with `g = ofComplex λ * beltrami μ`
(`TauCeti.GL2PlusCover.coords_ofComplex_mul_beltrami`). -/
def coords (g : GL2PlusCover) : ℂ × Metric.ball (0 : ℂ) 1 :=
  (↑(arg (1 + beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)) / π - g.phaseMap 0) +
      ↑(Real.log ‖complexCoeff (Matrix.GLPos.toComplexEnd g.proj)‖ / π) * I,
    beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj))

theorem coords_def (g : GL2PlusCover) :
    coords g =
      (↑(arg (1 + beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)) / π -
          g.phaseMap 0) + ↑(Real.log ‖complexCoeff (Matrix.GLPos.toComplexEnd g.proj)‖ / π) * I,
        beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)) :=
  (rfl)

theorem coords_ofComplex_mul_beltrami (l : ℂ) (μ : Metric.ball (0 : ℂ) 1) :
    coords (ofComplex l * beltrami μ) = (l, μ) := by
  obtain ⟨ha, hμ⟩ := complexCoeff_eq_and_beltramiCoeff_eq_of_ofComplex_mul_beltrami l μ
  rw [coords_def, ha, hμ, norm_exp]
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [beltramiLift_def]
  · simp [pi_ne_zero]

/-- **Bridgeland's coordinates.** `(λ, μ) ↦ ofComplex λ * beltrami μ` is a homeomorphism from
`ℂ × 𝔻` onto the cover. -/
@[expose, simps]
def coordHomeomorph : ℂ × Metric.ball (0 : ℂ) 1 ≃ₜ GL2PlusCover where
  toFun p := ofComplex p.1 * beltrami p.2
  invFun := coords
  left_inv p := coords_ofComplex_mul_beltrami p.1 p.2
  right_inv g := by
    obtain ⟨p, rfl⟩ := bijective_ofComplex_mul_beltrami.2 g
    exact congrArg (fun q : ℂ × Metric.ball (0 : ℂ) 1 ↦ ofComplex q.1 * beltrami q.2)
      (coords_ofComplex_mul_beltrami p.1 p.2)
  continuous_toFun := by
    refine isEmbedding_toProd.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · refine Matrix.GLPos.continuous_of_continuous_toComplexEnd_apply ?_ ?_ <;>
        simp only [toComplexEnd_proj_ofComplex_mul_beltrami, mul_apply_eq_comp,
          beltramiMap_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply'] <;> fun_prop
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      simp only [Function.uncurry_def, phaseMap_mul, ofComplex_phaseMap, beltrami_phaseMap]
      -- By definition `(f * g) φ = f (g φ)` and `translate (ofAdd x) φ = x + φ`.
      exact (continuous_re.comp (continuous_fst.comp continuous_fst)).neg.add
        (continuous_beltramiLift_apply.comp ((continuous_snd.comp continuous_fst).prodMk
          continuous_snd))
  continuous_invFun := by
    have hμ := Matrix.GLPos.continuous_beltramiCoeff_toComplexEnd.comp continuous_proj
    have harg : Continuous fun g : GL2PlusCover ↦
        arg (1 + beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)) :=
      continuous_iff_continuousAt.2 fun g ↦ ContinuousAt.comp (g := arg)
        (f := fun g : GL2PlusCover ↦
          1 + (beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj) : ℂ))
        (continuousAt_arg (mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.1
          (beltramiCoeff _ (Matrix.GLPos.det_toComplexEnd_pos g.proj)).property)))
        ((continuous_const.add (continuous_subtypeVal.comp hμ)).continuousAt)
    have hlog : Continuous fun g : GL2PlusCover ↦
        Real.log ‖complexCoeff (Matrix.GLPos.toComplexEnd g.proj)‖ :=
      (continuous_norm.comp (Matrix.GLPos.continuous_complexCoeff_toComplexEnd.comp
        continuous_proj)).log
        fun g ↦ norm_ne_zero_iff.2 (complexCoeff_ne_zero (Matrix.GLPos.det_toComplexEnd_pos _))
    have h0 : Continuous fun g : GL2PlusCover ↦ g.phaseMap 0 :=
      continuous_phaseMap_apply.comp (continuous_id.prodMk continuous_const)
    -- `coords` is this pair by definition (`coords_def`).
    exact (continuous_ofReal.comp ((harg.div_const π).sub h0)).add
      ((continuous_ofReal.comp (hlog.div_const π)).mul continuous_const) |>.prodMk hμ

/-- The embedding of `ℂ` is continuous. -/
theorem continuous_ofComplex : Continuous ofComplex := by
  have h := coordHomeomorph.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (⟨0, Metric.mem_ball_self one_pos⟩ :
      Metric.ball (0 : ℂ) 1))))
  simpa [Function.comp_def, coordHomeomorph_apply, beltrami_zero] using h

/-! ### Topological properties -/

/-- The product `ℂ × 𝔻`, as the open convex set `univ ×ˢ 𝔻` of `ℂ × ℂ`. -/
private def discProdHomeomorph :
    ↥((Set.univ : Set ℂ) ×ˢ Metric.ball (0 : ℂ) 1) ≃ₜ ℂ × Metric.ball (0 : ℂ) 1 :=
  (Homeomorph.Set.prod (Set.univ : Set ℂ) (Metric.ball (0 : ℂ) 1)).trans
    ((Homeomorph.Set.univ ℂ).prodCongr (Homeomorph.refl _))

/-- The cover is locally equiconnected: it is homeomorphic to an open subset of `ℂ × ℂ`. -/
instance instLocallyEquiconnectedSpace : LocallyEquiconnectedSpace GL2PlusCover :=
  haveI := (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)))
    |>.locallyEquiconnectedSpace (X := ℂ × ℂ)
  (discProdHomeomorph.trans coordHomeomorph).locallyEquiconnectedSpace

/-- The cover is contractible: it is homeomorphic to a convex subset of `ℂ × ℂ`. -/
instance instContractibleSpace : ContractibleSpace GL2PlusCover :=
  haveI := ((convex_univ : Convex ℝ (Set.univ : Set ℂ)).prod (convex_ball (0 : ℂ) 1))
    |>.contractibleSpace ⟨(0, 0), Set.mem_univ _, Metric.mem_ball_self one_pos⟩
  (discProdHomeomorph.trans coordHomeomorph).symm.contractibleSpace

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
  refine Matrix.GLPos.toComplexEnd_injective ?_
  rw [projHom_apply, coordHomeomorph_apply, toComplexEnd_proj_ofComplex_mul_beltrami,
    Matrix.GLPos.coeffHomeomorph_symm_apply, Matrix.GLPos.toComplexEnd_ofComplexEnd]
  rfl

private theorem continuous_mul_gl2PlusCover :
    Continuous fun p : GL2PlusCover × GL2PlusCover ↦ p.1 * p.2 := by
  refine isEmbedding_toProd.continuous_iff.2 (Continuous.prodMk ?_ ?_)
  -- Products are componentwise by definition (`proj_mul`, `phaseMap_mul`).
  · exact (continuous_proj.comp continuous_fst).mul (continuous_proj.comp continuous_snd)
  · exact ContinuousMap.continuous_comp'.comp
      (((continuous_snd.comp isEmbedding_toProd.continuous).comp continuous_snd).prodMk
        ((continuous_snd.comp isEmbedding_toProd.continuous).comp continuous_fst))

instance : ContinuousMul GL2PlusCover :=
  ⟨continuous_mul_gl2PlusCover⟩

/-- Inversion is the lift of `g ↦ (proj g)⁻¹` through the covering projection that fixes `1`. -/
private theorem continuous_inv_gl2PlusCover : Continuous fun g : GL2PlusCover ↦ g⁻¹ := by
  let f : C(GL2PlusCover, Matrix.GLPos (Fin 2) ℝ) := ⟨fun g ↦ g.proj⁻¹, continuous_proj.inv⟩
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ :=
    isCoveringMap_projHom.existsUnique_continuousMap_lifts f 1 1 (by simp [f])
  -- `g ↦ F g * g` lifts the constant map `1` and sends `1` to `1`, so it is constant.
  have hconst : (fun g ↦ F g * g) = fun _ ↦ 1 :=
    isCoveringMap_projHom.eq_of_comp_eq (by fun_prop) continuous_const
      (funext fun g ↦ by
        have hg : (F g).proj = g.proj⁻¹ := congrFun hF g
        simp [hg]) 1 (by simp [hF₀])
  exact F.continuous.congr fun g ↦ eq_inv_of_mul_eq_one_left (congrFun hconst g)

/-- The projection, as a continuous homomorphism, is a covering map. -/
theorem isCoveringMap_projContinuousHom : IsCoveringMap projContinuousHom :=
  isCoveringMap_projHom

/-- The cover is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup GL2PlusCover where
  continuous_inv := continuous_inv_gl2PlusCover

/-! ### The universal covering group -/

/-- **`GL2PlusCover` is the universal covering group of `GL⁺(2, ℝ)`**: it is continuously
isomorphic to `TauCeti.UniversalCover (1 : GL⁺(2, ℝ))`, and the isomorphism commutes with the
projections (`TauCeti.GL2PlusCover.proj_continuousMulEquivUniversalCover`). -/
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
  rw [UniversalCover.coe_projHom] at h
  rw [continuousMulEquivUniversalCover_def]
  -- `projContinuousHom g` is `g.proj` by definition.
  exact h

end TauCeti.GL2PlusCover
