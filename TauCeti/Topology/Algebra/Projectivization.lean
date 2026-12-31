/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Module.Equiv.Pi

/-!
# The quotient topology on projective space

`ℙ K V` is the quotient of the nonzero vectors `{v : V // v ≠ 0}` by the action of `Kˣ`.
When `V` carries a topology, Mathlib gives `ℙ K V` the quotient topology
(`Projectivization.instTopologicalSpace`) and shows that the quotient map `Projectivization.mk'`
is an open quotient map as soon as scalar multiplication by units of `K` is continuous on `V`
(`Projectivization.isOpenQuotientMap_mk'`, in `Mathlib/Topology/Algebra/Projectivization`).

We prove the separation and compactness properties of this topology which make
projective space a compact Hausdorff space, the ambient space of projective algebraic sets.
Over a topological field `K` whose continuous linear forms on `V` separate points (for instance
any normed space over `ℝ` or `ℂ`, by the Hahn–Banach theorem), two nonzero vectors span the same
line exactly when `f v * g w = f w * g v` for all continuous linear forms `f` and `g`. These are
closed conditions, so the relation is closed and `ℙ K V` is Hausdorff. Over `ℝ` or `ℂ` every
line meets the unit sphere, so for finite-dimensional `V` the projective space is a continuous
image of a compact sphere and is compact. Second countability passes to `ℙ K V` along the open
quotient map. When `V` has real dimension greater than one, its nonzero vectors form a
path-connected space, so `ℙ K V` is path-connected; over `ℝ` or `ℂ` the only other nonzero case is
a real line, whose projectivization is a point. Hence `ℙ 𝕜 V` is path-connected, and in particular
connected, for every nonzero normed space `V` over a normed field `𝕜` that is a normed
`ℝ`-algebra, such as `ℝ` or `ℂ`. Relatedly, the classes of the points of a real segment between
representatives of two distinct points avoid `0` and join the two points by a preconnected set.

Finally, over a field with continuous multiplication and inversion, the standard affine charts
`Projectivization.affineChart i` of `ℙ K (Fin (n + 1) → K)` are homeomorphisms from the open sets
`U_i = {[v] | v i ≠ 0}` onto the affine space `Fin n → K`. These charts form the standard atlas
of projective space.

## Main results

* `Projectivization.instIndiscreteTopology`: `ℙ K V` is indiscrete when `V` is.
* `Projectivization.isOpen_linearProjectionDomain`: the points where a continuous linear map does
  not vanish form an open set.
* `Projectivization.continuousOn_normalizedRep`: the representative normalized by a continuous
  linear form depends continuously on the point where the form does not vanish.
* `LinearMap.normalizedRepHomeomorph`: normalization identifies the chart of a continuous
  linear form with its level set at one.
* `Projectivization.isClosed_setOfPred_mem_submodule`: for a T₁ space `V` whose projective space
  is Hausdorff, the incidence relation is closed in `ℙ K V × V`.
* `ContinuousLinearEquiv.mapProjectivization`: a continuous semilinear equivalence
  `V ≃SL[σ] W` induces a homeomorphism `ℙ K V ≃ₜ ℙ L W`.
* `Projectivization.reindex`: an equivalence `ι ≃ ι'` induces a homeomorphism
  `ℙ K (ι → K) ≃ₜ ℙ K (ι' → K)`, by relabelling the homogeneous coordinates.
* `Projectivization.continuousAt_linearProjection`: the map induced by a linear map depends
  jointly continuously on the linear map and the point, where it is defined.
* `Projectivization.continuous_map_family`: the maps induced by a jointly continuous family of
  injective linear maps depend jointly continuously on the parameter and the point.
* `Projectivization.mk'_eq_mk'_iff_forall_strongDual`: when continuous linear forms separate
  points, two nonzero vectors span the same line iff all the `2 × 2` minors
  `f v * g w - f w * g v` vanish.
* `Projectivization.instT2Space`: `ℙ K V` is Hausdorff when continuous linear forms separate
  points.
* `Projectivization.instCompactSpace`: `ℙ 𝕜 V` is compact for a finite-dimensional normed space
  `V` over `ℝ` or `ℂ`.
* `Projectivization.isClosedEmbedding_map`: over `ℝ` or `ℂ`, the map induced by an injective
  linear map out of a finite-dimensional normed space is a closed embedding.
* `Projectivization.instSecondCountableTopology`: `ℙ K V` is second countable when `V` is.
* `Projectivization.pathConnectedSpace_of_one_lt_rank`: `ℙ K V` is path-connected when `V` has
  real dimension greater than one, for any division ring `K`.
* `Projectivization.instPathConnectedSpace`: `ℙ 𝕜 V` is path-connected for a nonzero normed space
  `V` over a normed field that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`.
* `Projectivization.exists_isPreconnected_of_forall_mk_mem`: a set containing the classes of the
  nonzero points of a real segment `[u, w]` contains a preconnected set through `[u]` and `[w]`.
* `Projectivization.isOpen_affineOpen`: the standard affine opens are open, and
  `Projectivization.isPreconnected_affineOpen`: over a preconnected field they are preconnected.
* `Projectivization.affineOpenPartialHomeomorph`: the standard affine chart as an open partial
  homeomorphism from `U_i` onto `Fin n → K`, with
  `Projectivization.isOpenEmbedding_affineChart_symm` showing that its inverse is an open
  embedding.
* `Projectivization.interAffineOpenHomeomorph`: the affine chart identifies the part `X ∩ U_i` of a
  set `X` with its image in `Fin n → K`.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section Topology

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

variable [TopologicalSpace V]

/-- The projective space of a space with the indiscrete topology is indiscrete. -/
instance instIndiscreteTopology [IndiscreteTopology V] : IndiscreteTopology (ℙ K V) :=
  .of_forall_inseparable <| isQuotientMap_mk'.surjective.forall₂.2 fun v w ↦
    (Inseparable.all v w).map continuous_mk'

/-- The set of points at which a continuous linear map does not vanish, the domain of
`Projectivization.linearProjection G`, is open. -/
theorem isOpen_linearProjectionDomain {W : Type*} [AddCommGroup W] [Module K W]
    [TopologicalSpace W] [T1Space W] {G : V →ₗ[K] W} (hG : Continuous G) :
    IsOpen (linearProjectionDomain G) := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  convert (isOpen_compl_singleton (x := (0 : W))).preimage (hG.comp continuous_subtypeVal) using 1
  ext v
  simp [mk'_eq_mk]

/-- **The incidence relation is closed for a T₁ space `V` with Hausdorff projective space**:
the pairs of a point and a vector on its line form a closed subset of `ℙ K V × V`. -/
theorem isClosed_setOfPred_mem_submodule [T1Space V] [T2Space (ℙ K V)] :
    IsClosed {p : ℙ K V × V | p.2 ∈ p.1.submodule} := by
  -- The complement is the image, under the open embedding `ℙ K V × (V ∖ 0) → ℙ K V × V`, of the
  -- open set of pairs `(x, v)` with `x ≠ [v]`.
  have hι : IsOpenEmbedding (Prod.map id Subtype.val : ℙ K V × {v : V // v ≠ 0} → ℙ K V × V) :=
    IsOpenEmbedding.id.prodMap (isOpen_ne.isOpenEmbedding_subtypeVal)
  have hc : {p : ℙ K V × V | p.2 ∈ p.1.submodule}ᶜ =
      Prod.map id Subtype.val '' {q : ℙ K V × {v : V // v ≠ 0} | q.1 ≠ mk' K q.2} := by
    ext ⟨x, v⟩
    simp only [mem_compl_iff, mem_ofPred_eq, mem_submodule_iff, not_forall, mem_image,
      Prod.exists, Prod.map, id_eq, Prod.mk.injEq, Subtype.exists, mk'_eq_mk]
    constructor
    · rintro ⟨hv, hx⟩
      exact ⟨x, v, hv, Ne.symm hx, rfl, rfl⟩
    · rintro ⟨x, v, hv, hx, rfl, rfl⟩
      exact ⟨hv, Ne.symm hx⟩
  rw [← isOpen_compl_iff, hc]
  exact hι.isOpenMap _ (isOpen_ne_fun continuous_fst (continuous_mk'.comp continuous_snd))

section MapProjectivization

variable {L W : Type*} [DivisionRing L] [AddCommGroup W] [Module L W] [TopologicalSpace W]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A continuous semilinear equivalence induces a continuous bijection of projective spaces. -/
@[fun_prop]
theorem _root_.LinearEquiv.continuous_mapProjectivization (f : V ≃ₛₗ[σ] W) (hf : Continuous f) :
    Continuous f.mapProjectivization :=
  (continuous_map f.injective hf).congr fun x ↦ (LinearEquiv.mapProjectivization_apply f x).symm

/-- A continuous semilinear equivalence `V ≃SL[σ] W` induces a homeomorphism `ℙ K V ≃ₜ ℙ L W`,
sending the line spanned by `v` to the line spanned by `e v`. -/
def _root_.ContinuousLinearEquiv.mapProjectivization (e : V ≃SL[σ] W) :
    ℙ K V ≃ₜ ℙ L W :=
  { e.toLinearEquiv.mapProjectivization with
    continuous_toFun := e.toLinearEquiv.continuous_mapProjectivization e.continuous
    continuous_invFun := by
      rw [Equiv.invFun_as_coe, LinearEquiv.mapProjectivization_symm,
        ← ContinuousLinearEquiv.toLinearEquiv_symm]
      exact e.symm.toLinearEquiv.continuous_mapProjectivization e.symm.continuous }

/-- The underlying equivalence is the projectivization of the underlying semilinear equivalence. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.toEquiv_mapProjectivization (e : V ≃SL[σ] W) :
    e.mapProjectivization.toEquiv = e.toLinearEquiv.mapProjectivization := by
  simp only [ContinuousLinearEquiv.mapProjectivization]

/-- The homeomorphism `ContinuousLinearEquiv.mapProjectivization` is `Projectivization.map`. -/
theorem _root_.ContinuousLinearEquiv.coe_mapProjectivization (e : V ≃SL[σ] W) :
    ⇑e.mapProjectivization = map (e : V →ₛₗ[σ] W) e.injective :=
  funext fun p ↦ e.toLinearEquiv.mapProjectivization_apply p

@[simp]
theorem _root_.ContinuousLinearEquiv.mapProjectivization_mk (e : V ≃SL[σ] W) (v : V)
    (hv : v ≠ 0) :
    e.mapProjectivization (mk K v hv) = mk L (e v) ((map_ne_zero_iff e e.injective).2 hv) :=
  e.toLinearEquiv.mapProjectivization_mk v hv

@[simp]
theorem _root_.ContinuousLinearEquiv.mapProjectivization_symm (e : V ≃SL[σ] W) :
    e.mapProjectivization.symm = e.symm.mapProjectivization := by
  ext p
  rw [← Homeomorph.coe_symm_toEquiv, ContinuousLinearEquiv.toEquiv_mapProjectivization,
    LinearEquiv.mapProjectivization_symm, ← ContinuousLinearEquiv.toLinearEquiv_symm,
    ← ContinuousLinearEquiv.toEquiv_mapProjectivization, Homeomorph.coe_toEquiv]

@[simp]
theorem _root_.ContinuousLinearEquiv.mapProjectivization_symm_apply_apply (e : V ≃SL[σ] W)
    (p : ℙ K V) : e.symm.mapProjectivization (e.mapProjectivization p) = p := by
  rw [← e.mapProjectivization_symm]
  exact e.mapProjectivization.symm_apply_apply p

@[simp]
theorem _root_.ContinuousLinearEquiv.mapProjectivization_apply_symm_apply (e : V ≃SL[σ] W)
    (p : ℙ L W) : e.mapProjectivization (e.symm.mapProjectivization p) = p := by
  rw [← e.mapProjectivization_symm]
  exact e.mapProjectivization.apply_symm_apply p

@[simp]
theorem _root_.ContinuousLinearEquiv.mapProjectivization_refl :
    (ContinuousLinearEquiv.refl K V).mapProjectivization = Homeomorph.refl (ℙ K V) := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  simp only [ContinuousLinearEquiv.mapProjectivization_mk, Homeomorph.refl_apply,
    ContinuousLinearEquiv.refl_apply, id_eq]

@[simp]
theorem _root_.ContinuousLinearEquiv.mapProjectivization_trans {M U : Type*} [DivisionRing M]
    [AddCommGroup U] [Module M U] [TopologicalSpace U] {τ : L →+* M} {τ' : M →+* L}
    {ρ : K →+* M} {ρ' : M →+* K} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ] [RingHomCompTriple σ τ ρ]
    [RingHomCompTriple τ' σ' ρ'] (e₁ : V ≃SL[σ] W) (e₂ : W ≃SL[τ] U) :
    (e₁.trans e₂).mapProjectivization = e₁.mapProjectivization.trans e₂.mapProjectivization := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  simp only [ContinuousLinearEquiv.mapProjectivization_mk, Homeomorph.trans_apply,
    ContinuousLinearEquiv.trans_apply]

end MapProjectivization

section Reindex

variable (K : Type*) [DivisionRing K] [TopologicalSpace K] {ι ι' : Type*}

/-- The homeomorphism `ℙ K (ι → K) ≃ₜ ℙ K (ι' → K)` that relabels the homogeneous coordinates along
an equivalence `ι ≃ ι'` of index types. -/
def reindex (e : ι ≃ ι') : ℙ K (ι → K) ≃ₜ ℙ K (ι' → K) :=
  (ContinuousLinearEquiv.piCongrLeft K (fun _ ↦ K) e).mapProjectivization

variable {K}

/-- Relabelling the homogeneous coordinates in terms of representatives. -/
@[simp]
theorem reindex_mk (e : ι ≃ ι') {v : ι → K} (hv : v ≠ 0) :
    reindex K e (mk K v hv) =
      mk K (v ∘ e.symm) (fun h ↦ hv (e.symm.surjective.injective_comp_right h)) := by
  rw [reindex, ContinuousLinearEquiv.mapProjectivization_mk]
  congr 1
  exact funext (ContinuousLinearEquiv.piCongrLeft_const_apply K K e v)

/-- The inverse of the relabelling along `e` is the relabelling along `e.symm`. -/
@[simp]
theorem reindex_symm (e : ι ≃ ι') : (reindex K e).symm = reindex K e.symm := by
  rw [reindex, ContinuousLinearEquiv.mapProjectivization_symm, reindex]
  congr 1
  ext v i
  simp

end Reindex

variable [ContinuousConstSMul Kˣ V]

/-- **The map induced by a linear map depends continuously on the linear map.** For a family of
linear maps `G t` such that `G t v` depends jointly continuously on `t` and `v`, the point
`linearProjection (G t) y` depends continuously on `(t, y)` at every `(t₀, y₀)` with `y₀` in the
domain `linearProjectionDomain (G t₀)`. -/
theorem continuousAt_linearProjection {T W : Type*} [TopologicalSpace T] [AddCommGroup W]
    [Module K W] [TopologicalSpace W] [T1Space W] [Nonempty (ℙ K W)] {G : T → V →ₗ[K] W}
    (hG : Continuous fun p : T × V ↦ G p.1 p.2) {t₀ : T} {y₀ : ℙ K V}
    (hy₀ : y₀ ∈ linearProjectionDomain (G t₀)) :
    ContinuousAt (fun p : T × ℙ K V ↦ linearProjection (G p.1) p.2) (t₀, y₀) := by
  have hq : IsOpenQuotientMap (Prod.map id (mk' K) : T × {v : V // v ≠ 0} → T × ℙ K V) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk'
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_mk'.surjective y₀
  rw [show (t₀, mk' K v) = Prod.map id (mk' K) (t₀, v) from rfl, ← hq.continuousAt_comp_iff]
  -- On the open set of pairs `(t, v)` with `G t v ≠ 0`, the composite is `(t, v) ↦ [G t v]`.
  have hGv : Continuous fun x : T × {v : V // v ≠ 0} ↦ G x.1 x.2 :=
    hG.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  let U := (fun x : T × {v : V // v ≠ 0} ↦ G x.1 x.2) ⁻¹' {0}ᶜ
  have hx : (t₀, v) ∈ U := by
    simpa [U, mk'_eq_mk, mk_mem_linearProjectionDomain_iff] using hy₀
  refine ContinuousOn.continuousAt ?_ ((isOpen_compl_singleton.preimage hGv).mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_mk (K := K) (hGv.comp continuous_subtypeVal) fun x : U ↦ x.property).congr
    fun x ↦ ?_
  simp [mk'_eq_mk, linearProjection_mk _ _ x.property]

/-- **Families of maps induced on projective spaces.** For injective linear maps `f t : V → W`
such that `f t v` depends jointly continuously on `t` and `v`, the map `(t, [v]) ↦ [f t v]` is
continuous on `T × ℙ K V`, provided scalar multiplication by units of `K` is continuous on `V`. -/
theorem continuous_map_family {T W : Type*} [TopologicalSpace T] [AddCommGroup W] [Module K W]
    [TopologicalSpace W] {f : T → V →ₗ[K] W} (hf : ∀ t, Function.Injective (f t))
    (hc : Continuous fun p : T × V ↦ f p.1 p.2) :
    Continuous fun p : T × ℙ K V ↦ map (f p.1) (hf p.1) p.2 := by
  rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk').isQuotientMap.continuous_iff]
  -- On representatives the map is `(t, v) ↦ [f t v]`.
  refine (continuous_mk (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp
    continuous_snd))) fun x ↦ (map_ne_zero_iff _ (hf x.1)).2 x.2.property).congr fun x ↦ ?_
  simp [mk'_eq_mk, map_mk]

/-- Projective space is second countable when the vector space is. -/
instance instSecondCountableTopology [SecondCountableTopology V] :
    SecondCountableTopology (ℙ K V) :=
  have : SecondCountableTopology {v : V // v ≠ 0} :=
    TopologicalSpace.secondCountableTopology_induced _ V Subtype.val
  isOpenQuotientMap_mk'.secondCountableTopology

end Topology

section NormalizedRep

variable {K V : Type*} [DivisionRing K] [TopologicalSpace K] [ContinuousInv₀ K] [AddCommGroup V]
  [Module K V] [TopologicalSpace V] [ContinuousSMul K V]

/-- **The normalized representative is continuous** on the open set of points where the continuous
linear form `f` does not vanish (`Projectivization.isOpen_linearProjectionDomain`). It is therefore
a nowhere-vanishing continuous section of the tautological line `x ↦ x.submodule` over that set. -/
theorem continuousOn_normalizedRep {f : V →ₗ[K] K} (hf : Continuous f) :
    ContinuousOn (normalizedRep f) (linearProjectionDomain f) := by
  intro x hx
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_mk'.surjective x
  refine ContinuousAt.continuousWithinAt ?_
  rw [← isOpenQuotientMap_mk'.continuousAt_comp_iff]
  -- Read through the quotient map, the normalized representative is `v ↦ (f v)⁻¹ • v`.
  have hfv : f v.val ≠ 0 := by
    simpa [mk'_eq_mk, mk_mem_linearProjectionDomain_iff] using hx
  refine (((hf.comp continuous_subtypeVal).continuousAt.inv₀ hfv).smul
    continuous_subtypeVal.continuousAt).congr (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [mk'_eq_mk]

/-- The affine chart of a continuous linear form, with coordinates in the hyperplane
where the form takes value one. For the zero form both spaces are empty. -/
noncomputable def _root_.LinearMap.normalizedRepHomeomorph (f : V →ₗ[K] K) (hf : Continuous f) :
    ↥(linearProjectionDomain f) ≃ₜ {v : V // f v = 1} where
  toFun x := ⟨normalizedRep f x, apply_normalizedRep x.property⟩
  invFun v := ⟨mk K v.val (by intro h; simpa [h] using v.property), by
    rw [mk_mem_linearProjectionDomain_iff, v.property]
    exact one_ne_zero⟩
  left_inv x := Subtype.ext (mk_normalizedRep x.property)
  right_inv v := by
    apply Subtype.ext
    simp only [normalizedRep_mk, v.property, inv_one, one_smul]
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_normalizedRep hf)).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_mk continuous_subtypeVal _

@[simp]
theorem _root_.LinearMap.coe_normalizedRepHomeomorph_apply (f : V →ₗ[K] K) (hf : Continuous f)
    (x : linearProjectionDomain f) :
    (f.normalizedRepHomeomorph hf x).val = normalizedRep f x :=
  (rfl)

@[simp]
theorem _root_.LinearMap.coe_normalizedRepHomeomorph_symm_apply (f : V →ₗ[K] K) (hf : Continuous f)
    (v : {v : V // f v = 1}) :
    ((f.normalizedRepHomeomorph hf).symm v).val =
      mk K v.val (by intro h; simpa [h] using v.property) :=
  (rfl)

end NormalizedRep

section Field

variable {K V : Type*} [Field K] [TopologicalSpace K] [AddCommGroup V] [Module K V]
  [TopologicalSpace V]

/-- When continuous linear forms separate the points of `V`, two nonzero vectors span the same
line iff the `2 × 2` minors `f v * g w - f w * g v` vanish for all continuous linear forms `f`
and `g`. -/
theorem mk'_eq_mk'_iff_forall_strongDual [SeparatingDual K V] (v w : {v : V // v ≠ 0}) :
    mk' K v = mk' K w ↔ ∀ f g : StrongDual K V, f v * g w = f w * g v := by
  rw [mk'_eq_mk'_iff]
  constructor
  · rintro ⟨a, rfl⟩ f g
    simp only [Units.smul_coe, Units.smul_def, map_smul, smul_eq_mul]
    ring
  · intro h
    obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := K) w.property
    -- A form `f` not vanishing on `w` determines the ratio `c = f v / f w` with `v = c • w`.
    have hvw : (v : V) = (f v / f w) • (w : V) := by
      rw [← sub_eq_zero]
      refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := K) fun g ↦ ?_
      rw [map_sub, map_smul, smul_eq_mul]
      field_simp
      linear_combination -h f g
    have hc : f v / f w ≠ 0 := fun hc ↦ v.property (by rw [hvw, hc, zero_smul])
    exact ⟨Units.mk0 _ hc, Subtype.ext (by rw [Units.smul_coe, Units.smul_def,
      Units.val_mk0, ← hvw])⟩

/-- **Projective space is Hausdorff** over a Hausdorff topological field, when continuous linear
forms separate the points of `V`: the relation of spanning the same line is cut out by the closed
conditions `f v * g w = f w * g v`, and the quotient map is open. -/
instance instT2Space [T2Space K] [ContinuousMul K] [ContinuousConstSMul Kˣ V]
    [SeparatingDual K V] : T2Space (ℙ K V) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk']
  have hrel : {q : {v : V // v ≠ 0} × {v : V // v ≠ 0} | mk' K q.1 = mk' K q.2} =
      ⋂ (f : StrongDual K V) (g : StrongDual K V),
        {q | f q.1 * g q.2 = f q.2 * g q.1} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mk'_eq_mk'_iff_forall_strongDual]
  rw [hrel]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)

end Field

section RCLike

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Every point of `ℙ 𝕜 V` is spanned by a unit vector. -/
theorem exists_norm_eq_one_mk_eq (x : ℙ 𝕜 V) :
    ∃ (v : V) (hv : v ≠ 0), ‖v‖ = 1 ∧ mk 𝕜 v hv = x := by
  refine ⟨(‖x.rep‖⁻¹ : 𝕜) • x.rep, smul_ne_zero (by simpa using x.rep_ne_zero) x.rep_ne_zero,
    norm_smul_inv_norm x.rep_ne_zero, ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' 𝕜 _ _ _ x.rep_ne_zero).2 ⟨_, rfl⟩

/-- **Projective space is compact** for a finite-dimensional normed space over `ℝ` or `ℂ`: it is
the image of the compact unit sphere. -/
instance instCompactSpace [FiniteDimensional 𝕜 V] : CompactSpace (ℙ 𝕜 V) := by
  have := FiniteDimensional.proper_rclike 𝕜 V
  have : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine Function.Surjective.compactSpace (f := fun v : Metric.sphere (0 : V) 1 ↦
    mk 𝕜 (v : V) (ne_zero_of_mem_sphere one_ne_zero v))
    (continuous_mk continuous_subtypeVal _) fun x ↦ ?_
  obtain ⟨v, -, hv, rfl⟩ := exists_norm_eq_one_mk_eq x
  exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩

/-- Over `ℝ` or `ℂ`, the map of projective spaces induced by an injective linear map out of a
finite-dimensional normed space is a closed embedding, since projective space is compact. -/
theorem isClosedEmbedding_map [FiniteDimensional 𝕜 V] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] (f : V →ₗ[𝕜] W) (hf : Function.Injective f) :
    IsClosedEmbedding (map f hf) :=
  (continuous_map hf f.continuous_of_finiteDimensional).isClosedEmbedding (map_injective f hf)

end RCLike

/-! ### Connectedness -/

section Connected

/-- Projective space is path-connected when `V`, as a real topological vector space, has
dimension greater than one: it is then the continuous image of the path-connected space of
nonzero vectors. The division ring `K` is arbitrary, so this applies equally to real, complex and
quaternionic projective spaces. -/
theorem pathConnectedSpace_of_one_lt_rank {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [TopologicalSpace V] [Module ℝ V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (h : 1 < Module.rank ℝ V) : PathConnectedSpace (ℙ K V) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_singleton_of_one_lt_rank h (0 : V))
  exact Function.Surjective.pathConnectedSpace
    (f := fun v : ({0}ᶜ : Set V) ↦ mk K (v : V) (mem_compl_singleton_iff.1 v.property))
    (fun x ↦ ⟨⟨x.rep, mem_compl_singleton_iff.2 x.rep_ne_zero⟩, x.mk_rep⟩)
    (continuous_mk continuous_subtypeVal _)

/-- **Segments between representatives.** Let `u` and `w` be nonzero vectors of a real
topological vector space `V` that is also a module over a real algebra `K`, and let `S ⊆ ℙ K V`
contain the class of every nonzero point of the segment `[u, w]`. Then `[u]` and `[w]` lie in a
preconnected subset of `S`: the point `[u]` if `[u] = [w]`, and otherwise the classes of the
points of the segment, which then avoids `0`. -/
theorem exists_isPreconnected_of_forall_mk_mem {K V : Type*} [DivisionRing K] [Algebra ℝ K]
    [AddCommGroup V] [Module K V] [Module ℝ V] [IsScalarTower ℝ K V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) {S : Set (ℙ K V)}
    (hS : ∀ x ∈ segment ℝ u w, ∀ hx : x ≠ 0, mk K x hx ∈ S) :
    ∃ C ⊆ S, IsPreconnected C ∧ mk K u hu ∈ C ∧ mk K w hw ∈ C := by
  have h₀ : mk K u hu ∈ S := hS u (left_mem_segment ℝ u w) hu
  by_cases huw : mk K u hu = mk K w hw
  · exact ⟨{mk K u hu}, singleton_subset_iff.2 h₀, isPreconnected_singleton, rfl, huw.symm⟩
  -- Between representatives of distinct points the line avoids `0`.
  have hne (t : ℝ) : (1 - t) • u + t • w ≠ 0 := by
    intro h
    have ht : 1 - t ≠ 0 := by
      intro ht
      obtain rfl : t = 1 := (sub_eq_zero.1 ht).symm
      simp [hw] at h
    refine huw ((mk_eq_mk_iff' K _ _ _ _).2 ⟨algebraMap ℝ K (-(t / (1 - t))), ?_⟩)
    rw [algebraMap_smul]
    refine smul_right_injective V ht ?_
    beta_reduce
    rw [smul_smul, eq_neg_of_add_eq_zero_left h, ← neg_smul, mul_neg, mul_div_cancel₀ _ ht]
  refine ⟨(fun t : ℝ ↦ mk K _ (hne t)) '' Icc 0 1, ?_, isPreconnected_Icc.image _ ?_,
    ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hS _ (segment_eq_image ℝ u w ▸ mem_image_of_mem _ ht) (hne t)
  · exact (continuous_mk (by fun_prop) hne).continuousOn

variable {𝕜 V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V]

/-- **Projective space is path-connected** for a nonzero normed space `V` over a normed field `𝕜`
that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, hence connected. In real dimension greater than
one this is `pathConnectedSpace_of_one_lt_rank`; otherwise `V` is a real line and `ℙ 𝕜 V` is a
single point. In particular `ℂℙⁿ` and `ℝℙⁿ` are connected for every `n`, including the point
`n = 0`. -/
instance instPathConnectedSpace [Nontrivial V] : PathConnectedSpace (ℙ 𝕜 V) := by
  let _ : NormedSpace ℝ V := .restrictScalars ℝ 𝕜 V
  have _ := IsScalarTower.restrictScalars ℝ 𝕜 V
  by_cases h : 1 < Module.rank ℝ V
  · exact pathConnectedSpace_of_one_lt_rank h
  -- The rank of `V` over `𝕜` is at most its real rank.
  have := TauCeti.projectivization_subsingleton_iff_rank_le_one.2
    ((Module.rank_top_le_rank_of_isScalarTower ℝ 𝕜 V).trans (not_lt.1 h))
  exact ⟨inferInstance, fun x y ↦ Subsingleton.elim x y ▸ Joined.refl x⟩

end Connected

/-! ### The standard affine charts -/

section AffineOpen

variable {K : Type*} [DivisionRing K] [TopologicalSpace K] [T1Space K] {ι : Type*}

/-- The standard affine open of projective space, where a given homogeneous coordinate is
nonzero, is open. -/
theorem isOpen_affineOpen (i : ι) : IsOpen (affineOpen (K := K) i) := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have : mk' K ⁻¹' affineOpen i = (fun v : {v : ι → K // v ≠ 0} ↦ v.val i) ⁻¹' {0}ᶜ := by
    ext v
    simp [mk'_eq_mk]
  rw [this]
  exact isOpen_compl_singleton.preimage ((continuous_apply i).comp continuous_subtypeVal)

end AffineOpen

section AffineChart

variable {K : Type*} [Field K] [TopologicalSpace K] {n : ℕ}

/-- The inverse `z ↦ [Fin.insertNth i 1 z]` of the standard affine chart is continuous. -/
theorem continuous_affineChart_symm (i : Fin (n + 1)) :
    Continuous (affineChart (K := K) i).symm := by
  rw [funext (affineChart_symm_apply i)]
  exact continuous_mk ((continuous_const (y := (1 : K))).finInsertNth (A := fun _ ↦ K) i
    continuous_id) _

/-- Over a preconnected field, such as `ℝ` or `ℂ`, the standard affine open `U_i` is preconnected:
it is the image of the affine space `Fin n → K` under the inverse of the affine chart. -/
theorem isPreconnected_affineOpen [PreconnectedSpace K] (i : Fin (n + 1)) :
    IsPreconnected (affineOpen (K := K) i) := by
  rw [← affineChart_source (K := K) i, ← (affineChart i).symm_image_target_eq_source,
    affineChart_target]
  exact isPreconnected_univ.image _ (continuous_affineChart_symm i).continuousOn

variable [ContinuousMul K] [ContinuousInv₀ K] [T1Space K]

omit [T1Space K] in
/-- The standard affine chart of projective space is continuous on its domain. -/
theorem continuousOn_affineChart (i : Fin (n + 1)) :
    ContinuousOn (affineChart (K := K) i) (affineOpen i) := by
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_mk'.surjective x
  rw [mk'_eq_mk, mk_mem_affineOpen_iff] at hx
  -- Composed with the quotient map, the chart is a family of ratios of coordinates.
  have hchart : affineChart i ∘ mk' K = fun v : {v : Fin (n + 1) → K // v ≠ 0} ↦
      fun j ↦ v.val (i.succAbove j) / v.val i :=
    funext fun v ↦ affineChart_mk i v.val v.property
  have hcoord (j : Fin (n + 1)) : Continuous fun v : {v : Fin (n + 1) → K // v ≠ 0} ↦ v.val j :=
    (continuous_apply j).comp continuous_subtypeVal
  rw [← isOpenQuotientMap_mk'.continuousAt_comp_iff, hchart]
  exact continuousAt_pi.2 fun j ↦ (hcoord _).continuousAt.div₀ (hcoord i).continuousAt hx

/-- The standard affine chart of projective space at the coordinate `i`, as an open partial
homeomorphism from the affine open `U_i = {[v] | v i ≠ 0}` onto `Fin n → K`. -/
noncomputable def affineOpenPartialHomeomorph (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ℙ K (Fin (n + 1) → K)) (Fin n → K) where
  toPartialEquiv := affineChart i
  open_source := by simpa using isOpen_affineOpen i
  open_target := by simp
  continuousOn_toFun := by simpa using continuousOn_affineChart i
  continuousOn_invFun := (continuous_affineChart_symm i).continuousOn

@[simp]
theorem affineOpenPartialHomeomorph_toPartialEquiv (i : Fin (n + 1)) :
    (affineOpenPartialHomeomorph (K := K) i).toPartialEquiv = affineChart i :=
  (rfl)

@[simp]
theorem coe_affineOpenPartialHomeomorph (i : Fin (n + 1)) :
    ⇑(affineOpenPartialHomeomorph (K := K) i) = affineChart i :=
  (rfl)

@[simp]
theorem coe_affineOpenPartialHomeomorph_symm (i : Fin (n + 1)) :
    ⇑(affineOpenPartialHomeomorph (K := K) i).symm = (affineChart i).symm :=
  (rfl)

/-- The inverse of the standard affine chart is an open embedding onto `affineOpen i`. -/
theorem isOpenEmbedding_affineChart_symm (i : Fin (n + 1)) :
    IsOpenEmbedding (affineChart (K := K) i).symm :=
  coe_affineOpenPartialHomeomorph_symm (K := K) i ▸
    (affineOpenPartialHomeomorph (K := K) i).symm.isOpenEmbedding (by simp)

/-- **The affine part of a subset of projective space.** The standard affine chart at the
coordinate `i` restricts to a homeomorphism from the part `X ∩ U_i` of a set `X` inside the affine
open `U_i = {[v] | v i ≠ 0}` onto its image `Z` in `Fin n → K`. -/
noncomputable def interAffineOpenHomeomorph {X : Set (ℙ K (Fin (n + 1) → K))} {i : Fin (n + 1)}
    {Z : Set (Fin n → K)} (hZ : affineChart i '' (X ∩ affineOpen i) = Z) :
    ↥(X ∩ affineOpen i) ≃ₜ Z :=
  (affineOpenPartialHomeomorph i).homeomorphOfImageSubsetSource (by simp) (by simpa using hZ)

/-- The homeomorphism `Projectivization.interAffineOpenHomeomorph` is the affine chart. -/
@[simp]
theorem coe_interAffineOpenHomeomorph_apply {X : Set (ℙ K (Fin (n + 1) → K))} {i : Fin (n + 1)}
    {Z : Set (Fin n → K)} (hZ : affineChart i '' (X ∩ affineOpen i) = Z)
    (y : ↥(X ∩ affineOpen i)) :
    (interAffineOpenHomeomorph hZ y : Fin n → K) = affineChart i y := by
  simp [interAffineOpenHomeomorph]

/-- The inverse of `Projectivization.interAffineOpenHomeomorph` is the inverse affine chart. -/
@[simp]
theorem coe_interAffineOpenHomeomorph_symm_apply {X : Set (ℙ K (Fin (n + 1) → K))}
    {i : Fin (n + 1)} {Z : Set (Fin n → K)} (hZ : affineChart i '' (X ∩ affineOpen i) = Z)
    (z : Z) :
    ((interAffineOpenHomeomorph hZ).symm z : ℙ K (Fin (n + 1) → K)) = (affineChart i).symm z := by
  simp [interAffineOpenHomeomorph]

end AffineChart

end Projectivization
