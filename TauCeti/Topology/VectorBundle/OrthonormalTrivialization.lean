/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.GramSchmidt

/-!
# Orthonormal trivializations of Riemannian vector bundles

`OrthonormalBasis.bundleTrivialization` turns a continuous local orthonormal basis into
a native bundle trivialization with isometric fibre maps. Coordinates are inner products
with the local basis; the inverse is the corresponding finite linear combination.
`Bundle.Trivialization.orthonormal` applies this construction to the Gram–Schmidt basis
of an existing linear chart. Thus every continuous finite-rank real Riemannian bundle
has local isometric charts, including rank zero. These charts give the orthogonal
coordinate changes used to trivialize the orthonormal frame bundle.

The construction uses Mathlib's `OrthonormalBasis.repr` and the continuous local
Gram–Schmidt bases in `TauCeti.Topology.VectorBundle.GramSchmidt`.
`Bundle.Trivialization.norm_symm_apply` and `Bundle.Trivialization.inner_symm_apply_left` record
that the inverse fibre maps of an isometric linear chart preserve norms and inner products.
`TauCeti.orthonormalBasisOfOrthonormalSections` additionally turns a pointwise orthonormal family
of sections matching the fibre rank into a pointwise `OrthonormalBasis` over any `RCLike` field.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §5.
-/

public section

noncomputable section

open Bundle Set
open scoped Topology InnerProductSpace

section

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
  {ι : Type*} [Fintype ι]

namespace OrthonormalBasis

variable (c : OrthonormalBasis ι ℝ F) {U : Set B} (hU : IsOpen U)
  (d : ∀ b : U, OrthonormalBasis ι ℝ (E b))
  (hd : ∀ i, Continuous fun b : U ↦ TotalSpace.mk' F (b : B) (d b i))

include hd in
private theorem continuous_local_repr :
    Continuous fun p : {p : TotalSpace F E // p.proj ∈ U} ↦
      (d ⟨p.val.proj, p.property⟩).repr p.val.snd := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  simp only [Function.comp_def, OrthonormalBasis.repr_apply_apply]
  have hbase : Continuous (fun p : {p : TotalSpace F E // p.proj ∈ U} ↦
      (⟨p.val.proj, p.property⟩ : U)) :=
    ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).subtype_mk _
  exact ((hd i).comp hbase).inner_bundle continuous_subtypeVal

include hd in
omit [IsContinuousRiemannianBundle F E] in
private theorem continuous_local_repr_symm :
    Continuous fun p : U × F ↦ TotalSpace.mk' F (p.1 : B)
      ((d p.1).repr.symm (c.repr p.2)) := by
  classical
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(continuous_subtypeVal.comp continuous_fst).continuousAt, ?_⟩
  let e := trivializationAt F E (p.1 : B)
  have hmem : ∀ᶠ q : U × F in 𝓝 p, (q.1 : B) ∈ e.baseSet :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (p.1 : B)))
  have hc (i : ι) : ContinuousAt
      (fun q : U × F ↦ TotalSpace.mk' F (q.1 : B) (d q.1 i)) p :=
    ((hd i).comp continuous_fst).continuousAt
  have he (i : ι) := ((FiberBundle.continuousAt_totalSpace F _).1 (hc i)).2
  have hcoef (i : ι) : Continuous (fun q : U × F ↦ c.repr q.2 i) := by
    fun_prop
  have hsum : ContinuousAt
      (fun q : U × F ↦ ∑ i, c.repr q.2 i • (e ⟨(q.1 : B), d q.1 i⟩).2) p :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (hcoef i).continuousAt.smul (he i)
  apply hsum.congr_of_eventuallyEq (hmem.mono fun q hq ↦ ?_)
  dsimp only at e ⊢
  simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq,
    ← map_smul, ← map_sum, OrthonormalBasis.sum_repr_symm]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hq _).symm

open scoped Classical in
/-- A continuous local orthonormal basis defines a bundle chart whose fibre map sends that
basis to the fixed orthonormal model basis `c`. -/
def bundleTrivialization : Trivialization F (π F E) where
  toFun p := (p.proj, if h : p.proj ∈ U then c.repr.symm ((d ⟨p.proj, h⟩).repr p.snd) else 0)
  invFun p := ⟨p.1, if h : p.1 ∈ U then (d ⟨p.1, h⟩).repr.symm (c.repr p.2) else 0⟩
  source := (π F E) ⁻¹' U
  target := U ×ˢ univ
  map_source' p hp := ⟨hp, mem_univ _⟩
  map_target' p hp := hp.1
  left_inv' p hp := by
    have hb : p.proj ∈ U := hp
    simp [hb]
  right_inv' p hp := by simp [hp.1]
  open_source := hU.preimage (FiberBundle.continuous_proj F E)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).prodMk
      ((c.repr.symm.continuous.comp (continuous_local_repr d hd)).congr
        fun p ↦ by simp [p.property])
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun p : U ×ˢ (univ : Set F) ↦
        ((⟨p.val.1, p.property.1⟩ : U), p.val.2)) :=
      ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtypeVal)
    exact ((continuous_local_repr_symm c d hd).comp h).congr fun p ↦ by
      simp [p.property.1]
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp]
theorem bundleTrivialization_baseSet :
    (bundleTrivialization c hU d hd).baseSet = U := (rfl)

/-- On its domain, the chart reads the coordinates in the supplied orthonormal basis. -/
@[simp]
theorem bundleTrivialization_apply {b : B} (hb : b ∈ U) (v : E b) :
    bundleTrivialization c hU d hd ⟨b, v⟩ =
      (b, c.repr.symm ((d ⟨b, hb⟩).repr v)) := by
  simp [bundleTrivialization, Trivialization.toFun', hb]

instance bundleTrivialization_isLinear :
    (bundleTrivialization c hU d hd).IsLinear ℝ where
  linear b hb := by
    constructor
    · intro v w
      simp [bundleTrivialization_apply c hU d hd hb]
    · intro a v
      simp [bundleTrivialization_apply c hU d hd hb]

/-- The fibre equivalence of the chart is the isometry between the two orthonormal bases. -/
@[simp]
theorem bundleTrivialization_linearEquivAt {b : B} (hb : b ∈ U) :
    (bundleTrivialization c hU d hd).linearEquivAt ℝ b
      (by simpa only [bundleTrivialization_baseSet] using hb) =
      ((d ⟨b, hb⟩).repr.trans c.repr.symm).toLinearEquiv := by
  ext v
  exact congrArg Prod.snd (bundleTrivialization_apply c hU d hd hb v)

/-- The inverse chart reconstructs a vector from its model coordinates. -/
@[simp]
theorem bundleTrivialization_symm {b : B} (hb : b ∈ U) (v : F) :
    (bundleTrivialization c hU d hd).symm b v =
      (d ⟨b, hb⟩).repr.symm (c.repr v) := by
  let t := bundleTrivialization c hU d hd
  have ht : b ∈ t.baseSet := by
    simpa only [t, bundleTrivialization_baseSet] using hb
  rw [← Trivialization.symmL_apply (R := ℝ) t ht v]
  apply (t.continuousLinearEquivAt ℝ b ht).injective
  rw [Trivialization.coe_continuousLinearEquivAt_eq, t.continuousLinearMapAt_symmL ht]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t ht]
  simp [t, bundleTrivialization_apply c hU d hd hb]

end OrthonormalBasis

namespace Bundle.Trivialization

variable [LinearOrder ι] [LocallyFiniteOrderBot ι] (e : Trivialization F (π F E)) [e.IsLinear ℝ]
  (c : OrthonormalBasis ι ℝ F)

/-- Orthogonalize a linear bundle chart by Gram–Schmidt, keeping its original base set. -/
def orthonormal : Trivialization F (π F E) :=
  OrthonormalBasis.bundleTrivialization c e.open_baseSet
    (e.orthonormalBasis c.toBasis) (e.continuous_orthonormalBasis c.toBasis)

/-- `Bundle.Trivialization.orthonormal` is `OrthonormalBasis.bundleTrivialization` applied to the
Gram–Schmidt basis `e.orthonormalBasis c.toBasis`, independent of the continuity proof by proof
irrelevance. -/
theorem orthonormal_eq_bundleTrivialization
    (hd : ∀ i, Continuous fun b : e.baseSet ↦
      TotalSpace.mk' F (b : B) (e.orthonormalBasis c.toBasis b i)) :
    e.orthonormal c =
      OrthonormalBasis.bundleTrivialization c e.open_baseSet (e.orthonormalBasis c.toBasis) hd :=
  (rfl)

@[simp]
theorem orthonormal_baseSet : (e.orthonormal c).baseSet = e.baseSet := by
  simp [orthonormal]

instance orthonormal_isLinear : (e.orthonormal c).IsLinear ℝ :=
  OrthonormalBasis.bundleTrivialization_isLinear c e.open_baseSet
    (e.orthonormalBasis c.toBasis) (e.continuous_orthonormalBasis c.toBasis)

/-- The orthogonalized chart reads coordinates in its Gram–Schmidt basis. -/
@[simp]
theorem orthonormal_apply {b : B} (hb : b ∈ e.baseSet) (v : E b) :
    e.orthonormal c ⟨b, v⟩ =
      (b, c.repr.symm ((e.orthonormalBasis c.toBasis ⟨b, hb⟩).repr v)) := by
  simp [orthonormal, hb]

/-- The inverse orthogonalized chart reconstructs a vector in its Gram–Schmidt basis. -/
@[simp]
theorem orthonormal_symm {b : B} (hb : b ∈ e.baseSet) (v : F) :
    (e.orthonormal c).symm b v =
      (e.orthonormalBasis c.toBasis ⟨b, hb⟩).repr.symm (c.repr v) := by
  simp [orthonormal, hb]

end Bundle.Trivialization

namespace OrthonormalBasis

variable [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- A continuous real Riemannian vector bundle with a finite orthonormal model basis has
a linear, norm-preserving trivialization around every base point. No separation or
paracompactness assumption on the base is needed. -/
theorem exists_orthonormal_trivialization (c : OrthonormalBasis ι ℝ F) (x : B) :
    ∃ e : Trivialization F (π F E), e.IsLinear ℝ ∧ x ∈ e.baseSet ∧
      ∀ (b : B), b ∈ e.baseSet → ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖ := by
  let e := trivializationAt F E x
  refine ⟨e.orthonormal c, inferInstance, ?_, ?_⟩
  · simpa only [Trivialization.orthonormal_baseSet] using mem_baseSet_trivializationAt F E x
  · intro b hb v
    have hb' : b ∈ e.baseSet := by
      simpa only [Trivialization.orthonormal_baseSet] using hb
    simp [hb']

end OrthonormalBasis

end

namespace Bundle.Trivialization

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  (e : Trivialization F (π F E))

/-- A trivialization with isometric fibre maps has isometric inverse fibre maps. -/
theorem norm_symm_apply (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖)
    {b : B} (hb : b ∈ e.baseSet) (u : F) : ‖e.symm b u‖ = ‖u‖ := by
  rw [← he b hb, e.apply_mk_symm hb]

/-- A linear trivialization with isometric fibre maps preserves inner products: the inner product
of `e.symm b u` with `v` is that of `u` with the coordinates of `v`. -/
theorem inner_symm_apply_left [InnerProductSpace ℝ F] [∀ b, InnerProductSpace ℝ (E b)]
    [e.IsLinear ℝ] (he : ∀ b ∈ e.baseSet, ∀ v : E b, ‖(e ⟨b, v⟩).2‖ = ‖v‖) {b : B}
    (hb : b ∈ e.baseSet) (u : F) (v : E b) : ⟪e.symm b u, v⟫_ℝ = ⟪u, (e ⟨b, v⟩).2⟫_ℝ := by
  let A : E b ≃ₗᵢ[ℝ] F :=
    { toLinearEquiv := e.linearEquivAt ℝ b hb
      norm_map' := fun v ↦ by simpa [linearEquivAt_apply] using he b hb v }
  have hA (v : E b) : A v = (e ⟨b, v⟩).2 := by simp [A, linearEquivAt_apply]
  have hsymm : e.symm b u = A.symm u := by
    apply A.injective
    rw [hA, e.apply_mk_symm hb, LinearIsometryEquiv.apply_symm_apply]
  rw [hsymm, ← A.inner_map_map, ← hA]
  simp

end Bundle.Trivialization

namespace TauCeti

section OrthonormalSections

variable {𝕜 B₀ F₀ : Type*} [RCLike 𝕜] [TopologicalSpace B₀]
  [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {E₀ : B₀ → Type*} [TopologicalSpace (TotalSpace F₀ E₀)]
  [∀ b, NormedAddCommGroup (E₀ b)] [∀ b, InnerProductSpace 𝕜 (E₀ b)]
  [FiberBundle F₀ E₀] [VectorBundle 𝕜 F₀ E₀]
  {ι₀ : Type*} [Fintype ι₀]

/-- A pointwise orthonormal family of sections indexed by `ι₀` with
`Fintype.card ι₀ = finrank 𝕜 F₀` defines a pointwise `OrthonormalBasis` of every fibre (including
rank zero). -/
def orthonormalBasisOfOrthonormalSections {v : ι₀ → ∀ b : B₀, E₀ b}
    (hv : ∀ b, Orthonormal 𝕜 (fun i ↦ v i b))
    (hrank : Fintype.card ι₀ = Module.finrank 𝕜 F₀) (b : B₀) :
    OrthonormalBasis ι₀ 𝕜 (E₀ b) := by
  have hlin := (trivializationAt F₀ E₀ b).linearEquivAt 𝕜 b (mem_baseSet_trivializationAt F₀ E₀ b)
  haveI : FiniteDimensional 𝕜 (E₀ b) := hlin.symm.finiteDimensional
  have hfin : Fintype.card ι₀ = Module.finrank 𝕜 (E₀ b) := hrank.trans hlin.finrank_eq.symm
  exact (basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ v i b)
    (hv b).linearIndependent hfin).toOrthonormalBasis
    (by simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv b)

@[simp]
theorem orthonormalBasisOfOrthonormalSections_apply {v : ι₀ → ∀ b : B₀, E₀ b}
    (hv : ∀ b, Orthonormal 𝕜 (fun i ↦ v i b))
    (hrank : Fintype.card ι₀ = Module.finrank 𝕜 F₀) (b : B₀) (i : ι₀) :
    orthonormalBasisOfOrthonormalSections hv hrank b i = v i b := by
  simp [orthonormalBasisOfOrthonormalSections]

end OrthonormalSections

end TauCeti
