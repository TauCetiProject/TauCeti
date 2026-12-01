/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.VectorBundle.IdempotentRange
public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Orthogonal complements of bundle embeddings

A continuous fibrewise injection of a finite-rank vector bundle into a fixed
finite-dimensional inner product space has continuously varying orthogonal range
projections. The ranges of the complementary projections therefore form a vector
bundle, with the subspace topology inherited from the ambient trivial bundle.

Use `bundleComplementProjection` for the complementary projections, whose continuity
also holds in possibly infinite-dimensional ambient spaces. In finite dimension,
install `bundleComplementFiberBundle` and `bundleComplementVectorBundle` locally to
work with the complementary bundle. The total-space homeomorphism
`bundleComplementHomeomorph` identifies its sum with the original bundle with the
ambient trivial bundle, linearly on each fibre. No norm or metric on the original
fibres is required. This applies to compact-base finite trivial embeddings after
transporting their ambient coordinate space to `EuclideanSpace`; no compactness
is needed once the embedding is supplied.

Once two splittings are given, `bundleComplementStableIsomorphic` exchanges
the complements by reassociating and permuting the summands. The continuity
of the exchange is provided by `Continuous.whitneySum_exchange`.

This is the orthogonal-complement construction in Hatcher, *Vector Bundles and
K-Theory*, Proposition 1.4, and Atiyah, *K-Theory*, Chapter I, §1.4.
-/

public section

noncomputable section

open Bundle Set Function Topology

namespace TauCeti

variable {𝕜 B F V : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

variable (j : ∀ x, E x →L[𝕜] V)
  (hj : Continuous (fun p : TotalSpace F E ↦ j p.proj p.snd))
  (hinj : ∀ x, Injective (j x))

section Projections

include hj hinj in
/-- The range projection of a continuous fibrewise embedding into an inner product space varies
continuously, without a metric on the source bundle. -/
theorem continuous_bundle_range_starProjection :
    letI := fun x ↦ VectorBundle.finiteDimensional 𝕜 F E x
    Continuous (fun x ↦ (j x).range.starProjection) := by
  let := fun x ↦ VectorBundle.finiteDimensional 𝕜 F E x
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  let e := trivializationAt F E x₀
  let A : B → F →L[𝕜] V := fun x ↦ (j x).comp (e.symmL 𝕜 x)
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E x₀
  have hA : ContinuousAt A x₀ := by
    refine continuousAt_clm_apply.2 fun v ↦ ?_
    have hs := e.continuousOn_symm.continuousAt (x := (x₀, v))
      ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ v⟩)
    have h := hj.continuousAt.comp
      (hs.comp (f := fun x : B ↦ (x, v)) (continuousAt_id.prodMk continuousAt_const))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    simp only [A, ContinuousLinearMap.comp_apply, e.symmL_apply hx]
    rfl
  have hs (x : B) (hx : x ∈ e.baseSet) : Surjective (e.symmL 𝕜 x) := by
    rw [← e.symm_continuousLinearEquivAt_eq hx]
    exact (e.continuousLinearEquivAt 𝕜 x hx).symm.surjective
  have hAi : Injective (A x₀) := (hinj x₀).comp (by
    simp only [ContinuousLinearMap.coe_coe]
    rw [← e.symm_continuousLinearEquivAt_eq hx₀]
    exact (e.continuousLinearEquivAt 𝕜 x₀ hx₀).symm.injective)
  refine (hA.starProjection_range hAi).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  have hr : (A x).range = (j x).range :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hs x hx))
  simp only [hr]

/-- The complementary projection associated to a fibrewise embedding into an inner
product space. Its range is the orthogonal complement of the embedded fibre. -/
def bundleComplementProjection (x : B) : V →L[𝕜] V :=
  letI := VectorBundle.finiteDimensional 𝕜 F E x
  1 - (j x).range.starProjection

/-- Complementary projection is orthogonal projection onto the complementary subspace. -/
theorem bundleComplementProjection_eq (x : B) :
    letI := VectorBundle.finiteDimensional 𝕜 F E x
    bundleComplementProjection (F := F) j x = (j x).rangeᗮ.starProjection := by
  let := VectorBundle.finiteDimensional 𝕜 F E x
  exact (Submodule.starProjection_orthogonal' _).symm

include hj hinj in
/-- The complementary projection is continuous in the base point. -/
theorem continuous_bundleComplementProjection :
    Continuous (bundleComplementProjection (F := F) j) := by
  let := fun x ↦ VectorBundle.finiteDimensional 𝕜 F E x
  exact continuous_const.sub (continuous_bundle_range_starProjection j hj hinj)

/-- Each complementary projection is idempotent. -/
theorem isIdempotentElem_bundleComplementProjection (x : B) :
    IsIdempotentElem (bundleComplementProjection (F := F) j x) := by
  let := VectorBundle.finiteDimensional 𝕜 F E x
  exact ((j x).range.isIdempotentElem_starProjection).one_sub

/-- The complementary projection has precisely the orthogonal complement as range. -/
@[simp]
theorem range_bundleComplementProjection (x : B) :
    (bundleComplementProjection (F := F) j x).range = (j x).rangeᗮ := by
  let := VectorBundle.finiteDimensional 𝕜 F E x
  rw [bundleComplementProjection_eq, Submodule.range_starProjection]

end Projections

variable [FiniteDimensional 𝕜 V]

private local instance : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V

include hinj in
/-- The complementary fibre has ambient dimension minus the rank of the source bundle. -/
theorem finrank_bundleComplementProjection (x : B) :
    Module.finrank 𝕜 (bundleComplementProjection (F := F) j x).range =
      Module.finrank 𝕜 V - Module.finrank 𝕜 F := by
  let := VectorBundle.finiteDimensional 𝕜 F E x
  rw [range_bundleComplementProjection,
    LinearMap.finrank_orthogonal_range_of_injective (hinj x)]
  exact congrArg (Module.finrank 𝕜 V - ·)
    (VectorBundle.continuousLinearEquivAt 𝕜 F E x).finrank_eq

private def complementModelEquiv (x : B) :
    (Fin (Module.finrank 𝕜 V - Module.finrank 𝕜 F) → 𝕜) ≃L[𝕜]
      (bundleComplementProjection (F := F) j x).range :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_fin_fun, finrank_bundleComplementProjection (F := F) j hinj])

/-- The orthogonal complements of the embedded fibres form a fibre bundle. Its total
space carries the subspace topology from `B × V`. Install this as a local instance. -/
@[instance_reducible]
def bundleComplementFiberBundle :
    FiberBundle (Fin (Module.finrank 𝕜 V - Module.finrank 𝕜 F) → 𝕜)
      (fun x ↦ (bundleComplementProjection (F := F) j x).range) :=
  rangeFiberBundle (continuous_bundleComplementProjection j hj hinj)
    (isIdempotentElem_bundleComplementProjection j)
    (fun x ↦ ⟨complementModelEquiv j hinj x⟩)

include hj hinj in
/-- The complementary fibre bundle is a vector bundle, with the expected finite model. -/
theorem bundleComplementVectorBundle :
    letI := bundleComplementFiberBundle j hj hinj
    VectorBundle 𝕜 (Fin (Module.finrank 𝕜 V - Module.finrank 𝕜 F) → 𝕜)
      (fun x ↦ (bundleComplementProjection (F := F) j x).range) :=
  rangeVectorBundle (continuous_bundleComplementProjection j hj hinj)
    (isIdempotentElem_bundleComplementProjection j)
    (fun x ↦ ⟨complementModelEquiv j hinj x⟩)

section Splitting

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]

/-- Adding an embedded vector and a vector in its orthogonal complement is a linear
homeomorphism on each fibre. -/
def bundleComplementFiberEquiv (x : B) :
    (E x × (bundleComplementProjection (F := F) j x).range) ≃L[𝕜] V := by
  let := FiberBundle.t2Space F E x
  let := VectorBundle.finiteDimensional 𝕜 F E x
  let e := (LinearEquiv.ofInjective (j x).toLinearMap (hinj x)).prodCongr
    (LinearEquiv.ofEq _ _ (range_bundleComplementProjection (F := F) j x))
  exact (e.trans ((j x).range.prodEquivOfIsCompl _
    (j x).range.isCompl_orthogonal)).toContinuousLinearEquiv

@[simp]
theorem bundleComplementFiberEquiv_apply (x : B)
    (v : E x × (bundleComplementProjection (F := F) j x).range) :
    bundleComplementFiberEquiv (F := F) j hinj x v = j x v.1 + v.2 := (rfl)

/-- The original component of the inverse fibre splitting maps to the orthogonal
projection onto the embedded fibre. -/
@[simp]
theorem bundleComplementFiberEquiv_symm_apply_fst (x : B) (v : V) :
    j x ((bundleComplementFiberEquiv (F := F) j hinj x).symm v).1 =
      (j x).range.starProjection v := by
  let w := (bundleComplementFiberEquiv (F := F) j hinj x).symm v
  have hw : j x w.1 + w.2 = v := by
    simpa only [bundleComplementFiberEquiv_apply] using
      (bundleComplementFiberEquiv (F := F) j hinj x).apply_symm_apply v
  have hm : (w.2 : V) ∈ (j x).rangeᗮ := by
    simpa only [range_bundleComplementProjection] using w.2.property
  exact (Submodule.eq_starProjection_of_mem_orthogonal'
    (LinearMap.mem_range_self (j x).toLinearMap w.1) hm hw.symm).symm

/-- The complementary component of the inverse fibre splitting is the complementary
orthogonal projection. -/
@[simp]
theorem bundleComplementFiberEquiv_symm_apply_snd (x : B) (v : V) :
    ((bundleComplementFiberEquiv (F := F) j hinj x).symm v).2.val =
      bundleComplementProjection (F := F) j x v := by
  have h := (bundleComplementFiberEquiv (F := F) j hinj x).apply_symm_apply v
  rw [bundleComplementFiberEquiv_apply, bundleComplementFiberEquiv_symm_apply_fst] at h
  calc
    _ = v - (j x).range.starProjection v := eq_sub_of_add_eq' h
    _ = bundleComplementProjection (F := F) j x v := by
      rw [bundleComplementProjection_eq, Submodule.starProjection_orthogonal_val]

include hj hinj in
/-- The embedded bundle plus its orthogonal complement is the ambient trivial bundle.
This isomorphism covers the identity of the base and is linear on each fibre via
`bundleComplementFiberEquiv`. -/
def bundleComplementHomeomorph :
    letI := bundleComplementFiberBundle (F := F) j hj hinj
    letI := bundleComplementVectorBundle (F := F) j hj hinj
    TotalSpace (F × (Fin (Module.finrank 𝕜 V - Module.finrank 𝕜 F) → 𝕜))
      (E ×ᵇ fun x ↦ (bundleComplementProjection (F := F) j x).range) ≃ₜ B × V := by
  letI := bundleComplementFiberBundle (F := F) j hj hinj
  letI := bundleComplementVectorBundle (F := F) j hj hinj
  let D : B → Type _ := fun x ↦ (bundleComplementProjection (F := F) j x).range
  let G := Fin (Module.finrank 𝕜 V - Module.finrank 𝕜 F) → 𝕜
  have hd := (FiberBundle.Prod.isInducing_diag F E G D).continuous
  have h₁ := hj.comp (continuous_fst.comp hd)
  have h₂ := (continuous_snd.comp (isEmbedding_totalSpace_range G
    (bundleComplementProjection (F := F) j)).continuous).comp (continuous_snd.comp hd)
  have h := (Bundle.Trivial.homeomorphProd B V).symm.continuous.comp
    ((FiberBundle.continuous_proj (F × G) (E ×ᵇ D)).prodMk (h₁.add h₂))
  have hc : Continuous (fun p : TotalSpace (F × G) (E ×ᵇ D) ↦
      TotalSpace.mk' V p.proj (bundleComplementFiberEquiv (F := F) j hinj p.proj p.snd)) :=
    h.congr (fun _ ↦ rfl)
  exact (bundleHomeomorph (fun x ↦ bundleComplementFiberEquiv (F := F) j hinj x) hc).trans
    (Bundle.Trivial.homeomorphProd B V)

@[simp]
theorem bundleComplementHomeomorph_apply
    (p : TotalSpace (F × (Fin (Module.finrank 𝕜 V - Module.finrank 𝕜 F) → 𝕜))
      (E ×ᵇ fun x ↦ (bundleComplementProjection (F := F) j x).range)) :
    bundleComplementHomeomorph (F := F) j hj hinj p = (p.proj, j p.proj p.snd.1 + p.snd.2) := by
  let := bundleComplementFiberBundle (F := F) j hj hinj
  let := bundleComplementVectorBundle (F := F) j hj hinj
  dsimp only [bundleComplementHomeomorph, Homeomorph.trans_apply]
  rw [bundleHomeomorph_apply]
  rfl

/-- The inverse splitting retains the base point and applies the inverse fibre equivalence. -/
@[simp]
theorem bundleComplementHomeomorph_symm_apply (q : B × V) :
    (bundleComplementHomeomorph (F := F) j hj hinj).symm q =
      ⟨q.1, (bundleComplementFiberEquiv (F := F) j hinj q.1).symm q.2⟩ := by
  let := bundleComplementFiberBundle (F := F) j hj hinj
  let := bundleComplementVectorBundle (F := F) j hj hinj
  dsimp only [bundleComplementHomeomorph]
  rw [Homeomorph.symm_trans_apply]
  rw [bundleHomeomorph_symm_apply]
  rfl

end Splitting

section StableComplement

variable {X R FE FA FC FV FW : Type*}
  {D A C V' W : X → Type*}
  [TopologicalSpace (TotalSpace FE D)] [TopologicalSpace (TotalSpace FA A)]
  [TopologicalSpace (TotalSpace FC C)] [TopologicalSpace (TotalSpace FV V')]
  [TopologicalSpace (TotalSpace FW W)]

/-- Unpack the second summand using `g`, then pair its first component with the original first
summand and apply `f`. This exchange is continuous for the Whitney sum topologies. -/
theorem _root_.Continuous.whitneySum_exchange
    {f : ∀ x, D x × A x → V' x} {g : ∀ x, W x → D x × C x}
    (hf : Continuous (fun p : TotalSpace (FE × FA) (D ×ᵇ A) ↦
      TotalSpace.mk' FV p.proj (f p.proj p.snd)))
    (hg : Continuous (fun p : TotalSpace FW W ↦
      TotalSpace.mk' (FE × FC) (E := D ×ᵇ C) p.proj (g p.proj p.snd))) :
    Continuous (fun p : TotalSpace (FA × FW) (A ×ᵇ W) ↦
      TotalSpace.mk' (FC × FV) (E := C ×ᵇ V') p.proj
        ((g p.proj p.snd.2).2, f p.proj ((g p.proj p.snd.2).1, p.snd.1))) := by
  let q (p : TotalSpace (FA × FW) (A ×ᵇ W)) : TotalSpace (FE × FC) (D ×ᵇ C) :=
    ⟨p.proj, g p.proj p.snd.2⟩
  have hp := (FiberBundle.Prod.isInducing_diag FA A FW W).continuous
  have hq : Continuous q := hg.comp (continuous_snd.comp hp)
  have hparts := (FiberBundle.Prod.isInducing_diag FE D FC C).continuous.comp hq
  have hpair : Continuous (fun p : TotalSpace (FA × FW) (A ×ᵇ W) ↦
      TotalSpace.mk' (FE × FA) (E := D ×ᵇ A) p.proj ((q p).snd.1, p.snd.1)) :=
    (FiberBundle.Prod.isInducing_diag FE D FA A).continuous_iff.2
      ((continuous_fst.comp hparts).prodMk (continuous_fst.comp hp))
  exact (FiberBundle.Prod.isInducing_diag FC C FV V').continuous_iff.2
    ((continuous_snd.comp hparts).prodMk (hf.comp hpair))

variable [Semiring R]
  [∀ x, AddCommMonoid (D x)] [∀ x, Module R (D x)]
  [∀ x, AddCommMonoid (A x)] [∀ x, Module R (A x)]
  [∀ x, AddCommMonoid (C x)] [∀ x, Module R (C x)]
  [∀ x, AddCommMonoid (V' x)] [∀ x, Module R (V' x)]
  [∀ x, AddCommMonoid (W x)] [∀ x, Module R (W x)]

section LinearExchange

variable {S M N P U T : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    [AddCommMonoid P] [Module S P] [AddCommMonoid U] [Module S U]
    [AddCommMonoid T] [Module S T]

/-- The linear exchange induced by the two splittings `eA` and `eC`: unpack the second
summand using `eC.symm` and apply `eA` to the common summand and the original first summand. -/
def _root_.LinearEquiv.complementExchange
    (eA : (M × N) ≃ₗ[S] U) (eC : (M × P) ≃ₗ[S] T) : (N × T) ≃ₗ[S] P × U :=
  (LinearEquiv.refl S N).prodCongr eC.symm ≪≫ₗ
    (LinearEquiv.prodAssoc S N M P).symm ≪≫ₗ
    (LinearEquiv.prodComm S N M).prodCongr (LinearEquiv.refl S P) ≪≫ₗ
    eA.prodCongr (LinearEquiv.refl S P) ≪≫ₗ
    LinearEquiv.prodComm S U P

/-- The forward exchange unpacks `eC.symm` and applies `eA` to the common summand. -/
@[simp]
theorem _root_.LinearEquiv.complementExchange_apply
    (eA : (M × N) ≃ₗ[S] U) (eC : (M × P) ≃ₗ[S] T) (p : N × T) :
    eA.complementExchange eC p = ((eC.symm p.2).2, eA ((eC.symm p.2).1, p.1)) := (rfl)

/-- Reversing the exchange swaps the roles of the two splittings. -/
@[simp]
theorem _root_.LinearEquiv.complementExchange_symm
    (eA : (M × N) ≃ₗ[S] U) (eC : (M × P) ≃ₗ[S] T) :
    (eA.complementExchange eC).symm = eC.complementExchange eA := by
  ext p <;> rfl

end LinearExchange

variable
    (hA : TotalSpace (FE × FA) (D ×ᵇ A) ≃ₜ TotalSpace FV V')
    (hC : TotalSpace (FE × FC) (D ×ᵇ C) ≃ₜ TotalSpace FW W)
    {eA : ∀ x, (D x × A x) ≃ₗ[R] V' x} {eC : ∀ x, (D x × C x) ≃ₗ[R] W x}
    (hA_apply : ∀ x v, hA ⟨x, v⟩ = ⟨x, eA x v⟩)
    (hC_apply : ∀ x v, hC ⟨x, v⟩ = ⟨x, eC x v⟩)

/-- If `D ⊕ A ≃ V'` and `D ⊕ C ≃ W` by bundle isomorphisms, then `A ⊕ W ≃ C ⊕ V'`
by a homeomorphism linear on fibres. Taking `V'` and `W` trivial gives stable independence of
the two complements, without compactness or rank assumptions once the splittings are given. -/
def bundleComplementStableIsomorphic :
    TotalSpace (FA × FW) (A ×ᵇ W) ≃ₜ TotalSpace (FC × FV) (C ×ᵇ V') where
  toFun p := ⟨p.proj, (eA p.proj).complementExchange (eC p.proj) p.snd⟩
  invFun p := ⟨p.proj, ((eA p.proj).complementExchange (eC p.proj)).symm p.snd⟩
  left_inv := fun ⟨x, v⟩ ↦
    congrArg (TotalSpace.mk x) (((eA x).complementExchange (eC x)).symm_apply_apply v)
  right_inv := fun ⟨x, v⟩ ↦
    congrArg (TotalSpace.mk x) (((eA x).complementExchange (eC x)).apply_symm_apply v)
  continuous_toFun := by
    have h₁ : Continuous (fun p : TotalSpace (FE × FA) (D ×ᵇ A) ↦
        TotalSpace.mk' FV p.proj (eA p.proj p.snd)) :=
      hA.continuous.congr fun ⟨x, v⟩ ↦ hA_apply x v
    have h₂' : Continuous (fun p : TotalSpace FW W ↦
        TotalSpace.mk' (FE × FC) (E := D ×ᵇ C) p.proj ((eC p.proj).symm p.snd)) :=
      hC.symm.continuous.congr fun ⟨x, v⟩ ↦ hC.injective (by
        rw [Homeomorph.apply_symm_apply, hC_apply, LinearEquiv.apply_symm_apply])
    exact h₁.whitneySum_exchange (f := fun x ↦ eA x) (g := fun x ↦ (eC x).symm) h₂'
  continuous_invFun := by
    have h₂ : Continuous (fun p : TotalSpace (FE × FC) (D ×ᵇ C) ↦
        TotalSpace.mk' FW p.proj (eC p.proj p.snd)) :=
      hC.continuous.congr fun ⟨x, v⟩ ↦ hC_apply x v
    have h₁' : Continuous (fun p : TotalSpace FV V' ↦
        TotalSpace.mk' (FE × FA) (E := D ×ᵇ A) p.proj ((eA p.proj).symm p.snd)) :=
      hA.symm.continuous.congr fun ⟨x, v⟩ ↦ hA.injective (by
        rw [Homeomorph.apply_symm_apply, hA_apply, LinearEquiv.apply_symm_apply])
    exact h₂.whitneySum_exchange (f := fun x ↦ eC x) (g := fun x ↦ (eA x).symm) h₁'

/-- The stable complement homeomorphism fixes the base point and acts by
`LinearEquiv.complementExchange` on its fibre. -/
@[simp]
theorem _root_.Bundle.TotalSpace.bundleComplementStableIsomorphic_apply
    (p : TotalSpace (FA × FW) (A ×ᵇ W)) :
    bundleComplementStableIsomorphic hA hC hA_apply hC_apply p =
      ⟨p.proj, (eA p.proj).complementExchange (eC p.proj) p.snd⟩ := (rfl)

/-- The inverse stable complement homeomorphism fixes the base point and applies the inverse
linear exchange on the fibre. -/
@[simp]
theorem _root_.Bundle.TotalSpace.bundleComplementStableIsomorphic_symm_apply
    (p : TotalSpace (FC × FV) (C ×ᵇ V')) :
    (bundleComplementStableIsomorphic hA hC hA_apply hC_apply).symm p =
      ⟨p.proj, ((eA p.proj).complementExchange (eC p.proj)).symm p.snd⟩ := (rfl)

end StableComplement

end TauCeti
