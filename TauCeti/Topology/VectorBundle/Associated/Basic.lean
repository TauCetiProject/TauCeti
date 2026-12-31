/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Vector structures on associated bundles

A continuous linear action on a finite-dimensional normed space makes the existing associated
bundle into a native `VectorBundle`, with its original topology and atlas. A point of the
principal fibre identifies the model vector space linearly with the associated fibre; changing
that point acts by the given representation, with the convention `[p g, v] = [p, g v]`.

Structure on the model that is compatible with the representation therefore descends to the
fibers. A family `φ` of linear maps out of the model, indexed by the principal fiber and
equivariant in the sense `φ (p g) v = φ p (g v)`, induces
`TauCeti.AssociatedBundle.descendLinearMap`, which reads `[p, v] ↦ φ p v` in every frame `p`
(`TauCeti.AssociatedBundle.descendLinearMap_mk`). An equivariant family of continuous linear
equivalences likewise induces `TauCeti.AssociatedBundle.descendContinuousLinearEquiv`
(`TauCeti.AssociatedBundle.descendContinuousLinearEquiv_mk`); for jointly continuous families onto
the fibers of another bundle, the induced equivalences are continuous on total spaces
(`TauCeti.AssociatedBundle.continuous_descendContinuousLinearEquiv`). An equivariant alternating
map `η` induces `TauCeti.AssociatedBundle.alternatingMap`, which reads `[p, v i] ↦ [p, η v]` in
every frame `p` (`TauCeti.AssociatedBundle.alternatingMap_mk`).
The induced alternating map vanishes only when `η` does
(`TauCeti.AssociatedBundle.alternatingMap_eq_zero_iff`).

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite Set
open scoped TensorProduct Topology

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [ContinuousSMul G F]

-- `AssociatedBundle G P F b` is the core's fibre, a type synonym of `F`.
-- These instances deliberately reuse the model's addition, zero and scalar multiplication.
instance instAddCommGroup (b : B) : AddCommGroup (AssociatedBundle G P F b) :=
  inferInstanceAs (AddCommGroup F)

/-- Addition is continuous for the existing associated-fibre topology. This delegate keeps
native bundle-metric constructions from having to unfold the fibre presentation. -/
instance instIsTopologicalAddGroup (b : B) : IsTopologicalAddGroup (AssociatedBundle G P F b) :=
  inferInstanceAs (IsTopologicalAddGroup F)

-- Commutation is needed for independence of the chosen chart. The model instance alone
-- would give an action on stored coordinates even for a nonlinear change of frame.
instance instModule [_comm : SMulCommClass G 𝕜 F] (b : B) : Module 𝕜 (AssociatedBundle G P F b) :=
  inferInstanceAs (Module 𝕜 F)

variable [SMulCommClass G 𝕜 F]

/-- A scalar tower on the model descends when both scalar actions commute with `G`.
In particular, the real structure of a complex associated fibre is the restriction of its
complex structure. -/
instance instIsScalarTower {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' F]
    [SMulCommClass G 𝕜' F] [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] (b : B) :
    IsScalarTower 𝕜 𝕜' (AssociatedBundle G P F b) :=
  inferInstanceAs (IsScalarTower 𝕜 𝕜' F)

/-- Fixed scalar multiplication is continuous for the associated fibre's native module and
topology, as required by the native Riemannian-metric installation API. -/
instance instContinuousConstSMul (b : B) :
    ContinuousConstSMul 𝕜 (AssociatedBundle G P F b) :=
  inferInstanceAs (ContinuousConstSMul 𝕜 F)

/-- Joint scalar multiplication is continuous for the associated fibre's native module and
topology. -/
instance instContinuousSMul (b : B) :
    ContinuousSMul 𝕜 (AssociatedBundle G P F b) :=
  inferInstanceAs (ContinuousSMul 𝕜 F)

/-- Associated-bundle charts are linear when the structure-group action is linear. -/
instance localTriv_isLinear (b : B) :
    ((associatedBundleCore G P F).localTriv b).IsLinear 𝕜 where
  linear x _ := by
    refine ⟨?_, ?_⟩
    · intro v w
      simp only [FiberBundleCore.localTriv_apply]
      rw [associatedBundleCore_coordChange (F := F) _ _ x (v + w),
        associatedBundleCore_coordChange (F := F) _ _ x v,
        associatedBundleCore_coordChange (F := F) _ _ x w]
      exact smul_add _ _ _
    · intro r v
      simp only [FiberBundleCore.localTriv_apply]
      rw [associatedBundleCore_coordChange (F := F) _ _ x (r • v),
        associatedBundleCore_coordChange (F := F) _ _ x v]
      -- The fibre module is the model module. Specify `F` to select the given
      -- commuting group action on the model rather than on the fibre synonym.
      exact @SMulCommClass.smul_comm G 𝕜 F _ _ ‹SMulCommClass G 𝕜 F› _ r v

/-- A linear action in finite dimension upgrades the associated fibre bundle to a vector
bundle without changing its topology or its chosen trivializations. -/
instance instVectorBundle [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] :
    VectorBundle 𝕜 F (AssociatedBundle G P F) where
  trivialization_linear' e he := by
    obtain ⟨b, rfl⟩ := he
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    obtain ⟨b, rfl⟩ := he
    obtain ⟨b', rfl⟩ := he'
    let e := (associatedBundleCore G P F).localTriv b
    let e' := (associatedBundleCore G P F).localTriv b'
    apply continuousOn_clm_apply.mpr
    intro v
    refine ((e.continuousOn_coordChange e').comp
      (continuousOn_id.prodMk (continuousOn_const (c := v)))
      (fun _ hx ↦ ⟨hx, mem_univ _⟩)).congr fun b hb ↦ ?_
    exact e.coordChangeL_apply' e' hb v

/-- Classes in a fixed principal frame respect addition. -/
@[simp]
theorem mk_add {b : B} (p : P b) (v w : F) :
    mk G p (v + w) = mk G p v + mk G p w := by
  simp only [mk_def, smul_add]
  -- The remaining equality identifies the fibre addition with the model addition,
  -- as specified by `instAddCommGroup`.
  rfl

/-- Classes in a fixed principal frame respect scalar multiplication. For vector bundles,
simplify outwards as for `mk_add` and the linear frame identification. -/
@[simp]
theorem mk_smul_scalar {b : B} (p : P b) (r : 𝕜) (v : F) :
    mk G p (r • v) = r • mk G p v :=
  -- Both the scalar action from `instModule` and `instSMul` in `smul_mk` reduce to the one on `F`.
  (smul_mk p r v).symm

variable (𝕜 G) in
/-- Each principal frame identifies the model with the associated fibre by a continuous
linear equivalence. This uses the existing associated-bundle class map. -/
def mkContinuousLinearEquiv {b : B} (p : P b) :
    F ≃L[𝕜] AssociatedBundle G P F b where
  toFun := mk G p
  -- Associated fibres have the model's topology and linear structure by construction.
  invFun x := @HSMul.hSMul G F F _ (trivializationAt G P b ⟨b, p⟩).2⁻¹ x
  left_inv v := by rw [mk_def]; exact inv_smul_smul _ v
  right_inv x := by
    rw [mk_def]
    -- View `x` in the model `F`, of which the fibre is a type synonym.
    exact @smul_inv_smul G F _ _ _ x
  map_add' := mk_add p
  map_smul' := mk_smul_scalar p
  continuous_toFun := by
    have h := continuous_const_smul (T := F) (trivializationAt G P b ⟨b, p⟩).2
    exact h.congr fun v ↦ (mk_def p v).symm
  continuous_invFun := continuous_const_smul (T := F) _

/-- The frame identification is the quotient class map. -/
@[simp]
theorem mkContinuousLinearEquiv_apply {b : B} (p : P b) (v : F) :
    mkContinuousLinearEquiv 𝕜 G p v = mk G p v := (rfl)

/-- With scalar model fibre, the class of `r` in a fixed principal frame is `r` times the class
of `1`. -/
theorem mk_eq_smul_mk_one [DistribMulAction G 𝕜] [SMulCommClass G 𝕜 𝕜] [ContinuousSMul G 𝕜]
    {b : B} (p : P b) (r : 𝕜) : mk G p r = r • mk G p (1 : 𝕜) := by
  rw [← mk_smul_scalar, smul_eq_mul, mul_one]

/-- **Pure tensors in fixed frames**: for associated bundles with scalar model fibre,
`[p, a] ⊗ [q, c] = (a c) ([p, 1] ⊗ [q, 1])`. -/
theorem mk_tmul_mk_eq_smul [DistribMulAction G 𝕜] [SMulCommClass G 𝕜 𝕜] [ContinuousSMul G 𝕜]
    {G' : Type*} [Group G'] [TopologicalSpace G']
    {Q : B → Type*} [TopologicalSpace (TotalSpace G' Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle G' Q] [∀ b, MulAction G'ᵐᵒᵖ (Q b)] [PrincipalBundle G' Q]
    [DistribMulAction G' 𝕜] [SMulCommClass G' 𝕜 𝕜] [ContinuousSMul G' 𝕜]
    {b : B} (p : P b) (q : Q b) (a c : 𝕜) :
    mk G p a ⊗ₜ[𝕜] mk G' q c = (a * c) • (mk G p (1 : 𝕜) ⊗ₜ[𝕜] mk G' q (1 : 𝕜)) := by
  rw [mk_eq_smul_mk_one p a, mk_eq_smul_mk_one q c, TensorProduct.smul_tmul_smul]

/-- The zero class is independent of the principal frame. -/
@[simp]
theorem mk_zero {b : B} (p : P b) : mk G p (0 : F) = 0 := by
  simp only [mk_def, smul_zero]
  -- `instAddCommGroup` uses the model zero as the fibre zero.
  rfl

/-- A class in a fixed principal frame vanishes exactly when its vector coordinate does. -/
@[simp]
theorem mk_eq_zero_iff {b : B} (p : P b) (v : F) : mk G p v = 0 ↔ v = 0 :=
  (mk_bijective p).injective.eq_iff' (mk_zero p)

/-- Classes in a fixed principal frame respect negation. -/
@[simp]
theorem mk_neg {b : B} (p : P b) (v : F) : mk G p (-v) = -mk G p v :=
  eq_neg_of_add_eq_zero_left (by rw [← mk_add, neg_add_cancel, mk_zero])

/-- The class of a difference is the difference of the classes in the same principal frame. -/
@[simp]
theorem mk_sub {b : B} (p : P b) (v w : F) : mk G p (v - w) = mk G p v - mk G p w := by
  rw [sub_eq_add_neg, mk_add, mk_neg, sub_eq_add_neg]

/-- Changing a principal frame transforms the vector coordinate by the division element. -/
@[simp]
theorem mkContinuousLinearEquiv_symm_apply_mk {b : B} (p q : P b) (v : F) :
    (mkContinuousLinearEquiv 𝕜 G p).symm (mk G q v) =
      PrincipalBundle.division G p q • v := by
  apply (mkContinuousLinearEquiv 𝕜 G p).injective
  simp only [ContinuousLinearEquiv.apply_symm_apply, mkContinuousLinearEquiv_apply]
  exact ((mk_eq_mk_iff (p := p) (q := q)).mpr rfl).symm

variable (𝕜 G) in
/-- An associated fibre with a principal frame is finite-dimensional if the model is. -/
theorem finiteDimensional [FiniteDimensional 𝕜 F] {b : B} (p : P b) :
    FiniteDimensional 𝕜 (AssociatedBundle G P F b) :=
  (mkContinuousLinearEquiv 𝕜 G p).toLinearEquiv.finiteDimensional

/-- In a local associated chart the linear transition acts by the principal transition. -/
theorem coordChangeL_apply [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {i j b : B} (hb : b ∈ (trivializationAt G P i).baseSet ∩
      (trivializationAt G P j).baseSet) (v : F) :
    (trivializationAt F (AssociatedBundle G P F) i).coordChangeL 𝕜
      (trivializationAt F (AssociatedBundle G P F) j) b v =
        (trivializationAt G P i).coordChange (trivializationAt G P j) b 1 • v := by
  rw [Trivialization.coordChangeL_apply']
  · rw [trivializationAt_eq_localTriv, trivializationAt_eq_localTriv]
    simp only [FiberBundleCore.localTriv_symm_apply, FiberBundleCore.localTriv_apply]
    rw [FiberBundleCore.coordChange_comp, associatedBundleCore_coordChange]
    simp only [FiberBundleCore.baseSet_at, associatedBundleCore_localTriv_baseSet,
      associatedBundleCore_indexAt]
    exact ⟨⟨hb.1, mem_baseSet_trivializationAt G P b⟩, hb.2⟩
  · simpa only [baseSet_trivializationAt] using hb

/-- **The class `[p, v]` in a preferred chart.** Over a point `b` of the base set of the preferred
chart at `b'`, the class `[p, v]` is the inverse of that chart applied to `(e p).2 • v`, where
`e = trivializationAt G P b'`. -/
theorem mk_eq_symmL [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (p : P b) (v : F) :
    mk G p v = (trivializationAt F (AssociatedBundle G P F) b').symmL 𝕜 b
      ((trivializationAt G P b' ⟨b, p⟩).2 • v) := by
  have hb' : b ∈ (trivializationAt F (AssociatedBundle G P F) b').baseSet := by
    rwa [baseSet_trivializationAt]
  rw [← trivializationAt_mk_snd hb,
    ← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hb',
    Trivialization.symmL_continuousLinearMapAt _ hb']

/-- **A point of `P ×_G F` read in a frame.** Let `p` be a point of `P` over a point `b` of the base
set of the preferred trivialization at `b₀`, with coordinate `g` there. The model vector `X` with
`[p, X] = Y` is `g⁻¹ • Y'`, where `Y'` is the coordinate of `Y` in the associated chart at `b₀`. -/
theorem mkContinuousLinearEquiv_symm_apply_eq_inv_smul [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {b₀ b : B} (hb : b ∈ (trivializationAt G P b₀).baseSet) (p : P b)
    (Y : AssociatedBundle G P F b) :
    (mkContinuousLinearEquiv 𝕜 G p).symm Y =
      (trivializationAt G P b₀ ⟨b, p⟩).2⁻¹ •
        (trivializationAt F (AssociatedBundle G P F) b₀ ⟨b, Y⟩).2 := by
  have hb' : b ∈ (trivializationAt F (AssociatedBundle G P F) b₀).baseSet := by
    rwa [baseSet_trivializationAt]
  rw [ContinuousLinearEquiv.symm_apply_eq, mkContinuousLinearEquiv_apply, mk_eq_symmL (𝕜 := 𝕜) hb,
    smul_inv_smul, Trivialization.symmL_apply _ hb', Trivialization.symm_apply_apply_mk _ hb']

/-- **Sections as classes in the preferred section.** Near a point `b` of the base set of the
preferred chart at `b'`, every section `σ` of the associated bundle is the class of its coordinate
in the associated chart at `b'`, taken in the point of `P` with coordinate `1` in the preferred
trivialization of `P` at `b'`. -/
theorem eventually_eq_mk_symm_one_trivializationAt_snd [∀ b, Nonempty (P b)] {b' b : B}
    (hb : b ∈ (trivializationAt G P b').baseSet) (σ : ∀ c, AssociatedBundle G P F c) :
    ∀ᶠ c in 𝓝 b, σ c = mk G ((trivializationAt G P b').symm c 1)
      (trivializationAt F (AssociatedBundle G P F) b' ⟨c, σ c⟩).2 := by
  filter_upwards [(trivializationAt G P b').open_baseSet.mem_nhds hb] with c hc
  exact (mk_symm_one_trivializationAt_snd hc (σ c)).symm

/-! ### Descent of structure on the model -/

variable (G P) in
/-- The point of the principal fiber over `b` with coordinate `1` in the chart at `b`, used to
read structure on the model in the fibers. -/
private def refPoint (b : B) : P b := (FiberBundle.homeomorphAt G P b).symm 1

variable (𝕜 G P F) in
/-- The associated fibers have the dimension of the model. -/
@[simp]
theorem finrank_eq (b : B) : Module.finrank 𝕜 (AssociatedBundle G P F b) = Module.finrank 𝕜 F :=
  (mkContinuousLinearEquiv 𝕜 G (F := F) (refPoint G P b)).toLinearEquiv.finrank_eq.symm

/-- The associated fibers of a finite-dimensional model are finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional 𝕜 F] (b : B) :
    FiniteDimensional 𝕜 (AssociatedBundle G P F b) :=
  (mkContinuousLinearEquiv 𝕜 G (F := F) (refPoint G P b)).toLinearEquiv.finiteDimensional

/-- The associated fibers of a finite-dimensional model carry the module topology, the finest
topology making addition and scalar multiplication continuous. -/
instance instIsModuleTopology [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] (b : B) :
    IsModuleTopology 𝕜 (AssociatedBundle G P F b) :=
  haveI := FiberBundle.t2Space F (AssociatedBundle G P F) b
  isModuleTopologyOfFiniteDimensional

section LinearMap

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [Module S F]

variable (𝕜 G P) in
/-- The linear map on the fiber over `b` induced by a family `φ` of linear maps out of the model,
indexed by the principal fiber over `b`, read through a fixed reference point `p₀` as
`[p₀, v] ↦ φ p₀ v`. The maps may be linear over any scalars `S` compatible with the
`𝕜`-linear structure, such as `ℝ` for complex `𝕜`. When `φ` is equivariant,
`φ (p g) v = φ p (g v)`, it reads `[p, v] ↦ φ p v` in every frame `p`
(`TauCeti.AssociatedBundle.descendLinearMap_mk`), so it does not depend on that choice. -/
def descendLinearMap {b : B} [Module S (AssociatedBundle G P F b)]
    [LinearMap.CompatibleSMul (AssociatedBundle G P F b) F S 𝕜] (φ : P b → F →ₗ[S] M) :
    AssociatedBundle G P F b →ₗ[S] M :=
  φ (refPoint G P b) ∘ₗ
    (((mkContinuousLinearEquiv 𝕜 G (F := F) (refPoint G P b)).symm.toLinearEquiv :
      AssociatedBundle G P F b →ₗ[𝕜] F).restrictScalars S)

/-- **An equivariant family of linear maps descends**: if `φ (p g) v = φ p (g v)`, the induced
linear map sends `[p, v]` to `φ p v` in every frame `p`. -/
theorem descendLinearMap_mk {b : B} [Module S (AssociatedBundle G P F b)]
    [LinearMap.CompatibleSMul (AssociatedBundle G P F b) F S 𝕜] {φ : P b → F →ₗ[S] M}
    (hφ : ∀ (p : P b) (g : G) (v : F), φ (op g • p) v = φ p (g • v)) (p : P b) (v : F) :
    descendLinearMap 𝕜 G P φ (mk G p v) = φ p v := by
  simp [descendLinearMap, mkContinuousLinearEquiv_symm_apply_mk, ← hφ,
    PrincipalBundle.smul_division]

/-- The induced linear map is injective when every map of the family is. -/
theorem descendLinearMap_injective {b : B} [Module S (AssociatedBundle G P F b)]
    [LinearMap.CompatibleSMul (AssociatedBundle G P F b) F S 𝕜] {φ : P b → F →ₗ[S] M}
    (hφ : ∀ p, Function.Injective (φ p)) : Function.Injective (descendLinearMap 𝕜 G P φ) :=
  (hφ _).comp (mkContinuousLinearEquiv 𝕜 G (F := F) _).symm.injective

end LinearMap

section ContinuousLinearEquiv

variable {M : Type*} [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M]

variable (𝕜 G P) in
/-- The continuous linear equivalence of the fiber over `b` with `M` induced by a family `φ` of
continuous linear equivalences out of the model, indexed by the principal fiber over `b`, read
through a fixed reference point `p₀` as `[p₀, v] ↦ φ p₀ v`. When `φ` is equivariant,
`φ (p g) v = φ p (g v)`, it reads `[p, v] ↦ φ p v` in every frame `p`
(`TauCeti.AssociatedBundle.descendContinuousLinearEquiv_mk`), so it does not depend on that
choice. -/
def descendContinuousLinearEquiv {b : B} (φ : P b → F ≃L[𝕜] M) :
    AssociatedBundle G P F b ≃L[𝕜] M :=
  (mkContinuousLinearEquiv 𝕜 G (F := F) (refPoint G P b)).symm.trans (φ (refPoint G P b))

/-- **An equivariant family of continuous linear equivalences descends**: if
`φ (p g) v = φ p (g v)`, the induced equivalence sends `[p, v]` to `φ p v` in every frame `p`. -/
@[simp]
theorem descendContinuousLinearEquiv_mk {b : B} {φ : P b → F ≃L[𝕜] M}
    (hφ : ∀ (p : P b) (g : G) (v : F), φ (op g • p) v = φ p (g • v)) (p : P b) (v : F) :
    descendContinuousLinearEquiv 𝕜 G P φ (mk G p v) = φ p v := by
  rw [descendContinuousLinearEquiv, ContinuousLinearEquiv.trans_apply,
    mkContinuousLinearEquiv_symm_apply_mk, ← hφ, PrincipalBundle.smul_division]

/-- The inverse of the induced equivalence of an equivariant family, `φ (p g) v = φ p (g v)`,
sends `w` to `[p, (φ p)⁻¹ w]` in every frame `p`. -/
theorem descendContinuousLinearEquiv_symm_apply {b : B} {φ : P b → F ≃L[𝕜] M}
    (hφ : ∀ (p : P b) (g : G) (v : F), φ (op g • p) v = φ p (g • v)) (p : P b) (w : M) :
    (descendContinuousLinearEquiv 𝕜 G P φ).symm w = mk G p ((φ p).symm w) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, descendContinuousLinearEquiv_mk hφ,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **An equivariant family of frames is a continuous bundle map.** Let `Φ b`, for `b : B`, be
families of continuous linear equivalences of the model with the fibers `E'_{f b}` of another
bundle. If they are equivariant, `Φ b (p g) v = Φ b p (g v)`, and jointly continuous in `p` and `v`,
the induced equivalences `(P ×_G F)_b ≃ E'_{f b}` are continuous on total spaces. -/
theorem continuous_descendContinuousLinearEquiv {B' F' : Type*} {E' : B' → Type*}
    [∀ b, AddCommMonoid (E' b)] [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)]
    [TopologicalSpace (TotalSpace F' E')] {f : B → B'} {Φ : ∀ b, P b → F ≃L[𝕜] E' (f b)}
    (hΦ : ∀ (b : B) (p : P b) (g : G) (v : F), Φ b (op g • p) v = Φ b p (g • v))
    (hcont : Continuous fun x : TotalSpace G P × F ↦
      TotalSpace.mk' F' (f x.1.proj) (Φ x.1.proj x.1.snd x.2)) :
    Continuous fun z : TotalSpace F (AssociatedBundle G P F) ↦
      TotalSpace.mk' F' (f z.proj) (descendContinuousLinearEquiv 𝕜 G P (Φ z.proj) z.snd) :=
  (isOpenQuotientMap_totalSpaceMk_mk G P F).continuous_comp_iff.1 <| hcont.congr fun x ↦
    congrArg (TotalSpace.mk' F' _) (descendContinuousLinearEquiv_mk (hΦ x.1.proj) x.1.snd x.2).symm

end ContinuousLinearEquiv

section AlternatingMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [DistribMulAction G F'] [SMulCommClass G 𝕜 F'] [ContinuousSMul G F'] {ι : Type*}

variable (G P) in
/-- The alternating map on the fibers over `b` induced by an alternating map `η` on the model,
read through a fixed reference point of the principal fiber over `b`. When `η` is equivariant it
reads `[p, v i] ↦ [p, η v]` in every frame `p` (`TauCeti.AssociatedBundle.alternatingMap_mk`), so it
does not depend on that choice. -/
def alternatingMap (η : F [⋀^ι]→ₗ[𝕜] F') (b : B) :
    AssociatedBundle G P F b [⋀^ι]→ₗ[𝕜] AssociatedBundle G P F' b :=
  ((mkContinuousLinearEquiv 𝕜 G (F := F') (refPoint G P b)).toLinearEquiv :
      F' →ₗ[𝕜] AssociatedBundle G P F' b).compAlternatingMap
    (η.compLinearMap ((mkContinuousLinearEquiv 𝕜 G (F := F) (refPoint G P b)).symm.toLinearEquiv :
      AssociatedBundle G P F b →ₗ[𝕜] F))

/-- **An equivariant alternating map in a frame.** If `η (g • v) = g • η v`, then in every
frame `p` the induced alternating map sends the classes `[p, v i]` to `[p, η v]`. -/
@[simp]
theorem alternatingMap_mk {η : F [⋀^ι]→ₗ[𝕜] F'}
    (hη : ∀ (g : G) (v : ι → F), η (fun i ↦ g • v i) = g • η v) {b : B} (p : P b)
    (v : ι → F) :
    alternatingMap G P η b (fun i ↦ mk G p (v i)) = mk G p (η v) := by
  simp only [alternatingMap, LinearMap.compAlternatingMap_apply,
    AlternatingMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv,
    mkContinuousLinearEquiv_symm_apply_mk, hη, mkContinuousLinearEquiv_apply]
  rw [← mk_smul, PrincipalBundle.smul_division]

/-- The induced alternating map vanishes only when the model alternating map does. -/
@[simp]
theorem alternatingMap_eq_zero_iff {η : F [⋀^ι]→ₗ[𝕜] F'} (b : B) :
    alternatingMap G P η b = 0 ↔ η = 0 :=
  -- Composing with the frame equivalences on the values and on the arguments preserves zero.
  ((mkContinuousLinearEquiv 𝕜 G (F := F') (refPoint G P b)).toLinearEquiv.alternatingMapCongrRight
      (M'' := AssociatedBundle G P F b) (ι := ι)).map_eq_zero_iff.trans
    (η.compLinearEquiv_eq_zero_iff
      (mkContinuousLinearEquiv 𝕜 G (F := F) (refPoint G P b)).symm.toLinearEquiv)

end AlternatingMap

end TauCeti.AssociatedBundle
