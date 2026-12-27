/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# Pointwise homomorphisms with the conjugation action

`TauCeti.PointwiseHom G M N` consists of additive homomorphisms from `M` to `N`,
with the topology of pointwise convergence and the conjugation action. For discrete `M`,
evaluation is jointly continuous, and jointly continuous actions on `M` and `N` give a
jointly continuous conjugation action. No finiteness assumption on `M` is required.

For finitely generated `M` and discrete `N` the pointwise topology is discrete. The
comparison with `TauCeti.InternalHom` is then a homeomorphism as well as an equivariant
additive equivalence. For general discrete `M`, comparison with Mathlib's compact-open
`ContinuousAddMonoidHom` identifies the pointwise topology with the compact-open topology.
Postcomposition with an additive map out of a discrete target is a continuous `ℤ`-linear map
(`TauCeti.PointwiseHom.postcompCLM`), functorial in the map (`TauCeti.PointwiseHom.postcompCLM_id`,
`TauCeti.PointwiseHom.postcompCLM_comp`).
This supplies the coefficient topology for cocycles measuring the failure of an additive
section to be equivariant.

The algebra and conjugation action are those of `TauCeti.InternalHom`; only the topology
changes. See Harpaz–Wittenberg, *The Massey vanishing conjecture for number fields*,
§5, Lemma 5.5, for the splitting construction. For an infinitely generated source its
Hom coefficient must carry the pointwise topology, rather than the discrete topology.
-/

public section

open Topology

namespace TauCeti

/-- Additive homomorphisms with pointwise convergence and the conjugation action of `G`.
The type synonym separates this topology from the discrete topology on `InternalHom`.
Its body is exposed so the inherited algebraic instances compile across module boundaries. -/
@[expose] def PointwiseHom (G M N : Type*) [AddMonoid M] [AddMonoid N] := InternalHom G M N

namespace PointwiseHom

variable {G M N : Type*} [AddMonoid M] [AddCommMonoid N]

instance : AddCommMonoid (PointwiseHom G M N) :=
  inferInstanceAs (AddCommMonoid (InternalHom G M N))

/-- Forget the pointwise topology, retaining the additive homomorphism and its action. -/
def toInternalHom : PointwiseHom G M N ≃+ InternalHom G M N := AddEquiv.refl _

/-- Regard an additive homomorphism as an element of the pointwise Hom. -/
def of (G) (φ : M →+ N) : PointwiseHom G M N :=
  toInternalHom.symm (InternalHom.of G φ)

/-- The constructor agrees with the corresponding internal Hom constructor. -/
@[simp]
theorem toInternalHom_of (φ : M →+ N) :
    toInternalHom (of G φ) = InternalHom.of G φ := (rfl)

/-- The evaluation pairing for the pointwise Hom. -/
def evalPairing : PointwiseHom G M N →+ (M →+ N) :=
  (InternalHom.evalPairing G).comp toInternalHom.toAddMonoidHom

instance : FunLike (PointwiseHom G M N) M N where
  coe f := (toInternalHom f).toAddMonoidHom
  coe_injective _ _ h := toInternalHom.injective (InternalHom.ext (DFunLike.coe_injective h))

instance : AddMonoidHomClass (PointwiseHom G M N) M N where
  map_zero f := (toInternalHom f).toAddMonoidHom.map_zero
  map_add f := (toInternalHom f).toAddMonoidHom.map_add

@[ext]
theorem ext {f g : PointwiseHom G M N} (h : ∀ m, f m = g m) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem of_apply (φ : M →+ N) (m : M) : of G φ m = φ m := (rfl)

@[simp]
theorem zero_apply (m : M) : (0 : PointwiseHom G M N) m = 0 := by
  exact congrArg (fun f : M →+ N => f m) InternalHom.toAddMonoidHom_zero

@[simp]
theorem add_apply (f g : PointwiseHom G M N) (m : M) : (f + g) m = f m + g m := by
  exact congrArg (fun f : M →+ N => f m) (InternalHom.toAddMonoidHom_add _ _)

@[simp]
theorem nsmul_apply (n : ℕ) (f : PointwiseHom G M N) (m : M) : (n • f) m = n • f m := by
  exact congrArg (fun f : M →+ N => f m) (InternalHom.toAddMonoidHom_nsmul n _)

section AddCommGroup

variable {N : Type*} [AddCommGroup N]

instance : AddCommGroup (PointwiseHom G M N) :=
  inferInstanceAs (AddCommGroup (InternalHom G M N))

@[simp]
theorem neg_apply (f : PointwiseHom G M N) (m : M) : (-f) m = -f m := by
  exact congrArg (fun f : M →+ N => f m) (InternalHom.toAddMonoidHom_neg _)

@[simp]
theorem sub_apply (f g : PointwiseHom G M N) (m : M) : (f - g) m = f m - g m := by
  exact congrArg (fun f : M →+ N => f m) (InternalHom.toAddMonoidHom_sub _ _)

@[simp]
theorem zsmul_apply (z : ℤ) (f : PointwiseHom G M N) (m : M) : (z • f) m = z • f m := by
  exact congrArg (fun f : M →+ N => f m) (InternalHom.toAddMonoidHom_zsmul z _)

end AddCommGroup

/-- Evaluation agrees with the underlying homomorphism of `InternalHom`. -/
@[simp]
theorem toInternalHom_apply (f : PointwiseHom G M N) (m : M) :
    (toInternalHom f).toAddMonoidHom m = f m := (rfl)

/-- Evaluation after constructing a pointwise Hom from an internal Hom. -/
@[simp]
theorem toInternalHom_symm_apply (f : InternalHom G M N) (m : M) :
    (toInternalHom.symm f : PointwiseHom G M N) m = f.toAddMonoidHom m := (rfl)

@[simp]
theorem evalPairing_apply (f : PointwiseHom G M N) (m : M) : evalPairing f m = f m := by
  simp [evalPairing, InternalHom.evalPairing_apply]

variable [TopologicalSpace N]

/-- The topology of pointwise convergence, induced by the coercion into the product `M → N`.
Unlike `InternalHom`, this type need not have the discrete topology. -/
instance : TopologicalSpace (PointwiseHom G M N) :=
  TopologicalSpace.induced (fun f : PointwiseHom G M N => (f : M → N)) inferInstance

/-- The pointwise Hom embeds into the product of copies of its target. -/
theorem isEmbedding_coe : IsEmbedding (fun f : PointwiseHom G M N => (f : M → N)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

/-- A family of pointwise homomorphisms is continuous precisely when all evaluations are. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → PointwiseHom G M N} :
    Continuous f ↔ ∀ m, Continuous fun x => f x m := by
  rw [isEmbedding_coe.isInducing.continuous_iff]
  exact continuous_pi_iff

/-- Evaluation at a fixed source element is continuous. -/
instance : ContinuousEvalConst (PointwiseHom G M N) M N where
  continuous_eval_const m := continuous_iff.mp continuous_id m

instance [T2Space N] : T2Space (PointwiseHom G M N) := isEmbedding_coe.t2Space

instance [ContinuousAdd N] : ContinuousAdd (PointwiseHom G M N) where
  continuous_add := continuous_iff.mpr fun m =>
    ((continuous_eval_const (F := PointwiseHom G M N) m).comp continuous_fst).add
      ((continuous_eval_const (F := PointwiseHom G M N) m).comp continuous_snd)

instance {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] :
    IsTopologicalAddGroup (PointwiseHom G M N) where
  continuous_add := continuous_add
  continuous_neg := continuous_iff.mpr fun m => (continuous_eval_const m).neg

section DiscreteSource

variable [TopologicalSpace M] [DiscreteTopology M]

/-- Evaluation is jointly continuous when the source is discrete. -/
instance : ContinuousEval (PointwiseHom G M N) M N :=
  ⟨continuous_prod_of_discrete_right.mpr continuous_eval_const⟩

/-- The evaluation pairing is jointly continuous when the source is discrete. This is the
continuity hypothesis of the cup products formed with it. -/
theorem continuous_evalPairing :
    Continuous fun p : PointwiseHom G M N × M => evalPairing p.1 p.2 := by
  simpa only [evalPairing_apply] using
    (continuous_eval : Continuous fun p : PointwiseHom G M N × M => p.1 p.2)

/-- On a discrete source, compact-open convergence of homomorphisms is pointwise convergence. -/
def continuousAddMonoidHomHomeomorph : PointwiseHom G M N ≃ₜ (M →ₜ+ N) where
  toFun f := ContinuousAddMonoidHom.ofClass f
  invFun f := of G f.toAddMonoidHom
  left_inv f := by ext m; simp
  right_inv f := by
    ext m
    exact (congrFun (ContinuousAddMonoidHom.coe_ofClass (of G f.toAddMonoidHom)) m).trans
      (of_apply _ m)
  continuous_toFun := ContinuousAddMonoidHom.continuous_of_continuous_uncurry _ (by
    simpa only [Function.uncurry_def, ContinuousAddMonoidHom.coe_ofClass] using
      (continuous_eval : Continuous fun p : PointwiseHom G M N × M => p.1 p.2))
  continuous_invFun := continuous_iff.mpr fun m => by
    simpa only [of_apply, ContinuousAddMonoidHom.coe_toAddMonoidHom,
      AddMonoidHom.coe_ofClass] using
      (continuous_eval_const m : Continuous fun f : M →ₜ+ N => f m)

@[simp]
theorem continuousAddMonoidHomHomeomorph_apply (f : PointwiseHom G M N) (m : M) :
    continuousAddMonoidHomHomeomorph f m = f m :=
  congrFun (ContinuousAddMonoidHom.coe_ofClass f) m

@[simp]
theorem continuousAddMonoidHomHomeomorph_symm_apply (f : M →ₜ+ N) (m : M) :
    (continuousAddMonoidHomHomeomorph.symm f : PointwiseHom G M N) m = f m :=
  of_apply _ m

variable [ContinuousAdd N]

/-- Forgetting continuity on a discrete source identifies continuous homomorphisms with
the pointwise Hom as additive monoids. -/
def continuousAddMonoidHomEquiv : PointwiseHom G M N ≃+ (M →ₜ+ N) where
  toEquiv := continuousAddMonoidHomHomeomorph.toEquiv
  map_add' f g := by ext m; simp

@[simp]
theorem continuousAddMonoidHomEquiv_apply (f : PointwiseHom G M N) (m : M) :
    continuousAddMonoidHomEquiv f m = f m :=
  continuousAddMonoidHomHomeomorph_apply f m

@[simp]
theorem continuousAddMonoidHomEquiv_symm_apply (f : M →ₜ+ N) (m : M) :
    (continuousAddMonoidHomEquiv.symm f : PointwiseHom G M N) m = f m :=
  continuousAddMonoidHomHomeomorph_symm_apply f m

end DiscreteSource

section Action

variable [Group G] [DistribMulAction G M] [DistribMulAction G N]

instance : DistribMulAction G (PointwiseHom G M N) :=
  inferInstanceAs (DistribMulAction G (InternalHom G M N))

omit [TopologicalSpace N] in
/-- Pointwise Hom uses the conjugation action, rather than the action on the codomain alone. -/
@[simp]
theorem smul_apply (g : G) (f : PointwiseHom G M N) (m : M) :
    (g • f) m = g • f (g⁻¹ • m) := by
  exact homAction_apply g (toInternalHom f).toAddMonoidHom m

omit [TopologicalSpace N] in
/-- The comparison with the discrete internal Hom is equivariant. -/
@[simp]
theorem toInternalHom_smul (g : G) (f : PointwiseHom G M N) :
    toInternalHom (g • f) = g • toInternalHom f := (rfl)

omit [TopologicalSpace N] in
/-- The inverse comparison with the discrete internal Hom is equivariant. -/
@[simp]
theorem toInternalHom_symm_smul (g : G) (f : InternalHom G M N) :
    toInternalHom.symm (g • f) = g • toInternalHom.symm f := (rfl)

omit [TopologicalSpace N] in
/-- Evaluation is equivariant for the diagonal action. -/
theorem evalPairing_equivariant (g : G) (f : PointwiseHom G M N) (m : M) :
    evalPairing (g • f) (g • m) = g • evalPairing f m := by
  simp

/-- For discrete `M`, continuous actions on `M` and `N` make the conjugation action on the
pointwise Hom jointly continuous. The group `G` only needs continuous inversion. -/
instance [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul G M] [ContinuousSMul G N] : ContinuousSMul G (PointwiseHom G M N) where
  continuous_smul := continuous_iff.mpr fun m => by
    simp only [smul_apply]
    exact continuous_fst.smul (continuous_eval.comp
      (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const)))

end Action

section FinitelyGenerated

/-- Finite generation of the source makes pointwise convergence into a discrete target discrete. -/
instance [AddMonoid.FG M] [DiscreteTopology N] :
    DiscreteTopology (PointwiseHom G M N) := by
  classical
  obtain ⟨s, hs⟩ := AddMonoid.exists_of_isAddFG M
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro f
  have hset : ({f} : Set (PointwiseHom G M N)) =
      ⋂ m ∈ s, {g | g m = f m} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro rfl m _
      rfl
    · intro h
      exact toInternalHom.injective (InternalHom.ext
        (AddMonoidHom.eq_of_eqOn_denseM hs h))
  rw [hset]
  exact isOpen_biInter_finset fun m _ =>
    (isOpen_discrete {f m}).preimage (continuous_eval_const m)

/-- For a finitely generated source, the pointwise and discrete Hom topologies agree. -/
def internalHomHomeomorph [AddMonoid.FG M] [DiscreteTopology N] :
    PointwiseHom G M N ≃ₜ InternalHom G M N :=
  toInternalHom.toEquiv.toHomeomorphOfDiscrete

@[simp]
theorem internalHomHomeomorph_apply [AddMonoid.FG M] [DiscreteTopology N]
    (f : PointwiseHom G M N) : internalHomHomeomorph f = toInternalHom f := (rfl)

@[simp]
theorem internalHomHomeomorph_symm_apply [AddMonoid.FG M] [DiscreteTopology N]
    (f : InternalHom G M N) :
    (internalHomHomeomorph.symm f : PointwiseHom G M N) = toInternalHom.symm f := (rfl)

end FinitelyGenerated

end PointwiseHom

/-- For a finitely generated discrete `G`-module `M` and a discrete `G`-module `N`, the conjugation
action on `InternalHom G M N` is continuous (transported through
`PointwiseHom.internalHomHomeomorph`). Only continuous inversion on `G` is required. -/
theorem continuousSMul_internalHom_of_fg
    {G M N : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [AddMonoid M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M] [AddMonoid.FG M]
    [AddCommMonoid N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N] :
    ContinuousSMul G (InternalHom G M N) := by
  let e := PointwiseHom.internalHomHomeomorph (G := G) (M := M) (N := N)
  refine ⟨(e.continuous.comp (continuous_smul.comp (continuous_id.prodMap e.symm.continuous))).congr
    fun ⟨g, f⟩ ↦ ?_⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq, e,
    PointwiseHom.internalHomHomeomorph_apply, PointwiseHom.internalHomHomeomorph_symm_apply,
    PointwiseHom.toInternalHom_smul, AddEquiv.apply_symm_apply]

namespace PointwiseHom

section Postcomp

variable {G M N N' : Type*} [AddMonoid M] [AddCommGroup N] [TopologicalSpace N]
  [DiscreteTopology N] [AddCommGroup N'] [TopologicalSpace N']

/-- Postcomposition `φ ↦ f ∘ φ` with an additive map `f : N → N'`, as a continuous `ℤ`-linear map
`Hom_pt(M, N) → Hom_pt(M, N')`. It is continuous for the pointwise topologies because `N` is
discrete. This is `TauCeti.InternalHom.postcomp` with the pointwise topology, without its
equivariance hypothesis on `f`. -/
def postcompCLM (f : N →+ N') : PointwiseHom G M N →L[ℤ] PointwiseHom G M N' :=
  ⟨(AddMonoidHom.mk' (fun φ : PointwiseHom G M N => of G (f.comp (evalPairing φ)))
      fun φ ψ => by ext; simp [evalPairing_apply]).toIntLinearMap,
    continuous_iff.2 fun m => by
      simpa [Function.comp_def, evalPairing_apply] using
        (continuous_of_discreteTopology (f := f)).comp
          (continuous_eval_const (F := PointwiseHom G M N) m)⟩

/-- Postcomposition evaluates as `(f ∘ φ)(m) = f (φ m)`. -/
@[simp]
theorem postcompCLM_apply (f : N →+ N') (φ : PointwiseHom G M N) (m : M) :
    postcompCLM f φ m = f (φ m) := by
  simp [postcompCLM, evalPairing_apply]

/-- Postcomposition with the identity is the identity. -/
@[simp]
theorem postcompCLM_id :
    postcompCLM (G := G) (M := M) (AddMonoidHom.id N) = ContinuousLinearMap.id ℤ _ := by
  ext φ m
  simp

/-- Postcomposition with a composite is the composite of the postcompositions. -/
theorem postcompCLM_comp {N'' : Type*} [AddCommGroup N''] [TopologicalSpace N'']
    [DiscreteTopology N'] (g : N' →+ N'') (f : N →+ N') :
    postcompCLM (G := G) (M := M) (g.comp f) = (postcompCLM g).comp (postcompCLM f) := by
  ext φ m
  simp

end Postcomp

end PointwiseHom

end TauCeti
