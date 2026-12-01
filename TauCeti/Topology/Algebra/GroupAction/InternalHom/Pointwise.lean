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
@[fun_prop]
theorem continuous_apply (m : M) : Continuous fun f : PointwiseHom G M N => f m :=
  continuous_iff.mp continuous_id m

instance [T2Space N] : T2Space (PointwiseHom G M N) := isEmbedding_coe.t2Space

instance [ContinuousAdd N] : ContinuousAdd (PointwiseHom G M N) where
  continuous_add := continuous_iff.mpr fun m =>
    ((continuous_apply m).comp continuous_fst).add ((continuous_apply m).comp continuous_snd)

instance {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] :
    IsTopologicalAddGroup (PointwiseHom G M N) where
  continuous_add := continuous_add
  continuous_neg := continuous_iff.mpr fun m => (continuous_apply m).neg

/-- Evaluation is jointly continuous when the source is discrete. -/
@[fun_prop]
theorem continuous_eval [TopologicalSpace M] [DiscreteTopology M] :
    Continuous fun p : PointwiseHom G M N × M => p.1 p.2 :=
  continuous_prod_of_discrete_right.mpr continuous_apply

section DiscreteSource

variable [TopologicalSpace M] [DiscreteTopology M]

instance : ContinuousMapClass (PointwiseHom G M N) M N where
  map_continuous _ := continuous_of_discreteTopology

variable [ContinuousAdd N]

/-- Forgetting continuity on a discrete source identifies continuous homomorphisms with
the pointwise Hom as additive monoids. -/
def continuousAddMonoidHomEquiv : PointwiseHom G M N ≃+ (M →ₜ+ N) where
  toFun f := (f : M →ₜ+ N)
  invFun f := of G f.toAddMonoidHom
  left_inv f := by ext m; simp
  right_inv f := by
    ext m
    exact (congrFun (ContinuousAddMonoidHom.coe_coe (of G f.toAddMonoidHom)) m).trans
      (of_apply _ m)
  map_add' f g := by ext m; exact add_apply f g m

@[simp]
theorem continuousAddMonoidHomEquiv_apply (f : PointwiseHom G M N) (m : M) :
    continuousAddMonoidHomEquiv f m = f m :=
  congrFun (ContinuousAddMonoidHom.coe_coe f) m

@[simp]
theorem continuousAddMonoidHomEquiv_symm_apply (f : M →ₜ+ N) (m : M) :
    (continuousAddMonoidHomEquiv.symm f : PointwiseHom G M N) m = f m :=
  of_apply _ m

/-- On a discrete source, compact-open convergence of homomorphisms is pointwise convergence. -/
def continuousAddMonoidHomHomeomorph : PointwiseHom G M N ≃ₜ (M →ₜ+ N) where
  toEquiv := continuousAddMonoidHomEquiv.toEquiv
  continuous_toFun := ContinuousAddMonoidHom.continuous_of_continuous_uncurry _ (by
    simpa only [Function.uncurry_def, AddEquiv.toFun_eq_coe,
      continuousAddMonoidHomEquiv_apply] using
      (continuous_eval (G := G) (M := M) (N := N)))
  continuous_invFun := continuous_iff.mpr fun m => by
    simpa only [AddEquiv.invFun_eq_symm, continuousAddMonoidHomEquiv_symm_apply] using
      (continuous_eval_const m : Continuous fun f : M →ₜ+ N => f m)

@[simp]
theorem continuousAddMonoidHomHomeomorph_apply (f : PointwiseHom G M N) :
    continuousAddMonoidHomHomeomorph f = continuousAddMonoidHomEquiv f := (rfl)

@[simp]
theorem continuousAddMonoidHomHomeomorph_symm_apply (f : M →ₜ+ N) :
    (continuousAddMonoidHomHomeomorph.symm f : PointwiseHom G M N) =
      continuousAddMonoidHomEquiv.symm f := (rfl)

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
    (isOpen_discrete {f m}).preimage (continuous_apply m)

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

end TauCeti
