/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Pointwise
public import TauCeti.LinearAlgebra.BilinearMap.IntLinear

/-!
# The pointwise `Hom` as a coefficient object of continuous cohomology

For discrete `G`-modules `M` and `N`, `TauCeti.PointwiseHom G M N` is the group of additive maps
`M → N` with the topology of pointwise convergence and the conjugation action
`(g • f)(m) = g • f(g⁻¹ • m)`. Without finite generation of `M` this topology need not be
discrete, so `Hom_pt(M, N)` cannot in general enter continuous cohomology through
`TauCeti.ofDiscreteModule`. This file makes it an object `TauCeti.PointwiseHom.topRep G M N` of
`TopRep ℤ G`, functorial in `N` along equivariant additive maps
(`TauCeti.PointwiseHom.topRepMap_id`, `TauCeti.PointwiseHom.topRepMap_comp`), and packages
evaluation `Hom_pt(M, N) × M → N` as a coefficient pairing `TauCeti.PointwiseHom.evalTopPairing`,
jointly continuous because `M` is discrete. Cup products formed with it are those of `Hom_pt`-valued
cochains with `M`-valued cochains; the class of the splitting torsor of a short exact sequence lives
in `H¹(G, Hom_pt(C, A))`, and the connecting map of the sequence is the cup product with it.

For finitely generated `M` the pointwise topology is discrete, and `Hom_pt(M, N)` is isomorphic in
`TopRep ℤ G` to the discrete module `TauCeti.InternalHom G M N`
(`TauCeti.PointwiseHom.topRepIsoInternalHom`), compatibly with the two evaluation pairings
(`TauCeti.PointwiseHom.ofDiscreteModulePairing_bil_topRepIsoInternalHom_hom`). This brings
`Hom_pt`-valued classes into the cohomology of discrete modules.

The body of `TauCeti.PointwiseHom.topRep` is exposed, as is that of `TauCeti.ofDiscreteModule`: a
homogeneous cochain with values in `topRep G M N` has values in the carrier `(topRep G M N).V`,
which is `PointwiseHom G M N` only by unfolding. The operators, the coefficient maps and the
pairing are read off through `TauCeti.PointwiseHom.topRep_ρ_apply`,
`TauCeti.PointwiseHom.topRepMap_hom_apply` and `TauCeti.PointwiseHom.evalTopPairing_bil_apply`.

## Main definitions

* `TauCeti.PointwiseHom.topRep`: `Hom_pt(M, N)` as a topological representation over `ℤ`.
* `TauCeti.PointwiseHom.topRepMap`: postcomposition with an equivariant additive map `N → N'`.
* `TauCeti.PointwiseHom.evalTopPairing`: the evaluation pairing `Hom_pt(M, N) × M → N`, natural in
  `N` (`TauCeti.PointwiseHom.ofDiscreteModulePair_evalTopPairing_bil`).
* `TauCeti.PointwiseHom.topRepIsoInternalHom`: for finitely generated `M`, the isomorphism of
  `Hom_pt(M, N)` with the discrete module `InternalHom G M N`.

## References

* Y. Harpaz, O. Wittenberg, *The Massey vanishing conjecture for number fields*, §5, Lemma 5.5,
  for the cup product with the evaluation pairing on `Hom(C, A)`; the pointwise topology removes
  their finite generation hypothesis on `C`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

namespace PointwiseHom

section TopRep

variable (G : Type u) [Group G] (M : Type v) [AddMonoid M] [DistribMulAction G M]
  (N : Type w) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]

/-- The conjugation action `(g • f)(m) = g • f(g⁻¹ • m)` on the pointwise `Hom`, as a continuous
representation over `ℤ`: each operator is continuous for the topology of pointwise convergence
because `N` is discrete. -/
def contRepresentation : ContRepresentation ℤ G (PointwiseHom G M N) :=
  .ofMonoidHom
    { toFun g := ⟨(DistribSMul.toAddMonoidHom (PointwiseHom G M N) g).toIntLinearMap,
        continuous_iff.2 fun m => by
          simpa [Function.comp_def] using (continuous_of_discreteTopology
            (f := fun n : N => g • n)).comp
              (continuous_eval_const (F := PointwiseHom G M N) (g⁻¹ • m))⟩
      map_one' := by ext f m; simp
      map_mul' g h := by ext f m; simp [mul_smul] }

variable {G M N} in
/-- The operator of `g` in `PointwiseHom.contRepresentation G M N` is the conjugation action. -/
@[simp]
theorem contRepresentation_apply (g : G) (f : PointwiseHom G M N) :
    contRepresentation G M N g f = g • f := (rfl)

/-- **The pointwise `Hom` as a topological representation**: the additive maps `M → N` with the
topology of pointwise convergence and the conjugation action `(g • f)(m) = g • f(g⁻¹ • m)`, as an
object of `TopRep ℤ G`. -/
@[expose] def topRep : TopRep ℤ G := .of (contRepresentation G M N)

variable {G M N}

/-- The underlying module of `PointwiseHom.topRep G M N` is `PointwiseHom G M N`. -/
@[simp]
theorem topRep_V : (topRep G M N).V = PointwiseHom G M N := (rfl)

/-- In `PointwiseHom.topRep G M N`, the operator of `g` is the conjugation action. -/
@[simp]
theorem topRep_ρ_apply (g : G) (f : PointwiseHom G M N) :
    ((topRep G M N).ρ g f : PointwiseHom G M N) = g • f := (rfl)

/-- The orbit maps `g ↦ g • f` of `PointwiseHom.topRep G M N` are continuous when the actions on
`M` and `N` are jointly continuous and `M` is discrete. -/
theorem continuous_topRep_ρ_apply [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousSMul G M] [ContinuousSMul G N] (f : PointwiseHom G M N) :
    Continuous fun g : G => (topRep G M N).ρ g f :=
  Continuous.congr (f := fun g : G => g • f) (continuous_id.smul continuous_const)
    fun g => (topRep_ρ_apply g f).symm

variable {N' : Type w} [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
  [DistribMulAction G N']

/-- **Postcomposition with an equivariant additive map** `f : N → N'`, as a morphism
`Hom_pt(M, N) ⟶ Hom_pt(M, N')` of topological representations. -/
def topRepMap (f : N →+ N') (hf : ∀ (g : G) (n : N), f (g • n) = g • f n) :
    topRep G M N ⟶ topRep G M N' :=
  TopRep.ofHom (ρ := contRepresentation G M N) (σ := contRepresentation G M N')
    { toContinuousLinearMap := postcompCLM f
      isIntertwining' g := by ext φ m; simp [hf] }

/-- The morphism `PointwiseHom.topRepMap f hf` is postcomposition with `f`. -/
@[simp]
theorem topRepMap_hom_apply (f : N →+ N') (hf : ∀ (g : G) (n : N), f (g • n) = g • f n)
    (φ : PointwiseHom G M N) : (topRepMap (M := M) f hf).hom φ = postcompCLM f φ := (rfl)

/-- Postcomposition with the identity is the identity morphism. -/
@[simp]
theorem topRepMap_id :
    topRepMap (G := G) (M := M) (AddMonoidHom.id N) (fun _ _ => rfl) = 𝟙 _ :=
  -- the underlying continuous linear map of `topRepMap f hf` is `postcompCLM f`
  TopRep.hom_ext (ContIntertwiningMap.ext postcompCLM_id)

/-- Postcomposition with a composite is the composite of the postcompositions. -/
theorem topRepMap_comp {N'' : Type w} [AddCommGroup N''] [TopologicalSpace N'']
    [DiscreteTopology N''] [DistribMulAction G N''] (f : N →+ N')
    (hf : ∀ (g : G) (n : N), f (g • n) = g • f n) (f' : N' →+ N'')
    (hf' : ∀ (g : G) (n : N'), f' (g • n) = g • f' n) :
    topRepMap (M := M) (f'.comp f) (fun g n => (congrArg f' (hf g n)).trans (hf' g (f n))) =
      topRepMap f hf ≫ topRepMap f' hf' :=
  TopRep.hom_ext (ContIntertwiningMap.ext (postcompCLM_comp f' f))

end TopRep

section Pairing

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] (N : Type v) [AddCommGroup N] [TopologicalSpace N]
  [DiscreteTopology N] [DistribMulAction G N]

/-- **The evaluation pairing** `Hom_pt(M, N) × M → N`, `(f, m) ↦ f m`, as a coefficient pairing
of topological representations. It is jointly continuous because `M` is discrete. -/
def evalTopPairing :
    TopPairing (topRep G M N) (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G N) where
  bil := (evalPairing (G := G) (M := M) (N := N)).toIntLinearMap₂
  cont := (continuous_eval (F := PointwiseHom G M N)).congr fun p =>
    ((AddMonoidHom.toIntLinearMap₂_apply _ _ _).trans (evalPairing_apply p.1 p.2)).symm
  -- the operators of `topRep` and `ofDiscreteModule` are the actions `g • ·`
  equivariant g (f : PointwiseHom G M N) (m : M) := calc
    evalPairing.toIntLinearMap₂ (g • f) (g • m) = evalPairing (g • f) (g • m) :=
        AddMonoidHom.toIntLinearMap₂_apply _ _ _
    _ = g • evalPairing f m := evalPairing_equivariant g f m
    _ = g • evalPairing.toIntLinearMap₂ f m :=
        congrArg (g • ·) (AddMonoidHom.toIntLinearMap₂_apply _ _ _).symm

/-- The evaluation pairing evaluates. -/
@[simp]
theorem evalTopPairing_bil_apply (f : PointwiseHom G M N) (m : M) :
    (evalTopPairing G M N).bil f m = f m :=
  (AddMonoidHom.toIntLinearMap₂_apply _ _ _).trans (evalPairing_apply f m)

variable {G M N} {N' : Type v} [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
  [DistribMulAction G N']

/-- **Naturality of the evaluation pairing** in the target: evaluation commutes with
postcomposition by an equivariant additive map `f : N → N'`, that is `f (φ m) = (f ∘ φ) m`. -/
theorem ofDiscreteModulePair_evalTopPairing_bil (f : N →+ N')
    (hf : ∀ (g : G) (n : N), f (g • n) = g • f n) (φ : PointwiseHom G M N) (m : M) :
    (ofDiscreteModulePair (MonoidHom.id G) f.toIntLinearMap hf).hom
        ((evalTopPairing G M N).bil φ m) =
      (evalTopPairing G M N').bil ((topRepMap f hf).hom φ) m := by
  -- both sides are `f (φ m)`; the `simp` lemma `ofDiscreteModulePair_hom_apply` is passed
  -- explicitly because `φ m` reaches it typed in `N`, not in the carrier of `ofDiscreteModule`
  simpa using ofDiscreteModulePair_hom_apply (MonoidHom.id G) f.toIntLinearMap hf (φ m)

/-- The form of `TauCeti.PointwiseHom.ofDiscreteModulePair_evalTopPairing_bil` for the flipped
pairing `M × Hom_pt(M, N) → N`, which is the one that cup products with `Hom_pt`-valued cochains
on the right use. -/
theorem ofDiscreteModulePair_evalTopPairing_flip_bil (f : N →+ N')
    (hf : ∀ (g : G) (n : N), f (g • n) = g • f n) (m : M) (φ : PointwiseHom G M N) :
    (ofDiscreteModulePair (MonoidHom.id G) f.toIntLinearMap hf).hom
        ((evalTopPairing G M N).flip.bil m φ) =
      (evalTopPairing G M N').flip.bil m ((topRepMap f hf).hom φ) := by
  calc _ = (ofDiscreteModulePair (MonoidHom.id G) f.toIntLinearMap hf).hom
          ((evalTopPairing G M N).bil φ m) :=
        congrArg _ (TopPairing.flip_bil (evalTopPairing G M N) m φ)
    _ = (evalTopPairing G M N').bil ((topRepMap f hf).hom φ) m :=
      ofDiscreteModulePair_evalTopPairing_bil f hf φ m
    _ = _ := (TopPairing.flip_bil (evalTopPairing G M N') m ((topRepMap f hf).hom φ)).symm

end Pairing

section FinitelyGenerated

variable (G : Type u) [Group G] (M : Type v) [AddMonoid M] [AddMonoid.FG M]
  [DistribMulAction G M] (N : Type w) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N]

/-- For a finitely generated source and a discrete target, the underlying module of
`PointwiseHom.topRep G M N` is discrete. This is the instance on `PointwiseHom G M N` read through
the carrier, which instance search does not unfold. -/
instance : DiscreteTopology (topRep G M N).V :=
  inferInstanceAs (DiscreteTopology (PointwiseHom G M N))

/-- **For a finitely generated source, the pointwise `Hom` is a discrete module**: the pointwise
topology on `Hom_pt(M, N)` is then discrete, so `PointwiseHom.topRep G M N` is isomorphic to the
discrete `G`-module `InternalHom G M N` of additive maps `M → N` with the conjugation action,
entered through `TauCeti.ofDiscreteModule`. Both directions are the identity on additive maps. -/
noncomputable def topRepIsoInternalHom :
    topRep G M N ≅ ofDiscreteModule ℤ G (InternalHom G M N) where
  hom := TopRep.ofHom (ρ := contRepresentation G M N)
    (σ := (ofDiscreteModule ℤ G (InternalHom G M N)).ρ)
    { toContinuousLinearMap :=
        ⟨(toInternalHom (G := G) (M := M) (N := N)).toAddMonoidHom.toIntLinearMap,
          continuous_of_discreteTopology⟩
      isIntertwining' g := ContinuousLinearMap.ext fun f => by
        simp only [ContinuousLinearMap.comp_apply, contRepresentation_apply]
        -- `simp` cannot match `ofDiscreteModule_ρ_apply_apply` through the carrier, so cite it
        exact (toInternalHom_smul g f).trans (ofDiscreteModule_ρ_apply_apply g _).symm }
  inv := TopRep.ofHom (ρ := (ofDiscreteModule ℤ G (InternalHom G M N)).ρ)
    (σ := contRepresentation G M N)
    { toContinuousLinearMap :=
        ⟨(toInternalHom (G := G) (M := M) (N := N)).symm.toAddMonoidHom.toIntLinearMap,
          continuous_of_discreteTopology⟩
      isIntertwining' g := ContinuousLinearMap.ext fun f => by
        simp only [ContinuousLinearMap.comp_apply, contRepresentation_apply]
        refine (congrArg _
          (ofDiscreteModule_ρ_apply_apply (R := ℤ) (M := InternalHom G M N) g f)).trans ?_
        apply toInternalHom.injective
        rw [toInternalHom_smul]
        exact (toInternalHom.apply_symm_apply _).trans
          (congrArg (g • ·) (toInternalHom.apply_symm_apply f).symm) }
  hom_inv_id := by ext f; exact toInternalHom.symm_apply_apply f
  inv_hom_id := by ext f; exact toInternalHom.apply_symm_apply f

variable {G M N}

/-- The forward direction of `PointwiseHom.topRepIsoInternalHom` forgets the pointwise
topology. -/
@[simp]
theorem topRepIsoInternalHom_hom_apply (f : PointwiseHom G M N) :
    (topRepIsoInternalHom G M N).hom.hom f = toInternalHom f := by
  -- after unfolding, both sides are `toInternalHom f`, read through `AddEquiv.toAddMonoidHom`
  simp only [topRepIsoInternalHom]
  rfl

/-- The inverse direction of `PointwiseHom.topRepIsoInternalHom` regards an element of the
internal `Hom` as a pointwise `Hom`. -/
@[simp]
theorem topRepIsoInternalHom_inv_apply (f : InternalHom G M N) :
    (topRepIsoInternalHom G M N).inv.hom f = toInternalHom.symm f := by
  -- after unfolding, both sides are `toInternalHom.symm f`, read through `AddEquiv.toAddMonoidHom`
  simp only [topRepIsoInternalHom]
  rfl

end FinitelyGenerated

section FinitelyGeneratedPairing

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [AddMonoid.FG M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] {N : Type v} [AddCommGroup N]
  [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]

/-- **The evaluation pairings agree** along `PointwiseHom.topRepIsoInternalHom`: evaluating
the image of `f` in the discrete module `InternalHom G M N` with the discrete evaluation pairing
`TauCeti.InternalHom.evalPairing` is evaluating `f` with `PointwiseHom.evalTopPairing`. -/
theorem ofDiscreteModulePairing_bil_topRepIsoInternalHom_hom
    (f : PointwiseHom G M N) (m : M) :
    (ofDiscreteModulePairing (InternalHom.evalPairing G)
        (InternalHom.evalPairing_equivariant (G := G))).bil
        ((topRepIsoInternalHom G M N).hom.hom f) m =
      (evalTopPairing G M N).bil f m := by
  rw [evalTopPairing_bil_apply, topRepIsoInternalHom_hom_apply, ← toInternalHom_apply f m,
    ← InternalHom.evalPairing_apply]
  exact ofDiscreteModulePairing_bil_apply _ _ (toInternalHom f) m

end FinitelyGeneratedPairing

end PointwiseHom

end TauCeti
