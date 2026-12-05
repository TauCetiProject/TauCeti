/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Pointwise

/-!
# The pointwise `Hom` as a coefficient object of continuous cohomology

For discrete `G`-modules `M` and `N`, `TauCeti.PointwiseHom G M N` is the group of additive maps
`M → N` with the topology of pointwise convergence and the conjugation action
`(g • f)(m) = g • f(g⁻¹ • m)`. Unless `M` is finitely generated this topology is not discrete, so
`Hom_pt(M, N)` does not enter continuous cohomology through `TauCeti.ofDiscreteModule`. This file
makes it an object `TauCeti.PointwiseHom.topRep G M N` of `TopRep ℤ G`, functorial in `N` along
equivariant additive maps, and packages evaluation `Hom_pt(M, N) × M → N` as a coefficient pairing
`TauCeti.PointwiseHom.evalTopPairing`, jointly continuous because `M` is discrete. Cup products
formed with it are those of `Hom_pt`-valued cochains with `M`-valued cochains; the class of the
splitting torsor of a short exact sequence lives in `H¹(G, Hom_pt(C, A))`, and the connecting map of
the sequence is the cup product with it.

The bodies of `TauCeti.PointwiseHom.contRepresentation`, `TauCeti.PointwiseHom.topRep`,
`TauCeti.PointwiseHom.topRepMap` and `TauCeti.PointwiseHom.evalTopPairing` are exposed, as is that
of `TauCeti.ofDiscreteModule`: a homogeneous cochain with values in `topRep G M N` has values in the
carrier `(topRep G M N).V`, which is `PointwiseHom G M N` only by unfolding, and the evaluation
lemmas of this file do not rewrite there. Arguments with such cochains read the operators, the
coefficient maps and the pairing off their definitions.

## Main definitions

* `TauCeti.PointwiseHom.topRep`: `Hom_pt(M, N)` as a topological representation over `ℤ`.
* `TauCeti.PointwiseHom.topRepMap`: postcomposition with an equivariant additive map `N → N'`.
* `TauCeti.PointwiseHom.evalTopPairing`: the evaluation pairing `Hom_pt(M, N) × M → N`.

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

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]
  (N : Type w) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]

/-- The conjugation action `(g • f)(m) = g • f(g⁻¹ • m)` on the pointwise `Hom`, as a continuous
representation over `ℤ`: each operator is continuous for the topology of pointwise convergence
because `N` is discrete. -/
@[expose] def contRepresentation : ContRepresentation ℤ G (PointwiseHom G M N) :=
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
  (continuous_id.smul continuous_const : Continuous fun g : G => g • f)

variable {N' : Type w} [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
  [DistribMulAction G N']

/-- **Postcomposition with an equivariant additive map** `f : N → N'`, as a morphism
`Hom_pt(M, N) ⟶ Hom_pt(M, N')` of topological representations. -/
@[expose] def topRepMap (f : N →+ N') (hf : ∀ (g : G) (n : N), f (g • n) = g • f n) :
    topRep G M N ⟶ topRep G M N' :=
  TopRep.ofHom (ρ := contRepresentation G M N) (σ := contRepresentation G M N')
    { toContinuousLinearMap := postcompCLM f
      isIntertwining' g := by ext φ m; simp [hf] }

/-- The morphism `PointwiseHom.topRepMap f hf` is postcomposition with `f`. -/
@[simp]
theorem topRepMap_hom_apply (f : N →+ N') (hf : ∀ (g : G) (n : N), f (g • n) = g • f n)
    (φ : PointwiseHom G M N) : (topRepMap (M := M) f hf).hom φ = postcompCLM f φ := (rfl)

end TopRep

section Pairing

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] (N : Type v) [AddCommGroup N] [TopologicalSpace N]
  [DiscreteTopology N] [DistribMulAction G N]

/-- **The evaluation pairing** `Hom_pt(M, N) × M → N`, `(f, m) ↦ f m`, as a coefficient pairing
of topological representations. It is jointly continuous because `M` is discrete. -/
@[expose] def evalTopPairing :
    TopPairing (topRep G M N) (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G N) where
  bil := LinearMap.mk₂ (M := PointwiseHom G M N) (Nₗ := M) (Pₗ := N) ℤ (fun f m => f m)
    (fun f f' m => add_apply f f' m)
    (fun r f m => zsmul_apply r f m) (fun f m m' => map_add f m m') (fun r f m => map_zsmul f r m)
  cont := continuous_eval (F := PointwiseHom G M N)
  equivariant g f m := (evalPairing_apply _ _).symm.trans
    ((evalPairing_equivariant g f m).trans (congrArg (g • ·) (evalPairing_apply f m)))

/-- The evaluation pairing evaluates. -/
@[simp]
theorem evalTopPairing_bil_apply (f : PointwiseHom G M N) (m : M) :
    (evalTopPairing G M N).bil f m = f m := (rfl)

end Pairing

end PointwiseHom

end TauCeti
