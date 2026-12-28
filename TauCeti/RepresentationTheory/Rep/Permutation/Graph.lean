/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Rep.Ihom
import Mathlib.LinearAlgebra.LeftExact
import TauCeti.CategoryTheory.Monoidal.Closed.Kernels

/-!
# The chain and coefficient sequences of a graph with a group action

Let a monoid `G` act on a set `V` of vertices and a set `E` of oriented edges, with equivariant
source and target maps `s t : E →[G] V`. Over any ring `k`, the oriented chains of this graph form
the augmented sequence of permutation representations
`k[E] ⟶ k[V] ⟶ k`, `[e] ↦ [t e] - [s e]`, `[v] ↦ 1`
(`TauCeti.graphChainSequence`). It is short exact for the oriented edges of a tree on which `G`
acts without inversions. The boundary is the equivariant form of
`TauCeti.SerreGraph.incidenceBoundary` on an orientation.

For a group `G` and a commutative ring `k`, applying `Homₖ(-, M)` gives the coefficient sequence
`M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M)` (`TauCeti.graphCoefficientSequence`) of a representation `M`.
It is short exact when the chain sequence is, since the `k`-dual of a sequence ending in the free
module `k` stays exact.

## Main definitions

* `TauCeti.graphBoundary`: the boundary `k[E] ⟶ k[V]`, `[e] ↦ [t e] - [s e]`.
* `TauCeti.graphChainSequence`: the augmented oriented chain sequence `k[E] ⟶ k[V] ⟶ k`.
* `TauCeti.graphCoefficientSequence`: the coefficient sequence
  `M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M)`, made of the constant cochains `TauCeti.constCochain`
  and precomposition with the boundary.
* `TauCeti.graphCoefficientSequenceMap`: the morphism of coefficient sequences induced by a
  morphism of representations.
* `TauCeti.graphCoefficientSequenceRes`: the morphism of coefficient sequences induced by a
  morphism of graphs that is equivariant along a group homomorphism.

## Main results

* `TauCeti.graphCoefficientSequence_shortExact`: the coefficient sequence is short exact when the
  chain sequence is.

## References

* J.-P. Serre, *Trees*, Springer, 1980, Chapter II, §2.8.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory _root_.Rep

namespace TauCeti

universe u

section Chains

variable (k : Type u) [Ring k] {G : Type u} [Monoid G] {V E : Type u}
  [MulAction G V] [MulAction G E]

/-- The boundary map `k[E] ⟶ k[V]`, `[e] ↦ [t e] - [s e]`, of the oriented chains of a `G`-graph
with source and target maps `s t : E →[G] V`. -/
def graphBoundary (s t : E →[G] V) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V :=
  (t.toRepRes (φ := MonoidHom.id G) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V) -
    s.toRepRes (φ := MonoidHom.id G)

/-- The boundary is the difference of the linear extensions of the target and source maps. -/
theorem graphBoundary_def (s t : E →[G] V) :
    graphBoundary k s t =
      (t.toRepRes (φ := MonoidHom.id G) : Rep.ofMulAction k G E ⟶ Rep.ofMulAction k G V) -
        s.toRepRes (φ := MonoidHom.id G) :=
  (rfl)

/-- The boundary, evaluated at a chain: the difference of its images under the linear extensions of
the target and source maps. -/
theorem graphBoundary_hom_apply (s t : E →[G] V) (x : MonoidAlgebra k E) :
    (graphBoundary k s t).hom x =
      (t.toRepRes (k := k) (φ := MonoidHom.id G)).hom x -
        (s.toRepRes (k := k) (φ := MonoidHom.id G)).hom x := by
  rw [graphBoundary, Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply]

/-- The boundary of an edge is its target minus its source. -/
@[simp]
theorem graphBoundary_hom_single (s t : E →[G] V) (e : E) (r : k) :
    (graphBoundary k s t).hom (MonoidAlgebra.single e r) =
      MonoidAlgebra.single (t e) r - MonoidAlgebra.single (s e) r :=
  (graphBoundary_hom_apply k s t _).trans <|
    congrArg₂ (· - ·) (t.toRepRes_hom_single (φ := MonoidHom.id G) e r)
      (s.toRepRes_hom_single (φ := MonoidHom.id G) e r)

/-- The boundary followed by the augmentation vanishes: linear extensions of equivariant maps
preserve the augmentation. -/
@[reassoc (attr := simp)]
theorem graphBoundary_comp_permutationAugmentation (s t : E →[G] V) :
    graphBoundary k s t ≫ permutationAugmentation k G V = 0 := by
  rw [graphBoundary, Preadditive.sub_comp]
  exact sub_eq_zero.2
    ((t.toRepRes_comp_permutationAugmentation (k := k) (φ := MonoidHom.id G)).trans
      (s.toRepRes_comp_permutationAugmentation (k := k) (φ := MonoidHom.id G)).symm)

/-- Boundaries have total coefficient zero. -/
theorem sumCoords_graphBoundary (s t : E →[G] V) (x : MonoidAlgebra k E) :
    (MonoidAlgebra.basis V k).sumCoords ((graphBoundary k s t).hom x) = 0 :=
  (permutationAugmentation_apply k G V _).symm.trans
    congr(($(graphBoundary_comp_permutationAugmentation k s t)).hom x)

/-- The augmented oriented chain sequence `k[E] ⟶ k[V] ⟶ k` of a `G`-graph, made of the boundary
`TauCeti.graphBoundary` and the augmentation `TauCeti.permutationAugmentation`. For the oriented
edges of a tree (one orientation of each geometric edge, preserved by `G`) it is short exact.

The body is exposed so that the terms of this short complex are the permutation representations
definitionally, as the statements of its maps require. -/
@[expose] def graphChainSequence (s t : E →[G] V) : ShortComplex (Rep k G) :=
  ShortComplex.mk (graphBoundary k s t) (permutationAugmentation k G V)
    (graphBoundary_comp_permutationAugmentation k s t)

@[simp]
theorem graphChainSequence_f (s t : E →[G] V) :
    (graphChainSequence k s t).f = graphBoundary k s t :=
  (rfl)

@[simp]
theorem graphChainSequence_g (s t : E →[G] V) :
    (graphChainSequence k s t).g = permutationAugmentation k G V :=
  (rfl)

end Chains

variable (k : Type u) [CommRing k] {G : Type u} [Group G] {V E : Type u}
  [MulAction G V] [MulAction G E]

/-- The coefficient sequence `M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M)` of a `G`-graph: the constant
cochains followed by precomposition with the boundary `TauCeti.graphBoundary`. It is the
`k`-dual of `TauCeti.graphChainSequence`, with `Homₖ(k, M) = M`.

The body is exposed so that the terms of this short complex are the internal homs
definitionally, which the connecting maps of its cohomology sequence (`Rep.treeδ`) need in order
to be composed with Shapiro's lemma. -/
@[expose] def graphCoefficientSequence (s t : E →[G] V) (M : Rep.{u} k G) :
    ShortComplex (Rep k G) :=
  ShortComplex.mk (constCochain k V M) ((MonoidalClosed.pre (graphBoundary k s t)).app M) <| by
    rw [constCochain_def]
    exact (Category.assoc _ _ _).trans <|
      (congrArg (MonoidalClosed.unitNatIso.hom.app M ≫ ·) (pre_app_comp_pre_app_eq_zero _ _
        (graphBoundary_comp_permutationAugmentation k s t) M)).trans comp_zero

@[simp]
theorem graphCoefficientSequence_f (s t : E →[G] V) (M : Rep.{u} k G) :
    (graphCoefficientSequence k s t M).f = constCochain k V M :=
  (rfl)

@[simp]
theorem graphCoefficientSequence_g (s t : E →[G] V) (M : Rep.{u} k G) :
    (graphCoefficientSequence k s t M).g = (MonoidalClosed.pre (graphBoundary k s t)).app M :=
  (rfl)

/-- The morphism of coefficient sequences of a `G`-graph that a morphism `f : M ⟶ M'` of
representations induces: `f` itself, and postcomposition with `f` on the cochains on the vertices
and on the edges. -/
def graphCoefficientSequenceMap (s t : E →[G] V) {M M' : Rep.{u} k G}
    (f : M ⟶ M') : graphCoefficientSequence k s t M ⟶ graphCoefficientSequence k s t M' where
  τ₁ := f
  τ₂ := (Rep.ihom (Rep.ofMulAction k G V)).map f
  τ₃ := (Rep.ihom (Rep.ofMulAction k G E)).map f
  comm₁₂ := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun m ↦
      LinearMap.ext fun x ↦ ?_
    -- Both sides send `m` to the cochain `x ↦ ε x • f m`. The composites on the two sides are
    -- applied definitionally: `(f ≫ g).hom m` is `g.hom (f.hom m)`.
    refine (constCochain_hom_apply k V M' (f.hom m) x).trans ?_
    refine (map_smul f.hom _ m).symm.trans ?_
    exact (congrArg f.hom (constCochain_hom_apply k V M m x).symm).trans
      (LinearMap.congr_fun (Rep.ihom_map_hom_apply _ f ((constCochain k V M).hom m)) x).symm
  comm₂₃ := ((MonoidalClosed.pre (graphBoundary k s t)).naturality f).symm

@[simp]
theorem graphCoefficientSequenceMap_τ₁ (s t : E →[G] V) {M M' : Rep.{u} k G} (f : M ⟶ M') :
    (graphCoefficientSequenceMap k s t f).τ₁ = f :=
  (rfl)

@[simp]
theorem graphCoefficientSequenceMap_τ₂ (s t : E →[G] V) {M M' : Rep.{u} k G} (f : M ⟶ M') :
    (graphCoefficientSequenceMap k s t f).τ₂ = (Rep.ihom (Rep.ofMulAction k G V)).map f :=
  (rfl)

@[simp]
theorem graphCoefficientSequenceMap_τ₃ (s t : E →[G] V) {M M' : Rep.{u} k G} (f : M ⟶ M') :
    (graphCoefficientSequenceMap k s t f).τ₃ = (Rep.ihom (Rep.ofMulAction k G E)).map f :=
  (rfl)

section ChangeOfGroup

variable {k} {G' : Type u} [Group G'] {V' E' : Type u} [MulAction G' V'] [MulAction G' E']
  (f : G' →* G) {s t : E →[G] V} {s' t' : E' →[G'] V'} (a : E' →ₑ[f] E) (b : V' →ₑ[f] V)
  (hs : ∀ e, s (a e) = b (s' e)) (ht : ∀ e, t (a e) = b (t' e)) (M : Rep.{u} k G)

/-- The morphism of coefficient sequences induced by a morphism of graphs along a homomorphism
`f : G' →* G`: maps `a` on edges and `b` on vertices, equivariant along `f` and compatible with
sources and targets. It is the identity on `M` and precomposition with the linear extensions of `b`
and `a` on the cochains on the vertices and on the edges. -/
def graphCoefficientSequenceRes :
    (graphCoefficientSequence k s t M).map (resFunctor f) ⟶
      graphCoefficientSequence k s' t' (res f M) where
  τ₁ := 𝟙 (res f M)
  τ₂ := f.ihomPrecomp b.toRepRes M
  τ₃ := f.ihomPrecomp a.toRepRes M
  comm₁₂ := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun (m : M) ↦
      (MonoidAlgebra.basis V' k).ext fun x ↦ ?_
    -- Both sides send `m` to the cochain with value `m` at every vertex.
    refine (constCochain_hom_apply k V' (res f M) m _).trans <| Eq.trans ?_
      ((f.ihomPrecomp_hom_apply b.toRepRes M ((constCochain k V M).hom m) _).trans
        (constCochain_hom_apply k V M m _)).symm
    simp
  comm₂₃ := by
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext
      fun (ℓ : MonoidAlgebra k V →ₗ[k] M) ↦ (MonoidAlgebra.basis E' k).ext fun e ↦ ?_
    -- The linear extensions of `a` and `b` commute with the boundaries.
    have hab : b.toRepRes.hom ((graphBoundary k s' t').hom (MonoidAlgebra.single e 1)) =
        (graphBoundary k s t).hom (a.toRepRes.hom (MonoidAlgebra.single e 1)) := by
      rw [graphBoundary_hom_single]
      refine (map_sub b.toRepRes.hom _ _).trans ?_
      refine Eq.trans ?_ (congrArg _ (a.toRepRes_hom_single e 1)).symm
      refine Eq.trans ?_ (graphBoundary_hom_single k s t (a e) 1).symm
      rw [hs, ht]
      exact congrArg₂ (· - ·) (b.toRepRes_hom_single _ 1) (b.toRepRes_hom_single _ 1)
    rw [MonoidAlgebra.basis_apply]
    exact (Rep.pre_app_hom_apply (graphBoundary k s' t') (res f M)
      ((f.ihomPrecomp b.toRepRes M).hom ℓ) _).trans <|
        (f.ihomPrecomp_hom_apply b.toRepRes M ℓ _).trans <| (congrArg ℓ hab).trans <|
          (Rep.pre_app_hom_apply (graphBoundary k s t) M ℓ _).symm.trans
            (f.ihomPrecomp_hom_apply a.toRepRes M
              (((MonoidalClosed.pre (graphBoundary k s t)).app M).hom ℓ) _).symm

@[simp]
theorem graphCoefficientSequenceRes_τ₁ :
    (graphCoefficientSequenceRes f a b hs ht M).τ₁ = 𝟙 (res f M) :=
  (rfl)

@[simp]
theorem graphCoefficientSequenceRes_τ₂ :
    (graphCoefficientSequenceRes f a b hs ht M).τ₂ = f.ihomPrecomp b.toRepRes M :=
  (rfl)

@[simp]
theorem graphCoefficientSequenceRes_τ₃ :
    (graphCoefficientSequenceRes f a b hs ht M).τ₃ = f.ihomPrecomp a.toRepRes M :=
  (rfl)

end ChangeOfGroup

/-- If the oriented chain sequence of a `G`-graph is short exact, so is its coefficient sequence
`0 ⟶ M ⟶ Homₖ(k[V], M) ⟶ Homₖ(k[E], M) ⟶ 0`, for every representation `M`. The underlying
sequence of `k`-modules splits because it ends in the free module `k`, so it stays exact under
`Homₖ(-, M)`. -/
theorem graphCoefficientSequence_shortExact {s t : E →[G] V}
    (h : (graphChainSequence k s t).ShortExact) (M : Rep.{u} k G) :
    (graphCoefficientSequence k s t M).ShortExact := by
  -- The chain sequence, read on underlying linear maps.
  let d : MonoidAlgebra k E →ₗ[k] MonoidAlgebra k V := (graphBoundary k s t).hom.toLinearMap
  let ε : MonoidAlgebra k V →ₗ[k] k := (MonoidAlgebra.basis V k).sumCoords
  have hε : ⇑(permutationAugmentation k G V).hom = ε :=
    funext (permutationAugmentation_apply k G V)
  have hexact : Function.Exact d ε := hε ▸ (Rep.exact_iff_function_exact _).1 h.exact
  have hinj : Function.Injective d := (Rep.mono_iff_injective _).1 h.mono_f
  have hsurj : Function.Surjective ε := hε ▸ (Rep.epi_iff_surjective _).1 h.epi_g
  -- The boundary has a `k`-linear retraction, since the augmentation has a section.
  obtain ⟨r, hr⟩ : ∃ r : MonoidAlgebra k V →ₗ[k] MonoidAlgebra k E, r ∘ₗ d = LinearMap.id :=
    ((hexact.split_tfae hinj hsurj).out 1 2).1
      (Module.projective_lifting_property ε LinearMap.id hsurj)
  refine
    { exact := (Rep.exact_iff_function_exact _).2 fun (ℓ : MonoidAlgebra k V →ₗ[k] M) ↦
        ⟨fun hℓ ↦ ?_, ?_⟩
      mono_f := (Rep.mono_iff_injective _).2 fun (m m' : M) hm ↦
        (LinearMap.ringLmapEquivSelf k k M).symm.injective <|
          LinearMap.lcomp_injective_of_surjective (S := k) (N := M) ε hsurj <|
            LinearMap.ext fun x ↦ ?_
      epi_g := (Rep.epi_iff_surjective _).2 fun (ℓ : MonoidAlgebra k E →ₗ[k] M) ↦
        ⟨ℓ ∘ₗ r, ?_⟩ }
  · -- A cochain killed by the boundary factors through the augmentation.
    have hd : LinearMap.lcomp k M d ℓ = 0 := LinearMap.ext fun x ↦
      (Rep.pre_app_hom_apply (graphBoundary k s t) M ℓ x).symm.trans
        (LinearMap.congr_fun hℓ x)
    obtain ⟨y, hy⟩ := (LinearMap.exact_lcomp_of_exact_of_surjective M hexact hsurj ℓ).1 hd
    refine ⟨y 1, LinearMap.ext fun x ↦ (constCochain_hom_apply k V M (y 1) x).trans ?_⟩
    rw [← map_smul, smul_eq_mul, mul_one]
    exact LinearMap.congr_fun hy x
  · rintro ⟨m, rfl⟩
    exact congrArg (fun F ↦ F.hom m) (graphCoefficientSequence k s t M).zero
  · -- Both constant cochains, evaluated at `x`, are `ε x • m` and `ε x • m'`.
    have := (constCochain_hom_apply k V M m x).symm.trans <|
      (LinearMap.congr_fun hm x).trans (constCochain_hom_apply k V M m' x)
    simp only [LinearMap.lcomp_apply, LinearMap.ringLmapEquivSelf_symm_apply,
      LinearMap.smulRight_apply, one_apply_eq_self]
    exact this
  · refine LinearMap.ext fun x ↦ (Rep.pre_app_hom_apply (graphBoundary k s t) M _ x).trans ?_
    exact congrArg ℓ (LinearMap.congr_fun hr x)

end TauCeti
