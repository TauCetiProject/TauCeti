/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.BundleMap
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

import TauCeti.Analysis.InnerProductSpace.CoreTransport

/-!
# Fibre metrics induced by bundle isomorphisms

Let `𝕜` be `ℝ` or `ℂ` (an `RCLike` field), `E` a vector bundle over `B` with normed fibres, `E'` a
vector bundle over `B` whose fibres are inner product spaces over `𝕜`, and
`G x : E x ≃L[𝕜] E' x` a family of continuous linear isomorphisms. The metric of `E'` induces the
fibre metric

`h_G(u, v) = ⟪G x u, G x v⟫`

on `E`, for which every `G x` is an isometry. For `E = E'` this is the metric `h(G ·, G ·)`
obtained from the metric `h` of `E` by a bundle automorphism `G`. More generally, a bundle
isomorphism `G` that is unitary from a Hermitian metric `h₁` on `E` to the metric `h₂` of `E'`
identifies `h₁` with the metric induced by `G` from `h₂`.

The fibres of `E` may already carry a norm, the instance metric when `E` is a Hermitian bundle,
which `h_G` does not induce. `TauCeti.WithInducedMetric G` is a copy of the fibres of `E`, with the
same topology, addition, scalar action and bundle structure, on which `h_G` is the inner product
(`TauCeti.WithInducedMetric.inner_toWithInducedMetric`). The copy unfolds to `E` definitionally,
and its norm is built so that its topology is that of `E` itself
(`InnerProductSpace.Core.toNormedAddCommGroupOfTopology`), as for Mathlib's Riemannian bundles
and `TauCeti.WithFiberMetric`. Mathlib's `InnerProductSpace.induced` gives the same inner product,
but with the uniform structure induced along `G x`, whose topology is not definitionally that of
`E x`, so the bundle structure of `E` would not transfer to it. The copy lets the spaces of
square-integrable sections and the realizations of operators on `E` be formed for the metric `h_G`
rather than the instance metric.

For real bundles of finite rank and `G` continuous on total spaces, the induced metric is also
the continuous Riemannian metric `TauCeti.inducedMetric`, and `TauCeti.WithFiberMetric` installs
it. That route goes through Mathlib's real Riemannian metrics and does not apply to complex
bundles with Hermitian metrics, the case this file is written for; here the field is any `RCLike`
field, the metric is defined for every family of isomorphisms, and continuity is asked only where
it is used.

The fibre maps `G x` are linear isometries from the copy onto `E'`
(`TauCeti.WithInducedMetric.linearIsometryEquiv`). When `G` and its inverse are continuous on total
spaces, they are bundle maps continuous in charts
(`TauCeti.WithInducedMetric.isContinuousBundleMap_linearIsometryEquiv` and
`TauCeti.WithInducedMetric.isContinuousBundleMap_linearIsometryEquiv_symm`), and when `G` is
continuous the fibre norm of the copy is continuous as soon as that of `E'` is
(`TauCeti.WithInducedMetric.continuousFiberNorm`). A map into the total space of `E` is continuous
exactly when it is continuous into that of the copy
(`TauCeti.WithInducedMetric.continuous_totalSpaceMk_toWithInducedMetric_iff`).

The construction of the copy, its topology and its fibre instances follows that of the Hermitian
direct sum `TauCeti.HermitianSum` (`TauCeti.Topology.VectorBundle.Riemannian.DirectSum`).

## Main definitions

* `TauCeti.WithInducedMetric G`: the fibres of `E` carrying the metric induced by `G` from `E'`.
* `TauCeti.WithInducedMetric.toWithInducedMetric`: the identity of a fibre of `E`, as a continuous
  linear equivalence onto the copy.
* `TauCeti.WithInducedMetric.linearIsometryEquiv`: the fibre map `G x`, as a linear isometric
  equivalence from the copy onto the fibre of `E'`.
* `Bundle.Trivialization.withInducedMetric`: a trivialization of `E`, as a trivialization of the
  copy.

## Main results

* `TauCeti.WithInducedMetric.inner_toWithInducedMetric`: the inner product of the copy is
  `⟪G x u, G x v⟫`.
* `TauCeti.WithInducedMetric.norm_toWithInducedMetric`: the norm of the copy is `‖G x u‖`.
* `TauCeti.WithInducedMetric.continuousFiberNorm`: the fibre norm of the copy is continuous when
  `G` and the fibre norm of `E'` are.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti

variable {B 𝕜 : Type*} [RCLike 𝕜] {E E' : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]

-- The copy must unfold to `E x` and its instances to those of `E`, so that the bundle structure
-- and the sections of `E` are those of the copy.
/-- The fibre at `x` of the bundle `E`, carrying the inner product `⟪G x u, G x v⟫` induced by
the isomorphisms `G x : E x ≃L[𝕜] E' x` from the metric of `E'`: a copy of `E x` with its topology,
addition and scalar action, on which this metric does not compete with any norm already present
on `E x`. -/
@[expose] def WithInducedMetric (_G : ∀ x, E x ≃L[𝕜] E' x) (x : B) : Type _ :=
  E x

namespace WithInducedMetric

variable (G : ∀ x, E x ≃L[𝕜] E' x)

/-! ### The fibres -/

section Fibre

instance (x : B) : AddCommGroup (WithInducedMetric G x) :=
  inferInstanceAs (AddCommGroup (E x))

instance (x : B) : Module 𝕜 (WithInducedMetric G x) :=
  inferInstanceAs (Module 𝕜 (E x))

/-- The topology of the fibre of `E`, from which the norm of the copy is built. -/
@[expose, reducible] def topologicalSpace (x : B) : TopologicalSpace (WithInducedMetric G x) :=
  inferInstanceAs (TopologicalSpace (E x))

attribute [local instance] topologicalSpace

/-- The fibres of the copy are topological groups for the topology of `E`. -/
theorem isTopologicalAddGroup (x : B) : IsTopologicalAddGroup (WithInducedMetric G x) :=
  inferInstanceAs (IsTopologicalAddGroup (E x))

/-- Multiplication by a scalar is continuous for the topology of `E`. -/
theorem continuousConstSMul (x : B) : ContinuousConstSMul 𝕜 (WithInducedMetric G x) :=
  inferInstanceAs (ContinuousConstSMul 𝕜 (E x))

attribute [local instance] isTopologicalAddGroup continuousConstSMul

/-- The fibre map `G x`, read on the copy: as the copy unfolds to `E x`, it is `G x` itself. -/
private def map (x : B) : WithInducedMetric G x →L[𝕜] E' x :=
  (G x : E x →L[𝕜] E' x)

/-- The inner product `⟪G x u, G x v⟫` induced by `G x`, as the core of an inner product on a
fibre of the copy. -/
@[instance_reducible] def innerCore (x : B) :
    InnerProductSpace.Core 𝕜 (WithInducedMetric G x) :=
  InnerProductSpace.toCore.comap (map G x).toLinearMap (G x).injective

/-- The inner product core is the inner product of the images under `G x`. -/
private theorem innerCore_inner (x : B) (u v : WithInducedMetric G x) :
    (innerCore G x).inner u v = ⟪map G x u, map G x v⟫_𝕜 :=
  InnerProductSpace.Core.comap_inner _ _ _ _ _

/-- The quadratic form of the inner product core is continuous at `0` for the topology of `E`. -/
theorem continuousAt_innerCore (x : B) :
    ContinuousAt (fun v : WithInducedMetric G x ↦ (innerCore G x).inner v v) 0 := by
  simp only [innerCore_inner]
  exact ((map G x).continuous.inner (map G x).continuous).continuousAt

/-- The unit ball of the inner product core is bounded for the topology of `E`, so the norm of the
core defines the topology of `E`. -/
theorem isVonNBounded_innerCore (x : B) :
    Bornology.IsVonNBounded 𝕜
      {v : WithInducedMetric G x | RCLike.re ((innerCore G x).inner v v) < 1} := by
  -- The set is the image of the unit ball of `E' x` under the inverse of `G x`.
  have hb := (NormedSpace.isVonNBounded_ball 𝕜 (E' x) 1).image
    ((G x).symm : E' x →L[𝕜] E x)
  refine hb.subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, innerCore_inner, inner_self_eq_norm_sq] at hv
  have hv' : ‖map G x v‖ < 1 := by nlinarith [norm_nonneg (map G x v)]
  exact (Set.mem_image _ _ _).2 ⟨map G x v, mem_ball_zero_iff.2 hv', (G x).symm_apply_apply v⟩

/-- The norm of the induced metric, whose topology is that of `E`. -/
instance (x : B) : NormedAddCommGroup (WithInducedMetric G x) :=
  (innerCore G x).toNormedAddCommGroupOfTopology (continuousAt_innerCore G x)
    (isVonNBounded_innerCore G x)

/-- The inner product `⟪G x u, G x v⟫` induced by `G x`. -/
instance (x : B) : InnerProductSpace 𝕜 (WithInducedMetric G x) :=
  .ofCoreOfTopology (innerCore G x) (continuousAt_innerCore G x) (isVonNBounded_innerCore G x)

/-- The fibres of the copy are finite-dimensional when those of `E` are. -/
instance [∀ x, FiniteDimensional 𝕜 (E x)] (x : B) : FiniteDimensional 𝕜 (WithInducedMetric G x) :=
  inferInstanceAs (FiniteDimensional 𝕜 (E x))

/-- The identity of the fibre `E x`, as a continuous linear equivalence onto the copy carrying the
metric induced by `G`. -/
def toWithInducedMetric (x : B) : E x ≃L[𝕜] WithInducedMetric G x :=
  ContinuousLinearEquiv.refl 𝕜 (E x)

-- Use these identities for explicit rewriting: simplifying away the transport loses the fibre
-- copy in inferred types and can prevent matching lemmas about its metric and norm.
/-- Transport to the copy preserves the underlying vector. -/
theorem toWithInducedMetric_apply (x : B) (v : E x) : toWithInducedMetric G x v = v :=
  (rfl)

/-- Transport back from the copy preserves the underlying vector. -/
theorem toWithInducedMetric_symm_apply (x : B) (v : WithInducedMetric G x) :
    (toWithInducedMetric G x).symm v = v :=
  (rfl)

/-- **The induced metric.** The inner product of the copy is `⟪G x u, G x v⟫`. -/
@[simp]
theorem inner_toWithInducedMetric (x : B) (u v : E x) :
    ⟪toWithInducedMetric G x u, toWithInducedMetric G x v⟫_𝕜 = ⟪G x u, G x v⟫_𝕜 := by
  calc
    _ = ⟪map G x (toWithInducedMetric G x u),
        map G x (toWithInducedMetric G x v)⟫_𝕜 := innerCore_inner G x _ _
    _ = _ := rfl

/-- The inner product of two vectors of the copy is the inner product of their images under
`G x`. -/
theorem inner_apply (x : B) (u v : WithInducedMetric G x) :
    ⟪u, v⟫_𝕜 =
      ⟪G x ((toWithInducedMetric G x).symm u), G x ((toWithInducedMetric G x).symm v)⟫_𝕜 := by
  calc
    _ = ⟪map G x u, map G x v⟫_𝕜 := innerCore_inner G x _ _
    _ = _ := rfl

/-- The norm of the copy is `‖G x u‖`. -/
@[simp]
theorem norm_toWithInducedMetric (x : B) (u : E x) : ‖toWithInducedMetric G x u‖ = ‖G x u‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), inner_toWithInducedMetric, inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The fibre map `G x`, as a linear isometric equivalence from the copy carrying the induced
metric onto the fibre of `E'`. -/
def linearIsometryEquiv (x : B) : WithInducedMetric G x ≃ₗᵢ[𝕜] E' x where
  toLinearEquiv := (toWithInducedMetric G x).symm.toLinearEquiv.trans (G x).toLinearEquiv
  norm_map' v := (norm_toWithInducedMetric G x v).symm

/-- The fibre map of the copy is `G x`, read on the underlying vector of `E x`. -/
theorem linearIsometryEquiv_apply (x : B) (v : WithInducedMetric G x) :
    linearIsometryEquiv G x v = G x ((toWithInducedMetric G x).symm v) :=
  (rfl)

/-- The fibre map of the copy sends the transport of `v` to `G x v`. -/
@[simp]
theorem linearIsometryEquiv_toWithInducedMetric (x : B) (v : E x) :
    linearIsometryEquiv G x (toWithInducedMetric G x v) = G x v :=
  (rfl)

/-- The inverse of the fibre map of the copy is the inverse of `G x`, transported to the copy. -/
@[simp]
theorem linearIsometryEquiv_symm_apply (x : B) (w : E' x) :
    (linearIsometryEquiv G x).symm w = toWithInducedMetric G x ((G x).symm w) :=
  (rfl)

end Fibre

/-! ### The bundle -/

section Bundle

variable [TopologicalSpace B] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] [TopologicalSpace (TotalSpace V E)]
  [TopologicalSpace (TotalSpace V' E')]

/-- The total space of the copy is the total space of `E`. -/
instance : TopologicalSpace (TotalSpace V (WithInducedMetric G)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace V E))

instance [FiberBundle V E] : FiberBundle V (WithInducedMetric G) :=
  inferInstanceAs (FiberBundle V E)

instance [FiberBundle V E] [VectorBundle 𝕜 V E] : VectorBundle 𝕜 V (WithInducedMetric G) :=
  inferInstanceAs (VectorBundle 𝕜 V E)

/-- A trivialization of `E`, as a trivialization of the copy carrying the metric induced by `G`:
both bundles have the same total space and the same topology. -/
def _root_.Bundle.Trivialization.withInducedMetric (e : Trivialization V (π V E)) :
    Trivialization V (π V (WithInducedMetric G)) :=
  e

omit [NormedSpace 𝕜 V] in
/-- The trivialization of the copy has the base set of the original trivialization. -/
@[simp]
theorem _root_.Bundle.Trivialization.baseSet_withInducedMetric (e : Trivialization V (π V E)) :
    (e.withInducedMetric G).baseSet = e.baseSet :=
  (rfl)

omit [NormedSpace 𝕜 V] in
/-- The trivialization of the copy has the source of the original trivialization: both bundles
have the same total space. -/
@[simp]
theorem _root_.Bundle.Trivialization.source_withInducedMetric (e : Trivialization V (π V E)) :
    (e.withInducedMetric G).source = e.source :=
  (rfl)

omit [NormedSpace 𝕜 V] in
/-- The trivialization of the copy reads a transported vector as the original trivialization reads
the vector. -/
@[simp]
theorem _root_.Bundle.Trivialization.withInducedMetric_apply (e : Trivialization V (π V E))
    (x : B) (v : E x) :
    e.withInducedMetric G ⟨x, toWithInducedMetric G x v⟩ = e ⟨x, v⟩ :=
  (rfl)

omit [NormedSpace 𝕜 V] in
/-- The inverse of the trivialization of the copy is the inverse of the original trivialization,
transported to the copy. -/
@[simp]
theorem _root_.Bundle.Trivialization.withInducedMetric_symm_apply (e : Trivialization V (π V E))
    (x : B) (w : V) :
    (e.withInducedMetric G).symm x w = toWithInducedMetric G x (e.symm x w) :=
  (rfl)

/-- The trivialization of the copy is linear when the original trivialization is. -/
instance (e : Trivialization V (π V E)) [e.IsLinear 𝕜] : (e.withInducedMetric G).IsLinear 𝕜 :=
  ⟨fun _ hx ↦ e.linear 𝕜 hx⟩

/-- The trivialization of the copy lies in its atlas when the original trivialization lies in the
atlas of `E`: both bundles have the same fibre bundle structure. -/
instance [FiberBundle V E] (e : Trivialization V (π V E)) [MemTrivializationAtlas e] :
    MemTrivializationAtlas (e.withInducedMetric G) :=
  ⟨MemTrivializationAtlas.out (e := e)⟩

omit [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- A map into the total space of `E` is continuous exactly when it is continuous into the total
space of the copy: both total spaces carry the same topology. -/
theorem continuous_totalSpaceMk_toWithInducedMetric_iff {X : Type*} [TopologicalSpace X]
    {p : X → B} {s : ∀ x, E (p x)} :
    Continuous (fun x ↦ TotalSpace.mk' V (E := WithInducedMetric G) (p x)
        (toWithInducedMetric G (p x) (s x))) ↔
      Continuous (fun x ↦ TotalSpace.mk' V (p x) (s x)) :=
  Iff.rfl

omit [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- The identity of total spaces, from the copy carrying the metric induced by `G` back to `E`, is
continuous: both total spaces carry the same topology. -/
theorem continuous_totalSpaceMk_toWithInducedMetric_symm :
    Continuous fun v : TotalSpace V (WithInducedMetric G) ↦
      TotalSpace.mk' V v.proj ((toWithInducedMetric G v.proj).symm v.snd) :=
  continuous_id

omit [TopologicalSpace B] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup V']
  [NormedSpace 𝕜 V'] in
/-- The fibre norm of the copy is continuous when `G` is continuous on total spaces and the fibre
norm of `E'` is continuous: it is `‖G x u‖`. -/
theorem continuousFiberNorm [ContinuousFiberNorm V' E']
    (hG : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V' z.proj (G z.proj z.snd)) :
    ContinuousFiberNorm V (WithInducedMetric G) :=
  ⟨((ContinuousFiberNorm.continuous_norm (F := V') (E := E')).comp hG).congr fun z ↦
    (norm_toWithInducedMetric G z.proj z.snd).symm⟩

variable [FiberBundle V E] [VectorBundle 𝕜 V E] [FiberBundle V' E'] [VectorBundle 𝕜 V' E']

/-- The fibre maps `G x`, read on the copy, form a bundle map continuous in charts over the
identity of the base when `G` is continuous on total spaces. -/
theorem isContinuousBundleMap_linearIsometryEquiv
    (hG : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V' z.proj (G z.proj z.snd)) :
    IsContinuousBundleMap 𝕜 V V' (E := WithInducedMetric G) id
      fun x ↦ (linearIsometryEquiv G x).toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous hG

/-- The inverses of the fibre maps `G x`, with values in the copy, form a bundle map continuous in
charts over the identity of the base when they are continuous on total spaces. -/
theorem isContinuousBundleMap_linearIsometryEquiv_symm
    (hG : Continuous fun z : TotalSpace V' E' ↦ TotalSpace.mk' V z.proj ((G z.proj).symm z.snd)) :
    IsContinuousBundleMap 𝕜 V' V (E' := WithInducedMetric G) id
      fun x ↦ (linearIsometryEquiv G x).symm.toLinearIsometry.toContinuousLinearMap :=
  isContinuousBundleMap_id_of_continuous hG

end Bundle

/-! ### Complex bundles as real bundles -/

section Complex

variable {E E' : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  (G : ∀ x, E x ≃L[ℂ] E' x) [TopologicalSpace B] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [TopologicalSpace (TotalSpace V E)] [FiberBundle V E]

-- The real structure of a fibre of the copy is the restriction of its complex structure
-- (`NormedSpace.complexToReal`), as for `E`.
/-- For complex bundles, the copy is a real vector bundle when `E` is. -/
instance [VectorBundle ℝ V E] : VectorBundle ℝ V (WithInducedMetric G) :=
  inferInstanceAs (VectorBundle ℝ V E)

end Complex

end WithInducedMetric

end TauCeti
