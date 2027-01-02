/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The fibres of a vector bundle carrying a chosen metric

A continuous Riemannian metric `g` on a real vector bundle `E` is data, and the fibres `E b` may
already carry a norm that `g` does not induce: for instance the fibres of the bundle of
alternating forms on a Riemannian manifold carry the operator norm, while their natural metric
is the Gram inner product. Installing `g` as an inner product on `E b` would give two
non-defeq norms on one type.

`TauCeti.WithFiberMetric g` is instead a copy of the fibres of `E`, with the same topology,
addition, scalar action and bundle structure, on which `g` is the inner product, through
Mathlib's `RiemannianBundle` mechanism. The metric `g` selects the inner product instance on
the copy. The underlying type `WithFiberMetric g b` unfolds to `E b` definitionally, whatever
the metric. The bundle trivializations give continuity of addition and scalar multiplication
on the copied fibres. With the `Bundle` scope open, the copy is a continuous Riemannian bundle
and its fibre norm is continuous. This lets us form spaces of square-integrable sections
using the metric `g`. The identity
`TauCeti.WithFiberMetric.toWithFiberMetric` transports vectors of `E` to the copy.

## Main definitions

* `TauCeti.WithFiberMetric g`: the fibres of `E` carrying the inner product `g`.
* `TauCeti.WithFiberMetric.toWithFiberMetric`: the identity of a fibre of `E`, as a continuous
  linear equivalence onto the copy.
* `Bundle.Trivialization.withFiberMetric`: a trivialization of `E`, as a trivialization of the
  copy.
* `TauCeti.WithFiberMetric.metricChange`: the identity of a fibre, as a continuous linear
  equivalence from the copy carrying a metric `g` to the copy carrying a metric `h`.

## Main results

* `TauCeti.WithFiberMetric.inner_toWithFiberMetric`: the inner product of the copy is `g`.
* `TauCeti.WithFiberMetric.isInducing_totalSpaceMk_toWithFiberMetric_symm`: the identity of total
  spaces back to `E` induces the topology of the copy, so it is a bundle isomorphism over the
  identity of the base.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

-- The copy must unfold to `E b` and its instances to those of `E`, so that sections of `E` are
-- sections of the copy and the inner product of the copy computes as `g`.
/-- The fibre at `b` of the vector bundle `E`, carrying the inner product of the continuous
Riemannian metric `g`: a copy of `E b` with its topology, addition and scalar action, on which
`g` does not compete with any norm already present on `E b`. -/
@[expose] def WithFiberMetric (_g : ContinuousRiemannianMetric F E) (b : B) : Type _ :=
  E b

namespace WithFiberMetric

variable (g : ContinuousRiemannianMetric F E)

instance (b : B) : TopologicalSpace (WithFiberMetric g b) :=
  inferInstanceAs (TopologicalSpace (E b))

instance (b : B) : AddCommGroup (WithFiberMetric g b) :=
  inferInstanceAs (AddCommGroup (E b))

instance (b : B) : Module ℝ (WithFiberMetric g b) :=
  inferInstanceAs (Module ℝ (E b))

/-- The fibres of the copy are finite-dimensional when those of `E` are. -/
instance instFiniteDimensional [∀ b, FiniteDimensional ℝ (E b)] (b : B) :
    FiniteDimensional ℝ (WithFiberMetric g b) :=
  inferInstanceAs (FiniteDimensional ℝ (E b))

/-- The total space of the copy is the total space of `E`. -/
instance : TopologicalSpace (TotalSpace F (WithFiberMetric g)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace F E))

instance : FiberBundle F (WithFiberMetric g) :=
  inferInstanceAs (FiberBundle F E)

instance : VectorBundle ℝ F (WithFiberMetric g) :=
  inferInstanceAs (VectorBundle ℝ F E)

/-- Addition and negation on the copied fibre are continuous in the bundle topology. -/
instance (b : B) : IsTopologicalAddGroup (WithFiberMetric g b) :=
  VectorBundle.isTopologicalAddGroup ℝ F (WithFiberMetric g) b

-- Give instance search a direct route to the class used by `RiemannianBundle` to construct
-- the fibre norm. Going through the general scalar action instance can time out on Hom bundles.
/-- Multiplication by a fixed real scalar is continuous on the copied fibre. -/
instance (b : B) : ContinuousConstSMul ℝ (WithFiberMetric g b) :=
  have := VectorBundle.continuousSMul ℝ F (WithFiberMetric g) b
  ContinuousSMul.continuousConstSMul

/-- The inner product on the fibres of the copy is `g`. -/
instance : RiemannianBundle (WithFiberMetric g) :=
  ⟨g.toRiemannianMetric⟩

/-- The inner product of the copy carrying `g` is `g`. -/
theorem inner_eq (b : B) (u v : WithFiberMetric g b) : ⟪u, v⟫_ℝ = g.inner b u v :=
  -- The inner product from `RiemannianBundle` is defined by the chosen metric.
  (rfl)

/-- The metric `g` varies continuously, so the copy is a continuous Riemannian bundle. -/
instance : IsContinuousRiemannianBundle F (WithFiberMetric g) :=
  ⟨⟨g.inner, g.continuous, inner_eq g⟩⟩

/-- The identity of the fibre `E b`, as a continuous linear equivalence onto the copy carrying
the metric `g`. -/
def toWithFiberMetric (b : B) : E b ≃L[ℝ] WithFiberMetric g b :=
  ContinuousLinearEquiv.refl ℝ (E b)

-- Use these identities for explicit rewriting: simplifying away the transport loses the
-- fibre copy in inferred types and can prevent matching lemmas about its metric and norm.
/-- Transport to the fibre carrying `g` preserves the underlying vector. -/
theorem toWithFiberMetric_apply (b : B) (v : E b) :
    toWithFiberMetric g b v = v :=
  (rfl)

/-- Transport back from the fibre carrying `g` preserves the underlying vector. -/
theorem toWithFiberMetric_symm_apply (b : B) (v : WithFiberMetric g b) :
    (toWithFiberMetric g b).symm v = v :=
  (rfl)

/-- The inner product of the copy is the metric `g`. -/
@[simp]
theorem inner_toWithFiberMetric (b : B) (v w : E b) :
    ⟪toWithFiberMetric g b v, toWithFiberMetric g b w⟫_ℝ = g.inner b v w := by
  rw [inner_eq, toWithFiberMetric_apply, toWithFiberMetric_apply]

/-- A trivialization of `E`, as a trivialization of the copy carrying `g`: both bundles have the
same total space and the same topology. -/
def _root_.Bundle.Trivialization.withFiberMetric (e : Trivialization F (π F E)) :
    Trivialization F (π F (WithFiberMetric g)) :=
  e

/-- The trivialization of the copy has the base set of the original trivialization. -/
@[simp]
theorem _root_.Bundle.Trivialization.baseSet_withFiberMetric (e : Trivialization F (π F E)) :
    (e.withFiberMetric g).baseSet = e.baseSet :=
  (rfl)

/-- The trivialization of the copy has the source of the original trivialization: both bundles
have the same total space. -/
@[simp]
theorem _root_.Bundle.Trivialization.source_withFiberMetric (e : Trivialization F (π F E)) :
    (e.withFiberMetric g).source = e.source :=
  (rfl)

/-- The trivialization of the copy reads a transported vector as the original trivialization reads
the vector. -/
@[simp]
theorem _root_.Bundle.Trivialization.withFiberMetric_apply (e : Trivialization F (π F E)) (b : B)
    (v : E b) :
    e.withFiberMetric g ⟨b, toWithFiberMetric g b v⟩ = e ⟨b, v⟩ :=
  (rfl)

/-- The inverse of the trivialization of the copy is the inverse of the original trivialization,
transported to the copy. -/
@[simp]
theorem _root_.Bundle.Trivialization.withFiberMetric_symm_apply (e : Trivialization F (π F E))
    (b : B) (w : F) :
    (e.withFiberMetric g).symm b w = toWithFiberMetric g b (e.symm b w) :=
  (rfl)

/-- The trivialization of the copy is linear when the original trivialization is. -/
instance (e : Trivialization F (π F E)) [e.IsLinear ℝ] : (e.withFiberMetric g).IsLinear ℝ :=
  ⟨fun _ hb ↦ e.linear ℝ hb⟩

/-- The trivialization of the copy lies in its atlas when the original trivialization lies in the
atlas of `E`: both bundles have the same fibre bundle structure. -/
instance (e : Trivialization F (π F E)) [MemTrivializationAtlas e] :
    MemTrivializationAtlas (e.withFiberMetric g) :=
  ⟨MemTrivializationAtlas.out (e := e)⟩

/-- A map into the total space of `E` is continuous exactly when it is continuous into the total
space of the copy: both total spaces carry the same topology. -/
theorem continuous_totalSpaceMk_toWithFiberMetric_iff {X : Type*} [TopologicalSpace X]
    {p : X → B} {s : ∀ x, E (p x)} :
    Continuous (fun x ↦ TotalSpace.mk' F (E := WithFiberMetric g) (p x)
        (toWithFiberMetric g (p x) (s x))) ↔
      Continuous (fun x ↦ TotalSpace.mk' F (p x) (s x)) :=
  Iff.rfl

/-- The identity of total spaces, from the copy carrying `g` back to `E`, is continuous: both total
spaces carry the same topology. -/
theorem continuous_totalSpaceMk_toWithFiberMetric_symm :
    Continuous fun v : TotalSpace F (WithFiberMetric g) ↦
      TotalSpace.mk' F v.proj ((toWithFiberMetric g v.proj).symm v.snd) :=
  continuous_id

/-- The identity of total spaces, from the copy carrying `g` back to `E`, induces the topology of
the copy: both total spaces carry the same topology. With
`TauCeti.totalSpaceHomeomorphOfContinuousLinearEquiv` this presents the copy as a bundle
isomorphic to `E` over the identity of the base. -/
theorem isInducing_totalSpaceMk_toWithFiberMetric_symm :
    Topology.IsInducing fun v : TotalSpace F (WithFiberMetric g) ↦
      TotalSpace.mk' F v.proj ((toWithFiberMetric g v.proj).symm v.snd) :=
  .id

variable (h h' : ContinuousRiemannianMetric F E)

/-- The **change of metric** on the fibre over `b`: the identity of `E b`, as a continuous linear
equivalence from the copy carrying `g` to the copy carrying `h`. It is not an isometry unless
`g = h` on the fibre. -/
def metricChange (b : B) : WithFiberMetric g b ≃L[ℝ] WithFiberMetric h b :=
  ContinuousLinearEquiv.refl ℝ (E b)

-- Not a simp lemma, like `toWithFiberMetric_apply`: simplifying away the change of metric loses
-- the target copy in inferred types and can prevent matching lemmas about its metric.
/-- The change of metric preserves the underlying vector. -/
theorem metricChange_apply (b : B) (v : WithFiberMetric g b) : metricChange g h b v = v :=
  (rfl)

/-- The inverse of the change of metric from `g` to `h` is the change of metric from `h` to `g`. -/
@[simp]
theorem metricChange_symm (b : B) : (metricChange g h b).symm = metricChange h g b :=
  (rfl)

/-- Changing the metric from `g` to itself is the identity. -/
@[simp]
theorem metricChange_self (b : B) :
    metricChange g g b = ContinuousLinearEquiv.refl ℝ (WithFiberMetric g b) :=
  (rfl)

/-- Changing the metric from `g` to `h` and then to `h'` is changing it from `g` to `h'`. -/
@[simp]
theorem metricChange_trans (b : B) :
    (metricChange g h b).trans (metricChange h h' b) = metricChange g h' b :=
  (rfl)

/-- The `h`-inner product of the images under the change of metric is the `h`-inner product of
the vectors. -/
@[simp]
theorem inner_metricChange (b : B) (u v : WithFiberMetric g b) :
    ⟪metricChange g h b u, metricChange g h b v⟫_ℝ = h.inner b u v := by
  rw [inner_eq, metricChange_apply, metricChange_apply]

/-- Read in the common coordinates of the two copies, the change of metric is the identity of the
model fibre near each point. -/
theorem continuousAt_inCoordinates_metricChange (x₀ : B) :
    ContinuousAt (fun x ↦ ContinuousLinearMap.inCoordinates F (WithFiberMetric g) F
      (WithFiberMetric h) x₀ x x₀ x
      (metricChange g h x : WithFiberMetric g x →L[ℝ] WithFiberMetric h x)) x₀ := by
  refine continuousAt_const (y := ContinuousLinearMap.id ℝ F) |>.congr ?_
  filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E x₀)] with x hx
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe, metricChange_apply,
    ContinuousLinearMap.id_apply]
  exact ((trivializationAt F E x₀).continuousLinearMapAt_symmL (R := ℝ) hx v).symm

end WithFiberMetric

end TauCeti
