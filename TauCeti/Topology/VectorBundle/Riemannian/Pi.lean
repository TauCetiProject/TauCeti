/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Pi
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Orthogonal direct sums of finitely many Hermitian vector bundles

Let `𝕜` be `ℝ` or `ℂ` (an `RCLike` field) and `E i`, for `i` in a finite type `ι`, vector bundles
over `B` whose fibres are inner product spaces over `𝕜`. The fibres `∀ i, E i x` of their direct
sum (`VectorBundle.pi`) carry the sup norm of the product, not an inner product. This file defines
a copy `TauCeti.HermitianPi 𝕜 E` of the direct sum on whose fibres the inner product is the
orthogonal sum

`⟪v, w⟫ = ∑ i, ⟪v i, w i⟫`

(`TauCeti.HermitianPi.inner_apply`), so `‖v‖² = ∑ i, ‖v i‖²`
(`TauCeti.HermitianPi.norm_sq_apply`). It is the analogue for finite families of
`TauCeti.HermitianSum`, and is built in the same way: the copy unfolds to `fun x ↦ ∀ i, E i x`
definitionally, with the same addition, scalar actions, fibre topology, total-space topology and
vector-bundle structures, and the norm of a fibre is built so that its topology is the product
topology itself. `TauCeti.HermitianPi.toPi` is the identity of a fibre, as a linear equivalence
onto the product. The fibre norm of the copy is continuous when those of the `E i` are.

The bundle `Ω^even = ⊕ₖ Λ²ᵏ T*M` of forms of even degree is of this kind. The smooth structure, the
smoothness of the summed metric and the smooth sections of the copy are in
`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pi`.

## Main definitions

* `TauCeti.HermitianPi 𝕜 E`: the direct sum of a finite family of bundles with inner products over
  `𝕜` on their fibres, with the orthogonal sum of their metrics.
* `TauCeti.HermitianPi.toPi`: the identity of a fibre, onto `∀ i, E i x`.

## Main results

* `TauCeti.HermitianPi.inner_apply`, `TauCeti.HermitianPi.norm_sq_apply`: the fibre metric is the
  orthogonal sum.
-/

public section

noncomputable section

open Bundle
open scoped InnerProductSpace

namespace TauCeti

variable {B : Type*} {𝕜 : Type*} {ι : Type*} {E : ι → B → Type*}

-- The copy must unfold to `fun x ↦ ∀ i, E i x` and its instances to those of the direct sum, so
-- that the bundle structure and the smooth sections of the direct sum are those of the copy. The
-- field `𝕜` does not enter the type, only the norm and inner product of its fibres.
/-- The direct sum of a family of bundles `E i` whose fibres are inner product spaces over `𝕜`: a
copy of `fun x ↦ ∀ i, E i x` whose fibres carry, for a finite family, the orthogonal sum
`∑ i, ⟪v i, w i⟫` of the inner products of the summands, in place of the sup norm of the
product. -/
@[expose] def HermitianPi (_𝕜 : Type*) (E : ι → B → Type*) (x : B) : Type _ :=
  ∀ i, E i x

namespace HermitianPi

/-! ### The fibres -/

section Fibre

variable [∀ i x, NormedAddCommGroup (E i x)]

instance (x : B) : AddCommGroup (HermitianPi 𝕜 E x) :=
  inferInstanceAs (AddCommGroup (∀ i, E i x))

/-- The product topology on a fibre, from which the norm of the fibre is built. -/
@[expose, reducible] def topologicalSpace (x : B) : TopologicalSpace (HermitianPi 𝕜 E x) :=
  inferInstanceAs (TopologicalSpace (∀ i, E i x))

attribute [local instance] topologicalSpace

/-- The fibres are topological groups for the product topology. -/
theorem isTopologicalAddGroup (x : B) : IsTopologicalAddGroup (HermitianPi 𝕜 E x) :=
  inferInstanceAs (IsTopologicalAddGroup (∀ i, E i x))

variable [RCLike 𝕜] [∀ i x, InnerProductSpace 𝕜 (E i x)]

instance (x : B) : Module 𝕜 (HermitianPi 𝕜 E x) :=
  inferInstanceAs (Module 𝕜 (∀ i, E i x))

/-- Multiplication by a scalar is continuous for the product topology. -/
theorem continuousConstSMul (x : B) : ContinuousConstSMul 𝕜 (HermitianPi 𝕜 E x) :=
  inferInstanceAs (ContinuousConstSMul 𝕜 (∀ i, E i x))

attribute [local instance] isTopologicalAddGroup continuousConstSMul

/-- The identity of a fibre of `HermitianPi 𝕜 E`, as a linear equivalence onto the product
`∀ i, E i x`. -/
@[expose] def toPi (x : B) : HermitianPi 𝕜 E x ≃ₗ[𝕜] ∀ i, E i x :=
  LinearEquiv.refl 𝕜 (∀ i, E i x)

theorem toPi_apply (x : B) (v : HermitianPi 𝕜 E x) : toPi x v = v :=
  (rfl)

theorem toPi_symm_apply (x : B) (v : ∀ i, E i x) : (toPi (𝕜 := 𝕜) x).symm v = v :=
  (rfl)

variable [Fintype ι]

/-- The orthogonal sum `∑ i, ⟪v i, w i⟫` of the inner products of the summands, as the core of an
inner product on a fibre of `HermitianPi 𝕜 E`. -/
@[instance_reducible] def innerCore (x : B) :
    InnerProductSpace.Core 𝕜 (HermitianPi 𝕜 E x) where
  inner v w := ∑ i, ⟪toPi x v i, toPi x w i⟫_𝕜
  conj_inner_symm v w := by simp
  re_inner_nonneg v := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ ↦ inner_self_nonneg
  add_left u v w := by
    simp only [map_add, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
  smul_left u v c := by
    simp only [map_smul, Pi.smul_apply, inner_smul_left, Finset.mul_sum]
  definite v h := by
    have h' : ((∑ i, ‖toPi x v i‖ ^ 2 : ℝ) : 𝕜) = 0 := by
      rw [← h]
      simp [inner_self_eq_norm_sq_to_K]
    have h₀ : ∑ i, ‖toPi x v i‖ ^ 2 = 0 := by exact_mod_cast h'
    refine (toPi x).injective (funext fun i ↦ ?_)
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h₀ i (Finset.mem_univ i)

/-- The inner product core is the orthogonal sum of the inner products of the components. -/
private theorem innerCore_inner (x : B) (v w : HermitianPi 𝕜 E x) :
    (innerCore x).inner v w = ∑ i, ⟪toPi x v i, toPi x w i⟫_𝕜 :=
  (rfl)

/-- The quadratic form of the inner product core is continuous at `0` for the product
topology. -/
theorem continuousAt_innerCore (x : B) :
    ContinuousAt (fun v : HermitianPi 𝕜 E x ↦ (innerCore x).inner v v) 0 := by
  simp only [innerCore_inner]
  have h (i : ι) : Continuous fun v : HermitianPi 𝕜 E x ↦ toPi x v i := continuous_apply i
  exact (continuous_finsetSum _ fun i _ ↦ (h i).inner (h i)).continuousAt

/-- The unit ball of the inner product core is bounded for the product topology, so the norm of
the core defines the product topology. -/
theorem isVonNBounded_innerCore (x : B) :
    Bornology.IsVonNBounded 𝕜
      {v : HermitianPi 𝕜 E x | RCLike.re ((innerCore x).inner v v) < 1} := by
  -- The set lies in the unit ball of the sup norm of the product.
  refine (NormedSpace.isVonNBounded_ball 𝕜 (∀ i, E i x) 1).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, innerCore_inner, map_sum] at hv
  simp only [inner_self_eq_norm_sq] at hv
  refine (mem_ball_zero_iff (a := toPi x v)).2 ((pi_norm_lt_iff one_pos).2 fun i ↦ ?_)
  have hi := (Finset.single_le_sum (f := fun i ↦ ‖toPi x v i‖ ^ 2) (fun i _ ↦ sq_nonneg _)
    (Finset.mem_univ i)).trans_lt hv
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 hi

/-- The norm of the orthogonal sum, whose topology is the product topology. -/
instance (x : B) : NormedAddCommGroup (HermitianPi 𝕜 E x) :=
  (innerCore x).toNormedAddCommGroupOfTopology (continuousAt_innerCore x)
    (isVonNBounded_innerCore x)

/-- The inner product `∑ i, ⟪v i, w i⟫` of the orthogonal sum. -/
instance (x : B) : InnerProductSpace 𝕜 (HermitianPi 𝕜 E x) :=
  .ofCoreOfTopology (innerCore x) (continuousAt_innerCore x) (isVonNBounded_innerCore x)

/-- **The metric of `HermitianPi 𝕜 E` is the orthogonal sum** of the metrics of the `E i`. -/
@[simp]
theorem inner_apply (x : B) (v w : HermitianPi 𝕜 E x) :
    ⟪v, w⟫_𝕜 = ∑ i, ⟪toPi x v i, toPi x w i⟫_𝕜 :=
  (rfl)

/-- The squared norm of `v` in `HermitianPi 𝕜 E` is `∑ i, ‖v i‖²`. -/
theorem norm_sq_apply (x : B) (v : HermitianPi 𝕜 E x) :
    ‖v‖ ^ 2 = ∑ i, ‖toPi x v i‖ ^ 2 := by
  rw [← RCLike.ofReal_inj (K := 𝕜)]
  push_cast
  rw [← inner_self_eq_norm_sq_to_K, inner_apply]
  simp only [inner_self_eq_norm_sq_to_K]

end Fibre

/-! ### The bundle -/

section Bundle

variable [Fintype ι] [RCLike 𝕜] [∀ i x, NormedAddCommGroup (E i x)]
  [∀ i x, InnerProductSpace 𝕜 (E i x)] [TopologicalSpace B]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, TopologicalSpace (TotalSpace (V i) (E i))]

/-- The total space of `HermitianPi 𝕜 E` is that of the direct sum of the `E i`. -/
instance : TopologicalSpace (TotalSpace (∀ i, V i) (HermitianPi 𝕜 E)) :=
  inferInstanceAs (TopologicalSpace (TotalSpace (∀ i, V i) (fun x ↦ ∀ i, E i x)))

/-- The fibre norm of `HermitianPi 𝕜 E` is continuous when those of the `E i` are. -/
instance [∀ i, ContinuousFiberNorm (V i) (E i)] :
    ContinuousFiberNorm (∀ i, V i) (HermitianPi 𝕜 E) := by
  -- The fibre norm is `√(∑ i, ‖v i‖²)`, and the components depend continuously on the point of the
  -- total space, whose topology is that of the direct sum.
  have h (i : ι) : Continuous fun z : TotalSpace (∀ i, V i) (HermitianPi 𝕜 E) ↦
      ‖toPi z.proj z.snd i‖ :=
    (ContinuousFiberNorm.continuous_norm (F := V i) (E := E i)).comp
      (FiberBundle.Pi.continuous_component i)
  refine ⟨(continuous_finsetSum Finset.univ fun i _ ↦ (h i).pow 2).sqrt.congr fun z ↦ ?_⟩
  simp only [Pi.pow_apply]
  rw [← norm_sq_apply, Real.sqrt_sq (norm_nonneg _)]

variable [∀ i, FiberBundle (V i) (E i)]

instance : FiberBundle (∀ i, V i) (HermitianPi 𝕜 E) :=
  inferInstanceAs (FiberBundle (∀ i, V i) (fun x ↦ ∀ i, E i x))

instance [∀ i, NormedSpace 𝕜 (V i)] [∀ i, VectorBundle 𝕜 (V i) (E i)] :
    VectorBundle 𝕜 (∀ i, V i) (HermitianPi 𝕜 E) :=
  inferInstanceAs (VectorBundle 𝕜 (∀ i, V i) (fun x ↦ ∀ i, E i x))

end Bundle

/-! ### Complex bundles as real bundles -/

section Complex

variable [Fintype ι] [∀ i x, NormedAddCommGroup (E i x)] [∀ i x, InnerProductSpace ℂ (E i x)]
  [TopologicalSpace B] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace ℂ (V i)] [∀ i, TopologicalSpace (TotalSpace (V i) (E i))]
  [∀ i, FiberBundle (V i) (E i)]

-- The real structure of a fibre is the restriction of its complex structure
-- (`NormedSpace.complexToReal`), as for the summands; for `𝕜 = ℝ` the instance over `𝕜` is the
-- real one.
/-- For complex bundles, `HermitianPi ℂ E` is a real vector bundle when the `E i` are. -/
instance [∀ i, VectorBundle ℝ (V i) (E i)] : VectorBundle ℝ (∀ i, V i) (HermitianPi ℂ E) :=
  inferInstanceAs (VectorBundle ℝ (∀ i, V i) (fun x ↦ ∀ i, E i x))

end Complex

end HermitianPi

end TauCeti
