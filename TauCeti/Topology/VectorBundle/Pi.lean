/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.FiberBundle.Pi

/-!
# The direct sum of finitely many vector bundles

For finitely many vector bundles `E i → B` with model fibres `F i` over a common base, the
fibrewise product `fun b ↦ ∀ i, E i b` (`FiberBundle.pi`) is a vector bundle with model fibre
`∀ i, F i` (`VectorBundle.pi`): the products of linear trivializations are linear
(`Bundle.Trivialization.pi.isLinear`), and their coordinate changes act componentwise
(`Bundle.Trivialization.coordChangeL_pi`). For two summands this is Mathlib's Whitney sum
`VectorBundle.prod`, which the construction follows.
-/

public section

noncomputable section

open Bundle Set

variable (𝕜 : Type*) {B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {ι : Type*}
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {E : ι → B → Type*} [∀ i, TopologicalSpace (TotalSpace (F i) (E i))]
  [∀ i b, AddCommMonoid (E i b)] [∀ i b, Module 𝕜 (E i b)]

namespace Bundle.Trivialization

variable (e e' : ∀ i, Trivialization (F i) (π (F i) (E i)))

section Finite

variable [Finite ι]

/-- The trivialization of a direct sum of vector bundles built from linear trivializations of the
summands is linear. -/
instance pi.isLinear [∀ i, (e i).IsLinear 𝕜] : (Trivialization.pi e).IsLinear 𝕜 where
  linear _ hb := (LinearMap.pi fun i ↦ ((e i).linear 𝕜 ((mem_pi_baseSet e).1 hb i)).mk' _ ∘ₗ
    LinearMap.proj i).isLinear

/-- The coordinate changes between trivializations of a direct sum of vector bundles act
componentwise, by the coordinate changes of the summands. -/
@[simp]
theorem coordChangeL_pi_apply [∀ i, (e i).IsLinear 𝕜] [∀ i, (e' i).IsLinear 𝕜] {b : B}
    (hb : (∀ i, b ∈ (e i).baseSet) ∧ ∀ i, b ∈ (e' i).baseSet) (v : ∀ i, F i) :
    (Trivialization.pi e).coordChangeL 𝕜 (Trivialization.pi e') b v =
      fun i ↦ (e i).coordChangeL 𝕜 (e' i) b (v i) := by
  rw [coordChangeL_apply' _ _ ⟨(mem_pi_baseSet e).2 hb.1, (mem_pi_baseSet e').2 hb.2⟩]
  funext i
  rw [coordChangeL_apply _ _ ⟨hb.1 i, hb.2 i⟩]
  -- Both sides read `e' i` at the point `⟨b, (e i).symm b (v i)⟩` of the total space of `E i`.
  rfl

end Finite

/-- **The coordinate changes of a direct sum of vector bundles**, as continuous linear maps: the sum
over the summands of the coordinate change of each, inserted between the projection onto that
summand and the inclusion of it. -/
theorem coordChangeL_pi [Fintype ι] [DecidableEq ι] [∀ i, (e i).IsLinear 𝕜]
    [∀ i, (e' i).IsLinear 𝕜] {b : B}
    (hb : b ∈ (Trivialization.pi e).baseSet ∩ (Trivialization.pi e').baseSet) :
    ((Trivialization.pi e).coordChangeL 𝕜 (Trivialization.pi e') b :
        (∀ i, F i) →L[𝕜] ∀ i, F i) =
      ∑ i, ContinuousLinearMap.single 𝕜 F i ∘L
        ((e i).coordChangeL 𝕜 (e' i) b : F i →L[𝕜] F i) ∘L ContinuousLinearMap.proj i := by
  ext v j
  rw [ContinuousLinearEquiv.coe_coe, coordChangeL_pi_apply 𝕜 e e'
    ⟨(mem_pi_baseSet e).1 hb.1, (mem_pi_baseSet e').1 hb.2⟩]
  simp

end Bundle.Trivialization

open Trivialization

variable [∀ i b, TopologicalSpace (E i b)] [∀ i, FiberBundle (F i) (E i)]

namespace Bundle.Trivialization

variable {𝕜} {e : ∀ i, Trivialization (F i) (π (F i) (E i))}

/-- The trivialization of a direct sum of vector bundles reads each component through the
continuous linear equivalence of the trivialization of its summand. -/
theorem pi_apply' [Finite ι] [∀ i, (e i).IsLinear 𝕜] {x : B} (hx : ∀ i, x ∈ (e i).baseSet)
    (v : ∀ i, E i x) :
    Trivialization.pi e ⟨x, v⟩ =
      (x, fun i ↦ (e i).continuousLinearEquivAt 𝕜 x (hx i) (v i)) :=
  rfl

/-- The continuous linear equivalence of the trivialization of a direct sum of vector bundles at a
point is the product of those of the summands. -/
@[simp]
theorem continuousLinearEquivAt_pi [Fintype ι] [∀ i, (e i).IsLinear 𝕜] {x : B}
    (hx : x ∈ (Trivialization.pi e).baseSet) :
    (Trivialization.pi e).continuousLinearEquivAt 𝕜 x hx =
      ContinuousLinearEquiv.piCongrRight fun i ↦
        (e i).continuousLinearEquivAt 𝕜 x ((mem_pi_baseSet e).1 hx i) := by
  ext v : 2
  -- Both sides read `e i` at the point `⟨x, v i⟩` of the total space of `E i`.
  rfl

end Bundle.Trivialization

/-- **The direct sum of finitely many vector bundles is a vector bundle**: its trivializations are
products of linear trivializations of the summands, and its coordinate changes are continuous
because those of the summands are. -/
instance VectorBundle.pi [Fintype ι] [∀ i, VectorBundle 𝕜 (F i) (E i)] :
    VectorBundle 𝕜 (∀ i, F i) (fun b ↦ ∀ i, E i b) where
  trivialization_linear' := by
    rintro _ ⟨e, he, rfl⟩
    infer_instance
  continuousOn_coordChange' := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    classical
    refine (continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.clm_comp
      (((continuousOn_coordChange 𝕜 (e i) (e' i)).mono
        fun b (hb : b ∈ (Trivialization.pi e).baseSet ∩ (Trivialization.pi e').baseSet) ↦
          ⟨(mem_pi_baseSet e).1 hb.1 i, (mem_pi_baseSet e').1 hb.2 i⟩).clm_comp
          continuousOn_const)).congr fun b hb ↦ coordChangeL_pi 𝕜 e e' hb
