/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Intertwining partial operators through their resolvents

A domain-aware intertwiner of two partial operators intertwines their continuous
resolvents at every common resolvent point; if the two operators agree, it commutes with the
resolvent at every scalar. In particular, the resolvents of one operator commute with each other
(`LinearPMap.resolvent_comm`). Conversely, intertwining at just one common
resolvent point recovers both domain transport and the operator identity. Thus bounded
resolvents characterize an intertwining relation between possibly unbounded operators.

The forward direction also holds for a map `X` that is semilinear over a ring homomorphism `σ`
and carries the graph of `A` into that of `B`: it carries the resolvent of `A` at `z` to that of
`B` at `σ z`. If `X` is a homeomorphism and `A` and `B` correspond under it, then it also carries
inverses of `z • I - A` to inverses of `σ z • I - B`
(`LinearPMap.IsResolventAt.map_continuousLinearEquiv`). So `σ z` is a resolvent point of `B` exactly
when `z` is one of `A` (`LinearPMap.map_mem_continuousResolventSet_iff`), and `X` carries the
resolvent of `A` at `z` to that of `B` at `σ z` for every scalar `z`
(`LinearPMap.resolvent_map_continuousLinearEquiv_apply`).

The statements first use arbitrary inverse witnesses `LinearPMap.IsResolventAt` and
then specialize to the chosen resolvents. They apply between different topological
modules over a ring, without completeness, closedness, or self-adjointness assumptions.

## References

K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Sections 1.1 and 2.2;
K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
Section IV.1. The inverse identities are those of `LinearPMap.IsResolventAt`.
-/

public section

namespace LinearPMap

section Semilinear

variable {𝕜 𝕜' E F 𝓕 : Type*} [Ring 𝕜] [Ring 𝕜'] {σ : 𝕜 →+* 𝕜'}
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜' F]
  [FunLike 𝓕 E F] [SemilinearMapClass 𝓕 σ E F]
  {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜'] F} {z : 𝕜}

/-- A `σ`-semilinear map that carries the graph of `A` into the graph of `B` carries an inverse
of `z • I - A` to an inverse of `σ z • I - B`. -/
theorem IsResolventAt.apply_map_eq {R : E →L[𝕜] E} {S : F →L[𝕜'] F} (hR : A.IsResolventAt z R)
    (hS : B.IsResolventAt (σ z) S) (X : 𝓕) (hX : ∀ p ∈ A.graph, (X p.1, X p.2) ∈ B.graph) (y : E) :
    S (X y) = X (R y) := by
  have h : S (σ z • X (R y) - X (z • R y - y)) = X (R y) :=
    (isResolventAt_iff_forall_mem_graph.1 hS).2 _
      (hX _ ((isResolventAt_iff_forall_mem_graph.1 hR).1 y))
  rwa [_root_.map_sub X, MulActionSemiHomClass.map_smulₛₗ X, sub_sub_cancel] at h

/-- A `σ`-semilinear map `X` that carries the graph of `A` into the graph of `B` carries the
resolvent of `A` at `z` to the resolvent of `B` at `σ z`: `R_B(σ z) X = X R_A(z)`. For an antilinear
`X` the spectral parameter is conjugated. -/
theorem resolvent_map_apply_of_forall_mem_graph (X : 𝓕)
    (hX : ∀ p ∈ A.graph, (X p.1, X p.2) ∈ B.graph) (hz : z ∈ A.continuousResolventSet)
    (hz' : σ z ∈ B.continuousResolventSet) (x : E) :
    B.resolvent (σ z) (X x) = X (A.resolvent z x) :=
  (isResolventAt_resolvent hz).apply_map_eq (isResolventAt_resolvent hz') X hX x

/-- Let `e` be a `σ`-semilinear homeomorphism under which the graphs of `A` and `B` correspond. If
`R` inverts `z • I - A`, then `e R e⁻¹` inverts `σ z • I - B`. -/
theorem IsResolventAt.map_continuousLinearEquiv {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] {R : E →L[𝕜] E} (hR : A.IsResolventAt z R) (e : E ≃SL[σ] F)
    (he : ∀ p, (e p.1, e p.2) ∈ B.graph ↔ p ∈ A.graph) :
    B.IsResolventAt (σ z)
      ((e : E →SL[σ] F).comp (R.comp (e.symm : F →SL[σ'] E))) := by
  rw [isResolventAt_iff_forall_mem_graph] at hR ⊢
  refine ⟨fun y ↦ ?_, fun p hp ↦ ?_⟩
  · simpa using (he _).2 (hR.1 (e.symm y))
  · simpa using congrArg e (hR.2 (e.symm p.1, e.symm p.2) ((he _).1 (by simpa using hp)))

/-- Let `e` be a `σ`-semilinear homeomorphism under which the graphs of `A` and `B` correspond.
Then `σ z` is a resolvent point of `B` exactly when `z` is a resolvent point of `A`. -/
theorem map_mem_continuousResolventSet_iff {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] (e : E ≃SL[σ] F) (he : ∀ p, (e p.1, e p.2) ∈ B.graph ↔ p ∈ A.graph) :
    σ z ∈ B.continuousResolventSet ↔ z ∈ A.continuousResolventSet := by
  refine ⟨fun hz ↦ ?_, fun hz ↦
    ((isResolventAt_resolvent hz).map_continuousLinearEquiv e he).mem_continuousResolventSet⟩
  have h := (isResolventAt_resolvent hz).map_continuousLinearEquiv e.symm (B := A) fun p ↦ by
    simp [← he]
  rw [RingHomInvPair.comp_apply_eq] at h
  exact h.mem_continuousResolventSet

/-- Let `e` be a `σ`-semilinear homeomorphism under which the graphs of `A` and `B` correspond.
Then `e` carries the resolvent of `A` at `z` to the resolvent of `B` at `σ z`. This holds at every
scalar: off the resolvent set both sides are `0`. -/
theorem resolvent_map_continuousLinearEquiv_apply {σ' : 𝕜' →+* 𝕜} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] (e : E ≃SL[σ] F) (he : ∀ p, (e p.1, e p.2) ∈ B.graph ↔ p ∈ A.graph)
    (z : 𝕜) (x : E) : B.resolvent (σ z) (e x) = e (A.resolvent z x) := by
  by_cases hz : z ∈ A.continuousResolventSet
  · exact resolvent_map_apply_of_forall_mem_graph e (fun p ↦ (he p).2) hz
      ((map_mem_continuousResolventSet_iff e he).2 hz) x
  · rw [resolvent_of_notMem_continuousResolventSet hz, resolvent_of_notMem_continuousResolventSet
      (mt (map_mem_continuousResolventSet_iff e he).1 hz), _root_.zero_apply, _root_.zero_apply,
      _root_.map_zero]

end Semilinear

variable {𝕜 E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
  {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F} {X : E →L[𝕜] F} {z : 𝕜}
  {R : E →L[𝕜] E} {S : F →L[𝕜] F}

/-- Intertwining partial operators passes through continuous inverses of their shifts. -/
theorem Intertwines.comp_eq_of_isResolventAt
    (h : A.Intertwines B X) (hR : A.IsResolventAt z R) (hS : B.IsResolventAt z S) :
    X ∘L R = S ∘L X := by
  ext y
  exact (hR.apply_map_eq (σ := RingHom.id 𝕜) hS X
    (intertwines_iff_forall_mem_graph.1 h) y).symm

/-- Intertwining two continuous inverses at the same parameter recovers the full
domain-aware intertwining relation of the partial operators. -/
theorem intertwines_of_comp_eq_of_isResolventAt
    (hR : A.IsResolventAt z R) (hS : B.IsResolventAt z S) (h : X ∘L R = S ∘L X) :
    A.Intertwines B X := by
  have hpoint (y : E) : X (R y) = S (X y) := by
    simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h y
  have hrecover (x : A.domain) : S (X (z • (x : E) - A x)) = X x := by
    rw [← hpoint, hR.apply_smul_sub x]
  have hmem (x : A.domain) : X x ∈ B.domain :=
    hrecover x ▸ hS.mem_domain (X (z • (x : E) - A x))
  refine ⟨hmem, fun x => ?_⟩
  have hright := hS.smul_sub_apply (X (z • (x : E) - A x))
  have hx : (⟨S (X (z • (x : E) - A x)), hS.mem_domain _⟩ : B.domain) =
      ⟨X x, hmem x⟩ := Subtype.ext (hrecover x)
  rw [hx, hrecover x, X.map_sub, X.map_smul] at hright
  exact (sub_right_inj.mp hright).symm

/-- At a common resolvent point, intertwining the operators is equivalent to
intertwining their bounded resolvents. A single such point suffices. -/
theorem intertwines_iff_comp_resolvent_eq
    (hA : z ∈ A.continuousResolventSet) (hB : z ∈ B.continuousResolventSet) :
    A.Intertwines B X ↔ X ∘L A.resolvent z = B.resolvent z ∘L X :=
  ⟨fun h => h.comp_eq_of_isResolventAt (LinearPMap.isResolventAt_resolvent hA)
      (LinearPMap.isResolventAt_resolvent hB),
    LinearPMap.intertwines_of_comp_eq_of_isResolventAt
      (LinearPMap.isResolventAt_resolvent hA) (LinearPMap.isResolventAt_resolvent hB)⟩

/-- A continuous endomorphism intertwining a partial operator with itself commutes with its
resolvent at every scalar: off the resolvent set the resolvent is `0`. -/
theorem Intertwines.commute_resolvent {X : E →L[𝕜] E} (h : A.Intertwines A X) (z : 𝕜) :
    Commute X (A.resolvent z) := by
  by_cases hz : z ∈ A.continuousResolventSet
  · simpa only [Commute, SemiconjBy, ContinuousLinearMap.mul_def] using
      h.comp_eq_of_isResolventAt (isResolventAt_resolvent hz) (isResolventAt_resolvent hz)
  · rw [resolvent_of_notMem_continuousResolventSet hz]
    exact Commute.zero_right X

/-- Resolvents at any two scalars commute: the resolvent at one scalar intertwines the operator with
itself. -/
theorem resolvent_comm (A : E →ₗ.[𝕜] E) (lambda mu : 𝕜) :
    A.resolvent lambda ∘L A.resolvent mu = A.resolvent mu ∘L A.resolvent lambda := by
  have h : A.Intertwines A (A.resolvent lambda) :=
    ⟨fun x ↦ A.resolvent_mem_domain lambda x, A.resolvent_apply_comm lambda⟩
  simpa only [ContinuousLinearMap.mul_def] using (h.commute_resolvent mu).eq

/-- At one actual resolvent point, a continuous endomorphism intertwines a partial
operator with itself exactly when it commutes with that resolvent. -/
theorem intertwines_self_iff_commute_resolvent {X : E →L[𝕜] E}
    (hz : z ∈ A.continuousResolventSet) : A.Intertwines A X ↔ Commute X (A.resolvent z) :=
  ⟨fun h => h.commute_resolvent z, fun h =>
    intertwines_of_comp_eq_of_isResolventAt (isResolventAt_resolvent hz)
      (isResolventAt_resolvent hz) (by simpa only [ContinuousLinearMap.mul_def] using h.eq)⟩

end LinearPMap
