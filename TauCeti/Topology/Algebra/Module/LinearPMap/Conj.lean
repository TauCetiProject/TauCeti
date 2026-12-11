/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.Conj
public import TauCeti.Topology.Algebra.Module.LinearPMap.ArrowCongr
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining

/-!
# Conjugating a partial linear map by a continuous linear equivalence

For a continuous linear equivalence `e : E ≃L[R] F`, the conjugate `A.conj e = e A e⁻¹` of a
partial linear map `A` on `E` (see `TauCeti.LinearAlgebra.LinearPMap.Conj`) has as graph the
preimage of the graph of `A` under the homeomorphism `e⁻¹ × e⁻¹`. Every notion defined through
the closure of the graph therefore passes through conjugation: closedness, closability, the
closure, density of the domain and graph cores. These are the case `a = c` of the corresponding
results for transports `c T a⁻¹` in `TauCeti.Topology.Algebra.Module.LinearPMap.ArrowCongr`.
Taking `e⁻¹` instead of `e` gives the pullback `e⁻¹ A e` of a partial map on `F` along `e`.
Resolvents and spectra of conjugates are in
`TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj`.

Conjugation is characterised by intertwining: `A.conj e = B` exactly when `e` intertwines `A`
with `B` and `e⁻¹` intertwines `B` with `A`.

## Main results

* `LinearPMap.isClosed_conj_iff`, `LinearPMap.isClosable_conj_iff` and
  `LinearPMap.closure_conj`: closedness, closability and closures.
* `LinearPMap.dense_conj_domain_iff` and `LinearPMap.HasCore.conj`: dense domains and cores.
* `LinearPMap.conj_mem_domain`, `LinearPMap.conj_apply_comp_conj`, and
  `LinearPMap.comp_conj_apply_conj`: transporting domain preservation and operator application
  under `e ∘L T ∘L e⁻¹`.
* `LinearPMap.conj_eq_iff_intertwines`: the intertwining characterisation.

## References

K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Sections 1.1 and 2.2.
-/

public section

namespace LinearPMap

section Ring

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

variable {A : E →ₗ.[R] E} (e : E ≃L[R] F)

/-- The graph of `e A e⁻¹` is, as a set, the preimage of the graph of `A` under `e⁻¹ × e⁻¹`. -/
theorem coe_graph_conj (A : E →ₗ.[R] E) :
    ((A.conj (e : E ≃ₗ[R] F)).graph : Set (F × F)) = Prod.map e.symm e.symm ⁻¹' A.graph := by
  simpa only [arrowCongr_self] using coe_graph_arrowCongr A e e

/-- The domain of a conjugate by a continuous linear equivalence is dense exactly when the domain
of the original partial map is. -/
@[simp]
theorem dense_conj_domain_iff :
    Dense ((A.conj (e : E ≃ₗ[R] F)).domain : Set F) ↔ Dense (A.domain : Set E) := by
  rw [← arrowCongr_self]
  exact dense_arrowCongr_domain_iff e (e : E ≃ₗ[R] F)

/-- If `T : E →L[R] E` preserves the domain of `A`, then `e ∘L T ∘L e⁻¹` preserves the domain of
`A.conj e`. -/
theorem conj_mem_domain (A : E →ₗ.[R] E) {T : E →L[R] E}
    (hT : ∀ {x : E}, x ∈ A.domain → T x ∈ A.domain) {y : F}
    (hy : y ∈ (A.conj (e : E ≃ₗ[R] F)).domain) :
    ((e : E →L[R] F) ∘L T ∘L (e.symm : F →L[R] E)) y ∈ (A.conj (e : E ≃ₗ[R] F)).domain := by
  simpa [mem_conj_domain_iff] using hT (mem_conj_domain_iff.1 hy)

/-- Evaluating `A.conj e` on `(e ∘L T ∘L e⁻¹) y` applies `e` to `A (T (e⁻¹ y))`. -/
theorem conj_apply_comp_conj (A : E →ₗ.[R] E) {T : E →L[R] E}
    (hT : ∀ {x : E}, x ∈ A.domain → T x ∈ A.domain)
    (y : (A.conj (e : E ≃ₗ[R] F)).domain) :
    A.conj (e : E ≃ₗ[R] F)
        ⟨((e : E →L[R] F) ∘L T ∘L (e.symm : F →L[R] E)) y,
          conj_mem_domain e A hT y.property⟩ =
      e (A ⟨T (e.symm y), hT (mem_conj_domain_iff.1 y.property)⟩) := by
  rw [conj_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  congr 2
  exact Subtype.ext (by simp)

/-- Evaluating `e ∘L T ∘L e⁻¹` on `A.conj e y` applies `e` to `T (A (e⁻¹ y))`. -/
theorem comp_conj_apply_conj (A : E →ₗ.[R] E) (T : E →L[R] E)
    (y : (A.conj (e : E ≃ₗ[R] F)).domain) :
    ((e : E →L[R] F) ∘L T ∘L (e.symm : F →L[R] E)) (A.conj (e : E ≃ₗ[R] F) y) =
      e (T (A ⟨e.symm y, mem_conj_domain_iff.1 y.property⟩)) := by
  simp [conj_apply]

/-! ### Intertwining -/

/-- `A.conj e = B` exactly when `e` intertwines `A` with `B` and `e⁻¹` intertwines `B` with
`A`. -/
theorem conj_eq_iff_intertwines {B : F →ₗ.[R] F} :
    A.conj (e : E ≃ₗ[R] F) = B ↔
      A.Intertwines B (e : E →L[R] F) ∧ B.Intertwines A (e.symm : F →L[R] E) := by
  simp only [intertwines_iff_forall_mem_graph]
  refine ⟨?_, fun ⟨hAB, hBA⟩ ↦ eq_of_eq_graph (le_antisymm (fun p hp ↦ ?_) fun p hp ↦ ?_)⟩
  · rintro rfl
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ mem_graph_conj_iff.1 hp⟩
    rw [mem_graph_conj_iff]
    simpa using hp
  · simpa using hAB _ (mem_graph_conj_iff.1 hp)
  · rw [mem_graph_conj_iff]
    exact hBA p hp

/-- `e` intertwines `A` with its conjugate `e A e⁻¹`. -/
theorem intertwines_conj (A : E →ₗ.[R] E) :
    A.Intertwines (A.conj (e : E ≃ₗ[R] F)) (e : E →L[R] F) :=
  ((conj_eq_iff_intertwines e).1 rfl).1

end Ring

/-! ### Closedness, closures and cores -/

section CommRing

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

variable {A : E →ₗ.[R] E} (e : E ≃L[R] F)

/-- The conjugate of a closed partial map by a continuous linear equivalence is closed. -/
theorem IsClosed.conj (hA : A.IsClosed) : (A.conj (e : E ≃ₗ[R] F)).IsClosed := by
  simpa only [arrowCongr_self] using hA.arrowCongr e e

/-- A conjugate by a continuous linear equivalence is closed exactly when the original partial
map is. -/
@[simp]
theorem isClosed_conj_iff : (A.conj (e : E ≃ₗ[R] F)).IsClosed ↔ A.IsClosed := by
  simpa only [arrowCongr_self] using isClosed_arrowCongr_iff e e

variable [ContinuousAdd E] [ContinuousAdd F] [TopologicalSpace R] [ContinuousSMul R E]
  [ContinuousSMul R F]

/-- The conjugate of a closable partial map by a continuous linear equivalence is closable. -/
theorem IsClosable.conj (hA : A.IsClosable) : (A.conj (e : E ≃ₗ[R] F)).IsClosable := by
  simpa only [arrowCongr_self] using hA.arrowCongr e e

/-- A conjugate by a continuous linear equivalence is closable exactly when the original partial
map is. -/
@[simp]
theorem isClosable_conj_iff : (A.conj (e : E ≃ₗ[R] F)).IsClosable ↔ A.IsClosable := by
  simpa only [arrowCongr_self] using isClosable_arrowCongr_iff e e

/-- The closure of `e A e⁻¹` is the conjugate of the closure of `A`. -/
@[simp]
theorem closure_conj (A : E →ₗ.[R] E) :
    (A.conj (e : E ≃ₗ[R] F)).closure = A.closure.conj e := by
  simpa only [arrowCongr_self] using closure_arrowCongr e e A

/-- Conjugation by a continuous linear equivalence carries a core of `A` to a core of
`e A e⁻¹`. -/
theorem HasCore.conj {S : Submodule R E} (hS : A.HasCore S) :
    (A.conj (e : E ≃ₗ[R] F)).HasCore (S.map ((e : E ≃ₗ[R] F) : E →ₗ[R] F)) := by
  simpa only [arrowCongr_self] using hS.arrowCongr e e

end CommRing

end LinearPMap
