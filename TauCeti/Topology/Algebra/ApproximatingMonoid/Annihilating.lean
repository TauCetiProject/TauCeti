/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.Trace.Limit
public import TauCeti.Topology.Algebra.ApproximatingMonoid
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Annihilating polynomials along approximating monoids

Let `N` be an approximating submonoid of `K × ((Σ η, ι η) → K)` along a nontrivial filter
(`Submonoid.IsApproximating`), over a characteristic-zero field `K`, and let `ρ` (semisimple) and
`r i` be finite-dimensional representations of a monoid `G` whose pairs of characters lie in `N`.
Suppose that `P` and all the `Q i` have degree below a common bound `d`. If `Q i` kills `r i s` and
`N` contains nonzero multiples of the pairs of coefficients of `P` and of the `Q i`, then `P` kills
`ρ s`. For Galois representations this says that, if the Hecke polynomials of the approximating
representations kill their Frobenius elements, then the Hecke polynomial of the limit
representation kills its Frobenius element.

## Main results

* `Submonoid.IsApproximating.aeval_eq_zero_of_coeff_mem`: annihilating polynomials pass to the
  first component of an approximating monoid.

## Provenance

Adapted from the last step of `New.GaloisRep.isCompatibleAt_of_isApproximatingMonoid` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology Polynomial

namespace Submonoid.IsApproximating

variable {K Λ G : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)] [Field K] [CharZero K]
  [UniformSpace K] [IsTopologicalRing K] [T2Space K] [Monoid G]
  {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} {c : ∀ η, ι η → K}

/-- **Annihilating polynomials pass to limits.** Let `N` be an approximating monoid along a
nontrivial filter, and let `ρ` (semisimple) and the `r i` be finite-dimensional representations of
a monoid `G` whose pairs of characters lie in `N`. If `Q i` kills `r i s`, all degrees are below
`d`, and `N` contains a nonzero multiple of each pair of coefficients of `P` and of the `Q i`, then
`P` kills `ρ s`. -/
theorem aeval_eq_zero_of_coeff_mem [l.NeBot] (hN : N.IsApproximating l c) {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {W : (Σ η, ι η) → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, FiniteDimensional K (W i)]
    {ρ : Representation K G V} [ρ.IsSemisimpleRepresentation] {r : ∀ i, Representation K G (W i)}
    (htr : ∀ g, (ρ.character g, fun i ↦ (r i).character g) ∈ N) (s : G) {d : ℕ} {P : K[X]}
    {Q : (Σ η, ι η) → K[X]} (hP : P.natDegree < d) (hQ : ∀ i, (Q i).natDegree < d)
    (hkill : ∀ i, aeval (r i s) (Q i) = 0)
    (hcoeff : ∀ j < d, ∃ a : K, a ≠ 0 ∧ (a * P.coeff j, fun i ↦ a * (Q i).coeff j) ∈ N) :
    aeval (ρ s) P = 0 := by
  -- Pass to matrices in bases of `V` and of the `W i`.
  let b := Module.finBasis K V
  let b' (i : Σ η, ι η) := Module.finBasis K (W i)
  let e := LinearMap.toMatrixAlgEquiv b
  let e' (i : Σ η, ι η) := LinearMap.toMatrixAlgEquiv (b' i)
  let ρ' : G →* Matrix _ _ K := e.toMonoidHom.comp ρ
  have := (Representation.Equiv.mk (ρ := ρ) (σ := Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ')
    b.equivFun fun g ↦ LinearMap.ext fun v ↦
      (LinearMap.toMatrix_mulVec_repr b b (ρ g) v).symm).isSemisimpleRepresentation_iff.1 ‹_›
  refine (map_eq_zero_iff e e.injective).1 ?_
  rw [← aeval_algHom_apply]
  refine TauCeti.RepresentationTheory.aeval_eq_zero_of_trace_limit_semisimple (F := l) (a := c)
    (r := ρ') (ρ := fun η i ↦ (e' ⟨η, i⟩).toMonoidHom.comp (r ⟨η, i⟩)) (Q := fun η i ↦ Q ⟨η, i⟩)
    s hP (fun η i ↦ hQ ⟨η, i⟩) (fun η i ↦ ?_) fun j hj g ↦ ?_
  · simpa [hkill] using aeval_algHom_apply (e' ⟨η, i⟩) (r ⟨η, i⟩ s) (Q ⟨η, i⟩)
  · obtain ⟨a, ha, hmem⟩ := hcoeff j hj
    have hρtr : ρ.character g = (ρ' g).trace := LinearMap.trace_eq_matrix_trace K b (ρ g)
    have hrtr (i : Σ η, ι η) : (r i).character g = (e' i (r i g)).trace :=
      LinearMap.trace_eq_matrix_trace K (b' i) (r i g)
    simpa [hρtr, hrtr, Finset.mul_sum, mul_left_comm _ a, mul_assoc, mul_inv_cancel_left₀ ha] using
      (hN.tendstoUniformlyOn.tendsto_at (N.mul_mem hmem (htr g))).const_mul a⁻¹

end Submonoid.IsApproximating
