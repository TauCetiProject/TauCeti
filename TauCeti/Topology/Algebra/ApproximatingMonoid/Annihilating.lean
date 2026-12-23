/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.Trace.Limit
public import TauCeti.Topology.Algebra.ApproximatingMonoid

/-!
# Annihilating polynomials along approximating monoids

Let `N` be an approximating submonoid of `K × ((Σ η, ι η) → K)` along a nontrivial filter
(`Submonoid.IsApproximating`), over a characteristic-zero field `K`, and let `ρ` (semisimple) and
`r i` be representations of a monoid `G` on `m → K` and `n i → K` whose pairs of characters lie in
`N`. If `Q i` kills `r i s` and `N` contains nonzero multiples of the pairs of coefficients of `P`
and of the `Q i`, then `P` kills `ρ s`. For Galois representations this says that, if the Hecke
polynomials of the approximating representations kill their Frobenius elements, then the Hecke
polynomial of the limit representation kills its Frobenius element.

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
  [UniformSpace K] [IsUniformAddGroup K] [IsTopologicalRing K] [T2Space K] [Monoid G]
  {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} {c : ∀ η, ι η → K}

/-- **Annihilating polynomials pass to limits.** Let `N` be an approximating monoid along a
nontrivial filter, and let `ρ` (semisimple) and the `r i` be representations of a monoid `G` on
`m → K` and `n i → K` whose pairs of characters lie in `N`. If `Q i` kills `r i s`, all degrees are
below `d`, and `N` contains a nonzero multiple of each pair of coefficients of `P` and of the
`Q i`, then `P` kills `ρ s`. -/
theorem aeval_eq_zero_of_coeff_mem [l.NeBot] (hN : N.IsApproximating l c) {m : Type*}
    {n : (Σ η, ι η) → Type*} [Finite m] [∀ i, Finite (n i)] {ρ : Representation K G (m → K)}
    [ρ.IsSemisimpleRepresentation] {r : ∀ i, Representation K G (n i → K)}
    (htr : ∀ g, (ρ.character g, fun i ↦ (r i).character g) ∈ N) (s : G) {d : ℕ} {P : K[X]}
    {Q : (Σ η, ι η) → K[X]} (hP : P.natDegree < d) (hQ : ∀ i, (Q i).natDegree < d)
    (hkill : ∀ i, aeval (r i s) (Q i) = 0)
    (hcoeff : ∀ j < d, ∃ a : K, a ≠ 0 ∧ (a * P.coeff j, fun i ↦ a * (Q i).coeff j) ∈ N) :
    aeval (ρ s) P = 0 := by
  classical
  have := Fintype.ofFinite m
  have (i : Σ η, ι η) := Fintype.ofFinite (n i)
  let ρ' : G →* Matrix m m K := Matrix.toLinAlgEquiv'.symm.toMonoidHom.comp ρ
  let r' (i : Σ η, ι η) : G →* Matrix (n i) (n i) K :=
    Matrix.toLinAlgEquiv'.symm.toMonoidHom.comp (r i)
  have hρ' : Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ' = ρ := by
    ext g : 1
    simp [ρ']
  have : Representation.IsSemisimpleRepresentation
      (Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ') := by
    rw [hρ']
    infer_instance
  have hρg (g : G) : ρ g = Matrix.toLinAlgEquiv' (ρ' g) := by simp [ρ']
  have hrg (i : Σ η, ι η) (g : G) : r i g = Matrix.toLinAlgEquiv' (r' i g) := by simp [r']
  have hkill' (η : Λ) (i : ι η) : aeval (r' ⟨η, i⟩ s) (Q ⟨η, i⟩) = 0 := by
    have := hkill ⟨η, i⟩
    rw [hrg, aeval_algEquiv, AlgHom.comp_apply] at this
    exact (map_eq_zero_iff _ Matrix.toLinAlgEquiv'.injective).1 this
  rw [hρg, aeval_algEquiv, AlgHom.comp_apply]
  refine (map_eq_zero_iff _ Matrix.toLinAlgEquiv'.injective).2 <|
    TauCeti.RepresentationTheory.aeval_eq_zero_of_trace_limit_semisimple (F := l) (a := c)
      (n := fun η i ↦ n ⟨η, i⟩) (ρ := fun η i ↦ r' ⟨η, i⟩)
      (Q := fun η i ↦ Q ⟨η, i⟩) s hP (fun η i ↦ hQ ⟨η, i⟩) hkill' fun j hj g ↦ ?_
  obtain ⟨a, ha, hmem⟩ := hcoeff j hj
  let v : Fin 2 → K × ((Σ η, ι η) → K) :=
    ![(a * P.coeff j, fun i ↦ a * (Q i).coeff j), (ρ.character g, fun i ↦ (r i).character g)]
  have hv : v ∈ Set.univ.pi fun _ ↦ (N : Set (K × ((Σ η, ι η) → K))) :=
    Set.mem_univ_pi.2 fun i ↦ by fin_cases i; exacts [hmem, htr g]
  have := (hN.tendstoUniformlyOn_eval
    (MvPolynomial.C a⁻¹ * MvPolynomial.X 0 * MvPolynomial.X 1)).tendsto_at hv
  have hρtr : ρ.character g = (ρ' g).trace := by
    rw [Representation.character, hρg]
    exact Matrix.trace_mulVecLin_eq _
  have hrtr (i : Σ η, ι η) : (r i).character g = (r' i g).trace := by
    rw [Representation.character, hrg]
    exact Matrix.trace_mulVecLin_eq _
  simpa [v, hρtr, hrtr, inv_mul_cancel_left₀ ha, mul_assoc] using this

end Submonoid.IsApproximating
