/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import TauCeti.RingTheory.Derivation.PCurvature.Flat

/-!
# The `p`-curvature of a flat connection as a Frobenius-semilinear map

Katz's `p`-linearity `ψ(a • D) = a ^ p • ψ(D)` and additivity `ψ(D + E) = ψ(D) + ψ(E)` say that the
`p`-curvature of a flat connection is a map from derivations to `A`-linear endomorphisms that is
semilinear along the Frobenius of `A`. Hence it vanishes as soon as it vanishes on derivations
spanning `Derivation R A A` over `A`. When `Ω[A⁄R]` has a basis of exact differentials `ds_i`, it
vanishes exactly when `(∇_{∂_i}) ^ p = 0` for every dual derivation `∂_i`.

## Main declarations

* `TauCeti.ModuleConnection.IsFlat.pCurvatureSemilinear`: the `p`-curvature of a flat connection
  as a Frobenius-semilinear map.
* `TauCeti.ModuleConnection.IsFlat.pCurvature_eq_zero_of_span_eq_top`: vanishing of the
  `p`-curvature is detected on a spanning set of derivations.
* `TauCeti.ModuleConnection.IsFlat.forall_pCurvature_eq_zero_iff`: the criterion in coordinates.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Proposition 5.2.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}

/-- The `p`-curvature `D ↦ ψ(D)` of a flat connection, as a map semilinear along the Frobenius
of `A`. -/
noncomputable def IsFlat.pCurvatureSemilinear (hc : c.IsFlat) (p : ℕ) [ExpChar A p] :
    Derivation R A A →ₛₗ[frobenius A p] Module.End A M where
  toFun := c.pCurvature p
  map_add' := hc.pCurvature_add p
  map_smul' a D := by rw [pCurvature_smul, frobenius_def]

@[simp]
theorem IsFlat.pCurvatureSemilinear_apply (hc : c.IsFlat) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) : hc.pCurvatureSemilinear p D = c.pCurvature p D :=
  (rfl)

/-- The `p`-curvature of a flat connection vanishes if it vanishes along derivations that span
all derivations over `A`. -/
theorem IsFlat.pCurvature_eq_zero_of_span_eq_top (hc : c.IsFlat) (p : ℕ) [ExpChar A p]
    {s : Set (Derivation R A A)} (hs : Submodule.span A s = ⊤)
    (h : ∀ D ∈ s, c.pCurvature p D = 0) (D : Derivation R A A) : c.pCurvature p D = 0 := by
  have h0 : hc.pCurvatureSemilinear p = 0 := LinearMap.ext_on hs fun E hE ↦ by simpa using h E hE
  simpa using LinearMap.congr_fun h0 D

/-- If `Ω[A⁄R]` has a basis of exact differentials, possibly infinite, with dual derivations `∂_i`,
the `p`-curvature of a flat connection vanishes if and only if `(∇_{∂_i}) ^ p = 0` for all `i`. -/
theorem IsFlat.forall_pCurvature_eq_zero_iff {ι : Type*} {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A}
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (hc : c.IsFlat) (p : ℕ) [Fact p.Prime]
    [CharP A p] :
    (∀ D, c.pCurvature p D = 0) ↔ ∀ i, c.evalDerivation (b.dualDerivation i) ^ p = 0 := by
  classical
  simp only [← pCurvature_dualDerivation_restrictScalars c hs]
  refine ⟨fun h i ↦ by rw [h, LinearMap.restrictScalars_zero], fun h D ↦ LinearMap.ext fun m ↦ ?_⟩
  -- Only finitely many `ds_i` occur in `∇ m`; derivations killing these `s_i` also kill `m`.
  have key (t : M ⊗[A] Ω[A⁄R]) : ∃ J : Finset ι, ∀ E : Derivation R A A, (∀ j ∈ J, E (s j) = 0) →
      E.liftKaehlerDifferential.lTensor M t = 0 := by
    induction t with
    | add x y hx hy =>
      obtain ⟨⟨J, hJ⟩, K, hK⟩ := hx, hy
      exact ⟨J ∪ K, fun E hE ↦ by rw [map_add, hJ E (by grind), hK E (by grind), add_zero]⟩
    | tmul n ω =>
      refine ⟨(b.repr ω).support, fun E hE ↦ ?_⟩
      rw [LinearMap.lTensor_tmul, ← b.linearCombination_repr ω, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum, Finset.sum_eq_zero fun j hj ↦ by simp [← hs, hE j hj], tmul_zero]
  obtain ⟨J, hJ⟩ := key (c m)
  let E := D - ∑ i ∈ J, D (s i) • b.dualDerivation i
  have hE : ∀ j ∈ J, E (s j) = 0 := fun j hj ↦ by
    simp [E, Module.Basis.dualDerivation_apply_of_kaehlerD_eq hs, hj]
  have hz (F : Derivation R A A) (hF : ∀ j ∈ J, F (s j) = 0) : c.evalDerivation F m = 0 := by
    rw [evalDerivation_apply, hJ F hF, map_zero]
  have h0 (i : ι) : hc.pCurvatureSemilinear p (b.dualDerivation i) = 0 :=
    LinearMap.restrictScalars_injective R (h i)
  have hD : c.pCurvature p D = c.pCurvature p E := by
    simp only [← hc.pCurvatureSemilinear_apply, E, map_sub, map_sum, LinearMap.map_smulₛₗ, h0,
      smul_zero, Finset.sum_const_zero, sub_zero]
  rw [hD, pCurvature_apply, hz _ fun j hj ↦ E.pPow_apply_eq_zero_of_apply_eq_zero p (hE j hj),
    Module.End.pow_map_zero_of_le (Fact.out : p.Prime).one_le (by simpa using hz E hE), sub_zero,
    LinearMap.zero_apply]

end TauCeti.ModuleConnection
