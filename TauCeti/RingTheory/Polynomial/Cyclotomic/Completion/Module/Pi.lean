/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Exact
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module.Pi

/-!
# Products and direct sums in the cyclotomic completion of polynomial modules

For every commutative ring `R`, every set `S` of orders and every family `M k` of `R`-modules, the
projections of the product induce an isomorphism `(∏ k, M k)[q]^S ≃ ∏ k, M k[q]^S`, linear over
`R[q]^S` (`TauCeti.CycloCompletionModule.piEquiv`). The polynomial module `(∏ k, M k)[q]` itself is
in general smaller than `∏ k, M k[q]`, since the degrees in a family of polynomial vectors may be
unbounded. The comparison is natural in the modules and commutes with restriction to a smaller set
of orders.

The comparison is continuous for the product topology on the right. If `S` contains a positive
order, it is a homeomorphism exactly when only finitely many of the `M k` are nonzero
(`TauCeti.CycloCompletionModule.continuous_piEquiv_symm_iff`). So for infinite products of nonzero
modules it is an isomorphism of modules only.

For direct sums, the inclusions of the summands induce the comparison
`TauCeti.PolyFamilyLimitModule.ofDirectSum : ⨁ k, M k[q]^S → (⨁ k, M k)[q]^S`. It is always
injective, and bijective for finite families (`TauCeti.CycloCompletionModule.ofDirectSumEquiv`). In
general, an element lies in its image exactly when only finitely many of its components are nonzero
(`TauCeti.CycloCompletionModule.mem_range_ofDirectSum_iff`).

## Main definitions

* `TauCeti.CycloCompletionModule.piEquiv R S M`: the product comparison.
* `TauCeti.CycloCompletionModule.ofDirectSumEquiv R S M`: the direct sum comparison for a finite
  family, as an isomorphism.

## Main results

* `TauCeti.CycloCompletionModule.piEquiv_map`, `TauCeti.CycloCompletionModule.restrict_piEquiv`:
  naturality of the product comparison in the modules and in the set of orders.
* `TauCeti.CycloCompletionModule.continuous_piEquiv`,
  `TauCeti.CycloCompletionModule.continuous_piEquiv_symm_iff`: its topology.
* `TauCeti.CycloCompletionModule.map_ofDirectSum`,
  `TauCeti.CycloCompletionModule.restrict_ofDirectSum`: naturality of the direct sum comparison.
* `TauCeti.CycloCompletionModule.ext_component`: an element of the completion for a direct sum is
  determined by its components.
* `TauCeti.CycloCompletionModule.mem_range_ofDirectSum_iff`: the image of the direct sum comparison.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.3,
  and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial PolynomialModule
open scoped DirectSum

namespace TauCeti.CycloCompletionModule

open PolyFamilyLimitModule (of ofDirectSum)

variable {R : Type*} [CommRing R] {S : Set ℕ} {κ : Type*}
  {M : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
  {M' : κ → Type*} [∀ k, AddCommGroup (M' k)] [∀ k, Module R (M' k)]

/-! ### The product comparison -/

variable (R S M) in
/-- **The product comparison.** The projections of `∏ k, M k` induce an isomorphism
`(∏ k, M k)[q]^S ≃ ∏ k, M k[q]^S`, linear over `R[q]^S`, for every family of `R`-modules. -/
noncomputable def piEquiv :
    CycloCompletionModule R S (∀ k, M k) ≃ₗ[CycloCompletion R S]
      ∀ k, CycloCompletionModule R S (M k) :=
  PolyFamilyLimitModule.piEquiv (isMonicCofinalChain_cycloChain R S)

/-- The coordinate at `k` of the product comparison is the map induced by the projection to
`M k`. -/
@[simp]
theorem piEquiv_apply (x : CycloCompletionModule R S (∀ k, M k)) (k : κ) :
    piEquiv R S M x k = map (LinearMap.proj k) x := by
  rw [piEquiv, PolyFamilyLimitModule.piEquiv_apply, map_def]

/-- The inverse of the product comparison sends a family `y` to the element with components
`y k`. -/
@[simp]
theorem map_proj_piEquiv_symm (y : ∀ k, CycloCompletionModule R S (M k)) (k : κ) :
    map (LinearMap.proj k) ((piEquiv R S M).symm y) = y k := by
  rw [← piEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The inverse of the product comparison sends the family concentrated at `k` with value `z` to the
image of `z` under the map induced by the inclusion of the factor `M k`. -/
@[simp]
theorem piEquiv_symm_single [DecidableEq κ] (k : κ) (z : CycloCompletionModule R S (M k)) :
    (piEquiv R S M).symm (Pi.single k z) = map (LinearMap.single R M k) z := by
  rw [piEquiv, PolyFamilyLimitModule.piEquiv_symm_single, map_def]

/-- The product comparison is natural in the modules `M k`. -/
theorem piEquiv_map (φ : ∀ k, M k →ₗ[R] M' k) (x : CycloCompletionModule R S (∀ k, M k)) (k : κ) :
    piEquiv R S M' (map (LinearMap.piMap φ) x) k = map (φ k) (piEquiv R S M x k) := by
  rw [piEquiv, piEquiv, map_def, map_def, PolyFamilyLimitModule.piEquiv_map]

/-- The product comparison commutes with restriction to a smaller set of orders. -/
theorem restrict_piEquiv {T : Set ℕ} (hTS : T ⊆ S) (x : CycloCompletionModule R S (∀ k, M k))
    (k : κ) : restrict hTS (piEquiv R S M x k) = piEquiv R T M (restrict hTS x) k := by
  rw [piEquiv_apply, piEquiv_apply, restrict_map]

/-- The product comparison is continuous for the product topology on `∏ k, M k[q]^S`. -/
@[fun_prop]
theorem continuous_piEquiv : Continuous (piEquiv R S M) :=
  PolyFamilyLimitModule.continuous_piEquiv _

/-- If only finitely many of the modules `M k` are nonzero, the inverse of the product comparison is
continuous. -/
theorem continuous_piEquiv_symm (hM : {k | Nontrivial (M k)}.Finite) :
    Continuous (piEquiv R S M).symm :=
  PolyFamilyLimitModule.continuous_piEquiv_symm _ hM

/-- **Topology of the product comparison.** If `S` contains a positive order, the inverse of the
product comparison is continuous for the product topology exactly when only finitely many of the
modules `M k` are nonzero. -/
theorem continuous_piEquiv_symm_iff (hS : ∃ n ∈ S, 0 < n) :
    Continuous (piEquiv R S M).symm ↔ {k | Nontrivial (M k)}.Finite := by
  cases subsingleton_or_nontrivial R
  · have (k : κ) : Subsingleton (M k) := Module.subsingleton R (M k)
    have hM : {k | Nontrivial (M k)}.Finite := by
      simp [← not_subsingleton_iff_nontrivial, this]
    exact iff_of_true (continuous_piEquiv_symm hM) hM
  obtain ⟨n, hn, hpos⟩ := hS
  have hp := isMonicCofinalChain_cycloChain R S
  obtain ⟨m, hm⟩ := hp.exists_dvd_chain ⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩
  refine PolyFamilyLimitModule.continuous_piEquiv_symm_iff hp ⟨m, ?_⟩
  calc 0 < (cyclotomic n R).natDegree := by simpa [natDegree_cyclotomic] using hpos
    _ ≤ _ := (cyclotomic.monic n R).natDegree_le_of_dvd (hp.monic m).ne_zero hm

/-! ### The direct sum comparison -/

/-- An element of the completion for a direct sum is determined by its components. -/
theorem ext_component {x y : CycloCompletionModule R S (⨁ k, M k)}
    (h : ∀ k, map (DirectSum.component R κ M k) x = map (DirectSum.component R κ M k) y) : x = y :=
  PolyFamilyLimitModule.ext_component (by simpa only [map_def] using h)

variable [DecidableEq κ]

/-- On the summand at `k`, the direct sum comparison is the map induced by the inclusion of
`M k`. It has high priority as a simp lemma, so that it is preferred to the general
`PolyFamilyLimitModule.ofDirectSum_lof`, whose right-hand side is not in terms of
`CycloCompletionModule.map`. -/
@[simp high]
theorem ofDirectSum_lof (k : κ) (z : CycloCompletionModule R S (M k)) :
    ofDirectSum (fun f : cycloIndex R S ↦ (f : R[X])) M
      (DirectSum.lof (CycloCompletion R S) κ (fun k ↦ CycloCompletionModule R S (M k)) k z) =
      map (DirectSum.lof R κ M k) z := by
  rw [map_def, PolyFamilyLimitModule.ofDirectSum_lof]

/-- The component at `k` of the image of `x` is the component of `x` at `k`. -/
@[simp]
theorem map_component_ofDirectSum (x : ⨁ k, CycloCompletionModule R S (M k)) (k : κ) :
    map (DirectSum.component R κ M k) (ofDirectSum (fun f : cycloIndex R S ↦ (f : R[X])) M x) =
      x k := by
  rw [map_def, PolyFamilyLimitModule.map_component_ofDirectSum]

/-- The direct sum comparison is natural in the modules `M k`. -/
@[simp]
theorem map_ofDirectSum (φ : ∀ k, M k →ₗ[R] M' k) (x : ⨁ k, CycloCompletionModule R S (M k)) :
    map (DirectSum.lmap φ) (ofDirectSum (fun f : cycloIndex R S ↦ (f : R[X])) M x) =
      ofDirectSum _ M' (DirectSum.lmap (fun k ↦ map (φ k)) x) := by
  simp only [map_def, PolyFamilyLimitModule.map_ofDirectSum]

/-- The direct sum comparison commutes with restriction to a smaller set of orders. -/
@[simp]
theorem restrict_ofDirectSum {T : Set ℕ} (hTS : T ⊆ S)
    (x : ⨁ k, CycloCompletionModule R S (M k)) :
    restrict hTS (ofDirectSum (fun f : cycloIndex R S ↦ (f : R[X])) M x) =
      ofDirectSum _ M (DirectSum.map (fun _ ↦ (restrict hTS).toAddMonoidHom) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k z =>
    simp only [DirectSum.map_of, LinearMap.toAddMonoidHom_coe]
    simp only [← DirectSum.lof_eq_of (CycloCompletion R S),
      ← DirectSum.lof_eq_of (CycloCompletion R T), ofDirectSum_lof, restrict_map]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The image of the direct sum comparison** `⨁ k, M k[q]^S → (⨁ k, M k)[q]^S` consists of the
elements with only finitely many nonzero components. -/
theorem mem_range_ofDirectSum_iff {y : CycloCompletionModule R S (⨁ k, M k)} :
    y ∈ LinearMap.range (ofDirectSum (fun f : cycloIndex R S ↦ (f : R[X])) M) ↔
      {k | map (DirectSum.component R κ M k) y ≠ 0}.Finite := by
  simp only [PolyFamilyLimitModule.mem_range_ofDirectSum_iff, map_def]

variable (R S M) in
/-- For a finite family of modules, the completion of the direct sum is the direct sum of the
completions, by the direct sum comparison. -/
noncomputable def ofDirectSumEquiv [Finite κ] :
    (⨁ k, CycloCompletionModule R S (M k)) ≃ₗ[CycloCompletion R S]
      CycloCompletionModule R S (⨁ k, M k) :=
  .ofBijective _ PolyFamilyLimitModule.ofDirectSum_bijective

@[simp]
theorem ofDirectSumEquiv_apply [Finite κ] (x : ⨁ k, CycloCompletionModule R S (M k)) :
    ofDirectSumEquiv R S M x = ofDirectSum _ M x :=
  LinearEquiv.ofBijective_apply _ _

/-- The component at `k` of the inverse of the direct sum comparison is the map induced by the
projection to the summand `M k`. -/
@[simp]
theorem ofDirectSumEquiv_symm_apply [Finite κ] (y : CycloCompletionModule R S (⨁ k, M k)) (k : κ) :
    (ofDirectSumEquiv R S M).symm y k = map (DirectSum.component R κ M k) y := by
  rw [← map_component_ofDirectSum, ← ofDirectSumEquiv_apply, LinearEquiv.apply_symm_apply]

end TauCeti.CycloCompletionModule
