/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.RingTheory.Depth.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.KernelQuotient
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.RingTheory.Flat.Fiber.Injective

/-!
# The acyclicity lemma

Let `C` be a chain complex of finite modules over a Noetherian local ring `R`, indexed by `ℕ`,
and let `i > 0`. The *acyclicity lemma*, in the form of the Stacks Project, says: if
`depth Cⱼ ≥ j` for every `j > i`, `depth Cᵢ ≥ 1`, and `C` is exact at every index larger than
`i`, then the homology `Hᵢ(C)` has depth at least one, that is, the maximal ideal is not an
associated prime of it.

The depth of the zero module is `⊤`. Since a finite nonzero module has depth at most the dimension
of `R`, the hypotheses on depth force `Cⱼ = 0` for large `j`, so `C` is bounded. The proof shows
first, by descending induction on `j`, that the module of boundaries `im (Cⱼ₊₁ → Cⱼ)` has depth at
least `j + 1` for every `j ≥ i`, using the depth bounds for the short exact sequences
`0 → im (Cⱼ₊₂ → Cⱼ₊₁) → Cⱼ₊₁ → im (Cⱼ₊₁ → Cⱼ) → 0`. Then `Hᵢ` is the quotient of the module of
cycles, which has depth at least one as a submodule of `Cᵢ`, by the boundaries, which have depth at
least `i + 1 ≥ 2`.

The original form of the lemma, due to Peskine and Szpiro, follows: a complex with
`depth Cⱼ ≥ j` for all `j > 0`, whose homology modules in positive degrees are each zero or of
depth zero (for instance, of finite length), is exact in positive degrees. This is how the lemma
proves that a complex is a resolution, for instance for Eagon–Northcott complexes, by induction on
the dimension of the localizations. The condition on the homology holds for a complex of finite
projective modules which is exact on the fibres at the nonmaximal primes, and such a complex has the
required depths if it is no longer than the depth of `R`.

## Main results

* `ChainComplex.le_depth_range_d`: under the hypotheses above, the boundaries in degree `j ≥ i`
  have depth at least `j + 1`.
* `ChainComplex.one_le_depth_homology`: the acyclicity lemma, the homology `Hᵢ` has depth at least
  one.
* `ChainComplex.exactAt_of_le_depth`: the acyclicity lemma of Peskine and Szpiro, a complex with
  `depth Cⱼ ≥ j` whose positive homology modules are each zero or of depth zero is exact in
  positive degrees.
* `ChainComplex.exactAt_of_exact_lTensor_residueField`: a complex of finite projective modules over
  a Noetherian local ring, no longer than the depth of the ring, which is exact on the fibres at the
  nonmaximal primes is a resolution.

## References

* C. Peskine and L. Szpiro, *Dimension projective finie et cohomologie locale*,
  Publ. Math. IHÉS 42 (1973), Chapitre I, Lemme 1.8.
* Stacks Project, Lemma 10.102.8 (Tag 00N0).
-/

public section

universe u v

open CategoryTheory IsLocalRing

namespace ChainComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  (C : ChainComplex (ModuleCat.{v} R) ℕ) [∀ j, Module.Finite R (C.X j)]

/-- Over a Noetherian local ring there is a bound `N` such that every term `Cₙ` with `n > N` and
`depth Cₙ ≥ n` is zero: any `N` at least the dimension of the ring works. -/
private theorem exists_subsingleton_X_of_le_depth :
    ∃ N : ℕ, ∀ n, N < n → (n : ℕ∞) ≤ depth (C.X n) → Subsingleton (C.X n) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ringKrullDim R ≤ N := ⟨_, ringKrullDim_le_spanFinrank_maximalIdeal R⟩
  refine ⟨N, fun n hn hdepth ↦ subsingleton_of_ringKrullDim_lt_depth (R := R) (M := C.X n) ?_⟩
  refine hN.trans_lt (lt_of_lt_of_le ?_ (WithBot.coe_le_coe.2 hdepth))
  exact WithBot.coe_lt_coe.2 (by exact_mod_cast hn)

/-- If `depth Cⱼ ≥ j` for every `j > i` and the complex is exact at every index larger than `i`,
then for every `j ≥ i` the boundaries `im (Cⱼ₊₁ → Cⱼ)` have depth at least `j + 1`. The
hypotheses force `C` to be bounded, which starts a descending induction on `j`. -/
theorem le_depth_range_d {i : ℕ} (hdepth : ∀ j : ℕ, i < j → (j : ℕ∞) ≤ depth (C.X j))
    (hexact : ∀ j : ℕ, i < j → C.ExactAt j) {j : ℕ} (hij : i ≤ j) :
    ((j + 1 : ℕ) : ℕ∞) ≤ depth (ModuleCat.of R (LinearMap.range (C.d (j + 1) j).hom)) := by
  obtain ⟨N, hN⟩ := C.exists_subsingleton_X_of_le_depth
  induction j using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨N, fun j hj hij ↦ ?_⟩
    have := hN (j + 1) (by omega) (hdepth (j + 1) (by omega))
    have : Subsingleton (LinearMap.range (C.d (j + 1) j).hom) :=
      (C.d (j + 1) j).hom.surjective_rangeRestrict.subsingleton
    rw [depth_eq_top_of_subsingleton]
    exact le_top
  | step j ih =>
    have hnext := ih (j + 1) (by omega) (by omega)
    refine le_trans (le_inf (hdepth (j + 1) (by omega)) ?_)
      (depth_min_snd_fst_sub_one_le_trd_of_exact _ _
        (HomologicalComplex.exact_subtype_rangeRestrict (i := j + 2) (k := j) (by simp) (by simp)
          (hexact (j + 1) (by omega)))
        (Submodule.injective_subtype _) (LinearMap.surjective_rangeRestrict _))
    exact ENat.le_sub_of_add_le_right ENat.one_ne_top (by exact_mod_cast hnext)

/-- **The acyclicity lemma**. Let `C` be a chain complex of finite modules
over a Noetherian local ring and let `i > 0`. If `depth Cᵢ ≥ 1`, `depth Cⱼ ≥ j` for every `j > i`,
and `C` is exact at every index larger than `i`, then the homology at `i` has depth at least `1`.
The depth of the zero module is `⊤`, and the conditions on depth force `C` to be bounded. -/
@[stacks 00N0]
theorem one_le_depth_homology {i : ℕ} (hi : 0 < i) (hdepthi : 1 ≤ depth (C.X i))
    (hdepth : ∀ j : ℕ, i < j → (j : ℕ∞) ≤ depth (C.X j)) (hexact : ∀ j : ℕ, i < j → C.ExactAt j) :
    1 ≤ depth (C.homology i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  -- The cycles `ker (Cₖ₊₁ → Cₖ)` have depth at least one, as a submodule of `Cₖ₊₁`.
  have hcycles : 1 ≤ depth (ModuleCat.of R (LinearMap.ker (C.d (k + 1) k).hom)) :=
    le_trans (le_inf hdepthi le_add_self)
      (depth_min_snd_trd_add_one_le_fst_of_exact _ _
        (LinearMap.exact_subtype_mkQ (LinearMap.ker (C.d (k + 1) k).hom))
        (Submodule.injective_subtype _) (Submodule.mkQ_surjective _))
  -- `Hₖ₊₁` is the quotient of the cycles by the boundaries `im (Cₖ₊₂ → Cₖ₊₁)`, which have depth at
  -- least `k + 2`.
  refine le_trans (le_inf hcycles ?_)
    (depth_min_snd_fst_sub_one_le_trd_of_exact _ _
      (C.exact_inclusion_moduleCatKerHomologyClass (n := k + 1) (m := k) (p := k + 2)
        (by simp) (by simp))
      (Submodule.inclusion_injective _) (C.moduleCatKerHomologyClass_surjective (by simp)))
  exact ENat.le_sub_of_add_le_right ENat.one_ne_top
    (le_trans (by exact_mod_cast (by omega : 1 + 1 ≤ k + 2))
      (C.le_depth_range_d hdepth hexact le_rfl))

/-- **The acyclicity lemma** of Peskine and Szpiro. A chain complex of finite modules over a
Noetherian local ring with `depth Cⱼ ≥ j` for every `j > 0`, whose homology at each positive index
is zero or has depth zero, is exact at every positive index. The homology is zero or of depth zero
when it has finite length, for instance. -/
theorem exactAt_of_le_depth (hdepth : ∀ j : ℕ, 0 < j → (j : ℕ∞) ≤ depth (C.X j))
    (hH : ∀ j : ℕ, 0 < j → C.ExactAt j ∨ depth (C.homology j) = 0) {i : ℕ} (hi : 0 < i) :
    C.ExactAt i := by
  obtain ⟨N, hN⟩ := C.exists_subsingleton_X_of_le_depth
  induction i using Nat.strong_decreasing_induction with
  | base =>
    refine ⟨N, fun i hNi hi ↦ ?_⟩
    have := hN i hNi (hdepth i hi)
    exact HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton (C.X i))
  | step i ih =>
    refine (hH i hi).resolve_right fun h0 ↦ ?_
    have h1 := C.one_le_depth_homology hi
      ((by exact_mod_cast hi : (1 : ℕ∞) ≤ i).trans (hdepth i hi))
      (fun j hj ↦ hdepth j (by omega))
      (fun j hj ↦ ih j hj (by omega))
    rw [h0] at h1
    exact absurd h1 (by simp)

/-- **Complexes exact off the closed point are resolutions.** Let `C` be a chain complex of finite
projective modules over a Noetherian local ring `R`, with no terms in degrees larger than the depth
of `R`. If `C` is exact in positive degrees on the fibre at every nonmaximal prime of `R`, then it
is exact in positive degrees. -/
theorem exactAt_of_exact_lTensor_residueField [∀ j, Module.Projective R (C.X j)]
    (hC : ∀ j : ℕ, depth (ModuleCat.of R R) < j → Subsingleton (C.X j))
    (h : ∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → ∀ j : ℕ, Function.Exact
      ((C.d (j + 2) (j + 1)).hom.lTensor p.ResidueField)
      ((C.d (j + 1) j).hom.lTensor p.ResidueField)) {i : ℕ} (hi : 0 < i) :
    C.ExactAt i := by
  refine C.exactAt_of_le_depth (fun j _ ↦ ?_) (fun j hj ↦ ?_) hi
  · rcases lt_or_ge (depth (ModuleCat.of R R)) j with hj | hj
    · have := hC j hj
      rw [depth_eq_top_of_subsingleton]
      exact le_top
    · exact hj.trans (Ideal.depth_self_le_depth_of_projective _ _)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hj
    have hle : LinearMap.range (C.d (j + 2) (j + 1)).hom ≤ LinearMap.ker (C.d (j + 1) j).hom :=
      LinearMap.range_le_ker_iff.2 (C.hom_d_comp_hom_d)
    let ψ := (LinearMap.range (C.d (j + 2) (j + 1)).hom).liftQ _ hle
    let e : C.homology (j + 1) ≃ₗ[R] LinearMap.ker ψ :=
      (C.homologyLinearEquiv (by simp) (by simp)).trans
        (LinearEquiv.ofEq _ _ (Submodule.ker_liftQ _ _ hle).symm)
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
      depth_eq_of_linearEquiv e, e.toEquiv.subsingleton_congr]
    rcases subsingleton_or_nontrivial (LinearMap.ker ψ) with hs | hs
    · exact .inl hs
    · obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (LinearMap.ker ψ)
      have := hp.isPrime
      refine .inr (((maximalIdeal R).fg_of_isNoetherianRing
        ).depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.2 ?_)
      by_cases hpm : p = maximalIdeal R
      · rwa [← hpm]
      · exact absurd hp (ψ.notMem_associatedPrimes_ker_of_lTensor_residueField_injective p
          ((LinearMap.exact_lTensor_iff_injective_lTensor_liftQ _ hle).1 (h p hpm j)))

end ChainComplex
