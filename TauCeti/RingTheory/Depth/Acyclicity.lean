/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.Depth.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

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
the dimension of the localizations.

## Main results

* `ChainComplex.le_depth_range_d`: under the hypotheses above, the boundaries in degree `j ≥ i`
  have depth at least `j + 1`.
* `ChainComplex.one_le_depth_homology`: the acyclicity lemma, the homology `Hᵢ` has depth at least
  one.
* `ChainComplex.exactAt_of_le_depth`: the acyclicity lemma of Peskine and Szpiro, a complex with
  `depth Cⱼ ≥ j` whose positive homology modules are each zero or of depth zero is exact in
  positive degrees.

## References

* C. Peskine and L. Szpiro, *Dimension projective finie et cohomologie locale*,
  Publ. Math. IHÉS 42 (1973), Chapitre I, Lemme 1.8.
* Stacks Project, Lemma 10.102.8 (Tag 00N0).
-/

public section

universe u v

open CategoryTheory IsLocalRing

namespace ChainComplex

section Exact

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ)

/-- In a chain complex indexed by `ℕ`, exactness at `j + 1` says that the boundaries coming from
`Cⱼ₊₂` are the kernel of the differential `Cⱼ₊₁ → Cⱼ`. -/
private theorem range_d_eq_ker_d {j : ℕ} (h : C.ExactAt (j + 1)) :
    LinearMap.range (C.d (j + 2) (j + 1)).hom = LinearMap.ker (C.d (j + 1) j).hom :=
  ((C.exactAt_iff' (j + 2) (j + 1) j (by simp) (by simp)).1 h).moduleCat_range_eq_ker

end Exact

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  (C : ChainComplex (ModuleCat.{v} R) ℕ) [∀ j, Module.Finite R (C.X j)]

/-- Over a Noetherian local ring there is a bound `N` such that every term `Cₙ` with `n > N` and
`depth Cₙ ≥ n` is zero: any `N` at least the dimension of the ring works. -/
private theorem exists_subsingleton_X_of_le_depth :
    ∃ N : ℕ, ∀ n, N < n → (n : ℕ∞) ≤ depth (C.X n) → Subsingleton (C.X n) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ringKrullDim R ≤ N := by
    have h := ringKrullDim_lt_top (R := R)
    generalize ringKrullDim R = d at h
    induction d using WithBot.recBotCoe with
    | bot => exact ⟨0, bot_le⟩
    | coe d =>
      induction d using ENat.recTopCoe with
      | top => exact absurd h (lt_irrefl _)
      | coe n => exact ⟨n, le_rfl⟩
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
  -- Descending induction on `j`, measured by the distance `t` from `j` to the bound `N`.
  suffices H : ∀ t j, i ≤ j → N ≤ j + t →
      ((j + 1 : ℕ) : ℕ∞) ≤ depth (ModuleCat.of R (LinearMap.range (C.d (j + 1) j).hom)) from
    H N j hij (Nat.le_add_left N j)
  intro t
  induction t with
  | zero =>
    intro j hij hj
    have := hN (j + 1) (by omega) (hdepth (j + 1) (by omega))
    have : Subsingleton (LinearMap.range (C.d (j + 1) j).hom) :=
      ⟨fun ⟨_, a, ha⟩ ⟨_, b, hb⟩ ↦ by subst ha hb; rw [Subsingleton.elim a b]⟩
    rw [depth_eq_top_of_subsingleton]
    exact le_top
  | succ t ih =>
    intro j hij hj
    have hnext := ih (j + 1) (by omega) (by omega)
    refine le_trans (le_inf (hdepth (j + 1) (by omega)) ?_)
      (depth_min_depth_ker_sub_one_le_depth_range (C.d (j + 1) j).hom)
    rw [← C.range_d_eq_ker_d (hexact (j + 1) (by omega))]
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
  -- Compute `Hₖ₊₁` as the quotient of the cycles `ker (Cₖ₊₁ → Cₖ)` by the boundaries.
  set S := C.sc' (k + 2) (k + 1) k
  rw [depth_eq_of_iso (C.homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp) ≪≫
    S.moduleCatHomologyIso), ShortComplex.moduleCatLeftHomologyData_H]
  -- The cycles have depth at least one, as a submodule of `Cₖ₊₁`.
  have hcycles : 1 ≤ depth (ModuleCat.of R (LinearMap.ker S.g.hom)) :=
    le_trans (le_inf hdepthi le_add_self)
      (depth_min_snd_trd_add_one_le_fst_of_exact _ _
        (LinearMap.exact_subtype_mkQ (LinearMap.ker S.g.hom))
        (Submodule.injective_subtype _) (Submodule.mkQ_surjective _))
  -- The boundaries, the image of `Cₖ₊₂`, have depth at least `k + 2`.
  have hboundaries : ((k + 2 : ℕ) : ℕ∞) ≤
      depth (ModuleCat.of R (LinearMap.range S.moduleCatToCycles)) := by
    refine le_trans (le_inf (hdepth (k + 2) (by omega)) ?_)
      (depth_min_depth_ker_sub_one_le_depth_range S.moduleCatToCycles)
    rw [LinearMap.ker_codRestrict, HomologicalComplex.shortComplexFunctor'_obj_f,
      ← C.range_d_eq_ker_d (hexact (k + 2) (by omega))]
    exact ENat.le_sub_of_add_le_right ENat.one_ne_top
      (by exact_mod_cast C.le_depth_range_d hdepth hexact (j := k + 2) (by omega))
  refine le_trans (le_inf hcycles ?_)
    (depth_min_snd_fst_sub_one_le_trd_of_exact _ _
      (LinearMap.exact_subtype_mkQ (LinearMap.range S.moduleCatToCycles))
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _))
  exact ENat.le_sub_of_add_le_right ENat.one_ne_top
    (le_trans (by exact_mod_cast (by omega : 1 + 1 ≤ k + 2)) hboundaries)

/-- **The acyclicity lemma** of Peskine and Szpiro. A chain complex of finite modules over a
Noetherian local ring with `depth Cⱼ ≥ j` for every `j > 0`, whose homology at each positive index
is zero or has depth zero, is exact at every positive index. The homology is zero or of depth zero
when it has finite length, for instance. -/
theorem exactAt_of_le_depth (hdepth : ∀ j : ℕ, 0 < j → (j : ℕ∞) ≤ depth (C.X j))
    (hH : ∀ j : ℕ, 0 < j → C.ExactAt j ∨ depth (C.homology j) = 0) {i : ℕ} (hi : 0 < i) :
    C.ExactAt i := by
  obtain ⟨N, hN⟩ := C.exists_subsingleton_X_of_le_depth
  -- Descending induction on the lowest index `i` of the range of exactness, measured by the
  -- distance `t` from `i` to the bound `N`.
  suffices H : ∀ t i, 0 < i → N < i + t → ∀ j, i ≤ j → C.ExactAt j from
    H (N + 1) i hi (by omega) i le_rfl
  intro t
  induction t with
  | zero =>
    intro i hi hNi j hij
    have := hN j (by omega) (hdepth j (by omega))
    exact (C.exactAt_iff j).2
      (ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton (C.X j)))
  | succ t ih =>
    intro i hi hNi j hij
    obtain hij | rfl := hij.lt_or_eq
    · exact ih (i + 1) (by omega) (by omega) j hij
    · refine (hH i hi).resolve_right fun h0 ↦ ?_
      have h1 := C.one_le_depth_homology hi
        ((by exact_mod_cast hi : (1 : ℕ∞) ≤ i).trans (hdepth i hi))
        (fun j hj ↦ hdepth j (by omega))
        (fun j hj ↦ ih (i + 1) (by omega) (by omega) j hj)
      rw [h0] at h1
      exact absurd h1 (by simp)

end ChainComplex
