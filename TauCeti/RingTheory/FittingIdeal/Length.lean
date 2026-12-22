/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Length
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RingTheory.Length.Determinant
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.RingTheory.FittingIdeal.ExteriorPower
import TauCeti.RingTheory.FittingIdeal.Span
import TauCeti.RingTheory.FittingIdeal.ValuationRing

/-!
# Fitting ideals and module lengths

For a square finite free presentation over a Noetherian domain of dimension at most one,
the cokernel length is the colength of its nonzero zeroth Fitting ideal
(`LinearMap.length_quotient_range_eq_length_quotient_fittingIdeal_zero`). This follows from
the determinant formula for cokernel length, and applies also over singular domains. Thus
equal zeroth Fitting ideals of such presentations give equal cokernel lengths, even when
the presentations have different sizes. In particular, passing to the top exterior power
preserves the cokernel length of an injective map between free modules of equal rank
(`LinearMap.length_quotient_range_exteriorPower_top`).

Likewise the transpose `f^* : N^* → M^*` of an injective map `f : M → N` between finite free
modules of equal rank over a Noetherian domain of dimension at most one has a cokernel of the same
length as that of `f` (`LinearMap.length_quotient_range_dualMap`), as both cokernels have the same
zeroth Fitting ideal (`LinearMap.fittingIdeal_coker_zero_dualMap`).

Let `O` be a discrete valuation ring with valuation `v` and uniformizer `ϖ`, and `R` an
`O`-algebra. This file compares the minors ideals (`Submodule.minorsIdeal`) of `R`-submodules with
`O`-lengths.

* Adjoining to an `R`-submodule `N ⊆ F` the `R`-span of an `O`-submodule `P` whose image in
  `F ⧸ N` has length at most `n` costs at most `ϖ ^ n`: `ϖ ^ n` multiplies the minors of
  `N ⊔ span R P` into those of `N`. Indeed, a nonzero image of finite length contains a nonzero
  element killed by `ϖ`, and adjoining it costs the colon ideal of `N` at it
  (`Submodule.colon_mul_minorsIdeal_sup_span_singleton_le`), which contains `ϖ`.
* For an `O`-algebra map `π : R → O` and an `R`-submodule `N ⊆ R^ι`, some maximal minor `F` of
  `N` has `v(π F)` equal to the colength of the image `π(N) ⊆ O^ι`: the image is spanned by the rows
  of a square matrix whose determinant has that valuation
  (`Matrix.length_quotient_span_range_eq_addVal_det`), and the rows lift to `N`.

## Main results

* `LinearMap.length_quotient_range_eq_length_quotient_fittingIdeal_zero`: the colength formula
  for square finite free presentations over a Noetherian domain of dimension at most one.
* `LinearMap.length_quotient_range_exteriorPower_top`: the top exterior power of an injective
  map between free modules of equal rank has a cokernel of the same length.
* `LinearMap.length_quotient_range_dualMap`: the transpose of an injective map between free
  modules of equal rank has a cokernel of the same length.
* `Submodule.pow_mul_mem_minorsIdeal_of_length_map_mkQ_le`: if the image of `P` in `F ⧸ N` has
  length at most `n`, then `ϖ ^ n` multiplies the minors of `N ⊔ span R P` into those of `N`.
* `Submodule.exists_mem_minorsIdeal_addVal_eq_length`: some maximal minor `F` of `N ⊆ R^ι` has
  `v(π F)` equal to the colength of `π(N)`.
* `TauCeti.fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq`: a finite `O`-module of length `n`
  has `Fitt₀ = 𝔪 ^ n`.
* `TauCeti.length_quotient_le_length_of_fittingIdeal_zero_le`: an ideal containing `Fitt₀(Y)` has
  colength at most the length of `Y`.
* `TauCeti.fittingIdeal_zero_quotient_pow_maximalIdeal_smul_top`: for `M ≃ ∏ i, O ⧸ 𝔪 ^ e i`,
  `Fitt₀(M ⧸ 𝔪 ^ k M) = 𝔪 ^ ∑ i, min k (e i)`.

## References

* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
* [Stacks Project, Tag 07Z6](https://stacks.math.columbia.edu/tag/07Z6), for Fitting ideals.
-/

public section

namespace LinearMap

open Module

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [Ring.KrullDimLE 1 R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- For a square finite free presentation over a Noetherian domain of dimension at most one,
the cokernel length is the colength of its zeroth Fitting ideal, provided this ideal is nonzero.
The two free modules need only have equal rank; no bases are part of the statement. -/
theorem length_quotient_range_eq_length_quotient_fittingIdeal_zero (f : M →ₗ[R] N)
    (hr : Module.finrank R M = Module.finrank R N)
    (hf : TauCeti.fittingIdeal R (N ⧸ range f) 0 ≠ ⊥) :
    Module.length R (N ⧸ range f) =
      Module.length R (R ⧸ TauCeti.fittingIdeal R (N ⧸ range f) 0) := by
  classical
  let e := LinearEquiv.ofFinrankEq N M hr.symm
  let g := f ∘ₗ e.toLinearMap
  have hfit : TauCeti.fittingIdeal R (N ⧸ range f) 0 = Ideal.span {g.det} := by
    rw [← e.range_comp f]
    exact g.fittingIdeal_coker_zero_eq_span_det
  have hdet : g.det ≠ 0 := by
    intro h
    exact hf (by simpa [h] using hfit)
  rw [hfit, ← e.range_comp f]
  let b := Module.finBasis R N
  rw [b.length_quotient_range_eq_length_quotient_range_toMatrix,
    Matrix.length_quotient_range_mulVecLin_eq_ord_det _ (by
      rwa [LinearMap.det_toMatrix]), LinearMap.det_toMatrix, Ring.ord]

/-- Passing to the top exterior power preserves the cokernel length of an injective map between
finite free modules of the same rank over a Noetherian domain of dimension at most one. Both
lengths are the colength of the same nonzero zeroth Fitting ideal, so the ring may be singular. -/
theorem length_quotient_range_exteriorPower_top (f : M →ₗ[R] N) {n : ℕ}
    (hM : Module.finrank R M = n) (hN : Module.finrank R N = n) (hf : Function.Injective f) :
    Module.length R (⋀[R]^n N ⧸ range (exteriorPower.map n f)) =
      Module.length R (N ⧸ range f) := by
  have hr : Module.finrank R M = Module.finrank R N := hM.trans hN.symm
  have hfit := f.fittingIdeal_coker_zero_exteriorPower_top hM hN
  have hne := (f.fittingIdeal_coker_zero_ne_bot_iff hr).mpr hf
  rw [(exteriorPower.map n f).length_quotient_range_eq_length_quotient_fittingIdeal_zero
      (by rw [exteriorPower.finrank_eq, exteriorPower.finrank_eq, hr]) (hfit ▸ hne), hfit,
    f.length_quotient_range_eq_length_quotient_fittingIdeal_zero hr hne]

/-- **Cokernel length of a transpose.** The transpose `f^* : N^* → M^*` of an injective map
`f : M → N` between finite free modules of the same rank over a Noetherian domain of dimension at
most one has a cokernel of the same length as that of `f`. Both lengths are the colength of the
same nonzero zeroth Fitting ideal (`LinearMap.fittingIdeal_coker_zero_dualMap`), so the ring may
be singular. -/
theorem length_quotient_range_dualMap (f : M →ₗ[R] N) (hr : finrank R M = finrank R N)
    (hf : Function.Injective f) :
    Module.length R (Dual R M ⧸ range f.dualMap) = Module.length R (N ⧸ range f) := by
  have hne := (f.fittingIdeal_coker_zero_ne_bot_iff hr).mpr hf
  have hfit := f.fittingIdeal_coker_zero_dualMap hr
  rw [f.dualMap.length_quotient_range_eq_length_quotient_fittingIdeal_zero (by
      rw [(Free.chooseBasis R N).toDualEquiv.finrank_eq.symm,
        (Free.chooseBasis R M).toDualEquiv.finrank_eq.symm, hr]) (hfit ▸ hne), hfit,
    f.length_quotient_range_eq_length_quotient_fittingIdeal_zero hr hne]

end LinearMap

open IsDiscreteValuationRing Module

namespace Submodule

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {R F : Type*} [CommRing R] [Algebra O R] [AddCommGroup F] [Module R F] [Module O F]
  [IsScalarTower O R F]

/-- **Adjoining relations of finite length.** Let `O` be a discrete valuation ring with uniformizer
`ϖ`, `R` an `O`-algebra and `N` an `R`-submodule of `F`. If the image of an `O`-submodule `P` of
`F` in `F ⧸ N` has length at most `n`, then `ϖ ^ n` multiplies the minors of `N ⊔ span R P` into
those of `N`. -/
theorem pow_mul_mem_minorsIdeal_of_length_map_mkQ_le {ϖ : O} (hϖ : Irreducible ϖ)
    {N : Submodule R F} {P : Submodule O F} {n : ℕ}
    (hP : length O (P.map (N.restrictScalars O).mkQ) ≤ n) {k : ℕ} {d : R}
    (hd : d ∈ (N ⊔ span R (P : Set F)).minorsIdeal k) :
    algebraMap O R (ϖ ^ n) * d ∈ N.minorsIdeal k := by
  induction n generalizing N d with
  | zero =>
    have hPN : span R (P : Set F) ≤ N := span_le.2 fun x hx ↦ by
      have : Subsingleton (P.map (N.restrictScalars O).mkQ) :=
        length_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hP)
      have h : (N.restrictScalars O).mkQ x = 0 := congrArg Subtype.val
        (Subsingleton.elim (⟨_, mem_map_of_mem hx⟩ : P.map (N.restrictScalars O).mkQ) 0)
      simpa [Quotient.mk_eq_zero] using h
    rw [sup_eq_left.2 hPN] at hd
    simpa using hd
  | succ n ih =>
    by_cases hPN : P ≤ N.restrictScalars O
    · rw [sup_eq_left.2 (span_le.2 fun x hx ↦ by simpa using hPN hx)] at hd
      exact Ideal.mul_mem_left _ _ hd
    -- A nonzero class of the image of `P` killed by `ϖ`, lifted to `u ∈ P`.
    obtain ⟨u₀, hu₀P, hu₀N⟩ := not_le_iff_exists_mem_notMem.1 hPN
    have htors : Module.IsTorsion O (P.map (N.restrictScalars O).mkQ) :=
      isTorsion_of_length_ne_top (ne_top_of_le_ne_top (by simp) hP)
    obtain ⟨m, hy0, hϖy⟩ := TauCeti.exists_pow_smul_ne_zero_and_smul_eq_zero
      (w := (⟨_, mem_map_of_mem hu₀P⟩ : P.map (N.restrictScalars O).mkQ))
      (fun h ↦ hu₀N <| by simpa [Quotient.mk_eq_zero] using congrArg Subtype.val h)
      ((isTorsion'_powers_iff ϖ).1 ((isTorsion_iff_isTorsion'_powers hϖ).1 htors) _)
    generalize ϖ ^ m • (⟨_, mem_map_of_mem hu₀P⟩ : P.map (N.restrictScalars O).mkQ) = y
      at hy0 hϖy
    obtain ⟨y, hyP⟩ := y
    obtain ⟨u, huP, rfl⟩ := mem_map.1 hyP
    have huN : u ∉ N := fun h ↦ hy0 <| Subtype.ext <| by
      simpa [Quotient.mk_eq_zero] using h
    have hϖu : ϖ • u ∈ N := by
      simpa [← Quotient.mk_smul, Quotient.mk_eq_zero] using congrArg Subtype.val hϖy
    -- Adjoin `u`, at the cost of one factor `ϖ`.
    have hu : R ∙ u ≤ span R (P : Set F) := (span_singleton_le_iff_mem _ _).2 (subset_span huP)
    have hsup : N ⊔ R ∙ u ⊔ span R (P : Set F) = N ⊔ span R (P : Set F) := by
      rw [sup_assoc, sup_eq_right.2 hu]
    -- The image of `P` modulo `N ⊔ R ∙ u` is shorter by one.
    have hlen : length O (P.map ((N ⊔ R ∙ u).restrictScalars O).mkQ) ≤ n := by
      have h := (TauCeti.length_map_mkQ_add_one_le (P := P)
        (fun x hx ↦ (mem_sup_left hx : x ∈ N ⊔ R ∙ u)) huP
        ((restrictScalars_mem O _ _).2 (mem_sup_right (mem_span_singleton_self u)))
        (by simpa using huN)).trans hP
      exact (WithTop.add_le_add_iff_right ENat.one_ne_top).1 (by exact_mod_cast h)
    have h₁ := ih hlen (hsup ▸ hd)
    have hcolon : algebraMap O R ϖ ∈ N.colon {u} := mem_colon_singleton.2 (by
      rwa [algebraMap_smul])
    have h₂ := colon_mul_minorsIdeal_sup_span_singleton_le N u k (Ideal.mul_mem_mul hcolon h₁)
    rwa [← mul_assoc, ← map_mul, ← pow_succ'] at h₂

/-- **A minors ideal read along an `O`-algebra map.** Let `π : R → O` be an `O`-algebra map to a
discrete valuation ring and `N` an `R`-submodule of `R^ι`. Some `F` in the ideal of `#ι × #ι`
minors of `N` has `v(π F)` equal to the colength of the image of `N` in `O^ι`. -/
theorem exists_mem_minorsIdeal_addVal_eq_length {ι : Type*} [Fintype ι] (π : R →ₐ[O] O)
    (N : Submodule R (ι → R)) :
    ∃ F ∈ N.minorsIdeal (Fintype.card ι), addVal O (π F) =
      length O ((ι → O) ⧸ (N.restrictScalars O).map (π.toLinearMap.compLeft ι)) := by
  classical
  by_cases hN : length O ((ι → O) ⧸ (N.restrictScalars O).map (π.toLinearMap.compLeft ι)) = ⊤
  · exact ⟨0, zero_mem _, by rw [map_zero, AddValuation.map_zero, hN]⟩
  set U := (N.restrictScalars O).map (π.toLinearMap.compLeft ι)
  obtain ⟨B, hB⟩ := exists_matrix_span_range_row_eq U hN
  have hrow (i : ι) : B.row i ∈ U := hB ▸ subset_span ⟨i, rfl⟩
  choose n hn hnB using fun i ↦ mem_map.1 (hrow i)
  let e := Fintype.equivFin ι
  refine ⟨(Matrix.of fun i j ↦ n i j).det, ?_, ?_⟩
  · have h := det_mem_minorsIdeal (N := N) (fun k ↦ LinearMap.proj (e.symm k))
      (v := fun k ↦ n (e.symm k)) fun k ↦ (restrictScalars_mem O _ _).1 (hn _)
    rw [← Matrix.det_reindex_self e (Matrix.of fun i j ↦ n i j)]
    convert h using 2
    ext i j
    simp
  · rw [← hB, Matrix.length_quotient_span_range_eq_addVal_det, ← AlgHom.coe_toRingHom,
      RingHom.map_det]
    congr 2
    ext i j
    simpa using congr_fun (hnB i) j

end Submodule

namespace TauCeti

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **The zeroth Fitting ideal of a module of finite length.** Over a discrete valuation ring with
maximal ideal `𝔪`, a finite module `Y` of length `n` has `Fitt₀(Y) = 𝔪 ^ n`. -/
theorem fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq {Y : Type*} [AddCommGroup Y]
    [Module O Y] [Module.Finite O Y] {n : ℕ} (h : length O Y = n) :
    fittingIdeal O Y 0 = IsLocalRing.maximalIdeal O ^ n := by
  induction n generalizing Y with
  | zero =>
    have : Subsingleton Y := length_eq_zero_iff.mp (by exact_mod_cast h)
    rw [pow_zero, Ideal.one_eq_top, fittingIdeal_zero_eq_top_iff]
    infer_instance
  | succ n ih =>
    -- A maximal proper submodule `N` of `Y ≠ 0` has simple quotient `Y ⧸ N ≃ O ⧸ 𝔪`.
    have : Nontrivial Y := by
      rw [← not_subsingleton_iff_nontrivial, ← length_eq_zero_iff (R := O), h]
      exact_mod_cast n.succ_ne_zero
    obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule O Y)).resolve_left bot_ne_top
    have hsimple : IsSimpleModule O (Y ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
    rw [IsLocalRing.eq_maximalIdeal hI] at e
    have hexact := LinearMap.exact_subtype_mkQ N
    have hlen : length O N = n := by
      have hadd := length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        hexact
      rw [h, length_eq_one_iff.mpr hsimple] at hadd
      exact WithTop.add_right_cancel ENat.one_ne_top (by exact_mod_cast hadd.symm)
    have : Module.FinitePresentation O (Y ⧸ N) := Module.finitePresentation_of_finite O _
    rw [fittingIdeal_eq_mul_of_exact_of_finitePresentation N.injective_subtype N.mkQ_surjective
      hexact, ih hlen, fittingIdeal_congr e, fittingIdeal_quotient_zero, pow_succ]

/-- **An ideal containing the zeroth Fitting ideal has colength at most the length.** Over a
discrete valuation ring, if an ideal `J` contains the zeroth Fitting ideal of a finite module `Y`,
then `O ⧸ J` has length at most that of `Y`. -/
theorem length_quotient_le_length_of_fittingIdeal_zero_le {Y : Type*} [AddCommGroup Y]
    [Module O Y] [Module.Finite O Y] {J : Ideal O} (h : fittingIdeal O Y 0 ≤ J) :
    length O (O ⧸ J) ≤ length O Y := by
  cases hY : length O Y with
  | top => exact le_top
  | coe n =>
    rw [fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq hY] at h
    exact (length_quotient_anti h).trans (length_quotient_pow_maximalIdeal O n).le

/-- **The Fitting ideal of `M ⧸ 𝔪 ^ k M` for a module of type `e`.** Over a discrete valuation
ring with maximal ideal `𝔪`, if `M ≃ ∏ i, O ⧸ 𝔪 ^ e i`, then
`Fitt₀(M ⧸ 𝔪 ^ k M) = 𝔪 ^ ∑ i, min k (e i)`. So the zeroth Fitting ideals of the quotients
`M ⧸ 𝔪 ^ k M` read off the numbers `∑ i, min k (e i)`, which determine the type `e` up to
reordering and zero parts. -/
theorem fittingIdeal_zero_quotient_pow_maximalIdeal_smul_top {M : Type*} [AddCommGroup M]
    [Module O M] [Module.Finite O M] {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (f : M ≃ₗ[O] ∀ i, O ⧸ IsLocalRing.maximalIdeal O ^ e i) (k : ℕ) :
    fittingIdeal O (M ⧸ (IsLocalRing.maximalIdeal O ^ k • ⊤ : Submodule O M)) 0 =
      IsLocalRing.maximalIdeal O ^ ∑ i, min k (e i) :=
  fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq
    (IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top f k)

end TauCeti
