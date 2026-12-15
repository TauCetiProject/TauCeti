/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.RingTheory.FittingIdeal.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.Valuation.ColengthDvd
import TauCeti.RingTheory.Valuation.Ideal.Span

/-!
# Colength bounds and Fitting ideals

For submodules `M`, `N` of a module `V` over a commutative ring `O` and `z ∈ O`, the colength
bound `M ⊸_z N` (`Submodule.ColengthDvd M N z`: every finite family in `M` is carried into `N` by
a square matrix whose determinant divides `z`) is compared here with the zeroth Fitting ideal of
`M / (M ∩ N)`, written `M ⧸ N.comap M.subtype`. Neither `N ≤ M` nor any finiteness of `N` is
assumed.

For a finite family `Φ` spanning `M`, the zeroth Fitting ideal of `M / (M ∩ N)` is spanned by the
determinants of the square matrices that carry `Φ` into `N`. So for `M` finitely generated a
colength bound `M ⊸_z N` gives `z ∈ Fitt₀(M / (M ∩ N))`, over every commutative ring. Over a ring
with total divisibility (`PreValuationRing`, for instance a valuation domain) the converse holds,
since one of finitely many such determinants divides the others; for any `M`, finitely generated
or not, `M ⊸_z N` then holds exactly when `z ∈ Fitt₀(M₀ / (M₀ ∩ N))` for every finitely
generated `M₀ ≤ M`. Applied to `M = Q` and `N = 0`, this shows that over such a ring the zeroth
Fitting ideal of a finite module is contained in that of each of its finite submodules.

Over a general ring the converse fails: over `O = k[x, y, t]` with `𝔪 = (x, y, t)`,
`Fitt₀(O / 𝔪²) = 𝔪²` contains `x²`, but a matrix carrying `(x, y, t)` into `𝔪²` has its entries
in `𝔪` and its determinant in `𝔪³`, and no element of `𝔪³` divides `x²`. The same example,
`𝔪 / 𝔪² ≤ O / 𝔪²` with `Fitt₀(𝔪 / 𝔪²) = 𝔪³`, shows that the inclusion for submodules needs the
hypothesis on `O`.

For ideals `I` and `J` in a ring with total divisibility, the colength bound for the product
submodule `I × J` holds exactly when `z ∈ I * J`. In a ring of integers of a valued field,
the bound for `(a) × 𝔪` with `a ≠ 0` is the strict comparison `v(z) < v(a)`.

## Main results

* `Submodule.fittingIdeal_quotient_comap_subtype_eq_span_det`: for a finite family `Φ` spanning
  `M`, `Fitt₀(M / (M ∩ N))` is spanned by the determinants of the square matrices `A` with
  `∑ k, A i k • Φ k ∈ N` for every `i`.
* `Submodule.ColengthDvd.mem_fittingIdeal`: for `M` finitely generated, `M ⊸_z N` gives
  `z ∈ Fitt₀(M / (M ∩ N))`.
* `Submodule.colengthDvd_iff_mem_fittingIdeal`: over a ring with total divisibility, for `M`
  finitely generated, `M ⊸_z N` holds exactly when `z ∈ Fitt₀(M / (M ∩ N))`.
* `Submodule.colengthDvd_iff_forall_mem_fittingIdeal`: over a ring with total divisibility,
  `M ⊸_z N` holds exactly when `z ∈ Fitt₀(M₀ / (M₀ ∩ N))` for every finitely generated
  `M₀ ≤ M`.
* `Submodule.exists_mem_fittingIdeal_iff_exists_colengthDvd`: over a ring with total divisibility,
  a finite family lies in a finitely generated `M` with `z ∈ Fitt₀(M / (M ∩ N))` exactly when it
  lies in some `M` with `M ⊸_z N`.
* `TauCeti.fittingIdeal_zero_le_of_injective`: over a ring with total divisibility, an injective
  linear map `Q₀ → Q` of finite modules gives `Fitt₀(Q) ≤ Fitt₀(Q₀)`.
* `Ideal.colengthDvd_top_prod_iff_mem_mul`: the colength bounds for `I × J` form the ideal `I * J`.
* `Valuation.Integers.colengthDvd_top_prod_span_maximalIdeal_iff`: the strict valuation comparison
  holds in any presentation of the ring of integers.
* `Valuation.colengthDvd_top_prod_span_maximalIdeal_iff`: the comparison in the valuation subring.

## References

* [Stacks Project, Tag 07Z6](https://stacks.math.columbia.edu/tag/07Z6), for Fitting ideals.
* The colength bound is `New.ColengthDvd` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, which
  states no comparison with Fitting ideals.
-/

public section

namespace Submodule

open TauCeti

variable {O V : Type*} [CommRing O] [AddCommGroup V] [Module O V] {M N : Submodule O V} {z : O}

/-- **The Fitting ideal of `M / (M ∩ N)` through generators.** Let the finite family `Φ` span
`M`. Then the zeroth Fitting ideal of `M / (M ∩ N)` is spanned by the determinants of the square
matrices `A` with `∑ k, A i k • Φ k ∈ N` for every `i`. -/
theorem fittingIdeal_quotient_comap_subtype_eq_span_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Module.Finite O M] {Φ : ι → V} (hΦ : span O (Set.range Φ) = M) :
    fittingIdeal O (M ⧸ N.comap M.subtype) 0 =
      Ideal.span {r | ∃ A : Matrix ι ι O, (∀ i, ∑ k, A i k • Φ k ∈ N) ∧ A.det = r} := by
  nontriviality O
  -- the coefficient vectors of `Φ` map onto `M / (M ∩ N)`, with kernel the relations into `N`
  let comb : (ι → O) →ₗ[O] M := (Fintype.linearCombination O Φ).codRestrict M fun v ↦ by
    rw [← hΦ, ← Fintype.range_linearCombination]
    exact LinearMap.mem_range_self _ v
  let π := (N.comap M.subtype).mkQ ∘ₗ comb
  have hπ : Function.Surjective π := by
    refine (mkQ_surjective _).comp fun x ↦ ?_
    obtain ⟨v, hv⟩ : (x : V) ∈ LinearMap.range (Fintype.linearCombination O Φ) := by
      rw [Fintype.range_linearCombination, hΦ]
      exact x.property
    exact ⟨v, Subtype.ext hv⟩
  have hker (v : ι → O) : v ∈ LinearMap.ker π ↔ ∑ k, v k • Φ k ∈ N := by
    simp [π, comb, Quotient.mk_eq_zero, Fintype.linearCombination_apply]
  rw [fittingIdeal_eq_minorsIdeal_ker hπ, Module.finrank_fintype_fun_eq_card, Nat.sub_zero,
    minorsIdeal_card_eq_span_det]
  simp only [hker]

/-- **A colength bound lies in the Fitting ideal.** Over any commutative ring, for `M` finitely
generated, `M ⊸_z N` gives `z ∈ Fitt₀(M / (M ∩ N))`. -/
theorem ColengthDvd.mem_fittingIdeal [Module.Finite O M] (h : M.ColengthDvd N z) :
    z ∈ fittingIdeal O (M ⧸ N.comap M.subtype) 0 := by
  classical
  obtain ⟨n, Φ, hΦ⟩ := fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 ‹_›)
  obtain ⟨A, hdet, hA⟩ := h.exists_matrix Φ fun k ↦ hΦ ▸ subset_span ⟨k, rfl⟩
  rw [fittingIdeal_quotient_comap_subtype_eq_span_det hΦ]
  exact Ideal.mem_of_dvd _ hdet (Ideal.subset_span ⟨A, hA, rfl⟩)

/-- **Colength bounds are Fitting ideal bounds.** Over a commutative ring with total divisibility,
for instance a valuation domain, let `M` be finitely generated. Then the colength of `N` in `M`
divides `z` exactly when `z ∈ Fitt₀(M / (M ∩ N))`. The forward direction holds over every
commutative ring (`Submodule.ColengthDvd.mem_fittingIdeal`). For an endomorphism `y` with
`y(M) ⊆ M` and `N = y(M) + p ^ n M`, so that `M ∩ N = N`, it says that
`M ⊸_{p ^ l} (y(M) + p ^ n M)` holds exactly when `p ^ l ∈ Fitt₀(M / (y(M) + p ^ n M))`. -/
theorem colengthDvd_iff_mem_fittingIdeal [PreValuationRing O] [Module.Finite O M] :
    M.ColengthDvd N z ↔ z ∈ fittingIdeal O (M ⧸ N.comap M.subtype) 0 := by
  classical
  refine ⟨ColengthDvd.mem_fittingIdeal, fun hz ↦ ?_⟩
  obtain ⟨n, Φ, hΦ⟩ := fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 ‹_›)
  rw [fittingIdeal_quotient_comap_subtype_eq_span_det hΦ] at hz
  -- one of the determinants spanning the ideal divides `z`; the zero matrix shows there is one
  have hne :
      {r | ∃ A : Matrix (Fin n) (Fin n) O, (∀ i, ∑ k, A i k • Φ k ∈ N) ∧ A.det = r}.Nonempty :=
    ⟨_, 0, fun i ↦ by simp, rfl⟩
  obtain ⟨_, ⟨A, hA, rfl⟩, hdvd⟩ := Ideal.exists_mem_dvd_of_mem_span hne hz
  exact (colengthDvd_iff_exists_matrix hΦ).2 ⟨A, hdvd, hA⟩

/-- **Modules that are not finitely generated.** Over a commutative ring with total divisibility,
for instance a valuation domain, the colength of `N` in `M` divides `z` exactly when
`z ∈ Fitt₀(M₀ / (M₀ ∩ N))` for every finitely generated submodule `M₀ ≤ M`. -/
theorem colengthDvd_iff_forall_mem_fittingIdeal [PreValuationRing O] :
    M.ColengthDvd N z ↔
      ∀ M₀ ≤ M, ∀ [Module.Finite O M₀], z ∈ fittingIdeal O (M₀ ⧸ N.comap M₀.subtype) 0 := by
  refine ⟨fun h M₀ hM₀ _ ↦ (h.mono hM₀ le_rfl).mem_fittingIdeal,
    fun h ↦ colengthDvd_iff.2 fun n Φ hΦ ↦ ?_⟩
  -- the family lies in the finitely generated submodule that it spans
  have : Module.Finite O (span O (Set.range Φ)) := .span_of_finite O (Set.finite_range Φ)
  have hM₀ := h _ (span_le.2 (Set.range_subset_iff.2 hΦ))
  exact (colengthDvd_iff_mem_fittingIdeal.2 hM₀).exists_matrix Φ fun k ↦ subset_span ⟨k, rfl⟩

/-- **A finite family inside a bounded module.** Over a commutative ring with total divisibility,
for instance a valuation domain, let `y` be a finite family in `V`. Some finitely generated
submodule `M` containing `y` has `z ∈ Fitt₀(M / (M ∩ N))` exactly when some submodule `M`
containing `y`, finitely generated or not, has colength of `N` in `M` dividing `z`. -/
theorem exists_mem_fittingIdeal_iff_exists_colengthDvd [PreValuationRing O] {I : Type*}
    [Finite I] {y : I → V} :
    (∃ (M : Submodule O V) (_ : Module.Finite O M), (∀ i, y i ∈ M) ∧
      z ∈ fittingIdeal O (M ⧸ N.comap M.subtype) 0) ↔
      ∃ M : Submodule O V, (∀ i, y i ∈ M) ∧ M.ColengthDvd N z := by
  refine ⟨fun ⟨M, _, hy, hz⟩ ↦ ⟨M, hy, colengthDvd_iff_mem_fittingIdeal.2 hz⟩,
    fun ⟨M, hy, hM⟩ ↦ ?_⟩
  -- pass to the finitely generated submodule spanned by the family
  have : Module.Finite O (span O (Set.range y)) := .span_of_finite O (Set.finite_range y)
  have hle : span O (Set.range y) ≤ M := span_le.2 (Set.range_subset_iff.2 hy)
  exact ⟨_, this, fun i ↦ subset_span ⟨i, rfl⟩, (hM.mono hle le_rfl).mem_fittingIdeal⟩

end Submodule

namespace TauCeti

variable {O Q₀ Q : Type*} [CommRing O] [PreValuationRing O] [AddCommGroup Q₀] [Module O Q₀]
  [Module.Finite O Q₀] [AddCommGroup Q] [Module O Q] [Module.Finite O Q]

/-- **Fitting ideals of submodules.** Over a commutative ring with total divisibility, for
instance a valuation domain, an injective linear map `f : Q₀ → Q` of finite modules gives
`Fitt₀(Q) ≤ Fitt₀(Q₀)`: the zeroth Fitting ideal of a finite module is contained in that of each
of its finite submodules. -/
theorem fittingIdeal_zero_le_of_injective {f : Q₀ →ₗ[O] Q} (hf : Function.Injective f) :
    fittingIdeal O Q 0 ≤ fittingIdeal O Q₀ 0 := by
  -- a submodule `P` of `Q` is `P / (P ∩ 0)`
  have hquot (P : Submodule O Q) [Module.Finite O P] :
      fittingIdeal O (P ⧸ (⊥ : Submodule O Q).comap P.subtype) 0 = fittingIdeal O P 0 :=
    fittingIdeal_congr (Submodule.quotEquivOfEqBot _ (by simp)) 0
  have : Module.Finite O (⊤ : Submodule O Q) := .equiv Submodule.topEquiv.symm
  intro z hz
  rw [fittingIdeal_congr Submodule.topEquiv.symm, ← hquot,
    ← Submodule.colengthDvd_iff_mem_fittingIdeal] at hz
  rw [fittingIdeal_congr (LinearEquiv.ofInjective f hf), ← hquot]
  exact (hz.mono le_top le_rfl).mem_fittingIdeal

end TauCeti

open IsLocalRing Submodule TauCeti

namespace Ideal

/-- Over a ring with total divisibility, the colength bound for the product submodule
`I × J` holds exactly for the elements of the ideal `I * J`. -/
@[simp 900] theorem colengthDvd_top_prod_iff_mem_mul {R : Type*} [CommRing R] [PreValuationRing R]
    (I J : Ideal R) (z : R) :
    (⊤ : Submodule R (R × R)).ColengthDvd (Submodule.prod I J) z ↔ z ∈ I * J := by
  let N := Submodule.prod I J
  have e := LinearMap.quotientComapEquivOfSupEqTop (⊤ : Submodule R (R × R)).subtype N
    (by simp only [range_subtype, top_sup_eq])
  rw [colengthDvd_iff_mem_fittingIdeal, fittingIdeal_congr (e.trans (quotientProdEquiv I J)),
    fittingIdeal_prod_zero, fittingIdeal_quotient_zero, fittingIdeal_quotient_zero]

end Ideal

namespace Valuation

/-- The colength bound for the product of `(a)` and the maximal ideal in any ring of integers
of `v` holds exactly below the multiplicative valuation of the nonzero generator. -/
theorem Integers.colengthDvd_top_prod_span_maximalIdeal_iff {K Γ₀ O : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [CommRing O] [IsLocalRing O] [Algebra O K]
    {v : Valuation K Γ₀} (hv : v.Integers O)
    {a z : O} (ha : a ≠ 0) : (⊤ : Submodule O (O × O)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) (maximalIdeal O)) z ↔
        v (algebraMap O K z) < v (algebraMap O K a) := by
  let := hv.hom_inj.isDomain
  let := ValuationRing.of_integers v hv
  rw [Ideal.colengthDvd_top_prod_iff_mem_mul, Ideal.mem_span_singleton_mul]
  refine Iff.trans ?_ (hv.dvdNotUnit_iff_lt (x := a) (y := z))
  simp [DvdNotUnit, ha, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, eq_comm]

/-- In the integer subring of a valued field, product colength at `(a) × 𝔪` is the strict
multiplicative valuation comparison with the nonzero generator `a`. -/
@[simp 950] theorem colengthDvd_top_prod_span_maximalIdeal_iff {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {a z : v.integer} (ha : a ≠ 0) :
    (⊤ : Submodule v.integer (v.integer × v.integer)).ColengthDvd
      (Submodule.prod (Ideal.span {a}) (maximalIdeal v.integer)) z ↔ v (z : K) < v (a : K) :=
  (Valuation.integer.integers v).colengthDvd_top_prod_span_maximalIdeal_iff ha

end Valuation
