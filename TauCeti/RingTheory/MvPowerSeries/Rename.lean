/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Analysis.Normed.Group.Defs
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.Data.Finsupp.Sigma

/-!
# Renaming the variables of a multivariate power series

Gaps in Mathlib's `rename` API, in three groups. The first compares a renaming with another
operation on the same series — substitution, evaluation, or reading a single-variable
coefficient — together with one consequence of those comparisons: that reindexing a two-variable
series along `unitSumUnitEquivFinTwo` carries an associativity identity with it. The second says
where a renamed series *vanishes*: at every exponent that is nonzero at a variable outside the
image of the renaming. The third is about several renamings at once, into disjoint images: along
two embeddings with disjoint images, a common value forces both series to be the same constant,
and the coefficients of their product split along the two images; for finitely many series
renamed into the blocks `σ i` of `Σ i, σ i`, the coefficients of the product are the products of
the coefficients at the blocks `d.split i`. The same product-coefficient identity specializes to
multivariate polynomials (`MvPolynomial.coeff_prod_rename`), and from it one obtains a product
construction for finite integer dual functionals on monomial coefficients
(`MvPolynomial.exists_int_dual_coeffs_prod_rename`), which is used to deduce multi-place
additive-subgroup integrality from one-place integrality. Finally, renaming along an equivalence
moves each coefficient to the transported exponent, and so reindexes the weighted coefficient norms
from which Gauss norms and restrictedness are computed. Renaming along a `TendstoCofinite` map
is continuous for `WithPiTopology`; this lets one transport continuous power series
coordinates, as in the two-variable Iwasawa coordinate.

Substituting after renaming is the substitution along the renamed index, and evaluating after
renaming is the evaluation at the reindexed family: Mathlib has all these operations and the law
that lets them be compared — `rename_eq_subst`, which says a renaming *is* the substitution
sending each variable to a variable — but not the comparisons themselves, which is what a caller
reindexing a series needs.
Conversely, `killCompl_eq_subst` and its sum specializations express restriction by substitution.

Reading the coefficient of a single-variable monomial through a renaming along an embedding is
likewise available only through `coeff_embDomain_rename`, which speaks about `Finsupp.embDomain`;
at one variable raised to an arbitrary power the `single (e i) n` spelling is the more usable one.
When the target variable type is `Unit`, the renamed series is a univariate `PowerSeries`, and
the same coefficient is recorded in the `PowerSeries.coeff` spelling.

Associativity is where the two spellings of a two-variable series genuinely diverge: the named
form substitutes an already-substituted series through `pairSubstitution`, the `Fin 2` form
through a `Matrix.cons` family over `Fin 3`. Transporting the identity therefore means
reindexing the three-variable ambient ring as well, along
`TauCeti.unitSumUnitSumUnitEquivFinThree`.

## Main results

* `MvPowerSeries.continuous_rename`: renaming along a map with finite fibers is continuous in
  the coefficient topology.
* `MvPowerSeries.subst_rename`: substituting into `rename e p` reindexes the family, i.e. it is
  substituting `g ∘ e` into `p`.
* `PowerSeries.toMvPowerSeries_subst`: viewing a substitution of one-variable series in a single
  variable `i` substitutes the series viewed in `i`.
* `MvPowerSeries.coeff_single_rename`: the coefficient of `rename e p` at the single-variable
  monomial `single (e i) n` is the coefficient of `p` at `single i n`, for any exponent `n`.
* `PowerSeries.coeff_rename`: renaming the variables of `p` along `e : σ ≃ Unit` gives a
  univariate power series whose `n`-th coefficient is that of `p` at `single (e.symm ()) n`.
* `MvPowerSeries.aeval_rename`: evaluating `rename e p` at a family reindexes the family, i.e. it
  is evaluating `p` at that family precomposed with `e`.
* `MvPowerSeries.rename_unitSumUnitEquivFinTwo_assoc`: reindexing a two-variable associative
  series from `Unit ⊕ Unit` to `Fin 2` preserves its associativity identity.
* `MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero`: a renamed series vanishes at every
  exponent that is nonzero at a variable outside the image of the renaming.
* `MvPowerSeries.coeff_equivMapDomain_rename`: renaming along an equivalence moves the
  coefficient at `t` to the exponent `t` transported along the equivalence.
* `MvPowerSeries.weightedCoeff_renameEquiv`: renaming along an equivalence reindexes the
  weighted coefficient norms `‖coeff t f‖ * ∏ cᵢ ^ tᵢ` along the induced equivalence of exponents.
* `MvPowerSeries.killCompl_coe`: on polynomials, restricting to an embedded set of variables is
  `MvPolynomial.killCompl`.
* `MvPowerSeries.killCompl_rename_of_disjoint`: restricting a renamed series to a disjoint
  block of variables gives its constant term.
* `MvPowerSeries.eq_C_of_rename_eq_rename` and
  `MvPowerSeries.right_eq_C_of_rename_eq_rename`: renamings along embeddings with disjoint images
  agree only when both series are the same constant.
* `MvPowerSeries.coeff_embDomain_add_embDomain_rename_mul_rename`: along embeddings with disjoint
  images, the coefficient of a product of renamings at an exponent split along the two images is
  the product of the coefficients. `MvPowerSeries.coeff_sumElim_rename_inl_mul_rename_inr` is the
  case of the two embeddings into a disjoint union.
* `MvPowerSeries.coeff_prod_rename`: for finitely many series `p i` renamed into the blocks of
  `Σ i, σ i`, the coefficient of the product at `d` is `∏ i, coeff (d.split i) (p i)`.
* `MvPolynomial.coeff_prod_rename`, `MvPolynomial.coeff_prod_rename_mapDomain`, and
  `MvPolynomial.exists_int_dual_coeffs_prod_rename`: the polynomial specialization of
  `MvPowerSeries.coeff_prod_rename` (both over a sigma type and over a finite index set in a
  product alphabet) and the resulting product of finite integer dual functionals on monomial
  coefficients.

## Provenance

Apart from `MvPowerSeries.coeff_prod_rename` (see below), no external source. The first three
statements are gaps in Mathlib's `MvPowerSeries` API and each proof is a few steps of that same
API; the fourth is the reindexing they were extracted for, and
its proof rewrites both sides of the identity through the three-variable renaming. The vanishing
and disjointness lemmas are likewise gaps in that API, and are recorded here rather than inside
their callers because they carry no content beyond `rename`. The two `MvPolynomial` lemmas at the
end sit here alongside `MvPowerSeries.coeff_prod_rename` because `MvPolynomial.coeff_prod_rename`
specializes it directly and `MvPolynomial.exists_int_dual_coeffs_prod_rename` is its immediate
dual-functional consequence for multi-place integrality.

`MvPowerSeries.coeff_prod_rename` adapts `New.coeff_prod_rename_copyEmbedding` in
`src/New/Derivatives/Sharpness/BoundAttained.lean` of the Lean proof of the Riemann hypothesis by
Levent Alpöge with Claude, as published under Apache 2.0 at
<https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, where the copies
are `X × Fin k × Unit` with the embeddings `New.copyEmbedding b` and the exponent
`New.copyExponent α`, over a commutative ring and for finitely many variables. Here the blocks are
the summands of an arbitrary sigma type, over every commutative semiring.
-/

public section

namespace MvPowerSeries

open Filter Finsupp TauCeti

variable {σ τ υ R : Type*}

open scoped WithPiTopology in
/-- Renaming variables along a map with finite fibers is continuous in the coefficient topology. -/
@[fun_prop]
theorem continuous_rename [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R]
    (f : σ → τ) [TendstoCofinite f] : Continuous (rename (R := R) f) := by
  refine continuous_pi fun d ↦ ?_
  simpa only [← coeff_apply, coeff_rename] using
    (continuous_finsetSum _ fun j _ ↦ WithPiTopology.continuous_coeff R j)

section CommSemiring

variable [CommSemiring R]

/-- **A single-variable monomial's coefficient survives a renaming along an embedding**, for any
exponent `n`. Mathlib's `coeff_embDomain_rename` states this through `Finsupp.embDomain`; at one
variable the `single (e i) n` spelling is the one a caller meets. -/
@[simp]
theorem coeff_single_rename (e : σ ↪ τ) (p : MvPowerSeries σ R) (i : σ) (n : ℕ) :
    coeff (single (e i) n) (rename e p) = coeff (single i n) p := by
  rw [← embDomain_single, coeff_embDomain_rename]

/-- **A series renamed onto the variable type `Unit` is read as a univariate power series**: its
`n`-th `PowerSeries` coefficient is the coefficient of `p` at the `n`-th power of the variable
`e.symm ()`. This is `MvPowerSeries.coeff_single_rename` in the `PowerSeries.coeff` spelling that
Mathlib's univariate API uses. -/
@[simp]
theorem _root_.PowerSeries.coeff_rename (e : σ ≃ Unit) (p : MvPowerSeries σ R) (n : ℕ) :
    PowerSeries.coeff n (rename e p) = MvPowerSeries.coeff (single (e.symm ()) n) p := by
  rw [← PowerSeries.coeff_coeToMvPowerSeries]
  exact coeff_single_rename e.toEmbedding p (e.symm ()) n

/-- **A renamed series has no exponent outside the image of `e`**: if `ν` is nonzero at a variable
`j` that `e` misses, then `ν` is not in the range of `Finsupp.mapDomain e`, so the coefficient
vanishes. This is Mathlib's `MvPowerSeries.coeff_rename_eq_zero` with the witness of
non-membership supplied by a single variable. -/
theorem coeff_rename_eq_zero_of_apply_ne_zero (e : σ ↪ τ) (p : MvPowerSeries σ R) {ν : τ →₀ ℕ}
    {j : τ} (hj : j ∉ Set.range e) (hν : ν j ≠ 0) : coeff ν (rename e p) = 0 :=
  coeff_rename_eq_zero _ _ fun ⟨s, hs⟩ ↦ hν (hs ▸ mapDomain_of_notMem_range s j hj)

/-- **Renaming along an equivalence moves each coefficient to the transported exponent**: the
coefficient of `rename e p` at `t` transported along `e : σ ≃ τ` is the coefficient of `p` at `t`.
This is Mathlib's `coeff_embDomain_rename` in the `Finsupp.equivMapDomain` spelling. -/
@[simp]
theorem coeff_equivMapDomain_rename (e : σ ≃ τ) (p : MvPowerSeries σ R) (t : σ →₀ ℕ) :
    coeff (t.equivMapDomain e) (rename e p) = coeff t p := by
  simpa [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain] using
    coeff_embDomain_rename e.toEmbedding p t

/-- **Renaming along an equivalence reindexes the weighted coefficients**: the weighted
coefficient norms `‖coeff t f‖ * ∏ (c ∘ e) i ^ t i` of a series `f` are those of its renaming
along `e : σ ≃ τ` at the polyradii `c`, read at the exponent `t` transported along `e`. Gauss norms
and restrictedness of renamed series are computed from this identity. -/
theorem weightedCoeff_renameEquiv [Norm R] (e : σ ≃ τ) (c : τ → ℝ) (f : MvPowerSeries σ R) :
    (fun t : σ →₀ ℕ ↦ ‖coeff t f‖ * t.prod ((c ∘ e) · ^ ·)) =
      (fun u : τ →₀ ℕ ↦ ‖coeff u (renameEquiv R e f)‖ * u.prod (c · ^ ·)) ∘
        Finsupp.equivCongrLeft e := by
  funext t
  simp [Finsupp.prod_equivMapDomain]

/-- Restricting to an embedded set of variables preserves the constant coefficient. -/
@[simp]
theorem constantCoeff_killCompl (e : σ ↪ τ) (p : MvPowerSeries τ R) :
    constantCoeff (killCompl e p) = constantCoeff p := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, embDomain_zero]

/-- Restricting a polynomial, as a power series, to an embedded set of variables is
`MvPolynomial.killCompl`. -/
@[simp]
theorem killCompl_coe (e : σ ↪ τ) (p : MvPolynomial τ R) :
    killCompl e (p : MvPowerSeries τ R) = (p.killCompl e.injective : MvPowerSeries σ R) := by
  ext s
  rw [coeff_killCompl, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_killCompl,
    embDomain_eq_mapDomain]

section Disjoint

variable {σ₁ σ₂ : Type*} {e₁ : σ₁ ↪ τ} {e₂ : σ₂ ↪ τ} {a : MvPowerSeries σ₁ R}
  {b : MvPowerSeries σ₂ R}

/-- Restricting a series renamed along `e₁` to a disjoint block `e₂` leaves only its constant
coefficient. -/
theorem killCompl_rename_of_disjoint (hdisj : ∀ i j, e₁ i ≠ e₂ j) :
    killCompl e₂ (rename e₁ a) = C (constantCoeff a) := by
  classical
  ext d
  rw [coeff_killCompl, coeff_C]
  split_ifs with hd
  · rw [hd, embDomain_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_rename]
  · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hd
    apply coeff_rename_eq_zero_of_apply_ne_zero e₁ a (j := e₂ j)
    · exact fun ⟨k, hk⟩ ↦ hdisj k j hk
    · simpa only [embDomain_apply_self, zero_apply] using hj

/-- **Renamings along embeddings with disjoint images agree only on constants**: if
`rename e₁ a = rename e₂ b` and no `e₁ i` is an `e₂ j`, then `a` is the constant series at its own
constant coefficient. `MvPowerSeries.right_eq_C_of_rename_eq_rename` is the companion for `b`,
which is the constant series at the *same* constant. The two series need not be indexed by the
same type: only the images of `e₁` and `e₂` inside `τ` have to be disjoint. -/
theorem eq_C_of_rename_eq_rename (hdisj : ∀ i j, e₁ i ≠ e₂ j) (h : rename e₁ a = rename e₂ b) :
    a = C (constantCoeff a) := by
  classical
  ext s
  rw [coeff_C]
  split_ifs with hs
  · rw [hs, coeff_zero_eq_constantCoeff_apply]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
  rw [← coeff_embDomain_rename e₁, h, coeff_rename_eq_zero_of_apply_ne_zero e₂ b
    (j := e₁ i) (fun ⟨j, hj⟩ ↦ hdisj i j hj.symm) (by simpa using hi)]

/-- **Both sides are the same constant**: the companion of
`MvPowerSeries.eq_C_of_rename_eq_rename` for `b`. Reading the constant coefficient through the
renamings identifies the two constants, so the two series are equal as well. -/
theorem right_eq_C_of_rename_eq_rename (hdisj : ∀ i j, e₁ i ≠ e₂ j)
    (h : rename e₁ a = rename e₂ b) : b = C (constantCoeff a) := by
  have hconst : constantCoeff b = constantCoeff a := by
    rw [← constantCoeff_rename (f := e₂) b, ← h, constantCoeff_rename]
  rw [← hconst]
  exact eq_C_of_rename_eq_rename (fun i j ↦ (hdisj j i).symm) h.symm

variable (a b) in
/-- **The coefficients of a product of renamings along embeddings with disjoint images** are
products of coefficients: at the exponent `μ` carried to the image of `e₁` plus `ν` carried to the
image of `e₂`, the coefficient of `rename e₁ a * rename e₂ b` is that of `a` at `μ` times that of
`b` at `ν`. The only way to split this exponent between the two renamed series, both nonzero, is
along the two images. -/
theorem coeff_embDomain_add_embDomain_rename_mul_rename (hdisj : ∀ i j, e₁ i ≠ e₂ j)
    (μ : σ₁ →₀ ℕ) (ν : σ₂ →₀ ℕ) :
    coeff (μ.embDomain e₁ + ν.embDomain e₂) (rename e₁ a * rename e₂ b) =
      coeff μ a * coeff ν b := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (μ.embDomain e₁, ν.embDomain e₂)]
  · rw [coeff_embDomain_rename, coeff_embDomain_rename]
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    by_cases hp : p ∈ Set.range (mapDomain e₁)
    · by_cases hq : q ∈ Set.range (mapDomain e₂)
      · obtain ⟨s, rfl⟩ := hp
        obtain ⟨t, rfl⟩ := hq
        simp only [← embDomain_eq_mapDomain] at hpq hne
        have h₁ : ∀ (x : σ₂ →₀ ℕ) i, x.embDomain e₂ (e₁ i) = 0 := fun x i ↦
          embDomain_of_notMem_range _ _ _ fun ⟨j, hj⟩ ↦ hdisj i j hj.symm
        have h₂ : ∀ (x : σ₁ →₀ ℕ) j, x.embDomain e₁ (e₂ j) = 0 := fun x j ↦
          embDomain_of_notMem_range _ _ _ fun ⟨i, hi⟩ ↦ hdisj i j hi
        have hs : s = μ := by
          ext i
          simpa [embDomain_apply_self, h₁] using congr($hpq (e₁ i))
        have ht : t = ν := by
          ext j
          simpa [embDomain_apply_self, h₂] using congr($hpq (e₂ j))
        exact (hne (by rw [hs, ht])).elim
      · rw [coeff_rename_eq_zero _ _ hq, mul_zero]
    · rw [coeff_rename_eq_zero _ _ hp, zero_mul]
  · exact fun h ↦ (h (by simp)).elim

end Disjoint

/-- The coefficients of a product of two series in disjoint sets of variables `σ` and `τ`: at the
exponent `μ` on `σ` and `ν` on `τ`, the coefficient is that of `a` at `μ` times that of `b` at `ν`.
-/
theorem coeff_sumElim_rename_inl_mul_rename_inr {τ : Type*} (a : MvPowerSeries σ R)
    (b : MvPowerSeries τ R) (μ : σ →₀ ℕ) (ν : τ →₀ ℕ) :
    coeff (μ.sumElim ν)
        (rename Function.Embedding.inl a * rename Function.Embedding.inr b) =
      coeff μ a * coeff ν b := by
  rw [← coeff_embDomain_add_embDomain_rename_mul_rename a b (e₁ := Function.Embedding.inl)
    (e₂ := Function.Embedding.inr) (by simp)]
  simp [← Finsupp.sumElim_add]

/-- **The coefficients of a product of series in disjoint blocks of variables** are products of
coefficients. For finitely many blocks `σ i`, with each series `p i` renamed into the block `i` of
the variables `Σ i, σ i`, the coefficient of the product at `d` is the product over `i` of the
coefficients of `p i` at the block `d.split i` of `d`. -/
theorem coeff_prod_rename {ι : Type*} [Fintype ι] {σ : ι → Type*}
    (p : ∀ i, MvPowerSeries (σ i) R) (d : (Σ i, σ i) →₀ ℕ) :
    coeff d (∏ i, rename (Function.Embedding.sigmaMk i) (p i)) = ∏ i, coeff (d.split i) (p i) := by
  classical
  -- The only nonzero term of `coeff_prod` takes the block `i` of `d` from the factor `i`.
  let l₀ : ι →₀ ((Σ i, σ i) →₀ ℕ) := equivFunOnFinite.symm fun i ↦ (d.split i).embSigma
  have h_l₀ (i : ι) : l₀ i = (d.split i).embSigma := by
    simp [l₀]
  have h_mem : l₀ ∈ Finset.univ.finsuppAntidiag d := by
    refine Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩
    simp only [h_l₀]
    exact sum_embSigma_split d
  -- In a nonzero term every exponent lies in its block, and then the sum fixes the blocks.
  have h_other (l : ι →₀ ((Σ i, σ i) →₀ ℕ)) (hl : l ∈ Finset.univ.finsuppAntidiag d)
      (hne : l ≠ l₀) : ∏ i, coeff (l i) (rename (Function.Embedding.sigmaMk i) (p i)) = 0 := by
    by_contra h_prod
    have h_range (i : ι) : l i ∈ Set.range (embSigma (ι := σ) (M := ℕ) (k := i)) := by
      by_contra hi
      refine h_prod (Finset.prod_eq_zero (Finset.mem_univ i) (coeff_rename_eq_zero _ _ ?_))
      exact fun ⟨v, hv⟩ ↦ hi ⟨v, by rw [embSigma, embDomain_eq_mapDomain, hv]⟩
    choose a ha using h_range
    have h_sum : ∑ i, (a i).embSigma = d := by
      simpa only [ha] using (Finset.mem_finsuppAntidiag.1 hl).1
    refine hne (Finsupp.ext fun i ↦ ?_)
    rw [h_l₀, ← ha, ← h_sum, split_sum_embSigma a (Finset.mem_univ i)]
  rw [coeff_prod, Finset.sum_eq_single_of_mem l₀ h_mem h_other]
  -- `embSigma` is `embDomain` along `Function.Embedding.sigmaMk`, the renaming of the factors.
  exact Finset.prod_congr rfl fun i _ ↦ by rw [h_l₀, embSigma, coeff_embDomain_rename]

end CommSemiring

section CommRing

variable [CommRing R]

/-- Restricting to an embedded set of variables substitutes zero for variables outside the
image and reindexes variables in the image. -/
theorem killCompl_eq_subst (e : σ ↪ τ)
    (p : MvPowerSeries τ R) : killCompl e p = p.subst (fun j ↦ killCompl e (X j)) := by
  have ha : HasSubst (fun j ↦ killCompl (R := R) e (X j)) :=
    { const_coeff := fun j ↦ by simp
      coeff_zero := fun d ↦ by
        simpa only [coeff_killCompl] using (HasSubst.X (S := R)).coeff_zero (embDomain e d) }
  have hp : p.subst (X (R := R)) = p := congrFun subst_self p
  ext d
  conv_lhs => rw [coeff_killCompl, ← hp, coeff_subst HasSubst.X]
  rw [coeff_subst ha]
  exact finsum_congr fun n ↦ by
    simp only [← coeff_killCompl, map_finsuppProd, map_pow]

/-- Setting the right variables of `p` to zero restricts it to the left summand. -/
theorem subst_sumElim_X_zero (p : MvPowerSeries (σ ⊕ τ) R) :
    p.subst (Sum.elim X (fun _ ↦ 0)) = killCompl Function.Embedding.inl p := by
  refine (congrArg (fun a ↦ p.subst a) ?_).trans (killCompl_eq_subst _ _).symm
  ext (j | j) : 1
  · exact (killCompl_X (e := Function.Embedding.inl) j).symm
  · exact (killCompl_X_eq_zero (e := Function.Embedding.inl) (by simp)).symm

/-- Setting the left variables of `p` to zero restricts it to the right summand. -/
theorem subst_sumElim_zero_X (p : MvPowerSeries (σ ⊕ τ) R) :
    p.subst (Sum.elim (fun _ ↦ 0) X) = killCompl Function.Embedding.inr p := by
  refine (congrArg (fun a ↦ p.subst a) ?_).trans (killCompl_eq_subst _ _).symm
  ext (j | j) : 1
  · exact (killCompl_X_eq_zero (e := Function.Embedding.inr) (by simp)).symm
  · exact (killCompl_X (e := Function.Embedding.inr) j).symm

private theorem rename_unitSumUnitEquivFinTwo_assoc_left_family
    (p : MvPowerSeries (Unit ⊕ Unit) R) :
    (![subst (![X 0, X 1] ∘ unitSumUnitEquivFinTwo) p, X 2] ∘
        unitSumUnitEquivFinTwo) =
      (fun s ↦ subst (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree)
        (pairSubstitution (subst
            (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
              (X (Sum.inr (Sum.inl ())))) p) (X (Sum.inr (Sum.inr ()))) s)) := by
  have h₀₁ : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) := hasSubst_pair (by simp) (by simp)
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  funext s
  rcases s with u | u <;> cases u
  · simp only [Function.comp_apply, unitSumUnitEquivFinTwo_inl, Matrix.cons_val_zero,
      Sum.elim_inl]
    rw [subst_comp_subst_apply h₀₁ hrename]
    congr 1
    funext t
    rcases t with v | v <;> cases v
    · simp [subst_X hrename]
    · simp [subst_X hrename]
  · simp [subst_X hrename]

private theorem rename_unitSumUnitEquivFinTwo_assoc_right_family
    (p : MvPowerSeries (Unit ⊕ Unit) R) :
    (![X 0, subst (![X 1, X 2] ∘ unitSumUnitEquivFinTwo) p] ∘
        unitSumUnitEquivFinTwo) =
      (fun s ↦ subst (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree)
        (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (subst
            (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ())))) p) s)) := by
  have h₁₂ : HasSubst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) :=
    hasSubst_pair (by simp) (by simp)
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  funext s
  rcases s with u | u <;> cases u
  · simp [subst_X hrename]
  · simp only [Function.comp_apply, unitSumUnitEquivFinTwo_inr, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Sum.elim_inr]
    rw [subst_comp_subst_apply h₁₂ hrename]
    congr 1
    funext t
    rcases t with v | v <;> cases v
    · simp [subst_X hrename]
    · simp [subst_X hrename]

/-- **Substituting into a renamed series reindexes the family**: `rename e p` followed by
substituting `g` is `p` with `g ∘ e` substituted.

Both hypotheses are the ones the two operations already carry: `rename` needs `e` to have finite
fibres (`TendstoCofinite`) for the renamed coefficients to be well defined, and `subst` needs
`HasSubst g`. Nothing is assumed about `e` beyond that — in particular it need not be injective,
since a collision merely substitutes the same series for two variables. -/
theorem subst_rename (e : σ → τ) [TendstoCofinite e] (p : MvPowerSeries σ R)
    {g : τ → MvPowerSeries υ R} (hg : HasSubst g) :
    (rename e p).subst g = p.subst (g ∘ e) := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hg]
  simp [subst_X hg, Function.comp_def]

/-- Renaming along a map with finite fibres preserves admissibility for substitution. -/
theorem HasSubst.rename {ι : Type*} {a : ι → MvPowerSeries σ R} (ha : HasSubst a)
    (e : σ → τ) [TendstoCofinite e] : HasSubst (fun i ↦ rename e (a i)) := by
  simpa only [rename_eq_subst, substAlgHom_apply] using ha.comp (HasSubst.X_comp e)

/-- Renaming the result of a substitution is the substitution of the renamed series. -/
theorem rename_subst (e : τ → υ) [TendstoCofinite e] (p : MvPowerSeries σ R)
    {g : σ → MvPowerSeries τ R} (hg : HasSubst g) :
    rename e (p.subst g) = p.subst (fun i ↦ rename e (g i)) := by
  simpa only [rename_eq_subst, Function.comp_def] using
    (subst_comp_subst_apply hg (HasSubst.X_comp e) p)

/-- Viewing a substitution of one-variable series in the single variable `i` is substituting the
one-variable series viewed in that variable: `toMvPowerSeries` is a renaming, so this is
`MvPowerSeries.rename_subst`. -/
theorem _root_.PowerSeries.toMvPowerSeries_subst (i : τ) (p : MvPowerSeries σ R)
    {a : σ → PowerSeries R} (ha : HasSubst a) :
    PowerSeries.toMvPowerSeries i (p.subst a : PowerSeries R) =
      p.subst fun j ↦ PowerSeries.toMvPowerSeries i (a j) :=
  rename_subst _ p ha

/-- Reindexing an associative two-variable series from `Unit ⊕ Unit` to `Fin 2` preserves
associativity in Mathlib's three-variable convention.

The source identity uses the named left, middle, and right variables supplied by the nested sum;
the target is exactly the identity expected by `FormalGroup.assoc`. -/
theorem rename_unitSumUnitEquivFinTwo_assoc (p : MvPowerSeries (Unit ⊕ Unit) R)
    (hp : constantCoeff p = 0)
    (hassoc :
      subst (pairSubstitution
          (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
            (X (Sum.inr (Sum.inl ())))) p)
          (X (Sum.inr (Sum.inr ())))) p =
        subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
          (subst (pairSubstitution (X (Sum.inr (Sum.inl ())))
            (X (Sum.inr (Sum.inr ())))) p)) p) :
    subst ![subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1]
        (rename unitSumUnitEquivFinTwo p), X 2]
        (rename unitSumUnitEquivFinTwo p) =
      subst ![(X 0 : MvPowerSeries (Fin 3) R),
        subst ![X 1, X 2] (rename unitSumUnitEquivFinTwo p)]
        (rename unitSumUnitEquivFinTwo p) := by
  have hzero : constantCoeff (rename unitSumUnitEquivFinTwo p) = 0 := by simp [hp]
  obtain hleft := HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hzero
  obtain hright := HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hzero
  rw [subst_rename unitSumUnitEquivFinTwo _ hleft,
    subst_rename unitSumUnitEquivFinTwo _ hright]
  rw [subst_rename unitSumUnitEquivFinTwo _ HasSubst.X_X,
    subst_rename unitSumUnitEquivFinTwo _ HasSubst.X_X]
  have h₀₁ : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) := hasSubst_pair (by simp) (by simp)
  have h₁₂ : HasSubst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) :=
    hasSubst_pair (by simp) (by simp)
  have hz₀₁ : constantCoeff (subst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
        (X (Sum.inr (Sum.inl ())))) p) = 0 :=
    constantCoeff_subst_eq_zero h₀₁ (by rintro (u | u) <;> simp) hp
  have hz₁₂ : constantCoeff (subst
      (pairSubstitution (X (Sum.inr (Sum.inl ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (X (Sum.inr (Sum.inr ())))) p) = 0 :=
    constantCoeff_subst_eq_zero h₁₂ (by rintro (u | u) <;> simp) hp
  have hsourceLeft : HasSubst
      (pairSubstitution (subst
          (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
            (X (Sum.inr (Sum.inl ())))) p) (X (Sum.inr (Sum.inr ())))) :=
              hasSubst_pair hz₀₁ (by simp)
  have hsourceRight : HasSubst
      (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) (subst
          (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ())))) p)) :=
            hasSubst_pair (by simp) hz₁₂
  have hrename : HasSubst
      (X (R := R) ∘ unitSumUnitSumUnitEquivFinThree) := HasSubst.X_comp _
  have h := congrArg (rename unitSumUnitSumUnitEquivFinThree) hassoc
  simp only [rename_eq_subst] at h
  rw [subst_comp_subst_apply hsourceLeft hrename,
    subst_comp_subst_apply hsourceRight hrename] at h
  rw [rename_unitSumUnitEquivFinTwo_assoc_left_family p,
    rename_unitSumUnitEquivFinTwo_assoc_right_family p]
  exact h

end CommRing

section Eval

open WithPiTopology

variable [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [T2Space S] [CompleteSpace S] [Algebra R S] [ContinuousSMul R S]

/-- **Evaluating a renamed series reindexes the family**: evaluating `rename e p` at `a` is
evaluating `p` at `a` precomposed with `e`. This is the evaluation counterpart of `subst_rename`,
and Mathlib has neither.

The reindexed family is a separate argument `b` together with the pointwise equation
`b s = a (e s)`, rather than the composite `a ∘ e` itself, because `aeval` carries its family in
the type of its `HasEval` argument: a caller who knows the reindexed family in a simplified form
cannot rewrite it under `aeval` afterwards, and supplying it here is the only way to state the
evaluation it actually wants. -/
theorem aeval_rename (e : σ → τ) [TendstoCofinite e] {a : τ → S} {b : σ → S} (ha : HasEval a)
    (hab : ∀ s, b s = a (e s)) (p : MvPowerSeries σ R) :
    aeval ha (rename e p) = eval₂ (algebraMap R S) b p := by
  have hb : HasEval b := by
    rw [show b = a ∘ e from funext hab]
    exact ⟨fun s ↦ ha.hpow (e s), ha.tendsto_zero.comp (TendstoCofinite.tendsto_cofinite e)⟩
  have hfam : (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) = b := by
    funext s
    rw [coe_aeval, Function.comp_apply, eval₂_X, hab]
  have hb' : HasEval fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R) := by
    rw [hfam]; exact hb
  rw [rename_eq_subst, aeval_subst (HasSubst.X_comp e) (continuous_aeval ha) hb' p]
  calc (aeval hb') p
      = eval₂ (algebraMap R S) (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) p :=
        congrFun (coe_aeval hb') p
    _ = eval₂ (algebraMap R S) b p := by rw [hfam]

end Eval

end MvPowerSeries

namespace MvPolynomial

/-- The `m`-th coefficient of a finite product of polynomials in disjoint variable blocks indexed
by `Φ` is the product of the factor coefficients at the slices of `m`. -/
theorem coeff_prod_rename {R Φ : Type*} [CommSemiring R] [Fintype Φ] {σ : Φ → Type*}
    (p : ∀ τ, MvPolynomial (σ τ) R) (m : (Σ τ, σ τ) →₀ ℕ) :
    (∏ τ : Φ, rename (Sigma.mk τ) (p τ)).coeff m =
      ∏ τ : Φ, (p τ).coeff (Finsupp.sigmaFinsuppEquivPiFinsupp m τ) := by
  have h := MvPowerSeries.coeff_prod_rename (fun τ ↦ (p τ : MvPowerSeries (σ τ) R)) m
  have hσ (τ : Φ) : (⇑(Function.Embedding.sigmaMk (β := σ) τ) : σ τ → Σ τ, σ τ) = Sigma.mk τ :=
    funext (Function.Embedding.sigmaMk_apply τ)
  simp only [MvPowerSeries.rename_coe, hσ, MvPolynomial.coeff_coe] at h
  have hprod : (∏ τ : Φ, ((rename (Sigma.mk τ) (p τ) :
      MvPolynomial (Σ τ, σ τ) R) : MvPowerSeries (Σ τ, σ τ) R)) =
      ((∏ τ : Φ, rename (Sigma.mk τ) (p τ) : MvPolynomial (Σ τ, σ τ) R) :
        MvPowerSeries (Σ τ, σ τ) R) :=
    (map_prod coeToMvPowerSeries.ringHom _ _).symm
  rw [hprod, MvPolynomial.coeff_coe] at h
  exact h.trans (Finset.prod_congr rfl fun τ _ ↦ congrArg (p τ).coeff
    (Finsupp.ext fun x ↦ (Finsupp.split_apply m τ x).trans
      (Finsupp.sigmaFinsuppEquivPiFinsupp_apply m τ x).symm))

/-- Extracting the coefficient of a sum of disjoint block-exponents from a product of polynomials
renamed into disjoint variable blocks `(·, s)` factors as the product of the individual
coefficients. -/
theorem coeff_prod_rename_mapDomain {ι κ R : Type*} [CommSemiring R]
    (S : Finset κ) (p : κ → MvPolynomial ι R) (d : κ → (ι →₀ ℕ)) :
    (∏ s ∈ S, rename (fun b : ι ↦ (b, s)) (p s)).coeff
        (∑ s ∈ S, (d s).mapDomain (fun b : ι ↦ (b, s))) =
      ∏ s ∈ S, (p s).coeff (d s) := by
  let f : (Σ _ : ↥S, ι) → ι × κ := fun x ↦ (x.2, x.1.val)
  have hf : Function.Injective f := by
    rintro ⟨⟨s₁, _⟩, b₁⟩ ⟨⟨s₂, _⟩, b₂⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  have hprod : (∏ s ∈ S, rename (fun b : ι ↦ (b, s)) (p s)) =
      rename f (∏ s : ↥S, rename (Sigma.mk s) (p s.val)) := by
    rw [← Finset.prod_coe_sort, map_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [rename_rename]
    rfl
  have hsum : (∑ s ∈ S, (d s).mapDomain (fun b : ι ↦ (b, s))) =
      (∑ s : ↥S, Finsupp.embSigma (ι := fun _ : ↥S ↦ ι) (k := s) (d s.val)).mapDomain f := by
    rw [← Finset.sum_coe_sort, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finsupp.embSigma, Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    rfl
  rw [hprod, hsum, coeff_rename_mapDomain _ hf, coeff_prod_rename, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun (s : ↥S) _ ↦ congrArg (p s.val).coeff ?_
  have hsplit : Finsupp.sigmaFinsuppEquivPiFinsupp
      (∑ t : ↥S, Finsupp.embSigma (ι := fun _ : ↥S ↦ ι) (k := t) (d t.val)) s =
      (∑ t : ↥S, Finsupp.embSigma (ι := fun _ : ↥S ↦ ι) (k := t) (d t.val)).split s :=
    Finsupp.ext fun b ↦ (Finsupp.sigmaFinsuppEquivPiFinsupp_apply _ _ _).trans
      (Finsupp.split_apply _ _ _).symm
  rw [hsplit, Finsupp.split_sum_embSigma (ι := fun _ : ↥S ↦ ι) (fun t : ↥S ↦ d t.val)
    (Finset.mem_univ s)]

/-- If each factor family `f τ : ι τ → MvPolynomial (σ τ) ℤ` admits finite integer dual functionals
on monomial coefficients, then the product family `U ↦ ∏ τ, rename (Sigma.mk τ) (f τ (U τ))` also
admits finite integer dual functionals on monomial coefficients. -/
theorem exists_int_dual_coeffs_prod_rename {Φ : Type*} [Fintype Φ] {ι σ : Φ → Type*}
    (f : ∀ τ, ι τ → MvPolynomial (σ τ) ℤ) [∀ τ, DecidableEq (ι τ)] [DecidableEq (∀ τ, ι τ)]
    (hf : ∀ τ : Φ, ∃ (Sτ : Finset (σ τ →₀ ℕ)) (cτ : ι τ → (σ τ →₀ ℕ) → ℤ),
      ∀ t u : ι τ, ∑ m ∈ Sτ, cτ t m * (f τ u).coeff m = if t = u then 1 else 0) :
    ∃ (S : Finset ((Σ τ : Φ, σ τ) →₀ ℕ)) (c : (∀ τ, ι τ) → ((Σ τ : Φ, σ τ) →₀ ℕ) → ℤ),
      ∀ T U : ∀ τ, ι τ,
        ∑ m ∈ S, c T m * (∏ τ : Φ, rename (Sigma.mk τ) (f τ (U τ))).coeff m =
          if T = U then 1 else 0 := by
  classical
  choose Sτ cτ hcτ using hf
  refine ⟨(Fintype.piFinset Sτ).image Finsupp.sigmaFinsuppEquivPiFinsupp.symm,
    fun T m ↦ ∏ τ : Φ, cτ τ (T τ) (Finsupp.sigmaFinsuppEquivPiFinsupp m τ), fun T U ↦ ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Finsupp.sigmaFinsuppEquivPiFinsupp.symm.injective h)]
  have hterm (d : ∀ τ : Φ, σ τ →₀ ℕ) :
      (∏ τ : Φ, cτ τ (T τ) (Finsupp.sigmaFinsuppEquivPiFinsupp
          (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) τ)) *
        (∏ τ : Φ, rename (Sigma.mk τ) (f τ (U τ))).coeff
          (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) =
      ∏ τ : Φ, cτ τ (T τ) (d τ) * (f τ (U τ)).coeff (d τ) := by
    rw [coeff_prod_rename, Equiv.apply_symm_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum Sτ (fun τ m ↦ cτ τ (T τ) m * (f τ (U τ)).coeff m)]
  simp_rw [hcτ, Finset.prod_boole]
  by_cases hTU : T = U
  · subst hTU; simp
  · have hne : ¬ ∀ τ : Φ, T τ = U τ := fun h ↦ hTU (funext h)
    simp [hTU, hne]

end MvPolynomial
