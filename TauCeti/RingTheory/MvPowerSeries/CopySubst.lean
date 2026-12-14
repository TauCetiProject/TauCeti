/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
public import TauCeti.Order.Filter.TendstoCofinite
public import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Finsupp.Prod
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Substituting a linear combination of copies of the variables

For a finite type `K` and coefficients `a : K → R`, the substitution
`copySubst a : F ↦ F (∑ k, a k • z_k)` replaces each variable `z_x` of a power series `F` by the
same linear combination `∑ k, a k • z_(x, k)` of `K` copies of it. The copy `k` of the variable
`x` is the variable `(x, k)` of `MvPowerSeries (σ × K) R`. The set `σ` of variables may be
infinite: every public result of this file allows any `σ`. A coefficient of `F (∑ a_k z_k)` only
involves the finitely many variables with a copy in its exponent: setting the other variables to
zero commutes with the substitution (`killCompl_prodMap_copySubst`), which reduces the chain rule,
the coefficient formula and the norm bound to finitely many variables.

The coefficient formula is the multinomial theorem: the coefficient of `z ^ γ` in
`F (∑ a_k z_k)` is `a ^ γ` times a product of multinomial coefficients times the coefficient of `F`
at the exponent `γ.mapDomain Prod.fst`, which adds up the copies of each variable. So the
coefficient of `z ^ γ` in `F (∑ a_k z_k)` is a multiple of the single coefficient of `F` at
`γ.mapDomain Prod.fst`. If the `a_k` have norm at most `1` in an ultrametric seminormed
commutative ring, then
`‖coeff γ (F (∑ a_k z_k))‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖`.

Products of series in independent copies enter separately. A product `∏ c, G_c (z_c)` of series
in independent copies `z_c` of the variables becomes, under the linear change of variables
`z_c = ∑ k, A c k • z'_k`, the product `∏ c, copySubst (A c) G_c` in the copies `z'_k`. Its
coefficients are sums of products of coefficients of the factors `copySubst (A c) G_c`, each of
which the formula above expresses through a coefficient of `G_c`. If the `A c k` have norm at
most `1` in an ultrametric seminormed commutative ring and the product is nonempty, the ultrametric
inequality selects one term: a lower bound on the norm of the coefficient of
`∏ c, copySubst (A c) G_c` at `γ` is a lower bound on the product of the norms of coefficients of
the `G_c` at exponents `α_c` adding up to `γ.mapDomain Prod.fst`.

Scaling the variables of every factor of such a product by `r` multiplies its coefficient at `γ`
by `r ^ γ.degree`.

## Main definitions and results

* `MvPowerSeries.copySubst a`: the algebra map `F ↦ F (∑ k, a k • z_k)`, with
  `MvPowerSeries.copySubst_def` and `MvPowerSeries.copySubst_apply` rewriting it to Mathlib's
  `substAlgHom` and `subst`.
* `MvPowerSeries.constantCoeff_copySubst`: substitution of copies preserves the constant term.
* `MvPowerSeries.rescale_copySubst_copies`: scaling the copies individually changes the
  corresponding weights.
* `MvPowerSeries.pderiv_copySubst`: the chain rule, for any set of variables.
* `MvPowerSeries.killCompl_copySubst`: setting all copies but one to zero gives `F (a_k z)`.
* `MvPowerSeries.rescale_copySubst`, `MvPowerSeries.map_copySubst`,
  `MvPowerSeries.copySubst_rename`: compatibility with scaling, ring maps and renaming along a
  map with finite fibers; the copies are renamed along `Prod.map e id`, which has finite fibers
  by `Filter.TendstoCofinite.prodMap`.
* `MvPowerSeries.killCompl_prodMap_copySubst`: setting the variables outside the range of an
  embedding to zero commutes with the substitution of copies.
* `MvPowerSeries.coeff_prod_sum_smul_X_pow`: the multinomial theorem for copies, over every
  commutative semiring and for any set of variables.
* `MvPowerSeries.coeff_copySubst`: the coefficients, by the multinomial theorem, for any set of
  variables.
* `MvPowerSeries.norm_coeff_copySubst_le`: over an ultrametric seminormed commutative ring, for any
  set of variables and
  coefficients `a_k` of norm at most `1`,
  `‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖`.
* `TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst`: under the same
  hypotheses, for a nonempty finite product of substitutions of copies, a lower bound on the norm
  of its coefficient at `γ` is a lower bound on the product of the norms of coefficients of the
  original series at exponents adding up to `γ.mapDomain Prod.fst`.
* `MvPowerSeries.norm_coeff_mul_prod_pderiv_copySubst`: a unit coefficient of a product of
  first partial derivatives gives a coefficient of norm one after substitution in two copies.
* `MvPowerSeries.coeff_prod_copySubst_rescale`: rescaling every factor of a product of
  substitutions of copies by `r` multiplies the coefficient at `γ` by `r ^ γ.degree`, for any set
  of variables.

## References

* `hasSubst_sum_smul_X`, `copySubst`, `copySubst_apply`, `pderiv_copySubst`, `map_copySubst`,
  `killCompl_copySubst`, `rescale_copySubst`, `coeff_copySubst` and `norm_coeff_copySubst_le` are
  adapted from `New.hasSubst_sum_smul_X`, `New.copySubst`, `New.copySubst_apply`,
  `New.pderiv_copySubst`, `New.map_copySubst`, `New.killCompl_copySubst`,
  `New.rescale_copySubst`, `New.coeff_copySubst` and `New.norm_coeff_copySubst_le` in
  `src/New/Derivatives/Sharpness/LeastValuation.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>. There the
  variables are finite, the coefficient formula is proved over a domain of characteristic zero,
  from a factorial identity through jets along linear substitutions, and the norm bound is over
  `ℂ_[p]`. Here the substitution and the chain rule allow any set of variables, the formula holds
  over every commutative ring, proved by the multinomial theorem, and the bound holds over every
  ultrametric seminormed commutative ring and any set of variables. The chain rule for infinitely
  many variables is new: it restricts each coefficient to finitely many variables. The
  intermediate steps `MvPowerSeries.coeff_prod_sum_smul_X_pow` (over every commutative semiring),
  `copySubst_rename` and `killCompl_prodMap_copySubst` are new, and so is the form of
  `coeff_copySubst` for any set of variables.
* `TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst` is the selection step of
  `New.CMLattice.leastValLE_of_copySubst` in the same file, stated there over `ℂ_[p]` for products
  of `H_c Θ` with `Θ` a product of theta functions; here it holds for any series over every
  ultrametric seminormed commutative ring.
* `MvPowerSeries.coeff_prod_copySubst_rescale` adapts `New.coeff_prod_copySubst_rescale` in
  `src/New/Derivatives/Sharpness/Couplings.lean` of the same repository, there for finitely many
  variables, a product over a finite type and one series in every factor.
-/

public section

namespace MvPowerSeries

open Finset

variable {σ K R : Type*} [Fintype K] [CommRing R]

/-- The linear forms `∑ k, a k • z_(x, k)` can be substituted, for any set of variables: they
have no constant term, and a monomial occurs in the forms of only finitely many variables. -/
theorem hasSubst_sum_smul_X (a : K → R) :
    HasSubst fun x : σ ↦ ∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) R) := by
  classical
  refine ⟨fun _ ↦ by simp, fun d ↦ (d.support.image Prod.fst).finite_toSet.subset fun x hx ↦ ?_⟩
  obtain ⟨k, -, hk⟩ :=
    exists_ne_zero_of_sum_ne_zero (by simpa only [Set.mem_ofPred_eq, map_sum] using hx)
  rw [coeff_smul, coeff_X] at hk
  split_ifs at hk with h
  · exact mem_image.2 ⟨(x, k), by simp [h], rfl⟩
  · exact absurd (mul_zero _) hk

/-- The substitution `F ↦ F (∑ k, a k • z_k)` of a linear combination of copies `z_k` of the
variables, with the same coefficients `a k` for every variable. The copy `k` of the variable `x`
is the variable `(x, k)`. -/
noncomputable def copySubst (a : K → R) : MvPowerSeries σ R →ₐ[R] MvPowerSeries (σ × K) R :=
  substAlgHom (hasSubst_sum_smul_X a)

/-- `copySubst a` is Mathlib's substitution algebra map `substAlgHom` for the family of linear
forms `x ↦ ∑ k, a k • X (x, k)`; rewrite with it to use the generic `substAlgHom` API. -/
theorem copySubst_def (a : K → R) :
    copySubst (σ := σ) a = substAlgHom (hasSubst_sum_smul_X a) := by
  rfl

/-- Applying `copySubst a` to `F` is `F.subst` with each variable `x` replaced by
`∑ k, a k • X (x, k)`; rewrite with it to use the generic `subst` API. -/
theorem copySubst_apply (a : K → R) (F : MvPowerSeries σ R) :
    copySubst a F = F.subst fun x : σ ↦ ∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) R) :=
  by rw [copySubst_def, substAlgHom_apply]

/-- The variable `z_x` goes to the linear form `∑ k, a k • z_(x, k)`. -/
@[simp]
theorem copySubst_X (a : K → R) (x : σ) :
    copySubst a (X x : MvPowerSeries σ R) = ∑ k : K, a k • X (x, k) := by
  rw [copySubst_apply, subst_X (hasSubst_sum_smul_X a)]

/-- The linear forms defining a substitution of copies have zero constant term, so the
substitution preserves the constant coefficient, even for an empty family of copies. -/
@[simp]
theorem constantCoeff_copySubst (a : K → R) (F : MvPowerSeries σ R) :
    constantCoeff (copySubst a F) = constantCoeff F := by
  rw [copySubst_apply]
  exact constantCoeff_subst_of_constantCoeff_zero (hasSubst_sum_smul_X a) (fun _ ↦ by simp) F

/-- The chain rule `pderiv_copySubst` for finitely many variables. -/
private theorem pderiv_copySubst_of_finite [Finite σ] (a : K → R) (F : MvPowerSeries σ R) (x : σ)
    (k : K) : pderiv (x, k) (copySubst a F) = a k • copySubst a (pderiv x F) := by
  classical
  have := Fintype.ofFinite σ
  have h_form (y : σ) : pderiv (x, k) (∑ k' : K, a k' • (X (y, k') : MvPowerSeries (σ × K) R)) =
      if y = x then a k • (1 : MvPowerSeries (σ × K) R) else 0 := by
    simp [pderiv_X, Pi.single_apply, Prod.ext_iff, ite_and]
  simp [copySubst_apply, pderiv_subst (hasSubst_sum_smul_X a), h_form, -map_sum]

/-- The substitution of copies commutes with a change of coefficients along a ring map `f`:
mapping `F (∑ a_k z_k)` along `f` gives `(map f F) (∑ f (a_k) z_k)`. -/
theorem map_copySubst {S : Type*} [CommRing S] (f : R →+* S) (a : K → R)
    (F : MvPowerSeries σ R) :
    map f (copySubst a F) = copySubst (fun k : K ↦ f (a k)) (map f F) := by
  rw [copySubst_apply, copySubst_apply, map_subst (hasSubst_sum_smul_X a)]
  simp [smul_eq_C_mul]

/-- Setting all copies but the `k`-th to zero, and reading the `k`-th copy `(x, k)` as `x`
(`killCompl` along `Function.Embedding.sectL σ k`), turns `F (∑ a_l z_l)` into `F (a_k z)`. -/
theorem killCompl_copySubst (a : K → R) (F : MvPowerSeries σ R) (k : K) :
    killCompl (Function.Embedding.sectL σ k) (copySubst a F) = rescale (fun _ : σ ↦ a k) F := by
  classical
  have h_form (x : σ) : killCompl (Function.Embedding.sectL σ k)
      (∑ k' : K, a k' • (X (x, k') : MvPowerSeries (σ × K) R)) = a k • X x := by
    rw [map_sum, sum_eq_single_of_mem k (mem_univ k), map_smul]
    · exact congrArg (a k • ·) (killCompl_X x)
    exact fun k' _ hk' ↦ by simp [killCompl_X_eq_zero, Prod.ext_iff, hk'.symm]
  ext d
  -- Both coefficients are sums over the monomials of `F`; compare them term by term.
  rw [coeff_killCompl, copySubst_apply, coeff_subst (hasSubst_sum_smul_X a), rescale_eq_subst,
    coeff_subst (HasSubst.smul_X _)]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow, h_form, Pi.smul_apply']

/-- Scaling each copy by its own factor multiplies its weight by that factor. -/
theorem rescale_copySubst_copies (a r : K → R) (F : MvPowerSeries σ R) :
    rescale (fun x : σ × K ↦ r x.2) (copySubst a F) = copySubst (fun k ↦ a k * r k) F := by
  rw [rescale_eq_subst, copySubst_apply, copySubst_apply,
    subst_comp_subst_apply (hasSubst_sum_smul_X a) (HasSubst.smul_X _)]
  congr 1
  funext x
  simp only [← coe_substAlgHom (HasSubst.smul_X _), map_sum, map_smul, substAlgHom_X,
    Pi.smul_apply', smul_smul]

/-- Scaling all variables by `r` commutes with the substitution of copies: both composites send
`F` to `F (∑ r a_k z_k)`. -/
theorem rescale_copySubst (a : K → R) (r : R) (F : MvPowerSeries σ R) :
    rescale (fun _ : σ × K ↦ r) (copySubst a F) = copySubst a (rescale (fun _ : σ ↦ r) F) := by
  have ha := hasSubst_sum_smul_X (σ := σ) a
  rw [rescale_copySubst_copies a (fun _ ↦ r) F, copySubst_apply, copySubst_apply,
    rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) ha]
  congr 1
  funext x
  -- Both sides are the linear form `∑ r a_k z_k`.
  rw [Pi.smul_apply', ← coe_substAlgHom ha, map_smul, substAlgHom_X, smul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]

/-- Renaming the variables along a map with finite fibers commutes with the substitution of
copies: `(rename e G) (∑ a_k z_k)` is `G (∑ a_k z_k)` with the copy `(t, k)` renamed to
`(e t, k)`. -/
theorem copySubst_rename {τ : Type*} (e : τ → σ) [Filter.TendstoCofinite e] (a : K → R)
    (G : MvPowerSeries τ R) :
    copySubst a (rename e G) = rename (Prod.map e (id : K → K)) (copySubst a G) := by
  rw [copySubst_apply, copySubst_apply, subst_rename e G (hasSubst_sum_smul_X a),
    rename_subst _ G (hasSubst_sum_smul_X a)]
  congr 1
  funext t
  -- Both sides are the linear form `∑ a_k z_(e t, k)`.
  simp [map_sum, map_smul, rename_X]

/-- **Locality of the coefficients**, a step towards `killCompl_prodMap_copySubst`. If every
variable `(x, k)` in `γ` has `x` in the range of an embedding `e`, then the coefficient of `z ^ γ`
in `F (∑ a_k z_k)` does not change when the variables of `F` outside the range of `e` are set to
zero. -/
private theorem coeff_copySubst_rename_killCompl {τ : Type*} (e : τ ↪ σ) (a : K → R)
    (F : MvPowerSeries σ R) {γ : σ × K →₀ ℕ} (hγ : ∀ y ∈ γ.support, y.1 ∈ Set.range e) :
    coeff γ (copySubst a (rename e (killCompl e F))) = coeff γ (copySubst a F) := by
  classical
  -- Weigh the copies of the variables outside the range of `e`: `γ` has weight `0`, and every
  -- monomial of the difference of the two series has a variable outside the range.
  let w : σ × K → ℕ := fun y ↦ if y.1 ∈ Set.range e then 0 else 1
  have hγw : Finsupp.weight w γ = 0 := by
    rw [Finsupp.weight_apply, Finsupp.sum,
      sum_eq_zero fun y hy ↦ by simp only [w, hγ y hy, ite_true, smul_zero]]
  have hL (x : σ) (hx : x ∉ Set.range e) :
      1 ≤ (∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) R)).weightedOrder w := by
    refine nat_le_weightedOrder w fun d' hd' ↦ ?_
    simp only [map_sum, coeff_smul, coeff_X]
    refine sum_eq_zero fun k _ ↦ ?_
    have hk : d' ≠ Finsupp.single (x, k) 1 := fun h ↦
      hx (by simpa [h, w, Finsupp.weight_single] using hd')
    simp [hk]
  rw [copySubst_apply, copySubst_apply]
  have h_ord := le_weightedOrder_subst w (hasSubst_sum_smul_X a)
    (rename e (killCompl e F) - F)
  rw [subst_sub (hasSubst_sum_smul_X a)] at h_ord
  refine coeff_eq_of_lt_weightedOrder_sub w
    (lt_of_lt_of_le (b := 1) ?_ ((le_iInf₂ fun d hd ↦ ?_).trans h_ord))
  · rw [hγw]; exact zero_lt_one
  · -- On the range of `e`, the two series have the same coefficients.
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ d.support, x ∉ Set.range e := by
      by_contra! h
      obtain ⟨d', rfl⟩ : d ∈ Set.range (Finsupp.embDomain e) :=
        (Finsupp.mem_range_embDomain_iff _ _).2 fun x hx ↦ h x hx
      simp [coeff_killCompl] at hd
    refine (hL x hxe).trans ?_
    exact Finsupp.le_weight_of_ne_zero'
      (weightedOrder w ∘ fun x ↦ ∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) R))
      (Finsupp.mem_support_iff.1 hx)

/-- **Restricting the variables commutes with the substitution of copies.** Setting the copies
`(x, k)` with `x` outside the range of an embedding `e` to zero in `F (∑ a_k z_k)` gives
`(killCompl e F) (∑ a_k z_k)`. -/
theorem killCompl_prodMap_copySubst {τ : Type*} (e : τ ↪ σ) (a : K → R) (F : MvPowerSeries σ R) :
    killCompl (e.prodMap (Function.Embedding.refl K)) (copySubst a F) =
      copySubst a (killCompl e F) := by
  ext γ'
  -- Both sides are coefficients of `F (∑ a_k z_k)` at exponents in the range of `e`.
  have hγ : ∀ y ∈ (Finsupp.embDomain (e.prodMap (Function.Embedding.refl K)) γ').support,
      y.1 ∈ Set.range e := by
    simp only [Finsupp.support_embDomain, mem_map]
    rintro _ ⟨y, -, rfl⟩
    simp [Function.Embedding.coe_prodMap]
  rw [coeff_killCompl, ← coeff_copySubst_rename_killCompl e a F hγ, copySubst_rename]
  simpa [Function.Embedding.coe_prodMap, Function.Embedding.coe_refl] using
    coeff_embDomain_rename (e.prodMap (Function.Embedding.refl K)) (copySubst a (killCompl e F)) γ'

/-- **The chain rule** for copies, for any set of variables: the derivative of `F (∑ a_l z_l)` in
the copy `k` of the variable `x` is `a k` times `(∂_x F) (∑ a_l z_l)`. -/
theorem pderiv_copySubst (a : K → R) (F : MvPowerSeries σ R) (x : σ) (k : K) :
    pderiv (x, k) (copySubst a F) = a k • copySubst a (pderiv x F) := by
  classical
  -- Each coefficient only involves the finitely many variables with a copy in its exponent,
  -- together with `x`, so it follows from the chain rule for finitely many variables by
  -- `killCompl_prodMap_copySubst`.
  ext γ
  -- Restrict to the variables `x` and those with a copy in `γ`.
  let s : Finset σ := insert x (γ.support.image Prod.fst)
  let e : s ↪ σ := Function.Embedding.subtype _
  let e₂ : s × K ↪ σ × K := e.prodMap (Function.Embedding.refl K)
  let x' : s := ⟨x, mem_insert_self _ _⟩
  obtain ⟨γ', hγ'⟩ : γ ∈ Set.range (Finsupp.embDomain e₂) :=
    Finsupp.mem_range_embDomain_subtype_prodMap fun y hy ↦ mem_insert_of_mem (mem_image_of_mem _ hy)
  have h_x : e₂ (x', k) = (x, k) := by simp [e₂, e, x', Function.Embedding.coe_prodMap]
  have h_x₁ : e x' = x := by simp [e, x']
  -- Both sides restrict to the two sides of the chain rule for the finitely many variables `s`.
  have h_left : killCompl e₂ (pderiv (x, k) (copySubst a F)) =
      pderiv (x', k) (copySubst a (killCompl e F)) := by
    rw [← h_x, killCompl_pderiv, killCompl_prodMap_copySubst]
  have h_right : killCompl e₂ (a k • copySubst a (pderiv x F)) =
      a k • copySubst a (pderiv x' (killCompl e F)) := by
    rw [map_smul, killCompl_prodMap_copySubst, ← h_x₁, killCompl_pderiv]
  have h_eq : killCompl e₂ (pderiv (x, k) (copySubst a F)) =
      killCompl e₂ (a k • copySubst a (pderiv x F)) :=
    h_left.trans ((pderiv_copySubst_of_finite a (killCompl e F) x' k).trans h_right.symm)
  simpa only [coeff_killCompl, hγ'] using congrArg (coeff γ') h_eq

section Fintype

variable [Fintype σ]

/-- The multinomial theorem for copies `coeff_prod_sum_smul_X_pow` for finitely many variables,
with the products over all variables and copies. -/
private theorem coeff_prod_sum_smul_X_pow_of_fintype {S : Type*} [CommSemiring S] [DecidableEq σ]
    (a : K → S)
    (d : σ →₀ ℕ) (γ : σ × K →₀ ℕ) :
    coeff γ (∏ x : σ, (∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) S)) ^ d x) =
      if γ.mapDomain Prod.fst = d then
        (∏ y : σ × K, a y.2 ^ γ y) * ∏ x : σ, (Nat.multinomial univ fun k : K ↦ γ (x, k) : S)
      else 0 := by
  classical
  -- Expand each power by the multinomial theorem into monomials.
  have h_pow (x : σ) : (∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) S)) ^ d x =
      ∑ f ∈ piAntidiag univ (d x), monomial (∑ k : K, Finsupp.single (x, k) (f k))
        ((Nat.multinomial univ f : S) * ∏ k : K, a k ^ f k) := by
    rw [sum_pow_eq_sum_piAntidiag]
    refine sum_congr rfl fun f _ ↦ ?_
    simp_rw [smul_pow, X_pow_eq, smul_eq_C_mul, ← monomial_zero_eq_C_apply, monomial_mul_monomial,
      zero_add, mul_one]
    rw [prod_monomial, ← map_natCast (C (σ := σ × K) (R := S)), ← monomial_zero_eq_C_apply,
      monomial_mul_monomial, zero_add]
  -- The exponent of the term of a choice `F` determines `F`.
  have h_exp (F : σ → K → ℕ) : γ = (∑ x : σ, ∑ k : K, Finsupp.single (x, k) (F x k)) ↔
      (fun x k ↦ γ (x, k)) = F := by
    have h_apply (y : σ × K) : (∑ x : σ, ∑ k : K, Finsupp.single (x, k) (F x k)) y = F y.1 y.2 := by
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.ext_iff, ite_and]
    constructor
    · rintro h
      funext x k
      rw [h, h_apply]
    · rintro rfl
      ext y
      rw [h_apply]
  have h_mem : (fun x k ↦ γ (x, k)) ∈ Fintype.piFinset (fun x : σ ↦ piAntidiag univ (d x)) ↔
      γ.mapDomain Prod.fst = d := by
    simp [Fintype.mem_piFinset, mem_piAntidiag, Finsupp.ext_iff, Finsupp.mapDomain_fst_apply]
  simp_rw [h_pow, prod_univ_sum, prod_monomial, map_sum, coeff_monomial, h_exp, sum_ite_eq]
  simp only [h_mem]
  split_ifs
  · rw [prod_mul_distrib, mul_comm, Fintype.prod_prod_type]
  · rfl

end Fintype

/-- **The multinomial theorem for copies**, for any set of variables and coefficients in a
commutative semiring. The coefficient of `z ^ γ` in the product over `x ∈ d.support` of the
powers `(∑ k, a k • z_(x, k)) ^ d x` vanishes unless the copies of each variable `x` in `γ` add
up to `d x`. If they do, it is `∏ a_k ^ γ (x, k)` over the copies `(x, k)` in `γ`, times the
product over the variables `x` with a copy in `γ` of the multinomial coefficients of the
exponents `γ (x, k)`, `k : K`. -/
theorem coeff_prod_sum_smul_X_pow {S : Type*} [CommSemiring S] [DecidableEq σ] (a : K → S)
    (d : σ →₀ ℕ) (γ : σ × K →₀ ℕ) :
    coeff γ (∏ x ∈ d.support, (∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) S)) ^ d x) =
      if γ.mapDomain Prod.fst = d then
        (∏ y ∈ γ.support, a y.2 ^ γ y) *
          ∏ x ∈ (γ.mapDomain Prod.fst).support, (Nat.multinomial univ fun k : K ↦ γ (x, k) : S)
      else 0 := by
  classical
  -- Rename the finite product from the variables in `d.support` into all variables.
  let e : d.support ↪ σ := Function.Embedding.subtype _
  let e₂ : d.support × K ↪ σ × K := e.prodMap (Function.Embedding.refl K)
  have h_e₂ (x : d.support) (k : K) : e₂ (x, k) = ((x : σ), k) := by
    simp [e₂, e, Function.Embedding.coe_prodMap]
  have h_comm : Prod.fst ∘ e₂ = e ∘ Prod.fst := funext fun y ↦ by
    simp [e₂, Function.Embedding.coe_prodMap]
  have hd : Finsupp.embDomain e (d.subtypeDomain (· ∈ d.support)) = d := by
    rw [Finsupp.embDomain_eq_mapDomain, Function.Embedding.coe_subtype]
    exact Finsupp.mapDomain_subtypeDomain_eq_self_iff.2 subset_rfl
  have h_prod : ∏ x ∈ d.support, (∑ k : K, a k • (X (x, k) : MvPowerSeries (σ × K) S)) ^ d x =
      rename e₂ (∏ x : d.support,
        (∑ k : K, a k • (X (x, k) : MvPowerSeries (d.support × K) S)) ^ d x) := by
    rw [map_prod, ← prod_coe_sort]
    refine prod_congr rfl fun x _ ↦ ?_
    simp [map_sum, map_smul, rename_X, h_e₂]
  rw [h_prod]
  by_cases hγ : γ ∈ Set.range (Finsupp.embDomain e₂)
  · obtain ⟨γ', rfl⟩ := hγ
    have h_apply (x : d.support) (k : K) : Finsupp.embDomain e₂ γ' ((x : σ), k) = γ' (x, k) := by
      rw [← h_e₂, Finsupp.embDomain_apply_self]
    have h_fst : (Finsupp.embDomain e₂ γ').mapDomain Prod.fst =
        Finsupp.embDomain e (γ'.mapDomain Prod.fst) := by
      simp only [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, h_comm]
    simp_rw [← Finsupp.subtypeDomain_apply (p := (· ∈ d.support)) (v := d)]
    rw [coeff_embDomain_rename, coeff_prod_sum_smul_X_pow_of_fintype]
    by_cases h : γ'.mapDomain Prod.fst = d.subtypeDomain (· ∈ d.support)
    · have h₂ : (Finsupp.embDomain e₂ γ').mapDomain Prod.fst = d := by rw [h_fst, h, hd]
      simp only [h, h₂, ↓reduceIte]
      -- Transport both products from the variables in `d.support` to all variables.
      congr 1
      · rw [Finsupp.support_embDomain, prod_map]
        rw [← prod_subset (subset_univ γ'.support) fun y _ hy ↦ by
          rw [Finsupp.notMem_support_iff.1 hy, pow_zero]]
        exact prod_congr rfl fun y _ ↦ by
          rw [Finsupp.embDomain_apply_self]
          simp [e₂, Function.Embedding.coe_prodMap]
      · rw [← prod_coe_sort d.support
          (fun x ↦ (Nat.multinomial univ fun k ↦ Finsupp.embDomain e₂ γ' (x, k) : S))]
        simp_rw [h_apply]
    · have h₂ : (Finsupp.embDomain e₂ γ').mapDomain Prod.fst ≠ d := fun h₂ ↦
        h (Finsupp.embDomain_injective e (by rw [← h_fst, h₂, hd]))
      simp only [h, h₂, ↓reduceIte]
  · -- A copy of a variable outside `d.support` occurs in `γ`, so both sides vanish.
    have h₂ : γ.mapDomain Prod.fst ≠ d := fun h₂ ↦ hγ <| Finsupp.mem_range_embDomain_subtype_prodMap
      fun y hy ↦ by
        rw [← h₂, Finsupp.mapDomain_support_of_subsingletonAddUnits]
        exact mem_image_of_mem _ hy
    rw [coeff_rename_eq_zero]
    · simp only [h₂, ↓reduceIte]
    · exact fun ⟨γ', hγ'⟩ ↦ hγ ⟨γ', by rw [Finsupp.embDomain_eq_mapDomain, hγ']⟩

/-- **The coefficients of a substitution of copies**, for any set of variables. The coefficient
of `z ^ γ` in `F (∑ a_k z_k)` is `∏ a_k ^ γ (x, k)` over the copies `(x, k)` in `γ`, times the
product over the variables `x` with a copy in `γ` (the support of `γ.mapDomain Prod.fst`) of the
multinomial coefficients of the exponents `γ (x, k)`, `k : K`, times the coefficient of `F` at
`γ.mapDomain Prod.fst`, which adds up the copies of each variable in `γ`. -/
theorem coeff_copySubst (a : K → R) (F : MvPowerSeries σ R) (γ : σ × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y ∈ γ.support, a y.2 ^ γ y) *
      (∏ x ∈ (γ.mapDomain Prod.fst).support, (Nat.multinomial univ fun k : K ↦ γ (x, k) : R)) *
        coeff (γ.mapDomain Prod.fst) F := by
  classical
  rw [copySubst_apply, coeff_subst (hasSubst_sum_smul_X a),
    finsum_eq_single _ (γ.mapDomain Prod.fst)]
  · rw [Finsupp.prod]
    simp only [coeff_prod_sum_smul_X_pow, ↓reduceIte, smul_eq_mul, mul_comm]
  · intro d hd
    rw [Finsupp.prod]
    simp [coeff_prod_sum_smul_X_pow, Ne.symm hd]

/-- **Copies with small coefficients do not enlarge coefficients.** Over an ultrametric
seminormed commutative ring, for any set of variables, if the coefficients `a k` have norm at most
`1`, then `‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖`: each coefficient of
`F (∑ a_k z_k)` is at most as large as the coefficient of `F` at the exponent that adds up the
copies of each variable. Neither `‖1‖ = 1` nor finitely many variables are needed. -/
theorem norm_coeff_copySubst_le {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R]
    {a : K → R} (ha : ∀ k, ‖a k‖ ≤ 1) (F : MvPowerSeries σ R) (γ : σ × K →₀ ℕ) :
    ‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖ := by
  rw [coeff_copySubst, ← Nat.cast_prod]
  set N : ℕ := ∏ x ∈ (γ.mapDomain Prod.fst).support, Nat.multinomial univ fun k : K ↦ γ (x, k)
  set c := coeff (γ.mapDomain Prod.fst) F
  -- The multinomial factor is a natural-number multiple, bounded by the ultrametric inequality,
  -- and the product of powers of the real numbers `‖a k‖ ≤ 1` is at most `1`.
  calc _ = ‖N • (c * ∏ y ∈ γ.support, a y.2 ^ γ y)‖ := by
        rw [nsmul_eq_mul, mul_comm _ (N : R), mul_assoc, mul_comm c]
    _ ≤ ‖c * ∏ y ∈ γ.support, a y.2 ^ γ y‖ := IsUltrametricDist.norm_nsmul_le _ _
    _ ≤ ‖c‖ * ∏ y ∈ γ.support, ‖a y.2‖ ^ γ y :=
        Finset.norm_mul_prod_pow_le γ.support (fun y ↦ a y.2) (fun y ↦ γ y) c
    _ ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg _)
        (prod_le_one₀ (fun _ _ ↦ by positivity) fun y _ ↦ pow_le_one₀ (norm_nonneg _) (ha y.2))

/-- **Rescaling the factors of a product of copies.** Scaling all variables by `r` in each factor
of `∏ c ∈ s, (F c) (∑ A c k z_k)` multiplies the coefficient of `z ^ γ` by `r ^ γ.degree`, the
total degree of `γ`. Any set of variables is allowed.

This adapts `New.coeff_prod_copySubst_rescale` in `src/New/Derivatives/Sharpness/Couplings.lean`
of <https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709>, there for
finitely many variables, a product over a finite type and one series `F`. -/
theorem coeff_prod_copySubst_rescale {ι : Type*} (s : Finset ι) (A : ι → K → R)
    (F : ι → MvPowerSeries σ R) (r : R) (γ : σ × K →₀ ℕ) :
    coeff γ (∏ c ∈ s, copySubst (A c) (rescale (fun _ : σ ↦ r) (F c))) =
      r ^ γ.degree * coeff γ (∏ c ∈ s, copySubst (A c) (F c)) := by
  have h_factor (c : ι) : copySubst (A c) (rescale (fun _ : σ ↦ r) (F c)) =
      rescale (fun _ : σ × K ↦ r) (copySubst (A c) (F c)) :=
    (rescale_copySubst (A c) r (F c)).symm
  rw [prod_congr rfl fun c _ ↦ h_factor c, ← map_prod, coeff_rescale]
  simp only [Finsupp.prod_pow_eq_pow_degree]

end MvPowerSeries

namespace MvPowerSeries

open Finset Finsupp Function

/-- Let `u` be a unit of the closed unit ball of an ultrametric normed field, `W` a unit of power
series over the ball with inverse `Wi`, and `U`, `Ξ` integral series. If the coefficient of the
product `∏ i, (∂_(y i) Ξ) ^ (j i)`, multiplied by `U` rescaled by `u⁻¹`, is a unit at `α`,
then the coefficient of `V * ∏ i, (∂_(y i, 1) H) ^ (j i)` at `α` in the first copy and zero
in the second has norm one in the field. The multidegree `β = ∑ i, j i • single (y i) 1`
counts the first partial derivatives in the second copy. Here `H` is the difference of the copies
`![u, 1]` and `![u, 0]` of `Ξ`, and `V` is the product of the copy `![1, 0]` of `U`, the copy
`![u, 1]` of `W` and the copy `![u, 0]` of `Wi`. -/
theorem norm_coeff_mul_prod_pderiv_copySubst {K X J : Type*} [NormedField K]
    [IsUltrametricDist K] [Fintype J] (u : (Subring.unitClosedBall K)ˣ)
    (U W Wi Ξ : MvPowerSeries X (Subring.unitClosedBall K)) (hWI : W * Wi = 1)
    (α : X →₀ ℕ) (y : J → X) (j : J → ℕ)
    (hunit : IsUnit (coeff α (rescale (fun _ : X ↦ (↑u⁻¹ : Subring.unitClosedBall K)) U *
      ∏ i : J, pderiv (y i) Ξ ^ j i))) :
    let A := Subring.unitClosedBall K
    let f := A.subtype
    let V := copySubst ![1, (0 : A)] U * copySubst ![(u : A), 1] W * copySubst ![(u : A), 0] Wi
    let H := copySubst ![(u : A), (1 : A)] Ξ - copySubst ![(u : A), 0] Ξ
    let ι₀ := Embedding.sectL X (0 : Fin 2)
    let ι₁ := Embedding.sectL X (1 : Fin 2)
    let β := ∑ i : J, j i • single (y i) 1
    ‖coeff (α.embDomain ι₀)
      (V.map f * (β.embDomain ι₁).prod fun x n ↦ pderiv x (H.map f) ^ n)‖ = 1 := by
  classical
  intro A f V H ι₀ ι₁ β
  have hV : killCompl ι₀ V = U := by
    simp only [V, ι₀, map_mul, killCompl_copySubst, Matrix.cons_val_zero, ← Pi.one_def,
      rescale_one, RingHom.id_apply]
    rw [mul_assoc, ← map_mul, hWI, map_one, mul_one]
  have hD (z : X) : killCompl ι₀ (pderiv (z, (1 : Fin 2)) H) =
      rescale (fun _ ↦ (u : A)) (pderiv z Ξ) := by
    simp [H, ι₀, pderiv_copySubst, killCompl_copySubst]
  let D := ∏ i : J, pderiv (y i) Ξ ^ j i
  have hP : killCompl ι₀ ((β.embDomain ι₁).prod fun x n ↦ pderiv x H ^ n) =
      rescale (fun _ ↦ (u : A)) D := by
    rw [prod_embDomain]
    dsimp only [β]
    rw [← prod_finsetSum_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [D, ι₁, Finsupp.smul_single, prod_single_index, hD]
  let S₀ := rescale (fun _ : X ↦ (↑u⁻¹ : A)) U
  have hS₀ : rescale (fun _ : X ↦ (u : A)) S₀ = U := by
    simpa [S₀] using rescale_inv_rescale (fun _ : X ↦ u⁻¹) U
  have hunit' : IsUnit (coeff α (U * rescale (fun _ ↦ (u : A)) D)) := by
    rw [← hS₀, ← map_mul, coeff_rescale, Finsupp.prod_pow_eq_pow_degree]
    exact (u.isUnit.pow _).mul hunit
  -- Mapping the coefficients commutes with the product of the derivatives.
  have hmap : ((β.embDomain ι₁).prod fun x n ↦ pderiv x (H.map f) ^ n) =
      (((β.embDomain ι₁).prod fun x n ↦ pderiv x H ^ n).map f) := by
    simp [Finsupp.prod, pderiv_map]
  rw [hmap, ← map_mul, coeff_map, ← coeff_killCompl, map_mul, hV, hP]
  exact TauCeti.isUnit_unitClosedBall_iff_norm_eq_one.mp hunit'

end MvPowerSeries

namespace TauCeti

open MvPowerSeries Finset

variable {σ K : Type*} [Fintype K]

open scoped NNReal in
/-- **Selecting one coefficient of a product of copies.** Over an ultrametric seminormed
commutative ring, let the coefficients `a i k` have norm at most `1`. For a nonempty finite product
`∏ i ∈ t, F_i (∑ a_ik z_k)`, a lower bound `r` on the norm of its coefficient at `γ` is a lower
bound on the product of the norms of coefficients of the original series at exponents `α i` that
add up to `γ.mapDomain Prod.fst`. The variables may be infinite, and `‖1‖ = 1` is not needed. -/
theorem exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst {R ι : Type*}
    [SeminormedCommRing R] [IsUltrametricDist R] (F : ι → MvPowerSeries σ R) {t : Finset ι}
    (ht : t.Nonempty) (a : ι → K → R) (ha : ∀ i ∈ t, ∀ k, ‖a i k‖₊ ≤ 1) {γ : σ × K →₀ ℕ}
    {r : ℝ≥0} (h : r ≤ ‖coeff γ (∏ i ∈ t, copySubst (a i) (F i))‖₊) :
    ∃ α : ι → σ →₀ ℕ, ∑ i ∈ t, α i = γ.mapDomain Prod.fst ∧
      r ≤ ∏ i ∈ t, ‖coeff (α i) (F i)‖₊ := by
  obtain ⟨β, h_sum, h_le⟩ := exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod _ ht h
  -- Each selected coefficient of a substitution of copies is bounded by `norm_coeff_copySubst_le`.
  have h_factor (i : ι) (hi : i ∈ t) :
      ‖coeff (β i) (copySubst (a i) (F i))‖₊ ≤ ‖coeff ((β i).mapDomain Prod.fst) (F i)‖₊ := by
    have h_a (k : K) : ‖a i k‖ ≤ 1 := by
      have h_coe := NNReal.coe_le_coe.mpr (ha i hi k)
      rwa [coe_nnNorm, NNReal.coe_one] at h_coe
    refine NNReal.coe_le_coe.mp ?_
    simp only [coe_nnNorm]
    exact norm_coeff_copySubst_le h_a (F i) (β i)
  refine ⟨fun i ↦ (β i).mapDomain Prod.fst, ?_, h_le.trans (prod_le_prod h_factor)⟩
  rw [← Finsupp.mapDomain_finsetSum, h_sum]


end TauCeti
