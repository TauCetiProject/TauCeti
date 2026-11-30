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
public import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Data.Finsupp.Prod
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Substituting a linear combination of copies of the variables

For a finite type `K` and coefficients `a : K → R`, the substitution
`copySubst a : F ↦ F (∑ k, a k • z_k)` replaces each variable `z_x` of a power series `F` by the
same linear combination `∑ k, a k • z_(x, k)` of `K` copies of it. The copy `k` of the variable
`x` is the variable `(x, k)` of `MvPowerSeries (σ × K) R`. The set `σ` of variables may be
infinite; only the chain rule takes it finite. A coefficient of `F (∑ a_k z_k)` only involves the
finitely many variables with a copy in its exponent: setting the other variables to zero commutes
with the substitution (`killCompl_prodMap_copySubst`), which reduces the coefficient formula and
the norm bound to finitely many variables.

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
which the formula above expresses through a coefficient of `G_c`.

## Main definitions and results

* `MvPowerSeries.copySubst a`: the algebra map `F ↦ F (∑ k, a k • z_k)`, with
  `MvPowerSeries.copySubst_def` and `MvPowerSeries.copySubst_apply` rewriting it to Mathlib's
  `substAlgHom` and `subst`.
* `MvPowerSeries.pderiv_copySubst`: the chain rule, for finitely many variables.
* `MvPowerSeries.killCompl_copySubst`: setting all copies but one to zero gives `F (a_k z)`.
* `MvPowerSeries.rescale_copySubst`, `MvPowerSeries.map_copySubst`,
  `MvPowerSeries.copySubst_rename`: compatibility with scaling, ring maps and renaming along an
  embedding.
* `MvPowerSeries.killCompl_prodMap_copySubst`: setting the variables outside the range of an
  embedding to zero commutes with the substitution of copies.
* `MvPowerSeries.coeff_copySubst`: the coefficients, by the multinomial theorem, for any set of
  variables.
* `MvPowerSeries.norm_coeff_copySubst_le`: over an ultrametric seminormed commutative ring, for any
  set of variables and
  coefficients `a_k` of norm at most `1`,
  `‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖`.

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
  `ℂ_[p]`. Here the substitution allows any set of variables, the formula holds over every
  commutative ring, proved by the multinomial theorem, and the bound holds over every ultrametric
  seminormed commutative ring and any set of variables. The intermediate steps
  `MvPowerSeries.coeff_prod_sum_smul_X_pow` (over every commutative semiring), `copySubst_rename`
  and `killCompl_prodMap_copySubst` are new, and so is the form of `coeff_copySubst` for any set of
  variables.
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

/-- **The chain rule** for copies, for finitely many variables: the derivative of
`F (∑ a_l z_l)` in the copy `k` of the variable `x` is `a k` times `(∂_x F) (∑ a_l z_l)`. -/
theorem pderiv_copySubst [Finite σ] (a : K → R) (F : MvPowerSeries σ R) (x : σ) (k : K) :
    pderiv (x, k) (copySubst a F) = a k • copySubst a (pderiv x F) := by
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

/-- Scaling all variables by `r` commutes with the substitution of copies: both composites send
`F` to `F (∑ r a_k z_k)`. -/
theorem rescale_copySubst (a : K → R) (r : R) (F : MvPowerSeries σ R) :
    rescale (fun _ : σ × K ↦ r) (copySubst a F) = copySubst a (rescale (fun _ : σ ↦ r) F) := by
  have ha := hasSubst_sum_smul_X (σ := σ) a
  have hr := HasSubst.smul_X (σ := σ × K) (fun _ ↦ r)
  rw [copySubst_apply, copySubst_apply, rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply ha hr, subst_comp_subst_apply (HasSubst.smul_X _) ha]
  congr 1
  funext x
  -- Both sides are the linear form `∑ r a_k z_k`.
  trans ∑ k : K, r • a k • (X (x, k) : MvPowerSeries (σ × K) R)
  · simp only [← coe_substAlgHom hr, map_sum, map_smul, substAlgHom_X, Pi.smul_apply',
      smul_comm r]
  · symm
    rw [Pi.smul_apply', ← coe_substAlgHom ha, map_smul, substAlgHom_X, smul_sum]

/-- Renaming the variables along an embedding commutes with the substitution of copies:
`(rename e G) (∑ a_k z_k)` is `G (∑ a_k z_k)` with the copy `(t, k)` renamed to `(e t, k)`. -/
theorem copySubst_rename {τ : Type*} (e : τ ↪ σ) (a : K → R) (G : MvPowerSeries τ R) :
    copySubst a (rename e G) =
      rename (e.prodMap (Function.Embedding.refl K)) (copySubst a G) := by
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
    exact ⟨y.1, rfl⟩
  rw [coeff_killCompl, ← coeff_copySubst_rename_killCompl e a F hγ, copySubst_rename,
    coeff_embDomain_rename]

section Fintype

variable [Fintype σ]

/-- **The multinomial theorem for copies**, for finitely many variables and coefficients in a
commutative semiring. The coefficient of `z ^ γ` in the product of the
powers `(∑ k, a k • z_(x, k)) ^ d x` is `a ^ γ` times the product of the multinomial coefficients
of the exponents `γ (x, k)`, `k : K`, if the copies of each variable `x` in `γ` add up to `d x`,
and zero otherwise. -/
theorem coeff_prod_sum_smul_X_pow {S : Type*} [CommSemiring S] [DecidableEq σ] (a : K → S)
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

/-- The coefficient formula `coeff_copySubst` for finitely many variables, with the products over
all variables and copies. -/
private theorem coeff_copySubst_of_fintype (a : K → R) (F : MvPowerSeries σ R) (γ : σ × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y : σ × K, a y.2 ^ γ y) *
      (∏ x : σ, (Nat.multinomial univ fun k : K ↦ γ (x, k) : R)) *
        coeff (γ.mapDomain Prod.fst) F := by
  classical
  rw [copySubst_apply, coeff_subst (hasSubst_sum_smul_X a),
    finsum_eq_single _ (γ.mapDomain Prod.fst)]
  · rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp only [coeff_prod_sum_smul_X_pow, ↓reduceIte, smul_eq_mul, mul_comm]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp [coeff_prod_sum_smul_X_pow, Ne.symm hd]

end Fintype

/-- **The coefficients of a substitution of copies**, for any set of variables. The coefficient
of `z ^ γ` in `F (∑ a_k z_k)` is `∏ a_k ^ γ (x, k)` over the copies `(x, k)` in `γ`, times the
product over the variables `x` with a copy in `γ` (the support of `γ.mapDomain Prod.fst`) of the
multinomial coefficients of the exponents
`γ (x, k)`, `k : K`, times the coefficient of `F` at `γ.mapDomain Prod.fst`, which adds up the
copies of each variable in `γ`. -/
theorem coeff_copySubst (a : K → R) (F : MvPowerSeries σ R) (γ : σ × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y ∈ γ.support, a y.2 ^ γ y) *
      (∏ x ∈ (γ.mapDomain Prod.fst).support, (Nat.multinomial univ fun k : K ↦ γ (x, k) : R)) *
        coeff (γ.mapDomain Prod.fst) F := by
  classical
  -- Only the finitely many variables `x` with a copy in `γ` matter.
  let s : Finset σ := γ.support.image Prod.fst
  let e : s ↪ σ := Function.Embedding.subtype _
  obtain ⟨γ', hγ'⟩ : γ ∈ Set.range (Finsupp.embDomain (e.prodMap (Function.Embedding.refl K))) := by
    rw [Finsupp.mem_range_embDomain_iff, Function.Embedding.coe_prodMap, Set.range_prodMap]
    exact fun y hy ↦ ⟨⟨⟨y.1, mem_image_of_mem _ hy⟩, rfl⟩, by simp⟩
  have h_comm : Prod.fst ∘ (e.prodMap (Function.Embedding.refl K)) = e ∘ Prod.fst := by
    funext y
    simp [Function.Embedding.coe_prodMap]
  have h_apply (x : s) (k : K) : γ' (x, k) = γ (x, k) := by
    rw [← hγ', ← Finsupp.embDomain_apply_self (e.prodMap (Function.Embedding.refl K))]
    rfl
  -- The two coefficients are coefficients over the finitely many variables in `s`.
  have h_left : coeff γ (copySubst a F) = coeff γ' (copySubst a (killCompl e F)) := by
    rw [← killCompl_prodMap_copySubst, coeff_killCompl, hγ']
  have h_right :
      coeff (γ.mapDomain Prod.fst) F = coeff (γ'.mapDomain Prod.fst) (killCompl e F) := by
    rw [coeff_killCompl]
    congr 1
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← h_comm,
      Finsupp.mapDomain_comp, ← Finsupp.embDomain_eq_mapDomain, hγ']
  have h_pow : ∏ y ∈ γ.support, a y.2 ^ γ y = ∏ y : s × K, a y.2 ^ γ' y := by
    rw [← prod_subset (subset_univ γ'.support) fun y _ hy ↦ by
      rw [Finsupp.notMem_support_iff.1 hy, pow_zero]]
    rw [← hγ', Finsupp.support_embDomain, prod_map]
    exact prod_congr rfl fun y _ ↦ by rw [Finsupp.embDomain_apply_self]; rfl
  have h_mult :
      ∏ x ∈ (γ.mapDomain Prod.fst).support, (Nat.multinomial univ fun k : K ↦ γ (x, k) : R) =
        ∏ x : s, (Nat.multinomial univ fun k : K ↦ γ' (x, k) : R) := by
    simp_rw [h_apply]
    rw [prod_coe_sort s fun x ↦ (Nat.multinomial univ fun k : K ↦ γ (x, k) : R)]
    -- A variable with no copy in `γ` contributes the multinomial coefficient `1`.
    refine prod_subset Finsupp.mapDomain_support fun x _ hx ↦ ?_
    rw [Finsupp.notMem_support_iff, Finsupp.mapDomain_fst_apply, sum_eq_zero_iff] at hx
    simp [hx, Nat.multinomial]
  rw [h_left, h_right, h_pow, h_mult, coeff_copySubst_of_fintype]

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

end MvPowerSeries
