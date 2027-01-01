/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct
public import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality

/-!
# The joint Taylor map

Let `R[q]^{>0} = CycloCompletion R {n | 0 < n}` be Habiro's cyclotomic completion at all positive
orders. For `m ≥ 1` let `A_m(R) = R[q]/(Φ_m)` be the universal cyclotomic algebra, whose universal
root `z_m` is the class of `q`. The joint Taylor map
`TauCeti.CycloCompletion.iota R : R[q]^{>0} →ₐ[R] TaylorProduct R` expands an element at every
`z_m` at once, in the variable `u` with `q = z_m (1 - u)`. On a polynomial `g` it is
`ι(g)_m = g(z_m (1 - u))`.

It is built from the additive Taylor expansion `TauCeti.CycloCompletion.taylorAt` at `z_m`, in the
variable `X = q - z_m`, by the change of variable `X = -z_m u` without constant term, Mathlib's
`PowerSeries.rescale (-z_m)`. So the coefficient of `u ^ k` is `(-z_m) ^ k` times the coefficient
of `X ^ k`. On a polynomial it is `(-z_m) ^ k D_k g(z_m)`, where `D_k` is the `k`th Hasse
derivative. The two expansions differ by a sign in every odd degree. At order one, where
`z_1 = 1`, the expansion of `q` is `1 - u`, while its additive expansion is `1 + X`.

A coefficient of `ι(x)` of weight `m (k + 1) ≤ N` depends only on the class of `x` modulo the
factorial polynomial `P_N`, since `Φ_m ^ (k + 1)` divides `P_N`. It is the coefficient of `ι(g)`
for any polynomial `g` representing `x` modulo `P_N`. The map is natural in the coefficient ring.
Every coefficient is locally constant, so `ι` is continuous for the product topology on the
coefficients, whatever the topologies on the `A_m(R)`.

## Main definitions

* `TauCeti.CycloCompletion.iota R`: the joint Taylor map `R[q]^{>0} →ₐ[R] TaylorProduct R`.

## Main results

* `TauCeti.CycloCompletion.iota_apply`: the order-`m` component is the additive Taylor expansion at
  `z_m` after the change of variable `X = -z_m u`.
* `TauCeti.CycloCompletion.iota_eq_multiplicativeCoordinates`,
  `TauCeti.CycloCompletion.multiplicativeCoordinates_mem_range_iota_iff`: so `ι(x)` is the
  collection of additive expansions of `x` in multiplicative coordinates, and a collection consists
  of the additive expansions of some `x` exactly when it lies in the image of `ι` after the change
  of variable.
* `TauCeti.CycloCompletion.multiplicativeCoordinates_sub_iota_mem_weightIdeal_iff`: the same for
  congruences modulo the weighted filtration.
* `TauCeti.CycloCompletion.coeff_iota_of_proj_eq_mk`: the coefficient of `u ^ k` in order `m` is
  `(-z_m) ^ k D_k g(z_m)` for every polynomial `g` representing the element modulo a multiple of
  `Φ_m ^ (k + 1)`.
* `TauCeti.CycloCompletion.iota_fromPoly`, `TauCeti.CycloCompletion.iota_fromPoly_X`,
  `TauCeti.CycloCompletion.coeff_iota_fromPoly`: on polynomials `ι(g)_m = g(z_m (1 - u))`, so
  `ι(q)_m = z_m - z_m u`, with coefficients `(-z_m) ^ k D_k g(z_m)`.
* `TauCeti.CycloCompletion.coord_iota_fromPoly`: the reduced coordinates of `ι(g)` are the
  coefficients of the remainders of the `(-q) ^ k D_k g` modulo the `Φ_m`.
* `TauCeti.CycloCompletion.coord_iota_fromPoly_of_cyclotomic_eq`: if `Φ_m = q - a`, they are the
  values `(-a) ^ k D_k g(a)`.
* `TauCeti.CycloCompletion.coord_iota_fromPoly_X_pow`: the reduced coordinates of `ι(q ^ d)`.
* `TauCeti.CycloCompletion.coeff_iota_of_proj_factorialIndex_eq_mk`: compatibility with the
  factorial projections.
* `TauCeti.CycloCompletion.iota_map`: naturality in the coefficient ring.
* `TauCeti.CycloCompletion.continuous_iota`: continuity for the product topology on the
  coefficients.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (298), p. 59.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable (R : Type*) [CommRing R]

/-- The joint Taylor map `ι : R[q]^{>0} → TaylorProduct R`. Its order-`m` component expands an
element at the universal root `z_m` of `A_m(R) = R[q]/(Φ_m)` in the variable `u` with
`q = z_m (1 - u)`: it is the additive Taylor expansion `taylorAt` at `z_m`, in `X = q - z_m`,
followed by the change of variable `X = -z_m u`. -/
noncomputable def iota : CycloCompletion R {n | 0 < n} →ₐ[R] TaylorProduct R :=
  (TaylorProduct.multiplicativeCoordinates R).toAlgHom.comp <|
    AlgHom.pi fun m ↦ taylorAt m.pos _ (aeval_root_cyclotomic R R m)

variable {R}

/-- The joint Taylor collection of `x` is the collection of its additive Taylor expansions at the
`z_m`, after the change of variable `X = -z_m u` in every order. -/
theorem iota_eq_multiplicativeCoordinates (x : CycloCompletion R {n | 0 < n}) :
    iota R x = TaylorProduct.multiplicativeCoordinates R fun m ↦
      taylorAt m.pos _ (aeval_root_cyclotomic R R m) x := by
  simp [iota, funext_iff]

/-- The order-`m` component of `ι(x)` is the additive Taylor expansion of `x` at `z_m` after the
change of variable `X = -z_m u`. -/
theorem iota_apply (x : CycloCompletion R {n | 0 < n}) (m : ℕ+) :
    iota R x m = PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) R))
      (taylorAt m.pos _ (aeval_root_cyclotomic R R m) x) := by
  rw [iota_eq_multiplicativeCoordinates, TaylorProduct.multiplicativeCoordinates_apply]

/-- **The image in additive coordinates.** A family `f` consists of the additive Taylor expansions
at the `z_m` of an element of the completion exactly when it lies in the image of `ι` after the
change of variable `X = -z_m u` in every order. -/
theorem multiplicativeCoordinates_mem_range_iota_iff {f : TaylorProduct R} :
    TaylorProduct.multiplicativeCoordinates R f ∈ Set.range (iota R) ↔
      ∃ x : CycloCompletion R {n | 0 < n},
        ∀ m : ℕ+, taylorAt m.pos _ (aeval_root_cyclotomic R R m) x = f m := by
  simp only [Set.mem_range, iota_eq_multiplicativeCoordinates, EmbeddingLike.apply_eq_iff_eq,
    funext_iff]

/-- **Congruence in additive coordinates.** A family `f`, after the change of variable `X = -z_m u`
in every order, is congruent to `ι(x)` modulo `P_{R,N}` exactly when its coefficients of weight less
than `N` are those of the additive Taylor expansions of `x` at the `z_m`. -/
theorem multiplicativeCoordinates_sub_iota_mem_weightIdeal_iff {N : ℕ} {f : TaylorProduct R}
    {x : CycloCompletion R {n | 0 < n}} :
    TaylorProduct.multiplicativeCoordinates R f - iota R x ∈ TaylorProduct.weightIdeal R N ↔
      ∀ (m : ℕ+) (k : ℕ), (m : ℕ) * (k + 1) < N → PowerSeries.coeff k (f m) =
        PowerSeries.coeff k (taylorAt m.pos _ (aeval_root_cyclotomic R R m) x) := by
  rw [iota_eq_multiplicativeCoordinates, ← map_sub,
    TaylorProduct.multiplicativeCoordinates_mem_weightIdeal_iff,
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero]
  simp only [Pi.sub_apply, map_sub, sub_eq_zero]

/-- The coefficient of `u ^ k` in the order-`m` component of `ι(x)` is `(-z_m) ^ k D_k g(z_m)` for
any polynomial `g` representing `x` modulo an index divisible by `Φ_m ^ (k + 1)`. -/
theorem coeff_iota_of_proj_eq_mk {m : ℕ+} {k : ℕ} {f : cycloIndex R {n | 0 < n}}
    (hf : cyclotomic (m : ℕ) R ^ (k + 1) ∣ (f : R[X])) {x : CycloCompletion R {n | 0 < n}}
    {g : R[X]} (hg : proj f x = AdjoinRoot.mk (f : R[X]) g) :
    PowerSeries.coeff k (iota R x m) = (-AdjoinRoot.root (cyclotomic (m : ℕ) R)) ^ k *
      AdjoinRoot.mk (cyclotomic (m : ℕ) R) (hasseDeriv k g) := by
  rw [iota_apply, PowerSeries.coeff_rescale, coeff_taylorAt_of_proj_eq_mk m.pos _ _ hf hg,
    AdjoinRoot.aeval_eq]

/-- **Values on polynomials.** On a polynomial `g`, the order-`m` component of `ι(g)` is
`g(z_m (1 - u))`. -/
@[simp]
theorem iota_fromPoly (g : R[X]) (m : ℕ+) :
    iota R (fromPoly R _ g) m =
      aeval (PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X)) g := by
  have h : (Pi.evalAlgHom R _ m).comp ((iota R).comp (fromPoly R {n | 0 < n})) =
      aeval (PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X)) := by
    refine Polynomial.algHom_ext ?_
    -- The change of variable fixes the constant `z_m`, by main's `PowerSeries.rescale_C`.
    simp [iota_apply, PowerSeries.rescale_X]
    ring
  exact AlgHom.congr_fun h g

/-- The order-`m` component of `ι(q)` is `z_m (1 - u) = z_m - z_m u`. -/
theorem iota_fromPoly_X (m : ℕ+) :
    iota R (fromPoly R _ X) m =
      PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X) := by
  rw [iota_fromPoly, aeval_X]

/-- On a polynomial `g`, the coefficient of `u ^ k` in the order-`m` component of `ι(g)` is
`(-z_m) ^ k D_k g(z_m)`. -/
theorem coeff_iota_fromPoly (g : R[X]) (m : ℕ+) (k : ℕ) :
    PowerSeries.coeff k (iota R (fromPoly R _ g) m) =
      (-AdjoinRoot.root (cyclotomic (m : ℕ) R)) ^ k *
        AdjoinRoot.mk (cyclotomic (m : ℕ) R) (hasseDeriv k g) :=
  coeff_iota_of_proj_eq_mk (f := ⟨_, cyclotomic_pow_mem_cycloIndex m.pos (k + 1)⟩) dvd_rfl
    (proj_fromPoly _ g)

/-- On a polynomial `g`, the reduced coordinates of the coefficient of `u ^ k` in the order-`m`
component of `ι(g)` are the coefficients of the remainder of `(-q) ^ k D_k g` modulo `Φ_m`. -/
theorem coord_iota_fromPoly (g : R[X]) (m : ℕ+) (k j : ℕ) :
    TaylorProduct.coord m k j (iota R (fromPoly R _ g)) =
      (((-X) ^ k * hasseDeriv k g) %ₘ cyclotomic (m : ℕ) R).coeff j :=
  TaylorProduct.coord_eq_coeff_modByMonic (by rw [coeff_iota_fromPoly]; simp) j

/-- If `Φ_m = q - a` over `R`, the constant reduced coordinate of the coefficient of `u ^ k` in the
order-`m` component of `ι(g)` is `(-a) ^ k D_k g(a)`. -/
theorem coord_iota_fromPoly_of_cyclotomic_eq {m : ℕ+} {a : R}
    (hm : cyclotomic (m : ℕ) R = X - C a) (g : R[X]) (k : ℕ) :
    TaylorProduct.coord m k 0 (iota R (fromPoly R _ g)) = (-a) ^ k * (hasseDeriv k g).eval a := by
  rw [coord_iota_fromPoly, hm, modByMonic_X_sub_C_eq_C_eval, coeff_C_zero, eval_mul, eval_pow,
    eval_neg, eval_X]

/-- The reduced coordinates of `ι(q ^ d)`: as `ι(q ^ d) = z_m ^ d (1 - u) ^ d` in order `m`, the
coefficient of `u ^ k` is `(-1) ^ k (d choose k) z_m ^ d`. -/
theorem coord_iota_fromPoly_X_pow (d : ℕ) (m : ℕ+) (k j : ℕ) :
    TaylorProduct.coord m k j (iota R (fromPoly R _ (X ^ d))) =
      (-1) ^ k * d.choose k * (X ^ d %ₘ cyclotomic (m : ℕ) R).coeff j := by
  have h : (-X) ^ k * hasseDeriv k (X ^ d) = C ((-1) ^ k * d.choose k : R) * X ^ d := by
    rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial, mul_one, neg_pow]
    rcases le_or_gt k d with hk | hk
    · rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← Nat.sub_add_cancel hk]
      simp [pow_add]
      ring
    · simp [Nat.choose_eq_zero_of_lt hk]
  rw [coord_iota_fromPoly, h, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]

/-- **Compatibility with the factorial projections.** If `g` represents `x` modulo `P_N`, the
coefficients of `ι(x)` and `ι(g)` of weight `m (k + 1) ≤ N` agree. -/
theorem coeff_iota_of_proj_factorialIndex_eq_mk {x : CycloCompletion R {n | 0 < n}} {N : ℕ}
    {g : R[X]} (hg : proj (factorialIndex R N) x = AdjoinRoot.mk _ g) {m : ℕ+} {k : ℕ}
    (hk : (m : ℕ) * (k + 1) ≤ N) :
    PowerSeries.coeff k (iota R x m) = PowerSeries.coeff k (iota R (fromPoly R _ g) m) := by
  rw [coeff_iota_fromPoly, coeff_iota_of_proj_eq_mk ?_ hg]
  rw [coe_factorialIndex]
  exact (cyclotomic_pow_dvd_factorialPoly hk).mul_left _

/-- **Coefficient naturality.** For a ring homomorphism `φ : R →+* R'`, the joint Taylor map
over `R'` of the coefficient change of `x` is the coefficient change of the joint Taylor map of
`x` over `R`. -/
theorem iota_map {R' : Type*} [CommRing R'] (φ : R →+* R') (x : CycloCompletion R {n | 0 < n}) :
    iota R' (CycloCompletion.map φ {n | 0 < n} x) = TaylorProduct.map φ (iota R x) := by
  funext m
  -- The coefficient change `A_m(R) → A_m(R')` carries the universal root to the universal root.
  have h := taylorAt_map (φ := φ) (ψ := AdjoinRoot.map φ _ _ (map_cyclotomic m φ).symm.dvd) m.pos
    (RingHom.ext fun r ↦ by simp [AdjoinRoot.algebraMap_eq])
    (ζ := AdjoinRoot.root _) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) x
  simp only [AdjoinRoot.map_root] at h
  ext k
  simp [iota_apply, h, PowerSeries.coeff_rescale]

open scoped PowerSeries.WithPiTopology in
/-- The joint Taylor map is continuous for the product topology on the coefficients, whatever the
topologies on the `A_m(R)`. -/
@[fun_prop, continuity]
theorem continuous_iota [∀ m : ℕ+, TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) R))] :
    Continuous (iota R) := by
  refine continuous_pi fun m ↦ continuous_iff_continuousAt.2 fun x ↦
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun k ↦ ?_
  simp only [iota_apply, PowerSeries.coeff_rescale]
  exact ((isLocallyConstant_coeff_taylorAt _ _ _ k).comp _).continuous.tendsto x

end TauCeti.CycloCompletion
