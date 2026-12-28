/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Philippon
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Philippon's upper bound away from a coordinate hyperplane

Over an infinite field `K`, take block weights on the variables of `K[X]`, `X = (Xᵢ)_{i ∈ σ}` with
`σ` finite of cardinality `n`, in which some variable `Y = X_y` is the only variable of its block
`k₀`. Let `F` be a space of polynomials of multidegree at most `c • D̂`, where the doubled
multidegree `D̂ = D + D_{k₀} e_{k₀}` has twice the entry of `D` in the block of `Y`. Philippon's
upper bound (`TauCeti.MvPolynomial.factorial_mul_coeff_multiWeightHilbertPolynomial_span_le`)
needs `dim K[X] ⧸ (F) ≤ r`, so it counts the components of the zero set of `(F)` contained in the
hyperplane `Y = 0`. This file proves the bound that counts only the components that meet the open
set `Y ≠ 0`: if every prime `q ⊇ (F)` with `Y ∉ q` has `dim K[X] ⧸ q ≤ r`, then for every ideal
`L ⊇ (F)` that is saturated with respect to `Y` (`Y f ∈ L` implies `f ∈ L`), the Hilbert–Samuel
polynomial `g` of `L` along the ray `t • D̂` has degree at most `r` and

`r! g_r ≤ c^(n - r) n! f_n`,

where `f` is the Hilbert–Samuel polynomial of `0` along `t • D̂`
(`TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_le_of_mul_X_mem`,
`TauCeti.MvPolynomial.factorial_mul_coeff_multiWeightHilbertPolynomial_le_of_mul_X_mem`).
An ideal is saturated with respect to `Y` exactly when `Y` lies in none of its associated primes;
the ideal of a finite union of cosets of an algebraic subgroup of `𝔾ₐ^d × 𝔾ₘ`, for instance, is
saturated with respect to the torus coordinate.

**The proof.** Close the torus `Y ≠ 0` in an affine space with one more variable `T`: the ring
`K[X, T] ⧸ (Y T - 1)` is `K[X][1/Y]`, and the image of the polynomials of multidegree at most
`D` in `K[X, T]`, with `T` in the block of `Y`, is spanned by the Laurent monomials whose exponent
of `Y` lies in the window `[-D_{k₀}, D_{k₀}]`. Multiplying by `Y^(D_{k₀})` moves this window to
`[0, 2 D_{k₀}]`. So for every ideal `J'` of `K[X, T]` containing `Y T - 1`, with contraction `L₀`
to `K[X]`,

`H(J'; D) = H(L₀; D̂)`

(`TauCeti.MvPolynomial.multiWeightHilbertFunction_optionWeight`), and the Hilbert–Samuel
polynomials agree. For `J' = (F) + (Y T - 1)`, the contraction `L₀` is the saturation of `(F)`, so
it lies in every saturated `L ⊇ (F)` (`TauCeti.MvPolynomial.comap_rename_map_sup_span_le`).
Philippon's bound for the complete intersection `(Y T - 1)` of `K[X, T]`
(`TauCeti.MvPolynomial.multiWeightHilbertPolynomial_ofList_sup_span_le`) applies to `J'`, whose
primes correspond to the primes `q ⊇ (F)` of `K[X]` with `Y ∉ q`. The Hilbert–Samuel polynomial of
`(Y T - 1)` is that of `0 ⊆ K[X]` along `t • D̂`.

In the zero estimate (W00 §8.4; Philippon, §5, Lemma 5.1) on `G = 𝔾ₐ^d × 𝔾ₘ`, written on
`K[z, Y]`, the components of the ideal of translates contained in `Y = 0` lie outside the group;
this bound lets the dimension count of the zero estimate ignore them.

## Main results

* `TauCeti.MvPolynomial.multiWeightHilbertFunction_optionWeight`,
  `TauCeti.MvPolynomial.multiWeightHilbertPolynomial_optionWeight`: the Hilbert function of an ideal
  of `K[X, T]` containing `Y T - 1` is that of its contraction along the doubled multidegree.
* `TauCeti.MvPolynomial.comap_rename_map_sup_span_le`: the contraction of `(J) + (Y T - 1)` lies
  in every ideal containing `J` and saturated with respect to `Y`.
* `TauCeti.MvPolynomial.ringKrullDim_quotient_le_of_forall_isPrime`: the dimension of
  `R[X, T] ⧸ J` for `J ∋ Y T - 1` is bounded by the primes of `R[X]` not containing `Y`.
* `TauCeti.MvPolynomial.natDegree_multiWeightHilbertPolynomial_le_of_mul_X_mem`,
  `TauCeti.MvPolynomial.factorial_mul_coeff_multiWeightHilbertPolynomial_le_of_mul_X_mem`:
  Philippon's upper bound for saturated ideals, counting only components meeting `Y ≠ 0`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.2.3, Theorem 8.4 (chapter by D. Roy).
* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383, Proposition 3.3 and Lemma 5.1.
-/

public section

open RingTheory.Sequence

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable {σ κ R K : Type*} [CommRing R] [Field K] {w : κ → σ → ℕ}

/-- The weights on `Option σ` that give the new variable `none` the weights of `y`. -/
def optionWeight (w : κ → σ → ℕ) (y : σ) (k : κ) (o : Option σ) : ℕ :=
  o.elim (w k y) (w k)

@[simp] theorem optionWeight_none (y : σ) (k : κ) : optionWeight w y k none = w k y := (rfl)

@[simp] theorem optionWeight_some (y : σ) (k : κ) (i : σ) :
    optionWeight w y k (some i) = w k i := (rfl)

/-- The weight of an exponent on `Option σ` is the weight of its restriction to `σ` plus the
weight of `y` times the exponent of `none`. -/
theorem weight_optionWeight (y : σ) (k : κ) (u : Option σ →₀ ℕ) :
    Finsupp.weight (optionWeight w y k) u = w k y * u none + Finsupp.weight (w k) u.some := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_option_index_smul]
  simp [mul_comm]

section TorusEquation

variable {y : σ}

/-- A monomial of `K[X, T]` is the product of the monomial of `K[X]` of its restriction to `σ` and
of a power of `T`. -/
private theorem monomial_option_eq (u : Option σ →₀ ℕ) :
    monomial u (1 : R) = rename some (monomial u.some (1 : R)) * X none ^ u none := by
  rw [monomial_eq, Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    monomial_eq, map_mul, rename_C, C_1, one_mul, one_mul, mul_comm]
  simp [Finsupp.prod, map_prod]

/-- `Y^b · p T^j ≡ p Y^(b - j)` modulo `Y T - 1` for `j ≤ b`. -/
private theorem X_pow_mul_sub_rename_mem {j b : ℕ} (hjb : j ≤ b) (p : MvPolynomial σ R) :
    X (some y) ^ b * (rename some p * X none ^ j) - rename some (p * X y ^ (b - j)) ∈
      Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)} := by
  rw [Ideal.mem_span_singleton]
  have h : X (some y) ^ b * (rename some p * X none ^ j) - rename some (p * X y ^ (b - j)) =
      rename some p * X (some y) ^ (b - j) * ((X (some y) * X none) ^ j - 1 ^ j) := by
    rw [map_mul, map_pow, rename_X, ← Nat.sub_add_cancel hjb, pow_add, mul_pow]
    simp only [Nat.add_sub_cancel, one_pow]
    ring
  rw [h]
  exact (sub_dvd_pow_sub_pow _ _ _).mul_left _

/-- `Y` is a unit modulo every ideal containing `Y T - 1`. -/
private theorem mem_of_X_pow_mul_mem {J : Ideal (MvPolynomial (Option σ) R)}
    (hQ : X (some y) * X none - 1 ∈ J) {b : ℕ} {g : MvPolynomial (Option σ) R}
    (hg : X (some y) ^ b * g ∈ J) : g ∈ J := by
  have h : g = X none ^ b * (X (some y) ^ b * g) - g * ((X (some y) * X none) ^ b - 1 ^ b) := by
    rw [one_pow, mul_pow]; ring
  rw [h]
  exact J.sub_mem (J.mul_mem_left _ hg) (J.mul_mem_left _ (J.mem_of_dvd
    (sub_dvd_pow_sub_pow _ _ _) hQ))

end TorusEquation

section Weights

variable {y : σ} {k₀ : κ}

/-- Under the block conditions, the block `k₀` of `y` sees only the exponent of `y`. -/
private theorem weight_eq_apply (hw₁ : ∀ k i, w k i ≤ 1) (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y)
    (m : σ →₀ ℕ) : Finsupp.weight (w k₀) m = m y := by
  classical
  have h : w k₀ = Pi.single y 1 := by
    funext i
    by_cases hi : i = y
    · subst hi
      have := hw₁ k₀ i
      have := (hy i).2 rfl
      simp only [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hi]
      by_contra h
      exact hi ((hy i).1 h)
  rw [h, Finsupp.weight_single_one_apply]

/-- The other blocks do not see `y`. -/
private theorem eq_zero_of_ne (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) {k : κ} (hk : k ≠ k₀) : w k y = 0 := by
  obtain ⟨k₁, hk₁⟩ := hw y
  by_cases h : k = k₁
  · subst h
    exact absurd (hk₁ k₀ (Ne.symm hk)) ((hy y).2 rfl)
  · exact hk₁ k h

private theorem weight_add_single (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
    (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) {k : κ} (hk : k ≠ k₀) (m : σ →₀ ℕ) (e : ℕ) :
    Finsupp.weight (w k) (m + Finsupp.single y e) = Finsupp.weight (w k) m := by
  rw [map_add, Finsupp.weight_single, eq_zero_of_ne hw hy hk, smul_zero, add_zero]

variable [DecidableEq κ] {D : κ → ℕ}

/-- The doubled multidegree `D + D_{k₀} e_{k₀}` agrees with `D` outside `k₀`. -/
private theorem add_single_apply_of_ne {k : κ} (hk : k ≠ k₀) :
    (D + Pi.single k₀ (D k₀) : κ → ℕ) k = D k := by
  simp [hk]

private theorem add_single_apply_self :
    (D + Pi.single k₀ (D k₀) : κ → ℕ) k₀ = D k₀ + D k₀ := by
  simp

/-- Scaling commutes with doubling the entry `k₀`. -/
private theorem nsmul_add_pi_single (k₀ : κ) (D : κ → ℕ) (t : ℕ) :
    t • D + Pi.single k₀ ((t • D) k₀) = t • (D + Pi.single k₀ (D k₀)) := by
  funext k
  by_cases hk : k = k₀
  · subst hk
    simp [mul_add]
  · simp [hk]

end Weights

section Window

variable [DecidableEq κ] {y : σ} {k₀ : κ}

omit [DecidableEq κ] in
private theorem weight_self (hw₁ : ∀ k i, w k i ≤ 1) (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) :
    w k₀ y = 1 := by
  have := hw₁ k₀ y
  have := (hy y).2 rfl
  omega

variable (hw₁ : ∀ k i, w k i ≤ 1) (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0)
  (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y)
include hw₁ hw hy

/-- **The Laurent window, upwards.** If `g ∈ K[X, T]` has multidegree at most `D`, then
`Y^(D_{k₀}) g` is congruent modulo `Y T - 1` to a polynomial of `K[X]` of multidegree at most the
doubled multidegree `D + D_{k₀} e_{k₀}`. -/
private theorem exists_X_pow_mul_sub_rename_mem {D : κ → ℕ} {g : MvPolynomial (Option σ) R}
    (hg : g ∈ multiWeightFiltration R (optionWeight w y) D) :
    ∃ f ∈ multiWeightFiltration R w (D + Pi.single k₀ (D k₀)),
      X (some y) ^ D k₀ * g - rename some f ∈
        Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)} := by
  let S : Submodule R (MvPolynomial (Option σ) R) :=
    (Submodule.map (rename some).toLinearMap
      (multiWeightFiltration R w (D + Pi.single k₀ (D k₀))) ⊔
      (Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)}).restrictScalars R).comap
      (LinearMap.mulLeft R (X (some y) ^ D k₀))
  suffices h : multiWeightFiltration R (optionWeight w y) D ≤ S by
    obtain ⟨_, ⟨f, hf, rfl⟩, q, hq, hfq⟩ := Submodule.mem_sup.mp (h hg)
    refine ⟨f, hf, ?_⟩
    simp only [LinearMap.mulLeft_apply] at hfq
    rw [← hfq, AlgHom.toLinearMap_apply, add_sub_cancel_left]
    exact hq
  intro g hg
  rw [g.as_sum]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  rw [← mul_one (g.coeff u), ← smul_eq_mul, ← smul_monomial]
  refine S.smul_mem _ ?_
  have hu := mem_multiWeightFiltration_iff.mp hg u hu
  have hk₀ := hu k₀
  rw [weight_optionWeight, weight_self hw₁ hy, one_mul, weight_eq_apply hw₁ hy,
    Finsupp.some_apply] at hk₀
  have hjb : u none ≤ D k₀ := by omega
  have hmem := X_pow_mul_sub_rename_mem (y := y) hjb (monomial u.some (1 : R))
  rw [← monomial_option_eq] at hmem
  refine Submodule.mem_comap.mpr (Submodule.mem_sup.mpr
    ⟨_, ⟨monomial u.some 1 * X y ^ (D k₀ - u none), ?_, rfl⟩, _, hmem, ?_⟩)
  · rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, SetLike.mem_coe,
      monomial_mem_multiWeightFiltration_iff]
    refine Or.inl fun k ↦ ?_
    by_cases hk : k = k₀
    · subst hk
      rw [weight_eq_apply hw₁ hy, add_single_apply_self, add_apply,
        Finsupp.single_eq_same, Finsupp.some_apply]
      omega
    · rw [weight_add_single hw hy hk, add_single_apply_of_ne hk]
      have := hu k
      rw [weight_optionWeight] at this
      omega
  · simp only [LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    ring

/-- **The Laurent window, downwards.** If `f ∈ K[X]` has multidegree at most the doubled
multidegree `D + D_{k₀} e_{k₀}`, then `f` is congruent modulo `Y T - 1` to `Y^(D_{k₀}) g` for a
polynomial `g ∈ K[X, T]` of multidegree at most `D`. -/
private theorem exists_X_pow_mul_sub_rename_mem_of_mem {D : κ → ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ multiWeightFiltration R w (D + Pi.single k₀ (D k₀))) :
    ∃ g ∈ multiWeightFiltration R (optionWeight w y) D,
      X (some y) ^ D k₀ * g - rename some f ∈
        Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)} := by
  let S : Submodule R (MvPolynomial σ R) :=
    (Submodule.map (LinearMap.mulLeft R (X (some y) ^ D k₀))
      (multiWeightFiltration R (optionWeight w y) D) ⊔
      (Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)}).restrictScalars R).comap
      (rename some).toLinearMap
  suffices h : multiWeightFiltration R w (D + Pi.single k₀ (D k₀)) ≤ S by
    obtain ⟨_, ⟨g, hg, rfl⟩, q, hq, hgq⟩ := Submodule.mem_sup.mp (h hf)
    refine ⟨g, hg, ?_⟩
    rw [AlgHom.toLinearMap_apply] at hgq
    rw [← hgq, LinearMap.mulLeft_apply, sub_add_cancel_left]
    exact neg_mem hq
  intro f hf
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial]
  refine S.smul_mem _ ?_
  have hm := mem_multiWeightFiltration_iff.mp hf m hm
  have hk₀ := hm k₀
  rw [weight_eq_apply hw₁ hy, add_single_apply_self] at hk₀
  obtain ⟨a, ha⟩ : ∃ a, a = min (m y) (D k₀) := ⟨_, rfl⟩
  have hle : Finsupp.single y a ≤ m := Finsupp.single_le_iff.mpr (by omega)
  have hp : monomial (m - Finsupp.single y a) (1 : R) * X y ^ a = monomial m 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]
  have hmem := X_pow_mul_sub_rename_mem (y := y) (Nat.sub_le (D k₀) a)
    (monomial (m - Finsupp.single y a) (1 : R))
  rw [Nat.sub_sub_self (by omega), hp] at hmem
  refine Submodule.mem_comap.mpr ?_
  rw [AlgHom.toLinearMap_apply, ← sub_sub_cancel (X (some y) ^ D k₀ * _) (rename some _)]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, ?_, rfl⟩) (Submodule.mem_sup_right hmem)
  have hu := monomial_option_eq (R := R) ((m - Finsupp.single y a).optionElim (D k₀ - a))
  rw [Finsupp.some_optionElim, Finsupp.optionElim_apply_none] at hu
  rw [← hu, SetLike.mem_coe, monomial_mem_multiWeightFiltration_iff]
  refine Or.inl fun k ↦ ?_
  rw [weight_optionWeight, Finsupp.some_optionElim, Finsupp.optionElim_apply_none]
  by_cases hk : k = k₀
  · subst hk
    rw [weight_self hw₁ hy, weight_eq_apply hw₁ hy, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · have := hm k
    rw [add_single_apply_of_ne hk, ← tsub_add_cancel_of_le hle,
      weight_add_single hw hy hk] at this
    rw [eq_zero_of_ne hw hy hk]
    omega

omit [DecidableEq κ] hw hy in
private theorem optionWeight_le_one (k : κ) (o : Option σ) : optionWeight w y k o ≤ 1 := by
  cases o <;> simp [hw₁]

omit [DecidableEq κ] hw₁ hy in
private theorem exists_forall_ne_optionWeight_eq_zero (o : Option σ) :
    ∃ k, ∀ k', k' ≠ k → optionWeight w y k' o = 0 := by
  cases o <;> simp [hw]

/-- **The Hilbert function away from `Y = 0`.** For an ideal `J` of `K[X, T]` containing
`Y T - 1`, the Hilbert function of `J` at `D`, where `T` has the weights of `Y`, is that of its
contraction to `K[X]` at the doubled multidegree `D + D_{k₀} e_{k₀}`. -/
theorem multiWeightHilbertFunction_optionWeight {J : Ideal (MvPolynomial (Option σ) K)}
    (hQ : X (some y) * X none - 1 ∈ J) (D : κ → ℕ) :
    multiWeightHilbertFunction (optionWeight w y) J D =
      multiWeightHilbertFunction w (J.comap (rename (R := K) (Option.some : σ → Option σ) :
        MvPolynomial σ K →+* MvPolynomial (Option σ) K)) (D + Pi.single k₀ (D k₀)) := by
  have hspan : Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) K)} ≤ J :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr hQ
  -- `Y` is a unit modulo `J`, so multiplication by `Y^(D_{k₀})` is injective modulo `J`.
  have hunit : IsUnit (Ideal.Quotient.mk J (X (some y) ^ D k₀)) := by
    refine map_pow (Ideal.Quotient.mk J) _ _ ▸ IsUnit.pow _ (IsUnit.of_mul_eq_one
      (Ideal.Quotient.mk J (X none)) ?_)
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact hQ
  let μ := LinearMap.mulLeft K (Ideal.Quotient.mk J (X (some y) ^ D k₀))
  have hμ : Function.Injective μ := fun _ _ h ↦ hunit.mul_left_cancel h
  let φ := Ideal.quotientMapₐ J (rename (R := K) (some : σ → Option σ)) le_rfl
  have hφ : Function.Injective φ := Ideal.quotientMap_injective
  suffices h : ((multiWeightFiltration K (optionWeight w y) D).map
      (Ideal.Quotient.mkₐ K J).toLinearMap).map μ =
      ((multiWeightFiltration K w (D + Pi.single k₀ (D k₀))).map
        (Ideal.Quotient.mkₐ K _).toLinearMap).map φ.toLinearMap by
    rw [multiWeightHilbertFunction_def, multiWeightHilbertFunction_def,
      (Submodule.equivMapOfInjective μ hμ _).finrank_eq, h,
      ← (Submodule.equivMapOfInjective φ.toLinearMap hφ _).finrank_eq]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨f, hf, hfg⟩ := exists_X_pow_mul_sub_rename_mem hw₁ hw hy hg
    refine ⟨Ideal.Quotient.mk _ f, ⟨f, hf, rfl⟩, ?_⟩
    simp only [μ, φ, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.quotient_map_mkₐ, ← map_mul]
    exact (Ideal.Quotient.eq.mpr (hspan hfg)).symm
  · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨g, hg, hfg⟩ := exists_X_pow_mul_sub_rename_mem_of_mem hw₁ hw hy hf
    refine ⟨Ideal.Quotient.mk _ g, ⟨g, hg, rfl⟩, ?_⟩
    simp only [μ, φ, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.quotient_map_mkₐ, ← map_mul]
    exact Ideal.Quotient.eq.mpr (hspan hfg)

/-- **The Hilbert–Samuel polynomial away from `Y = 0`.** For an ideal `J` of `K[X, T]` containing
`Y T - 1`, the Hilbert–Samuel polynomial of `J` along `t • D` is that of its contraction to `K[X]`
along `t • (D + D_{k₀} e_{k₀})`. -/
theorem multiWeightHilbertPolynomial_optionWeight {J : Ideal (MvPolynomial (Option σ) K)}
    (hQ : X (some y) * X none - 1 ∈ J) (D : κ → ℕ) :
    multiWeightHilbertPolynomial (optionWeight w y) J D =
      multiWeightHilbertPolynomial w (J.comap (rename (R := K) (Option.some : σ → Option σ) :
        MvPolynomial σ K →+* MvPolynomial (Option σ) K)) (D + Pi.single k₀ (D k₀)) := by
  refine (multiWeightHilbertPolynomial_eq_of_eventually ?_).symm
  filter_upwards [eventually_multiWeightHilbertFunction_nsmul_eq (optionWeight_le_one hw₁)
    (exists_forall_ne_optionWeight_eq_zero hw) J D] with t ht
  rw [← ht, multiWeightHilbertFunction_optionWeight hw₁ hw hy hQ (t • D), nsmul_add_pi_single]

end Window

section Saturation

variable {y : σ}

/-- An ideal saturated with respect to `Y` is saturated with respect to its powers. -/
private theorem mem_of_X_pow_mul_mem_of_saturated {L : Ideal (MvPolynomial σ R)}
    (hL : ∀ f, X y * f ∈ L → f ∈ L) (n : ℕ) {f : MvPolynomial σ R} (hf : X y ^ n * f ∈ L) :
    f ∈ L := by
  induction n with
  | zero => simpa using hf
  | succ n ih => exact ih (hL _ (by rwa [pow_succ', mul_assoc] at hf))

/-- **The contraction of `(J) + (Y T - 1)` lies in the saturation of `J`.** Over a commutative ring
`R`, every element of `R[X]` lying in `J R[X, T] + (Y T - 1)` lies in every ideal `L ⊇ J`
saturated with respect to `Y`. -/
theorem comap_rename_map_sup_span_le {J L : Ideal (MvPolynomial σ R)} (hJL : J ≤ L)
    (hL : ∀ f, X y * f ∈ L → f ∈ L) :
    (J.map (rename (R := R) (Option.some : σ → Option σ) :
        MvPolynomial σ R →+* MvPolynomial (Option σ) R) ⊔
      Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)}).comap
        (rename (R := R) (Option.some : σ → Option σ) :
        MvPolynomial σ R →+* MvPolynomial (Option σ) R) ≤ L := by
  let S := Localization.Away (X y : MvPolynomial σ R)
  -- the evaluation `R[X, T] → R[X][1/Y]` at `T = 1/Y`
  let Φ : MvPolynomial (Option σ) R →+* S :=
    eval₂Hom ((algebraMap (MvPolynomial σ R) S).comp C)
      fun o ↦ o.elim (IsLocalization.Away.invSelf (X y : MvPolynomial σ R))
        fun i ↦ algebraMap (MvPolynomial σ R) S (X i)
  have hΦ : Φ.comp (rename some).toRingHom = algebraMap (MvPolynomial σ R) S :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp [Φ]) fun _ ↦ by simp [Φ]
  have hle : J.map (rename (R := R) (Option.some : σ → Option σ) :
        MvPolynomial σ R →+* MvPolynomial (Option σ) R) ⊔
      Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)} ≤
      (J.map (algebraMap _ S)).comap Φ := by
    refine sup_le (Ideal.map_le_iff_le_comap.mpr fun j hj ↦ ?_) ?_
    · rw [Ideal.mem_comap, Ideal.mem_comap, ← RingHom.comp_apply, ← AlgHom.toRingHom_eq_coe, hΦ]
      exact Ideal.mem_map_of_mem _ hj
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      have : Φ (X (some y) * X none - 1) = 0 := by
        simp [Φ, IsLocalization.Away.mul_invSelf]
      rw [this]
      exact zero_mem _
  intro f hf
  have hf' : algebraMap _ S f ∈ J.map (algebraMap _ S) := by
    have h := hle hf
    rw [Ideal.mem_comap] at h
    rwa [← RingHom.congr_fun hΦ f]
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (X y))] at hf'
  obtain ⟨⟨⟨j, hj⟩, ⟨_, a, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers (X y))] at h
  obtain ⟨⟨_, c, rfl⟩, h⟩ := h
  refine mem_of_X_pow_mul_mem_of_saturated hL (c + a) ?_
  rw [pow_add, mul_assoc, mul_comm (X y ^ a) f]
  simp only at h
  rw [h]
  exact L.mul_mem_left _ (hJL hj)

end Saturation

section Dimension

variable {y : σ}

/-- Two ideals `P ≤ P'` of `R[X, T]` with `Y T - 1 ∈ P` and the same contraction to `R[X]` are
equal. -/
private theorem le_of_comap_le {P P' : Ideal (MvPolynomial (Option σ) R)}
    (hQ : X (some y) * X none - 1 ∈ P) (hPP' : P ≤ P')
    (h : P'.comap (rename (R := R) (Option.some : σ → Option σ) :
        MvPolynomial σ R →+* MvPolynomial (Option σ) R) ≤
      P.comap (rename (R := R) (Option.some : σ → Option σ) :
        MvPolynomial σ R →+* MvPolynomial (Option σ) R)) :
    P' ≤ P := by
  classical
  intro g hg
  -- Weigh `Y` alone, so that `Y^b g ≡ f mod Y T - 1` for some `f ∈ K[X]`.
  let w₀ : Unit → σ → ℕ := fun _ i ↦ if i = y then 1 else 0
  obtain ⟨D, hD⟩ := exists_mem_multiWeightFiltration (optionWeight w₀ y) g
  obtain ⟨f, -, hf⟩ := exists_X_pow_mul_sub_rename_mem (k₀ := ())
    (fun _ i ↦ by dsimp only [w₀]; split_ifs <;> omega)
    (fun _ ↦ ⟨(), fun k' hk' ↦ absurd rfl hk'⟩)
    (fun i ↦ by simp [w₀]) hD
  have hspan : Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) R)} ≤ P :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr hQ
  have h₁ : rename some f ∈ P' := by
    have := P'.sub_mem (P'.mul_mem_left (X (some y) ^ D ()) hg) (hPP' (hspan hf))
    rwa [sub_sub_cancel] at this
  have h₂ : rename some f ∈ P := h h₁
  refine mem_of_X_pow_mul_mem hQ (b := D ()) ?_
  have := P.add_mem (hspan hf) h₂
  rwa [sub_add_cancel] at this

/-- **Dimension away from `Y = 0`.** Over a commutative ring `R`, let `J` be an ideal of `R[X, T]`
containing `Y T - 1`. If every prime `q` of `R[X]` containing the contraction of `J` and not
containing `Y` has `dim R[X] ⧸ q ≤ r`, then `dim R[X, T] ⧸ J ≤ r`. -/
theorem ringKrullDim_quotient_le_of_forall_isPrime {J : Ideal (MvPolynomial (Option σ) R)}
    (hQ : X (some y) * X none - 1 ∈ J) {r : WithBot ℕ∞}
    (h : ∀ q : Ideal (MvPolynomial σ R), q.IsPrime →
      J.comap (rename (R := R) (Option.some : σ → Option σ) :
        MvPolynomial σ R →+* MvPolynomial (Option σ) R) ≤ q →
      X y ∉ q → ringKrullDim (MvPolynomial σ R ⧸ q) ≤ r) :
    ringKrullDim (MvPolynomial (Option σ) R ⧸ J) ≤ r := by
  let ι : MvPolynomial σ R →+* MvPolynomial (Option σ) R :=
    rename (R := R) (Option.some : σ → Option σ)
  rw [ringKrullDim_quotient]
  refine iSup_le fun l ↦ ?_
  have hQl (i : Fin (l.length + 1)) : X (some y) * X none - 1 ∈ (l i).val.asIdeal :=
    (l i).property hQ
  -- Contracting the chain gives a chain of primes over the first contraction `q₀`.
  have hmono {i j : Fin (l.length + 1)} (hij : i ≤ j) :
      (l i).val.asIdeal.comap ι ≤ (l j).val.asIdeal.comap ι :=
    Ideal.comap_mono (l.strictMono.monotone hij)
  have hstrict {i j : Fin (l.length + 1)} (hij : i < j) :
      (l i).val.asIdeal.comap ι < (l j).val.asIdeal.comap ι :=
    lt_of_le_of_ne (hmono hij.le) fun heq ↦ (l.strictMono hij).ne <|
      le_antisymm (l.strictMono.monotone hij.le) <| Subtype.coe_le_coe.mp <|
        (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp <|
          le_of_comap_le (hQl i) (l.strictMono.monotone hij.le) heq.ge
  let q₀ : Ideal (MvPolynomial σ R) := (l 0).val.asIdeal.comap ι
  let m : LTSeries (PrimeSpectrum.zeroLocus (R := MvPolynomial σ R) q₀) :=
    .mk l.length (fun i ↦ ⟨⟨(l i).val.asIdeal.comap ι, inferInstance⟩, hmono (Fin.zero_le i)⟩)
      fun _ _ hij ↦ hstrict hij
  refine (Order.LTSeries.length_le_krullDim m).trans ?_
  rw [← ringKrullDim_quotient]
  refine h q₀ inferInstance (Ideal.comap_mono (l 0).property) fun hY ↦ ?_
  -- `Y` is a unit modulo `Y T - 1`.
  have h₁ : X (some y) * X none ∈ (l 0).val.asIdeal :=
    Ideal.mul_mem_right _ _ (by simpa [q₀, ι] using hY)
  exact (l 0).val.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    simpa using (l 0).val.asIdeal.sub_mem h₁ (hQl 0)))

end Dimension

section Philippon

variable [Infinite K] [Finite σ] [DecidableEq κ] {y : σ} {k₀ : κ}

omit [Infinite K] [Finite σ] in
/-- For a space `F` of polynomials of multidegree at most `c • D̂`, the ideal `(F) + (Y T - 1)` of
`K[X, T]` is generated by `Y T - 1` and by its elements of multidegree at most `c • D`. -/
private theorem ofList_sup_span_eq (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) {D : κ → ℕ}
    {c : ℕ} (F : Submodule K (MvPolynomial σ K))
    (hF : F ≤ multiWeightFiltration K w (c • (D + Pi.single k₀ (D k₀)))) :
    let J' := (Ideal.span (F : Set (MvPolynomial σ K))).map
      (rename (R := K) (Option.some : σ → Option σ) :
        MvPolynomial σ K →+* MvPolynomial (Option σ) K) ⊔
      Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) K)}
    Ideal.ofList [X (some y) * X none - 1] ⊔ Ideal.span
      ((multiWeightFiltration K (optionWeight w y) (c • D) ⊓ J'.restrictScalars K :
        Submodule K (MvPolynomial (Option σ) K)) : Set (MvPolynomial (Option σ) K)) = J' := by
  intro J'
  have hQ : X (some y) * X none - 1 ∈ J' := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  rw [Ideal.ofList_singleton]
  refine le_antisymm (sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hQ)
    (Ideal.span_le.mpr fun g hg ↦ hg.2)) (sup_le ?_ le_sup_left)
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  -- `f ≡ Y^b g` with `g` of multidegree at most `c • D`, and `g ∈ J'` as `Y` is a unit mod `J'`.
  have hf' : f ∈ multiWeightFiltration K w (c • D + Pi.single k₀ ((c • D) k₀)) := by
    rw [nsmul_add_pi_single]
    exact hF hf
  obtain ⟨g, hg, hgf⟩ := exists_X_pow_mul_sub_rename_mem_of_mem hw₁ hw hy hf'
  have hfJ : rename some f ∈ J' :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span hf))
  have hgJ : g ∈ J' := mem_of_X_pow_mul_mem hQ (b := (c • D) k₀) (by
    have := J'.add_mem (Ideal.mem_sup_right hgf) hfJ
    rwa [sub_add_cancel] at this)
  have := Ideal.sub_mem _
    (Ideal.mem_sup_right (S := Ideal.span {(X (some y) * X none - 1 : MvPolynomial (Option σ) K)})
      (Ideal.mul_mem_left _ (X (some y) ^ (c • D) k₀) (Ideal.subset_span
        (s := ((multiWeightFiltration K (optionWeight w y) (c • D) ⊓ J'.restrictScalars K :
          Submodule K (MvPolynomial (Option σ) K)) : Set (MvPolynomial (Option σ) K)))
        ⟨hg, hgJ⟩)))
    (Ideal.mem_sup_left hgf)
  rwa [sub_sub_cancel] at this

/-- The common core of Philippon's bound away from `Y = 0`. -/
private theorem multiWeightHilbertPolynomial_le_of_mul_X_mem (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) {D : κ → ℕ} {c : ℕ} (F : Submodule K (MvPolynomial σ K))
    (hF : F ≤ multiWeightFiltration K w (c • (D + Pi.single k₀ (D k₀))))
    {L : Ideal (MvPolynomial σ K)} (hFL : Ideal.span (F : Set (MvPolynomial σ K)) ≤ L)
    (hL : ∀ f, X y * f ∈ L → f ∈ L) {r : ℕ}
    (hr : ∀ q : Ideal (MvPolynomial σ K), q.IsPrime → Ideal.span (F : Set (MvPolynomial σ K)) ≤ q →
      X y ∉ q → ringKrullDim (MvPolynomial σ K ⧸ q) ≤ r) :
    (multiWeightHilbertPolynomial w L (D + Pi.single k₀ (D k₀))).natDegree ≤ r ∧
      (r.factorial : ℚ) * (multiWeightHilbertPolynomial w L (D + Pi.single k₀ (D k₀))).coeff r ≤
        c ^ (Nat.card σ - r) * (Nat.card σ).factorial *
          (multiWeightHilbertPolynomial w (⊥ : Ideal (MvPolynomial σ K))
            (D + Pi.single k₀ (D k₀))).coeff (Nat.card σ) := by
  let ι : MvPolynomial σ K →+* MvPolynomial (Option σ) K :=
    rename (R := K) (Option.some : σ → Option σ)
  let Q : MvPolynomial (Option σ) K := X (some y) * X none - 1
  let J' := (Ideal.span (F : Set (MvPolynomial σ K))).map ι ⊔ Ideal.span {Q}
  have hQ : Q ∈ J' := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  -- The generators of `J'` of multidegree at most `c • D`.
  let F' : Submodule K (MvPolynomial (Option σ) K) :=
    multiWeightFiltration K (optionWeight w y) (c • D) ⊓ J'.restrictScalars K
  have hJ' : Ideal.ofList [Q] ⊔ Ideal.span (F' : Set (MvPolynomial (Option σ) K)) = J' :=
    ofList_sup_span_eq hw₁ hw hy F hF
  have hr' : ringKrullDim (MvPolynomial (Option σ) K ⧸
      Ideal.ofList [Q] ⊔ Ideal.span (F' : Set (MvPolynomial (Option σ) K))) ≤ r := by
    rw [hJ']
    exact ringKrullDim_quotient_le_of_forall_isPrime hQ fun q hq hJq hYq ↦
      hr q hq ((Ideal.map_le_iff_le_comap.mp le_sup_left).trans hJq) hYq
  have hQne : Q ≠ 0 := fun h ↦ by
    have := congrArg (eval fun _ ↦ (0 : K)) h
    simp [Q] at this
  have hQs : IsWeaklyRegular (MvPolynomial (Option σ) K) [Q] :=
    (isWeaklyRegular_cons_iff _ _ _).mpr ⟨IsSMulRegular.of_ne_zero hQne, .nil _ _⟩
  -- The ideal `(Y T - 1)` contracts to `0`, so it has the Hilbert–Samuel polynomial of `0`.
  have hbot : (Ideal.ofList [Q]).comap ι = ⊥ := by
    refine le_bot_iff.mp ?_
    have h := comap_rename_map_sup_span_le (y := y) (le_refl (⊥ : Ideal (MvPolynomial σ K)))
      fun f hf ↦ by simpa [X_ne_zero] using hf
    rwa [Ideal.map_bot, bot_sup_eq, ← Ideal.ofList_singleton] at h
  have hP₀ : multiWeightHilbertPolynomial (optionWeight w y) (Ideal.ofList [Q]) D =
      multiWeightHilbertPolynomial w (⊥ : Ideal (MvPolynomial σ K))
        (D + Pi.single k₀ (D k₀)) := by
    rw [multiWeightHilbertPolynomial_optionWeight hw₁ hw hy
      (by rw [Ideal.ofList_singleton]; exact Ideal.mem_span_singleton_self _), hbot]
  have hcard : Nat.card (Option σ) - [Q].length = Nat.card σ := by
    simp [Finite.card_option]
  have hpos' (o : Option σ) : ∃ k, optionWeight w y k o ≠ 0 := by
    cases o <;> simp [hpos]
  obtain ⟨h₁, h₂⟩ := multiWeightHilbertPolynomial_ofList_sup_span_le (optionWeight_le_one hw₁)
    (exists_forall_ne_optionWeight_eq_zero hw) hpos' hQs
    (by rw [hP₀, hcard]; exact natDegree_multiWeightHilbertPolynomial_le hpos ⊥ _) F' inf_le_left
    hr'
  rw [hJ', multiWeightHilbertPolynomial_optionWeight hw₁ hw hy hQ] at h₁ h₂
  rw [hcard, hP₀] at h₂
  have hle : J'.comap ι ≤ L := comap_rename_map_sup_span_le hFL hL
  exact ⟨natDegree_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos hle h₁,
    (mul_le_mul_of_nonneg_left (coeff_multiWeightHilbertPolynomial_le_of_le hw₁ hw hpos hle h₁)
      (by positivity)).trans h₂⟩

/-- **The Hilbert–Samuel polynomial of a saturated ideal has degree at most the dimension away
from `Y = 0`.** Over an infinite field, with `σ` finite and block weights in which every variable
has a positive weight and `Y = X_y` is the only variable of the block `k₀`, let `F` be a space of
polynomials of multidegree at most `c • D̂`, where `D̂ = D + D_{k₀} e_{k₀}`. If every prime
`q ⊇ (F)` with `Y ∉ q` has `dim K[X] ⧸ q ≤ r`, then for every ideal `L ⊇ (F)` saturated with
respect to `Y`, the Hilbert–Samuel polynomial of `L` along `t • D̂` has degree at most `r`. -/
theorem natDegree_multiWeightHilbertPolynomial_le_of_mul_X_mem (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) {D : κ → ℕ} {c : ℕ} (F : Submodule K (MvPolynomial σ K))
    (hF : F ≤ multiWeightFiltration K w (c • (D + Pi.single k₀ (D k₀))))
    {L : Ideal (MvPolynomial σ K)} (hFL : Ideal.span (F : Set (MvPolynomial σ K)) ≤ L)
    (hL : ∀ f, X y * f ∈ L → f ∈ L) {r : ℕ}
    (hr : ∀ q : Ideal (MvPolynomial σ K), q.IsPrime → Ideal.span (F : Set (MvPolynomial σ K)) ≤ q →
      X y ∉ q → ringKrullDim (MvPolynomial σ K ⧸ q) ≤ r) :
    (multiWeightHilbertPolynomial w L (D + Pi.single k₀ (D k₀))).natDegree ≤ r :=
  (multiWeightHilbertPolynomial_le_of_mul_X_mem hw₁ hw hpos hy F hF hFL hL hr).1

/-- **Philippon's upper bound away from `Y = 0`** (W00, Theorem 8.4, counting only the components
that meet `Y ≠ 0`). Over an infinite field, with `σ` finite and block weights in which every
variable has a positive weight and `Y = X_y` is the only variable of the block `k₀`, let `F` be a
space of polynomials of multidegree at most `c • D̂`, where `D̂ = D + D_{k₀} e_{k₀}`, and let `f`
and `g` be the Hilbert–Samuel polynomials along the ray `t • D̂` of `0` and of an ideal `L ⊇ (F)`
saturated with respect to `Y`. If every prime `q ⊇ (F)` with `Y ∉ q` has `dim K[X] ⧸ q ≤ r`,
then `r! g_r ≤ c^(n - r) n! f_n`, where `n = #σ`. -/
theorem factorial_mul_coeff_multiWeightHilbertPolynomial_le_of_mul_X_mem (hw₁ : ∀ k i, w k i ≤ 1)
    (hw : ∀ i, ∃ k, ∀ k', k' ≠ k → w k' i = 0) (hpos : ∀ i, ∃ k, w k i ≠ 0)
    (hy : ∀ i, w k₀ i ≠ 0 ↔ i = y) {D : κ → ℕ} {c : ℕ} (F : Submodule K (MvPolynomial σ K))
    (hF : F ≤ multiWeightFiltration K w (c • (D + Pi.single k₀ (D k₀))))
    {L : Ideal (MvPolynomial σ K)} (hFL : Ideal.span (F : Set (MvPolynomial σ K)) ≤ L)
    (hL : ∀ f, X y * f ∈ L → f ∈ L) {r : ℕ}
    (hr : ∀ q : Ideal (MvPolynomial σ K), q.IsPrime → Ideal.span (F : Set (MvPolynomial σ K)) ≤ q →
      X y ∉ q → ringKrullDim (MvPolynomial σ K ⧸ q) ≤ r) :
    (r.factorial : ℚ) * (multiWeightHilbertPolynomial w L (D + Pi.single k₀ (D k₀))).coeff r ≤
      c ^ (Nat.card σ - r) * (Nat.card σ).factorial *
        (multiWeightHilbertPolynomial w (⊥ : Ideal (MvPolynomial σ K))
          (D + Pi.single k₀ (D k₀))).coeff (Nat.card σ) :=
  (multiWeightHilbertPolynomial_le_of_mul_X_mem hw₁ hw hpos hy F hF hFL hL hr).2

end Philippon

end TauCeti.MvPolynomial
