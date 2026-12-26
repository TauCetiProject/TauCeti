/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm

/-!
# The plethystic logarithm

Let `B = ⨁ₙ Bₙ` be an `ℕ`-graded commutative ring with a pre-λ structure whose positive
λ-operations scale degrees, and let `B̂` be its completion (`TauCeti.gradedCompletion`). The
plethystic exponential `Ω[g] = Σₙ hₙ[g]` (`TauCeti.CompletedSymmetricFunction.plethysticExp`) is
defined on the elements `g` of `B̂` without term of degree `0`. This file shows that it is a
bijection from these elements onto the elements of `B̂` with term `1` in degree `0`, and defines the
**plethystic logarithm** as its inverse.

Write `δ` for an element of `B̂` without terms of degree less than `n`, nor of degree `0`. Since
`h₁[δ] = λ¹(δ) = δ` and `hₖ[δ]` has no terms of degree less than `k n`, `Ω[δ]` has the same terms
as `1 + δ` in the degrees at most `n`. As `Ω[g + δ] = Ω[g] Ω[δ]`, the term of degree `n` of
`Ω[g + δ]` is that of `Ω[g]` plus that of `δ`. So the term of degree `n` of `Ω[g]` is the term
`gₙ` plus an expression in `g₁, …, g_(n-1)`. This makes `Ω[·]` injective, degree by degree, and
lets one solve `Ω[g] = f` for `g` one degree at a time.

The main case is `B̂ = Λ̂_A`, the completion of the symmetric functions over a ring `A` with a
pre-λ structure. When `1` is a line element of `A`, the plethystic logarithm sends `Ω` to `X = p₁`
and `Σₙ (-1)ⁿ eₙ` to `-X`.

## Main definitions

* `TauCeti.CompletedSymmetricFunction.plethysticLog hΛ f hf`: the plethystic logarithm of an
  element `f` of `B̂` with term `1` in degree `0`, the unique `g` without term of degree `0` with
  `Ω[g] = f`.

## Main results

* `TauCeti.CompletedSymmetricFunction.jet_plethysticExp_eq_jet_plethysticExp_iff`: `Ω[g]` and
  `Ω[g']` have the same terms of degree less than `N` exactly when `g` and `g'` do.
* `TauCeti.CompletedSymmetricFunction.plethysticExp_inj`: `Ω[g] = Ω[g']` exactly when `g = g'`.
* `TauCeti.CompletedSymmetricFunction.exists_plethysticExp_eq`: every element of `B̂` with term `1`
  in degree `0` is a plethystic exponential.
* `TauCeti.CompletedSymmetricFunction.plethysticExp_plethysticLog`,
  `TauCeti.CompletedSymmetricFunction.plethysticLog_plethysticExp`: the plethystic exponential and
  logarithm are inverse to each other.
* `TauCeti.CompletedSymmetricFunction.plethysticLog_one`,
  `TauCeti.CompletedSymmetricFunction.plethysticLog_mul`: the plethystic logarithm turns products
  into sums.
* `TauCeti.CompletedSymmetricFunction.plethysticLog_hsymmSum`,
  `TauCeti.CompletedSymmetricFunction.plethysticLog_mk_neg_one_pow_smul_stableEsymm`: in `Λ̂_A`, the
  plethystic logarithm of `Ω` is `X` and that of `Σₙ (-1)ⁿ eₙ` is `-X`, when `1` is a line element
  of `A`.

## References

* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), Section 2: the plethystic exponential and logarithm.
-/

public noncomputable section

open _root_.DirectSum

open PowerSeries hiding jet jet_eq_jet_iff trunc trunc_apply

namespace TauCeti

open PreLambdaStructure gradedCompletion

namespace CompletedSymmetricFunction

section GradedCompletion

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {ℬ : ℕ → Submodule R B}
  [GradedAlgebra ℬ] {Λ : PreLambdaStructure B}
  (hΛ : ∀ k ≠ 0, ∀ i, ∀ x ∈ ℬ i, Λ.lambda k x ∈ ℬ (k * i))

/-- If `δ` has no terms of degree less than `n`, nor of degree `0`, then `Ω[δ]` has the same terms
as `1 + δ` in the degrees at most `n`. -/
private theorem jet_plethysticExp_of_coeff_eq_zero {δ : gradedCompletion ℬ}
    (hδ : coeff 0 (δ : PowerSeries B) = 0) {n : ℕ}
    (hδn : ∀ m < n, coeff m (δ : PowerSeries B) = 0) :
    jet ℬ (n + 1) (plethysticExp hΛ δ hδ) = jet ℬ (n + 1) (1 + δ) := by
  refine jet_eq_jet_iff.2 fun j hj => ?_
  -- `h₀[δ] = 1`, `h₁[δ] = λ¹(δ) = δ`, and `hₖ[δ]` has no terms of degree less than `k n`.
  rw [coeff_plethysticExp, Finset.sum_range_succ', SymmetricFunction.of_stableHsymm_zero, map_one,
    add_comm, Subalgebra.coe_add, map_add]
  refine congrArg _ ?_
  cases j with
  | zero => rw [Finset.sum_range_zero, hδ]
  | succ j =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => ?_, zero_add, zero_add,
      ← stablePsum_one, stablePsum_one_eq_stableEsymm, SymmetricFunction.plethysm_of_stableEsymm,
      lambda_one]
    refine SymmetricFunction.coeff_plethysm_gradedCompletion_eq_zero_of_lt hΛ hδn
      (of_mem_summand _ _) ?_
    calc j + 1 < 2 * n := by omega
      _ ≤ (k + 1 + 1) * n := Nat.mul_le_mul_right n (by omega)

/-- **Adding an element of high order**: if `δ` has no terms of degree less than `n`, nor of degree
`0`, the term of degree `n` of `Ω[g + δ]` is that of `Ω[g]` plus that of `δ`. -/
theorem coeff_plethysticExp_add_of_coeff_eq_zero {g δ : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) (hδ : coeff 0 (δ : PowerSeries B) = 0) {n : ℕ}
    (hδn : ∀ m < n, coeff m (δ : PowerSeries B) = 0) :
    coeff n (plethysticExp hΛ (g + δ) (by rw [Subalgebra.coe_add, map_add, hg, hδ, add_zero]) :
      PowerSeries B) =
      coeff n (plethysticExp hΛ g hg : PowerSeries B) + coeff n (δ : PowerSeries B) := by
  have h : jet ℬ (n + 1) (plethysticExp hΛ (g + δ)
      (by rw [Subalgebra.coe_add, map_add, hg, hδ, add_zero])) =
      jet ℬ (n + 1) (plethysticExp hΛ g hg * (1 + δ)) := by
    rw [plethysticExp_add hΛ hg hδ, map_mul, map_mul,
      jet_plethysticExp_of_coeff_eq_zero hΛ hδ hδn]
  -- As `δ` has order at least `n`, the term of degree `n` of `δ Ω[g]` is `δₙ Ω[g]₀ = δₙ`.
  have hmul : coeff n ((δ : PowerSeries B) * (plethysticExp hΛ g hg : PowerSeries B)) =
      coeff n (δ : PowerSeries B) := by
    rw [coeff_def (R := B) (Finsupp.single_eq_same (a := ()) (b := n)),
      MvPowerSeries.coeff_mul_eq_coeff_mul_constantCoeff_of_le_order
        ((nat_le_order _ n hδn).trans_eq order_eq_order) _ (Finsupp.degree_single () n).le,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← coeff_def (R := B) (zero_apply (F := Unit →₀ ℕ) ()), coeff_zero_plethysticExp, mul_one]
  rw [jet_eq_jet_iff.1 h n n.lt_succ_self, mul_one_add, Subalgebra.coe_add, map_add,
    Subalgebra.coe_mul, mul_comm, hmul]

/-- If `Ω[g + δ]` and `Ω[g]` have the same terms of degree less than `N`, then `δ` has no terms of
degree less than `N`. -/
private theorem coeff_eq_zero_of_coeff_plethysticExp_add_eq {g δ : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) (hδ : coeff 0 (δ : PowerSeries B) = 0) {N : ℕ}
    (h : ∀ m < N, coeff m (plethysticExp hΛ (g + δ)
      (by rw [Subalgebra.coe_add, map_add, hg, hδ, add_zero]) : PowerSeries B) =
        coeff m (plethysticExp hΛ g hg : PowerSeries B)) :
    ∀ m < N, coeff m (δ : PowerSeries B) = 0 := by
  induction N with
  | zero => exact fun m hm => absurd hm m.not_lt_zero
  | succ N ih =>
    have hN := ih fun m hm => h m (by omega)
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact hN m hm
    · have hm := h m hm
      rwa [coeff_plethysticExp_add_of_coeff_eq_zero hΛ hg hδ hN, add_eq_left] at hm

/-- **`Ω[·]` is local and injective, degree by degree**: `Ω[g]` and `Ω[g']` have the same terms of
degree less than `N` exactly when `g` and `g'` do. -/
theorem jet_plethysticExp_eq_jet_plethysticExp_iff {g g' : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) (hg' : coeff 0 (g' : PowerSeries B) = 0) {N : ℕ} :
    jet ℬ N (plethysticExp hΛ g hg) = jet ℬ N (plethysticExp hΛ g' hg') ↔
      jet ℬ N g = jet ℬ N g' := by
  refine ⟨fun h => ?_, fun h => by simp only [jet_plethysticExp, map_sum,
    SymmetricFunction.jet_plethysm_gradedCompletion_eq (isDegreeLocal_of_lambda_mem ℬ hΛ) h]⟩
  -- Write `g' = g + δ`; then `δ` has no terms of degree less than `N`.
  obtain ⟨δ, rfl⟩ : ∃ δ, g' = g + δ := ⟨g' - g, (add_sub_cancel g g').symm⟩
  have hδ : coeff 0 (δ : PowerSeries B) = 0 := by
    rwa [Subalgebra.coe_add, map_add, hg, zero_add] at hg'
  have hδN := coeff_eq_zero_of_coeff_plethysticExp_add_eq hΛ hg hδ fun m hm =>
    (jet_eq_jet_iff.1 h m hm).symm
  exact jet_eq_jet_iff.2 fun m hm => by rw [Subalgebra.coe_add, map_add, hδN m hm, add_zero]

/-- **The plethystic exponential is injective**: `Ω[g] = Ω[g']` exactly when `g = g'`. -/
@[simp]
theorem plethysticExp_inj {g g' : gradedCompletion ℬ} (hg : coeff 0 (g : PowerSeries B) = 0)
    (hg' : coeff 0 (g' : PowerSeries B) = 0) :
    plethysticExp hΛ g hg = plethysticExp hΛ g' hg' ↔ g = g' := by
  refine ⟨fun h => eq_of_forall_jet_eq fun N =>
    (jet_plethysticExp_eq_jet_plethysticExp_iff hΛ hg hg').1 (by rw [h]), fun h => ?_⟩
  subst h
  rfl

/-- For `f` with term `1` in degree `0`, some `Ω[g]` has the same terms as `f` in the degrees less
than `N`. -/
private theorem exists_jet_plethysticExp_eq {f : gradedCompletion ℬ}
    (hf : coeff 0 (f : PowerSeries B) = 1) (N : ℕ) :
    ∃ g : gradedCompletion ℬ, ∃ hg : coeff 0 (g : PowerSeries B) = 0,
      jet ℬ N (plethysticExp hΛ g hg) = jet ℬ N f := by
  induction N with
  | zero => exact ⟨0, by rw [ZeroMemClass.coe_zero, map_zero],
      jet_eq_jet_iff.2 fun m hm => absurd hm m.not_lt_zero⟩
  | succ N ih =>
    obtain ⟨g, hg, hN⟩ := ih
    -- Add to `g` the defect `c` of `Ω[g]` in degree `N`.
    set c := coeff N (f : PowerSeries B) - coeff N (plethysticExp hΛ g hg : PowerSeries B)
      with hc_def
    have hc : c ∈ ℬ N := sub_mem ((mem_gradedCompletion_iff _).1 f.property N)
      ((mem_gradedCompletion_iff _).1 (plethysticExp hΛ g hg).property N)
    have hδ (m : ℕ) :
        coeff m (toGradedCompletion ℬ c : PowerSeries B) = if m = N then c else 0 := by
      rw [coe_toGradedCompletion_apply, gradedComponentSeries_of_mem ℬ hc, coeff_monomial]
    have hδ0 : coeff 0 (toGradedCompletion ℬ c : PowerSeries B) = 0 := by
      rw [hδ, ite_eq_right_iff]
      intro h
      rw [hc_def, ← h, hf, coeff_zero_plethysticExp, sub_self]
    refine ⟨g + toGradedCompletion ℬ c, by rw [Subalgebra.coe_add, map_add, hg, hδ0, add_zero],
      jet_eq_jet_iff.2 fun m hm => ?_⟩
    rw [coeff_plethysticExp_add_of_coeff_eq_zero hΛ hg hδ0 fun k hk => by
      rw [hδ, ite_eq_right (by omega)], hδ]
    split_ifs with h
    · rw [h, hc_def, add_sub_cancel]
    · rw [add_zero]
      exact jet_eq_jet_iff.1 hN m (by omega)

/-- **The plethystic exponential is surjective**: every element `f` of the completion with term `1`
in degree `0` is `Ω[g]` for some `g` without term of degree `0`. -/
theorem exists_plethysticExp_eq {f : gradedCompletion ℬ} (hf : coeff 0 (f : PowerSeries B) = 1) :
    ∃ g : gradedCompletion ℬ, ∃ hg : coeff 0 (g : PowerSeries B) = 0,
      plethysticExp hΛ g hg = f := by
  choose G hG hGf using exists_jet_plethysticExp_eq hΛ hf
  -- The solutions `G N` modulo degree `N` are compatible, by injectivity of `Ω[·]` modulo degree
  -- `N`.
  have hcompat (N : ℕ) : jet ℬ N (G (N + 1)) = jet ℬ N (G N) := by
    refine (jet_plethysticExp_eq_jet_plethysticExp_iff hΛ (hG _) (hG _)).1 ?_
    rw [hGf N, jet_eq_jet_iff]
    exact fun k hk => jet_eq_jet_iff.1 (hGf (N + 1)) k (by omega)
  -- So they are the jets of a power series `p`, whose terms are in the right degrees.
  obtain ⟨p, hp⟩ := PowerSeries.exists_forall_jet_eq (fun N => jet ℬ N (G N)) fun N => by
    rw [gradedCompletion.jet_apply, PowerSeries.algHomOfDvd_jet N.le_succ,
      ← gradedCompletion.jet_apply, hcompat]
  have hpG (N : ℕ) : ∀ m < N, coeff m p = coeff m (G N : PowerSeries B) :=
    PowerSeries.jet_eq_jet_iff.1 ((hp N).trans (gradedCompletion.jet_apply N (G N)))
  obtain ⟨g, hgp⟩ : ∃ g : gradedCompletion ℬ, (g : PowerSeries B) = p :=
    ⟨⟨p, (mem_gradedCompletion_iff _).2 fun m => by
      rw [hpG (m + 1) m m.lt_succ_self]
      exact (mem_gradedCompletion_iff _).1 (G (m + 1)).property m⟩, rfl⟩
  have hgG (N : ℕ) : jet ℬ N g = jet ℬ N (G N) := by
    rw [gradedCompletion.jet_apply, hgp, hp]
  have hg : coeff 0 (g : PowerSeries B) = 0 := by rw [hgp, hpG 1 0 zero_lt_one, hG]
  exact ⟨g, hg, eq_of_forall_jet_eq fun N =>
    ((jet_plethysticExp_eq_jet_plethysticExp_iff hΛ hg (hG N)).2 (hgG N)).trans (hGf N)⟩

/-- **The plethystic logarithm** of an element `f` of the completion with term `1` in degree `0`:
the unique `g` without term of degree `0` with `Ω[g] = f`
(`TauCeti.CompletedSymmetricFunction.plethysticLog_eq_iff`). -/
def plethysticLog (f : gradedCompletion ℬ) (hf : coeff 0 (f : PowerSeries B) = 1) :
    gradedCompletion ℬ :=
  (exists_plethysticExp_eq hΛ hf).choose

/-- **The plethystic logarithm has no term of degree `0`.** -/
@[simp]
theorem coeff_zero_plethysticLog {f : gradedCompletion ℬ} (hf : coeff 0 (f : PowerSeries B) = 1) :
    coeff 0 (plethysticLog hΛ f hf : PowerSeries B) = 0 :=
  (exists_plethysticExp_eq hΛ hf).choose_spec.choose

/-- **`Ω[log f] = f`.** -/
@[simp]
theorem plethysticExp_plethysticLog {f : gradedCompletion ℬ}
    (hf : coeff 0 (f : PowerSeries B) = 1) :
    plethysticExp hΛ (plethysticLog hΛ f hf) (coeff_zero_plethysticLog hΛ hf) = f :=
  (exists_plethysticExp_eq hΛ hf).choose_spec.choose_spec

/-- **Characterization of the plethystic logarithm**: `log f = g` exactly when `Ω[g] = f`. -/
theorem plethysticLog_eq_iff {f g : gradedCompletion ℬ} (hf : coeff 0 (f : PowerSeries B) = 1)
    (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysticLog hΛ f hf = g ↔ plethysticExp hΛ g hg = f := by
  rw [← plethysticExp_inj hΛ (coeff_zero_plethysticLog hΛ hf) hg, plethysticExp_plethysticLog,
    eq_comm]

/-- **`log Ω[g] = g`.** -/
@[simp]
theorem plethysticLog_plethysticExp {g : gradedCompletion ℬ}
    (hg : coeff 0 (g : PowerSeries B) = 0) :
    plethysticLog hΛ (plethysticExp hΛ g hg) (coeff_zero_plethysticExp hΛ hg) = g :=
  (plethysticLog_eq_iff hΛ _ hg).2 rfl

/-- **`log 1 = 0`.** -/
@[simp]
theorem plethysticLog_one :
    plethysticLog hΛ (1 : gradedCompletion ℬ) (by rw [Subalgebra.coe_one, coeff_zero_one]) = 0 :=
  (plethysticLog_eq_iff hΛ _ (by rw [ZeroMemClass.coe_zero, map_zero])).2 (plethysticExp_zero hΛ)

/-- **The plethystic logarithm turns products into sums**: `log (f f') = log f + log f'`. -/
theorem plethysticLog_mul {f f' : gradedCompletion ℬ} (hf : coeff 0 (f : PowerSeries B) = 1)
    (hf' : coeff 0 (f' : PowerSeries B) = 1) :
    plethysticLog hΛ (f * f') (by simp [coeff_mul, hf, hf']) =
      plethysticLog hΛ f hf + plethysticLog hΛ f' hf' :=
  (plethysticLog_eq_iff hΛ _ _).2 <| by
    rw [plethysticExp_add hΛ (coeff_zero_plethysticLog hΛ hf) (coeff_zero_plethysticLog hΛ hf'),
      plethysticExp_plethysticLog, plethysticExp_plethysticLog]

end GradedCompletion

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- **The plethystic logarithm of `Ω` is `X = p₁`**, if `1` is a line element of the coefficients.
-/
theorem plethysticLog_hsymmSum (h : Λ.IsLine 1) :
    plethysticLog (symmetricFunction_lambda_mem_summand_of_ne_zero Λ) (hsymmSum A)
        (by rw [coeff_hsymmSum, SymmetricFunction.of_stableHsymm_zero]) =
      toGradedCompletion _ (of _ 1 (stablePsum A one_ne_zero)) :=
  (plethysticLog_eq_iff (symmetricFunction_lambda_mem_summand_of_ne_zero Λ) _
    coeff_zero_toGradedCompletion_stablePsum_one).2 (plethysticExp_stablePsum_one h)

/-- **The plethystic logarithm of `Σₙ (-1)ⁿ eₙ` is `-X`**, if `1` is a line element of the
coefficients. -/
theorem plethysticLog_mk_neg_one_pow_smul_stableEsymm (h : Λ.IsLine 1) :
    plethysticLog (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (mk fun n => (-1 : A) ^ n • stableEsymm A n)
        (by rw [coeff_mk, pow_zero, one_smul, SymmetricFunction.of_stableEsymm_zero]) =
      -toGradedCompletion _ (of _ 1 (stablePsum A one_ne_zero)) :=
  (plethysticLog_eq_iff (symmetricFunction_lambda_mem_summand_of_ne_zero Λ) _ _).2
    (plethysticExp_neg_stablePsum_one h)

end CompletedSymmetricFunction

end TauCeti
