/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Regular.Basis
public import TauCeti.RingTheory.PowerSeries.Ideal
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.QuotSMulTop

/-!
# Invariants and coinvariants of a power series module

For an Iwasawa module with generator acting by `1 + X`, the invariants are `M[X]` and
the coinvariants are `M / XM`. Both are finite over the coefficient ring when it is
noetherian and the module is finite over the power series ring.

The freeness criterion of Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*,
§5.3, (5.3.19)–(5.3.20), works over any commutative coefficient ring for finitely generated
modules. We lift a basis modulo `X`, using `X`-adic separatedness for linear independence
and Nakayama's lemma for spanning.

Over a domain `R`, a module `M` with a free resolution
`0 → R⟦X⟧^{a₂} → R⟦X⟧^{a₁} → R⟦X⟧^{a₀} → M → 0` satisfies the rank identity
`rank_{R⟦X⟧}(M) + rank_R(M[X]) = rank_R(M / XM)` of NSW (5.3.20). Both sides are computed from the
resolution: the alternating sum `a₀ - a₁ + a₂` is the rank of `M` over `R⟦X⟧`, and, since `X` is
regular on free modules, reducing the resolution modulo `X` shows that it is also the difference of
the ranks of the coinvariants and of the invariants over `R`.

## Main results

* `PowerSeries.free_iff_torsionBy_X_eq_bot_and_free_quotSMulTop`: the freeness criterion.
* `PowerSeries.finrank_add_finrank_torsionBy_X_eq_finrank_quotSMulTop_X_of_exact`,
  `PowerSeries.rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X_of_exact`: the rank identity for a
  module with a free resolution of length two.
-/

public section

namespace PowerSeries

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R⟦X⟧ M] [Module R M]
  [IsScalarTower R R⟦X⟧ M]

/-- The coinvariants of a finite power series module are finite over the coefficients. -/
instance finite_quotSMulTop_X [Module.Finite R⟦X⟧ M] :
    Module.Finite R (QuotSMulTop (X : R⟦X⟧) M) :=
  (Module.isTorsionBy_quotient_element_smul M (X : R⟦X⟧)).finite_of_finite_quotient

/-- The invariants of a noetherian power series module are finite over the coefficients. -/
instance finite_torsionBy_X [IsNoetherian R⟦X⟧ M] :
    Module.Finite R (Submodule.torsionBy R⟦X⟧ M X) :=
  (Submodule.torsionBy_isTorsionBy (M := M) (X : R⟦X⟧)).finite_of_finite_quotient

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- A finitely generated power series module is free exactly when its invariants vanish
and its coinvariants are free over the coefficient ring. -/
theorem free_iff_torsionBy_X_eq_bot_and_free_quotSMulTop [Module.Finite R⟦X⟧ M] :
    Module.Free R⟦X⟧ M ↔
      Submodule.torsionBy R⟦X⟧ M X = ⊥ ∧ Module.Free R (QuotSMulTop (X : R⟦X⟧) M) := by
  let I := Ideal.span {(X : R⟦X⟧)}
  rw [← isSMulRegular_iff_torsionBy_eq_bot,
    Module.Free.iff_of_equiv (quotSMulTopXSemilinearEquiv R M)]
  constructor
  · intro
    exact ⟨Module.Flat.isSMulRegular_of_nonZeroDivisors
      (MvPowerSeries.X_mem_nonZeroDivisors (i := ())), inferInstance⟩
  rintro ⟨h, hf⟩
  exact (Module.free_quotSMulTop_iff_free_of_isHausdorff R⟦X⟧ M
    ((Ideal.span_singleton_le_iff_mem _).mp (IsAdicComplete.le_jacobson I)) h).mp hf

section RankIdentity

open Function Submodule TauCeti

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R⟦X⟧ M] [Module R M]
  [IsScalarTower R R⟦X⟧ M] {a₀ a₁ a₂ : ℕ} {d₂₁ : (Fin a₂ → R⟦X⟧) →ₗ[R⟦X⟧] (Fin a₁ → R⟦X⟧)}
  {d₁₀ : (Fin a₁ → R⟦X⟧) →ₗ[R⟦X⟧] (Fin a₀ → R⟦X⟧)} {ε : (Fin a₀ → R⟦X⟧) →ₗ[R⟦X⟧] M}

omit [IsDomain R] in
/-- The reduction `R⟦X⟧^a ⧸ X R⟦X⟧^a ≃ R^a` of a free module has rank `a` over `R`. -/
private theorem finrank_quotSMulTop_X_pi [Nontrivial R] (a : ℕ) :
    Module.finrank R (QuotSMulTop (X : R⟦X⟧) (Fin a → R⟦X⟧)) = a := by
  rw [(quotSMulTopXPiEquiv R (Fin a)).finrank_eq, Module.finrank_fin_fun]

/-- In an exact sequence `0 → K → R⟦X⟧^a → M → 0`, the connecting map of the six-term sequence of
multiplication by `X` embeds the invariants `M[X]` into the coinvariants `K ⧸ XK`, `R`-linearly. -/
private theorem injective_torsionByδ_X {K : Submodule R⟦X⟧ (Fin a₀ → R⟦X⟧)}
    (hKε : Exact K.subtype ε) (hε : Surjective ε) :
    Injective ((torsionByδ (X : R⟦X⟧) hKε K.injective_subtype hε).restrictScalars R) := by
  simpa only [LinearMap.coe_restrictScalars] using injective_torsionByδ hKε K.injective_subtype hε
    (IsSMulRegular.of_ne_zero X_ne_zero : IsSMulRegular (Fin a₀ → R⟦X⟧) (X : R⟦X⟧))

/-- **The rank identity**, in `finrank` form (NSW (5.3.20)). Let `R` be a domain and let
`0 → R⟦X⟧^{a₂} → R⟦X⟧^{a₁} → R⟦X⟧^{a₀} → M → 0` be an exact sequence of `R⟦X⟧`-modules. Then
`rank_{R⟦X⟧}(M) + rank_R(M[X]) = rank_R(M ⧸ XM)`. -/
theorem finrank_add_finrank_torsionBy_X_eq_finrank_quotSMulTop_X_of_exact (hd₂₁ : Injective d₂₁)
    (h₂₁ : Exact d₂₁ d₁₀) (h₁₀ : Exact d₁₀ ε) (hε : Surjective ε) :
    Module.finrank R⟦X⟧ M + Module.finrank R (torsionBy R⟦X⟧ M X) =
      Module.finrank R (QuotSMulTop (X : R⟦X⟧) M) := by
  have hKε : Exact (LinearMap.range d₁₀).subtype ε := h₁₀.range_subtype
  have hreg : IsSMulRegular (Fin a₀ → R⟦X⟧) (X : R⟦X⟧) := .of_ne_zero X_ne_zero
  -- Write `K` for the image of `d₁₀`. Over `R⟦X⟧`, the short exact sequences
  -- `0 → K → R⟦X⟧^{a₀} → M → 0` and `0 → R⟦X⟧^{a₂} → R⟦X⟧^{a₁} → K → 0` give
  -- `a₀ = rank K + rank M` and `a₁ = a₂ + rank K`.
  have e₀ := hKε.finrank_eq_add (LinearMap.range d₁₀).injective_subtype hε
  have e₁ := h₂₁.rangeRestrict.finrank_eq_add hd₂₁ d₁₀.surjective_rangeRestrict
  -- As `X` is regular on `K`, the second sequence stays exact modulo `X`: `a₁ = a₂ + rank_R(K/XK)`.
  have e₂ := Exact.finrank_eq_add (k := R)
    (f := (QuotSMulTop.map (X : R⟦X⟧) d₂₁).restrictScalars R)
    (g := (QuotSMulTop.map (X : R⟦X⟧) d₁₀.rangeRestrict).restrictScalars R)
    (by simpa only [LinearMap.coe_restrictScalars] using
      QuotSMulTop.map_exact X h₂₁.rangeRestrict d₁₀.surjective_rangeRestrict)
    (by simpa only [LinearMap.coe_restrictScalars] using
      injective_quotSMulTop_map_of_isSMulRegular h₂₁.rangeRestrict hd₂₁ (hreg.submodule _ _))
    (by simpa only [LinearMap.coe_restrictScalars] using
      QuotSMulTop.map_surjective X d₁₀.surjective_rangeRestrict)
  -- As `R⟦X⟧^{a₀}` has no `X`-torsion, the six-term sequence of `X` on the first sequence is
  -- `0 → M[X] → K/XK → R^{a₀} → M/XM → 0`.
  set δ :=
    (torsionByδ (X : R⟦X⟧) hKε (LinearMap.range d₁₀).injective_subtype hε).restrictScalars R
  set q := (QuotSMulTop.map (X : R⟦X⟧) (LinearMap.range d₁₀).subtype).restrictScalars R
  have hδq : Exact δ q := by
    simpa only [δ, q, LinearMap.coe_restrictScalars] using
      exact_torsionByδ_quotSMulTop_map hKε (LinearMap.range d₁₀).injective_subtype hε
  have hqπ : Exact q ((QuotSMulTop.map (X : R⟦X⟧) ε).restrictScalars R) := by
    simpa only [q, LinearMap.coe_restrictScalars] using QuotSMulTop.map_exact X hKε hε
  have e₃ := hδq.rangeRestrict.finrank_eq_add (injective_torsionByδ_X hKε hε)
    q.surjective_rangeRestrict
  have e₄ := hqπ.range_subtype.finrank_eq_add (LinearMap.range q).injective_subtype
    (by simpa only [LinearMap.coe_restrictScalars] using QuotSMulTop.map_surjective X hε)
  simp only [Module.finrank_fin_fun, finrank_quotSMulTop_X_pi] at e₀ e₁ e₂ e₄
  omega

/-- **The rank identity** (NSW (5.3.20)). Let `R` be a domain and let
`0 → R⟦X⟧^{a₂} → R⟦X⟧^{a₁} → R⟦X⟧^{a₀} → M → 0` be an exact sequence of `R⟦X⟧`-modules. Then
`rank_{R⟦X⟧}(M) + rank_R(M[X]) = rank_R(M ⧸ XM)`; all three ranks are finite. -/
theorem rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X_of_exact (hd₂₁ : Injective d₂₁)
    (h₂₁ : Exact d₂₁ d₁₀) (h₁₀ : Exact d₁₀ ε) (hε : Surjective ε) :
    Module.rank R⟦X⟧ M + Module.rank R (torsionBy R⟦X⟧ M X) =
      Module.rank R (QuotSMulTop (X : R⟦X⟧) M) := by
  have : Module.Finite R⟦X⟧ M := .of_surjective ε hε
  -- `M[X]` embeds into the coinvariants of the finitely generated module `range d₁₀`.
  have hH₁ : Module.rank R (torsionBy R⟦X⟧ M X) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mp <|
      (LinearMap.lift_rank_le_of_injective _ (injective_torsionByδ_X h₁₀.range_subtype hε)).trans_lt
        (Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 _ _))
  have h₁ : (Module.finrank R (torsionBy R⟦X⟧ M X) : Cardinal) =
      Module.rank R (torsionBy R⟦X⟧ M X) := Cardinal.cast_toNat_of_lt_aleph0 hH₁
  rw [← Module.finrank_eq_rank (R := R⟦X⟧) (M := M), ← h₁,
    ← Module.finrank_eq_rank (R := R) (M := QuotSMulTop (X : R⟦X⟧) M), ← Nat.cast_add,
    finrank_add_finrank_torsionBy_X_eq_finrank_quotSMulTop_X_of_exact hd₂₁ h₂₁ h₁₀ hε]

end RankIdentity

end PowerSeries
