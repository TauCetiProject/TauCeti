/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.RingTheory.AdicCompletion.Regular.Basis
public import TauCeti.RingTheory.PowerSeries.Ideal
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.Algebra.Module.Torsion.Finite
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

Over a noetherian domain `R`, every finitely generated `R⟦X⟧`-module `M` satisfies the rank identity
`rank_{R⟦X⟧}(M) + rank_R(M[X]) = rank_R(M / XM)` of NSW (5.3.20). Both `rank_{R⟦X⟧}(M)` and
`rank_R(M / XM) - rank_R(M[X])` are additive in short exact sequences, the latter by the six-term
sequence of multiplication by `X`, and `M` has a finite filtration with quotients `R⟦X⟧ / P` for
prime ideals `P`. For `P = 0` both sides of the identity are `1`. For `P ≠ 0` the
module `R⟦X⟧ / P` is torsion, and either `X` kills it, or `X` is regular on it and its coinvariants
are torsion over `R`.

## Main results

* `PowerSeries.free_iff_torsionBy_X_eq_bot_and_free_quotSMulTop`: the freeness criterion.
* `PowerSeries.rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X`,
  `PowerSeries.finrank_add_finrank_torsionBy_X_eq_finrank_quotSMulTop_X`: the rank identity for
  finitely generated modules over `R⟦X⟧`, with `R` a noetherian domain.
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

universe u

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The rank identity for a module killed by `X`: both `M[X]` and `M ⧸ XM` are `M` itself, which is
torsion over `R⟦X⟧`. -/
private theorem rank_add_rank_torsionBy_X_of_isTorsionBy {M : Type*} [AddCommGroup M]
    [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M]
    (hM : Module.IsTorsionBy R⟦X⟧ M X) :
    Module.rank R⟦X⟧ M + Module.rank R (torsionBy R⟦X⟧ M X) =
      Module.rank R (QuotSMulTop (X : R⟦X⟧) M) := by
  have h₀ : Module.rank R⟦X⟧ M = 0 := rank_eq_zero_iff.2 fun m ↦ ⟨X, X_ne_zero, @hM m⟩
  have h₁ : torsionBy R⟦X⟧ M X = ⊤ := (Module.isTorsionBy_iff_torsionBy_eq_top _).1 hM
  rw [h₀, zero_add, (hM.quotSMulTopEquiv.restrictScalars R).rank_eq, h₁,
    ((topEquiv (R := R⟦X⟧) (M := M)).restrictScalars R).rank_eq]

/-- The rank identity for `R⟦X⟧ ⧸ P` with `P` a prime ideal. If `X ∉ P`, then `X` is regular on
`R⟦X⟧ ⧸ P`; if moreover `P ≠ 0`, then `P` contains a series with nonzero constant coefficient, which
kills the coinvariants. -/
private theorem rank_add_rank_torsionBy_X_of_equiv_quotient_prime {M : Type*} [AddCommGroup M]
    [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M] {P : Ideal R⟦X⟧} (hP : P.IsPrime)
    (e : M ≃ₗ[R⟦X⟧] R⟦X⟧ ⧸ P) :
    Module.rank R⟦X⟧ M + Module.rank R (torsionBy R⟦X⟧ M X) =
      Module.rank R (QuotSMulTop (X : R⟦X⟧) M) := by
  have hkill {f : R⟦X⟧} (hf : f ∈ P) (m : M) : f • m = 0 := e.injective <| by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (e m)
    rw [map_smul, map_zero, ← hg, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact P.mul_mem_right g hf
  by_cases hX : (X : R⟦X⟧) ∈ P
  · exact rank_add_rank_torsionBy_X_of_isTorsionBy fun m ↦ hkill hX m
  have hreg : IsSMulRegular M (X : R⟦X⟧) := (e.isSMulRegular_congr X).2 <|
    (isSMulRegular_quotient_iff_mem_of_smul_mem P X).2 fun f hf ↦ (hP.mem_or_mem hf).resolve_left hX
  have htors : Subsingleton (torsionBy R⟦X⟧ M X) :=
    subsingleton_iff_eq_bot.2 ((isSMulRegular_iff_torsionBy_eq_bot M X).1 hreg)
  rw [rank_subsingleton' R (torsionBy R⟦X⟧ M X), add_zero]
  obtain rfl | hP₀ := eq_or_ne P ⊥
  · let e' : M ≃ₗ[R⟦X⟧] (Unit → R⟦X⟧) :=
      e ≪≫ₗ quotEquivOfEqBot ⊥ rfl ≪≫ₗ (LinearEquiv.funUnique Unit R⟦X⟧ R⟦X⟧).symm
    have h₁ : Module.rank R⟦X⟧ M = 1 := by simpa using e'.lift_rank_eq
    have h₂ : Module.rank R (QuotSMulTop (X : R⟦X⟧) M) = 1 := by
      simpa using ((QuotSMulTop.congr X e').restrictScalars R).lift_rank_eq
    rw [h₁, h₂]
  · -- Dividing a nonzero `f ∈ P` by the largest power of `X` gives `g ∈ P` with `g(0) ≠ 0`.
    obtain ⟨f, hf, hf₀⟩ := P.ne_bot_iff.1 hP₀
    have hg : divXPowOrder f ∈ P :=
      (hP.mem_or_mem (X_pow_order_mul_divXPowOrder (f := f) ▸ hf)).resolve_left
        fun h ↦ hX (hP.mem_of_pow_mem _ h)
    rw [rank_eq_zero_iff.2 fun m ↦ ⟨f, hf₀, hkill hf m⟩, eq_comm, rank_eq_zero_iff]
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨constantCoeff (divXPowOrder f), constantCoeff_divXPowOrder_eq_zero_iff.not.2 hf₀, ?_⟩
    -- `g(0) - g` is divisible by `X`, and `g` kills `m`.
    obtain ⟨h, hh⟩ : (X : R⟦X⟧) ∣ C (constantCoeff (divXPowOrder f)) - divXPowOrder f :=
      X_dvd_iff.2 (by simp)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← algebraMap_smul R⟦X⟧,
      algebraMap_eq, ← sub_zero (C _ • m), ← hkill hg m, ← sub_smul, hh, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

variable [IsNoetherianRing R]

/-- **The rank identity** (NSW (5.3.20)). Let `R` be a noetherian domain and `M` a finitely
generated `R⟦X⟧`-module. Then `rank_{R⟦X⟧}(M) + rank_R(M[X]) = rank_R(M ⧸ XM)`; all three ranks are
finite. -/
theorem rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X (M : Type u) [AddCommGroup M]
    [Module R⟦X⟧ M] [Module.Finite R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M] :
    Module.rank R⟦X⟧ M + Module.rank R (torsionBy R⟦X⟧ M X) =
      Module.rank R (QuotSMulTop (X : R⟦X⟧) M) := by
  -- Dévissage: `M` has a finite filtration with quotients `R⟦X⟧ ⧸ P` for primes `P`, and by the
  -- six-term sequence of `X` the identity for `N₁` and `N₃` gives it for an extension `N₂`.
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R⟦X⟧ ‹Module.Finite R⟦X⟧ M›
    (motive := fun N _ _ _ ↦ ∀ [Module R N] [IsScalarTower R R⟦X⟧ N],
      Module.rank R⟦X⟧ N + Module.rank R (torsionBy R⟦X⟧ N X) =
        Module.rank R (QuotSMulTop (X : R⟦X⟧) N)) ?_ ?_ ?_
  · intro N _ _ _ _ _ _
    simp
  · intro N _ _ _ P e _ _
    exact rank_add_rank_torsionBy_X_of_equiv_quotient_prime P.isPrime e
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg h₁ h₃ _ _
    let : Module R N₁ := Module.compHom N₁ (algebraMap R R⟦X⟧)
    let : Module R N₃ := Module.compHom N₃ (algebraMap R R⟦X⟧)
    have : IsScalarTower R R⟦X⟧ N₁ := .of_algebraMap_smul fun _ _ ↦ rfl
    have : IsScalarTower R R⟦X⟧ N₃ := .of_algebraMap_smul fun _ _ ↦ rfl
    have h := rank_torsionBy_add_rank_torsionBy_add_rank_quotSMulTop_eq (r := (X : R⟦X⟧)) R
      hfg hf hg
    have hN : Module.rank R⟦X⟧ N₂ = Module.rank R⟦X⟧ N₃ + Module.rank R⟦X⟧ N₁ := by
      rw [g.rank_eq_of_surjective hg, hfg.linearMap_ker_eq, rank_range_of_injective f hf]
    refine Cardinal.eq_of_add_eq_add_left (a := Module.rank R (torsionBy R⟦X⟧ N₁ X) +
      Module.rank R (torsionBy R⟦X⟧ N₃ X)) ?_
      (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _))
    rw [h, ← h₁, ← h₃, hN]
    ac_rfl

/-- **The rank identity**, in `finrank` form (NSW (5.3.20)). Let `R` be a noetherian domain and `M`
a finitely generated `R⟦X⟧`-module. Then `rank_{R⟦X⟧}(M) + rank_R(M[X]) = rank_R(M ⧸ XM)`. -/
theorem finrank_add_finrank_torsionBy_X_eq_finrank_quotSMulTop_X (M : Type*) [AddCommGroup M]
    [Module R⟦X⟧ M] [Module.Finite R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M] :
    Module.finrank R⟦X⟧ M + Module.finrank R (torsionBy R⟦X⟧ M X) =
      Module.finrank R (QuotSMulTop (X : R⟦X⟧) M) := by
  rw [← Nat.cast_inj (R := Cardinal), Nat.cast_add, Module.finrank_eq_rank, Module.finrank_eq_rank,
    Module.finrank_eq_rank, rank_add_rank_torsionBy_X_eq_rank_quotSMulTop_X]

end RankIdentity

end PowerSeries
