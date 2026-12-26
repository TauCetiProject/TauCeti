/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.QuotientPair
public import TauCeti.RingTheory.Polynomial.Cyclotomic.SignedControl.Ideal
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly

/-!
# Finite-level signed decomposition over the Iwasawa algebra

Write `Λ = O⟦X⟧`, `γ = 1 + X` and `ω⁺, ω⁻` for the signed control polynomials evaluated at
`γ`. Given a finite-level module `M` killed by `γ ^ p ^ n - 1` and two quotients `P` and `N`
whose kernels are killed by `ω⁻` and `ω⁺`, respectively, consider the comparison

```text
M → P / ω⁺ P × N / ω⁻ N.
```

For example, on Pontryagin duals the kernel condition for the first quotient comes from
`ω⁻` carrying ordinary classes into the plus subgroup, with the involution preserving
the principal control ideal. The two projections need not realize complementary summands
integrally.

* `TauCeti.Iwasawa.finite_quotient_span_signedControl` proves the common error ring
  `Λ / (ω⁺, ω⁻)` is finite when `O` is complete for an ideal containing `p` and `O / pO` is
  finite.
* `TauCeti.Iwasawa.finite_ker_prodQuotSMulTop_signedControl` and
  `TauCeti.Iwasawa.finite_coker_prodQuotSMulTop_signedControl` give finite kernel and
  cokernel for a noetherian source and finitely generated targets, respectively.
* `TauCeti.Iwasawa.bijective_baseChange_prodQuotSMulTop_signedControl` gives the isomorphism
  after extending coefficients to any algebra in which `p` is invertible.
* `TauCeti.Iwasawa.signedControlEquiv` exhibits the two factors separately and is linear
  over the extended Iwasawa algebra, so it respects character projectors.

## References

* A. Agboola and B. Howard, *Anticyclotomic Iwasawa theory of CM elliptic curves II*,
  Math. Res. Lett. 12 (2005), §5, Proposition 5.3, p. 620.
-/

public section

open Polynomial LinearMap
open scoped PowerSeries TensorProduct

namespace TauCeti.Iwasawa

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "ω⁺[" A ", " q ", " m "]" =>
  (Polynomial.comp (signedControlPlus A q m) (X + 1) : PowerSeries A)
local notation "ω⁻[" A ", " q ", " m "]" =>
  (Polynomial.comp (signedControlMinus A q m) (X + 1) : PowerSeries A)

/-- Product of the signed factors in the coordinate `γ = 1 + X`. -/
theorem signedControlPlus_comp_X_add_one_mul_signedControlMinus_comp_X_add_one :
    ω⁺[O, p, n] * ω⁻[O, p, n] = (1 + PowerSeries.X) ^ p ^ n - 1 := by
  rw [← coe_mul, ← mul_comp, signedControlPlus_mul_signedControlMinus]
  simp [Polynomial.sub_comp, pow_comp, add_comm]

/-- The common error ring at level `n` is killed by `p ^ (n - 1)`. In particular the
ideal is the whole ring at levels zero and one. -/
theorem pow_mem_span_signedControl :
    (p : O⟦X⟧) ^ (n - 1) ∈ Ideal.span {ω⁺[O, p, n], ω⁻[O, p, n]} := by
  let φ := coeToPowerSeries.ringHom.comp (compRingHom (X + 1 : O[X]))
  have h := Ideal.mem_map_of_mem φ
    (pow_mem_span_signedControlPlus_signedControlMinus (R := O) p n)
  rw [map_pow, map_natCast, Ideal.map_span, Set.image_pair] at h
  simpa only [φ, RingHom.comp_apply, coe_compRingHom_apply, coeToPowerSeries.ringHom_apply] using h

/-- The two signed factors generate the whole ring precisely at the first two levels
or when `p` is a unit. In particular the error ring is nonzero from level two onwards
over a ring of integers of residue characteristic `p`. -/
theorem span_signedControl_eq_top_iff :
    Ideal.span {ω⁺[O, p, n], ω⁻[O, p, n]} = ⊤ ↔ n ≤ 1 ∨ IsUnit (p : O) := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hn ↦ ?_
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp h)
    have hminus : (signedControlMinus O p n).eval 1 = 0 := by
      simp [signedControlMinus_eq_X_sub_one_mul]
    have he : PowerSeries.constantCoeff u * (signedControlPlus O p n).eval 1 = 1 := by
      simpa [coeff_zero_eq_eval_zero, hminus] using congrArg PowerSeries.constantCoeff huv
    have hΦ : cyclotomic (p ^ (1 + 1)) O ∣ signedControlPlus O p n := by
      rw [signedControlPlus_eq_prod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, Even.add_self 1⟩)
    have hd := _root_.map_dvd (evalRingHom (1 : O)) hΦ
    rw [coe_evalRingHom, eval_one_cyclotomic_prime_pow] at hd
    apply isUnit_of_dvd_one
    rw [← he]
    exact dvd_mul_of_dvd_right hd _
  · intro h
    apply Ideal.eq_top_of_isUnit_mem _ pow_mem_span_signedControl
    rcases h with hn | hp
    · simp [Nat.sub_eq_zero_of_le hn]
    · simpa using (hp.map (algebraMap O O⟦X⟧)).pow (n - 1)

section Finite

variable {I : Ideal O} [IsAdicComplete I O] [Finite (O ⧸ Ideal.span {(p : O)})]

/-- The simultaneous quotient by the two signed control elements is finite. -/
theorem finite_quotient_span_signedControl (hp : (p : O) ∈ I) (n : ℕ) :
    Finite (O⟦X⟧ ⧸ Ideal.span {ω⁺[O, p, n], ω⁻[O, p, n]}) := by
  let J : Ideal O⟦X⟧ := Ideal.span {ω⁺[O, p, n], ω⁻[O, p, n]}
  have hF :=
    (isDistinguishedAt_signedControlPlus_comp_X_add_one p hp n).isWeierstrassFactorizationAt
  have : Module.Finite O (O⟦X⟧ ⧸ J) := hF.finite_of_isTorsionBy
    ((Module.isTorsionBy_quotient_iff J ω⁺[O, p, n]).mpr fun x ↦
      J.mul_mem_right x (Ideal.subset_span (by simp)))
  have hpow : Ideal.span {(p : O)} ^ (n - 1) ≤ Module.annihilator O (O⟦X⟧ ⧸ J) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
    intro x
    rw [← IsScalarTower.algebraMap_smul O⟦X⟧, map_pow, map_natCast]
    have hm : (p : O⟦X⟧) ^ (n - 1) ∈ Module.annihilator O⟦X⟧ (O⟦X⟧ ⧸ J) := by
      rw [Ideal.annihilator_quotient]
      exact pow_mem_span_signedControl
    exact Module.mem_annihilator.mp hm x
  have := Ideal.finite_quotient_pow (I := Ideal.span {(p : O)}) (Submodule.fg_span_singleton _)
    (n - 1)
  exact Module.finite_of_le_annihilator hpow

end Finite

variable {M P N : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup P] [Module O⟦X⟧ P]
  [AddCommGroup N] [Module O⟦X⟧ N] {f : M →ₗ[O⟦X⟧] P} {g : M →ₗ[O⟦X⟧] N}

section Finite

variable {I : Ideal O} [IsAdicComplete I O] [Finite (O ⧸ Ideal.span {(p : O)})]

/-- Finiteness of the kernel of the map to the two signed quotients. -/
theorem finite_ker_prodQuotSMulTop_signedControl [IsNoetherian O⟦X⟧ M]
    (hp : (p : O) ∈ I) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hM : (1 + PowerSeries.X) ^ p ^ n - 1 ∈ Module.annihilator O⟦X⟧ M)
    (hP : ω⁻[O, p, n] ∈ (ker f).annihilator) (hN : ω⁺[O, p, n] ∈ (ker g).annihilator) :
    Finite (ker (f.prodQuotSMulTop g ω⁺[O, p, n] ω⁻[O, p, n])) := by
  have := finite_quotient_span_signedControl hp n
  rw [← signedControlPlus_comp_X_add_one_mul_signedControlMinus_comp_X_add_one] at hM
  have h := span_pair_le_annihilator_ker_prodQuotSMulTop hf hg hM hP hN
  exact Module.finite_of_le_annihilator h

/-- Finiteness of the cokernel only requires the two surjections and finite generation
of the targets. -/
theorem finite_coker_prodQuotSMulTop_signedControl [Module.Finite O⟦X⟧ P] [Module.Finite O⟦X⟧ N]
    (hp : (p : O) ∈ I) (hf : Function.Surjective f) (hg : Function.Surjective g) (n : ℕ) :
    Finite ((QuotSMulTop ω⁺[O, p, n] P × QuotSMulTop ω⁻[O, p, n] N) ⧸
      range (f.prodQuotSMulTop g ω⁺[O, p, n] ω⁻[O, p, n])) := by
  have := finite_quotient_span_signedControl hp n
  have h := span_pair_le_annihilator_coker_prodQuotSMulTop hf hg ω⁺[O, p, n] ω⁻[O, p, n]
  exact Module.finite_of_le_annihilator h

end Finite

variable [Module O M] [IsScalarTower O O⟦X⟧ M] [Module O P] [IsScalarTower O O⟦X⟧ P]
  [Module O N] [IsScalarTower O O⟦X⟧ N]

/-- The signed comparison becomes an isomorphism over any coefficient algebra in which
`p` is a unit. This applies to character fields and requires no finite generation. -/
theorem bijective_baseChange_prodQuotSMulTop_signedControl
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hM : (1 + PowerSeries.X) ^ p ^ n - 1 ∈ Module.annihilator O⟦X⟧ M)
    (hP : ω⁻[O, p, n] ∈ (ker f).annihilator) (hN : ω⁺[O, p, n] ∈ (ker g).annihilator)
    (L : Type*) [Semiring L] [Algebra O L] (hp : IsUnit (p : L)) :
    Function.Bijective
      (((f.prodQuotSMulTop g ω⁺[O, p, n] ω⁻[O, p, n]).restrictScalars O).baseChange L) := by
  rw [← signedControlPlus_comp_X_add_one_mul_signedControlMinus_comp_X_add_one] at hM
  have hk := span_pair_le_annihilator_ker_prodQuotSMulTop hf hg hM hP hN
    pow_mem_span_signedControl
  have hc := span_pair_le_annihilator_coker_prodQuotSMulTop hf hg ω⁺[O, p, n] ω⁻[O, p, n]
    pow_mem_span_signedControl
  let F := f.prodQuotSMulTop g ω⁺[O, p, n] ω⁻[O, p, n]
  let G := F.scaledInverse hk hc
  let c := (p : O) ^ (n - 1)
  have hu : IsUnit (algebraMap O L (c * c)) := by
    simp only [c, map_mul, map_pow, map_natCast]
    exact (hp.pow _).mul (hp.pow _)
  have he : (p : O⟦X⟧) ^ (n - 1) * p ^ (n - 1) = algebraMap O O⟦X⟧ (c * c) := by simp [c]
  refine baseChange_bijective_of_comp_eq_smul (f := F.restrictScalars O)
    (g := G.restrictScalars O) ?_ ?_ L hu hu
  all_goals
    apply LinearMap.ext
    intro x
    simp only [comp_apply, restrictScalars_apply, G, scaledInverse_apply_apply,
      apply_scaledInverse_apply, LinearMap.smul_apply, id_apply, he, IsScalarTower.algebraMap_smul]

attribute [local instance low] CentralBaseChange.module

variable (hf : Function.Surjective f) (hg : Function.Surjective g)
  (hM : (1 + PowerSeries.X) ^ p ^ n - 1 ∈ Module.annihilator O⟦X⟧ M)
  (hP : ω⁻[O, p, n] ∈ (ker f).annihilator) (hN : ω⁺[O, p, n] ∈ (ker g).annihilator)
  (L : Type*) [CommRing L] [Algebra O L] (hp : IsUnit (p : L))

/-- The decomposition into the two signed pieces after inverting `p`. Linearity over
`L ⊗[O] O⟦X⟧` gives compatibility with any projector expressed as an `L`-linear combination
of powers of the generator. -/
noncomputable def signedControlEquiv :
    L ⊗[O] M ≃ₗ[L ⊗[O] O⟦X⟧]
      (L ⊗[O] QuotSMulTop ω⁺[O, p, n] P) × (L ⊗[O] QuotSMulTop ω⁻[O, p, n] N) :=
  (LinearEquiv.ofBijective
    (CentralBaseChange.map (A := O) L (f.prodQuotSMulTop g ω⁺[O, p, n] ω⁻[O, p, n])) (by
      rw [CentralBaseChange.coe_map, ← LinearMap.baseChange_eq_lTensor]
      exact bijective_baseChange_prodQuotSMulTop_signedControl hf hg hM hP hN L hp)).trans
    (CentralBaseChange.prodRight O L O⟦X⟧ _ _)

@[simp]
theorem signedControlEquiv_tmul (l : L) (x : M) :
    signedControlEquiv hf hg hM hP hN L hp (l ⊗ₜ[O] x) =
      (l ⊗ₜ[O] (Submodule.Quotient.mk (f x) : QuotSMulTop ω⁺[O, p, n] P),
       l ⊗ₜ[O] (Submodule.Quotient.mk (g x) : QuotSMulTop ω⁻[O, p, n] N)) := by
  simp [signedControlEquiv]

end TauCeti.Iwasawa
