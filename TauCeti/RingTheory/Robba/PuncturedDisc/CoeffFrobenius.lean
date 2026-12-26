/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.RingTheory.Robba.OpenAnnulus
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The coefficient Frobenius on the punctured open unit disc

Let `R` be a complete ultrametric normed ring of characteristic exponent `p`.
`TauCeti.PuncturedDiscRing R` is the ring of bilateral series `∑_{i ∈ ℤ} aᵢ tⁱ` with coefficients in
`R` that converge for `0 < |t| < 1`. Raising the coefficients to the power `p ^ n` and fixing the
variable `t` is a continuous ring endomorphism `coeffFrobenius R p n` of it: the radius `ρ ^ p ^ n`
for the image corresponds to the radius `ρ` for the given series. If `R` is perfect and its norm is
power-multiplicative, `coeffFrobenius R p n` is bijective.

If `(R, R⁺)` is a perfectoid affinoid algebra over the field with `q = p ^ n` elements, this ring
with this endomorphism is the ring of functions on the space `Y_S` over `S = Spa (R, R⁺)`, with its
Frobenius, for the local field `𝔽_q((t))`; the relative Fargues–Fontaine curve is the quotient
of `Y_S` by the Frobenius. The fixed ring plays the role of the base field, and
`coeffFrobeniusEnd` is the Frobenius as a linear endomorphism over it, that is, the Frobenius of the
unit object of `TauCeti.FrobeniusModuleCat (coeffFrobenius R p n)`.

## Main definitions

* `TauCeti.PuncturedDiscRing`: the ring of series converging on the punctured open unit disc.
* `TauCeti.PuncturedDiscRing.coeffFrobenius`: the ring endomorphism `∑ aᵢ tⁱ ↦ ∑ aᵢ ^ p ^ n tⁱ`.
* `TauCeti.PuncturedDiscRing.coeffFrobeniusEquiv`: the same map as a ring automorphism.
* `TauCeti.PuncturedDiscRing.fixedRing`: the subring of series fixed by `coeffFrobenius R p n`.
* `TauCeti.PuncturedDiscRing.coeffFrobeniusEnd`: the coefficient Frobenius as an endomorphism of a
  module over the fixed ring.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section II.1.
-/

public section

open Filter Topology

namespace TauCeti

open OpenAnnulusRing

/-- The ring of bilateral series `∑_{i ∈ ℤ} aᵢ tⁱ` over `R` converging on the punctured open unit
disc `0 < |t| < 1`. -/
abbrev PuncturedDiscRing (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] :=
  OpenAnnulusRing R ⟨0, Set.mem_Iio.2 one_pos⟩

namespace PuncturedDiscRing

variable (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
  (p : ℕ) [ExpChar R p] (m n : ℕ)

/-- **The coefficient Frobenius** `∑ aᵢ tⁱ ↦ ∑ aᵢ ^ p ^ n tⁱ` on the ring of series converging on
the punctured open unit disc. -/
def coeffFrobenius : PuncturedDiscRing R →+* PuncturedDiscRing R :=
  map (iterateFrobenius R p n) fun a ha ↦ by
    have h : ⇑(iterateFrobenius R p n) ∘ a = a ^ p ^ n :=
      funext fun i ↦ iterateFrobenius_def p n (a i)
    simpa only [h, zero_pow (expChar_pow_pos R p n).ne'] using pow_mem_annularCoeff (p ^ n) ha

variable {R}

@[simp]
theorem coe_coeffFrobenius (f : PuncturedDiscRing R) :
    (coeffFrobenius R p n f : ℤ → R) = (f : ℤ → R) ^ p ^ n := by
  rw [coeffFrobenius, coe_map]
  exact funext fun i ↦ iterateFrobenius_def p n _

/-- The coefficient Frobenius fixes the variable and raises coefficients to the power `p ^ n`. -/
@[simp]
theorem coeffFrobenius_monomial (i : ℤ) (c : R) :
    coeffFrobenius R p n (monomial i c) = monomial i (c ^ p ^ n) := by
  rw [coeffFrobenius, map_monomial, iterateFrobenius_def]

/-- The coefficient Frobenius raises constants to the power `p ^ n`. -/
@[simp]
theorem coeffFrobenius_algebraMap (c : R) :
    coeffFrobenius R p n (algebraMap R _ c) = algebraMap R _ (c ^ p ^ n) := by
  rw [coeffFrobenius, map_algebraMap, iterateFrobenius_def]

variable (R)

@[simp]
theorem coeffFrobenius_zero : coeffFrobenius R p 0 = RingHom.id _ :=
  RingHom.ext fun f ↦ ext fun i ↦ by simp

variable {R} in
/-- Composing the coefficient Frobenii for `p ^ n` and `p ^ m` gives that for `p ^ (m + n)`. -/
@[simp]
theorem coeffFrobenius_coeffFrobenius (f : PuncturedDiscRing R) :
    coeffFrobenius R p m (coeffFrobenius R p n f) = coeffFrobenius R p (m + n) f :=
  ext fun i ↦ by simp [pow_add, pow_mul, pow_right_comm _ (p ^ m)]

theorem coeffFrobenius_add :
    coeffFrobenius R p (m + n) = (coeffFrobenius R p m).comp (coeffFrobenius R p n) :=
  RingHom.ext fun f ↦ (coeffFrobenius_coeffFrobenius p m n f).symm

/-- The coefficient Frobenius is continuous for the Fréchet topology. -/
theorem continuous_coeffFrobenius : Continuous (coeffFrobenius R p n) := by
  have hq : p ^ n ≠ 0 := (expChar_pow_pos R p n).ne'
  refine continuous_of_continuousAt_zero (coeffFrobenius R p n) ?_
  rw [ContinuousAt, map_zero]
  refine tendsto_zero_of_forall_norm_mul_zpow_le fun ρ h₀ _ h₁ ↦ ?_
  -- The Gauss norm of the image at `ρ = s ^ p ^ n` is controlled by the Gauss norm at `s`.
  obtain ⟨s, ⟨hs₀, hs₁⟩, rfl⟩ :=
    (Real.image_rpow_Ioo_zero_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hq))).ge ⟨h₀, h₁⟩
  simp only [Real.rpow_natCast] at h₀ h₁ ⊢
  have : Fact (0 < s) := ⟨hs₀⟩
  have hc := ((uniformContinuous_restrictToClosedAnnulus (R := R)
    (r := ⟨0, Set.mem_Iio.2 one_pos⟩) hs₀ le_rfl hs₁).continuous.norm.pow (p ^ n)).tendsto' 0 0
      (by rw [Pi.pow_apply, map_zero, norm_zero, zero_pow hq])
  refine ⟨_, hc, .of_forall fun f i ↦ ?_⟩
  have hb := (mem_annularCoeff.1 f.coeff_mem s hs₀ hs₀ hs₁).bddAbove
  refine (le_laurentGaussNorm
    (mem_annularCoeff.1 (coeffFrobenius R p n f).coeff_mem _ h₀ h₀ h₁).bddAbove i).trans ?_
  rw [coe_coeffFrobenius, Pi.pow_apply, ClosedAnnulusRing.norm_def,
    coe_restrictToClosedAnnulus, max_self]
  exact laurentGaussNorm_pow_le hb hs₀.le hq

variable {R} in
/-- The coefficient Frobenius commutes with changes of the coefficient ring. -/
theorem map_coeffFrobenius {S : Type*} [NormedCommRing S] [IsUltrametricDist S]
    [CompleteSpace S] [ExpChar S p] {σ : R →+* S}
    {h : ∀ a ∈ annularCoeff R 0, ⇑σ ∘ a ∈ annularCoeff S 0} (f : PuncturedDiscRing R) :
    (map σ h (coeffFrobenius R p n f) : PuncturedDiscRing S) =
      coeffFrobenius S p n (map σ h f) :=
  ext fun i ↦ by simp

section Perfect

variable [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ))

/-- **The coefficient Frobenius is an automorphism** if `R` is perfect and its norm is
power-multiplicative. The inverse takes `p ^ n`-th roots of the coefficients. -/
noncomputable def coeffFrobeniusEquiv : PuncturedDiscRing R ≃+* PuncturedDiscRing R :=
  RingEquiv.ofBijective (coeffFrobenius R p n)
    ⟨fun f g hfg ↦ ext fun i ↦ (bijective_iterateFrobenius R p n).1 <| by
        simpa [iterateFrobenius_def] using
          congrArg (fun f : PuncturedDiscRing R ↦ (f : ℤ → R) i) hfg,
      fun g ↦ by
        have hq : p ^ n ≠ 0 := (expChar_pow_pos R p n).ne'
        have hg : (⇑(iterateFrobeniusEquiv R p n).symm ∘ (g : ℤ → R)) ^ p ^ n = (g : ℤ → R) :=
          funext fun i ↦ by
            rw [Pi.pow_apply, Function.comp_apply, ← iterateFrobeniusEquiv_def,
              RingEquiv.apply_symm_apply]
        refine ⟨ofCoeffs (⇑(iterateFrobeniusEquiv R p n).symm ∘ (g : ℤ → R)) ?_, ext fun i ↦ ?_⟩
        · refine (pow_mem_annularCoeff_iff hR le_rfl hq).1 ?_
          simpa only [hg, zero_pow hq] using g.coeff_mem
        · rw [coe_coeffFrobenius, coe_ofCoeffs, hg]⟩

@[simp]
theorem coeffFrobeniusEquiv_apply (f : PuncturedDiscRing R) :
    coeffFrobeniusEquiv R p n hR f = coeffFrobenius R p n f := (rfl)

@[simp]
theorem coe_coeffFrobeniusEquiv_symm (f : PuncturedDiscRing R) :
    ((coeffFrobeniusEquiv R p n hR).symm f : ℤ → R) =
      ⇑(iterateFrobeniusEquiv R p n).symm ∘ (f : ℤ → R) := by
  obtain ⟨g, rfl⟩ := (coeffFrobeniusEquiv R p n hR).surjective f
  ext i
  rw [RingEquiv.symm_apply_apply, Function.comp_apply, RingEquiv.eq_symm_apply]
  simp [iterateFrobenius_def]

end Perfect

/-! ### The fixed ring -/

/-- The subring of the series fixed by the coefficient Frobenius `∑ aᵢ tⁱ ↦ ∑ aᵢ ^ p ^ n tⁱ`. -/
noncomputable abbrev fixedRing : Subring (PuncturedDiscRing R) :=
  (coeffFrobenius R p n).eqLocus (RingHom.id _)

variable {R p n} in
/-- A series is fixed by the coefficient Frobenius exactly when all its coefficients are fixed by
the `p ^ n`-th power map. -/
theorem mem_fixedRing_iff {f : PuncturedDiscRing R} :
    f ∈ fixedRing R p n ↔ ∀ i, (f : ℤ → R) i ^ p ^ n = (f : ℤ → R) i := by
  rw [RingHom.mem_eqLocus, RingHom.id_apply]
  refine ⟨fun h i ↦ ?_, fun h ↦ ext fun i ↦ by simpa using h i⟩
  simpa using congrArg (fun f : PuncturedDiscRing R ↦ (f : ℤ → R) i) h

/-- The Laurent monomial `tⁱ` as an element of the fixed ring. -/
noncomputable def fixedMonomial (i : ℤ) : fixedRing R p n :=
  ⟨monomial i 1, by simp [RingHom.mem_eqLocus]⟩

@[simp]
theorem coe_fixedMonomial (i : ℤ) : (fixedMonomial R p n i : PuncturedDiscRing R) = monomial i 1 :=
  (rfl)

@[simp]
theorem fixedMonomial_zero : fixedMonomial R p n 0 = 1 :=
  Subtype.ext <| by simp

@[simp]
theorem fixedMonomial_mul_fixedMonomial (i j : ℤ) :
    fixedMonomial R p n i * fixedMonomial R p n j = fixedMonomial R p n (i + j) :=
  Subtype.ext <| by simp

@[simp]
theorem fixedMonomial_pow (i : ℤ) (k : ℕ) :
    fixedMonomial R p n i ^ k = fixedMonomial R p n (k * i) :=
  Subtype.ext <| by simp

theorem isUnit_fixedMonomial (i : ℤ) : IsUnit (fixedMonomial R p n i) :=
  .of_mul_eq_one (fixedMonomial R p n (-i)) (by simp)

/-- The Laurent monomial `tⁱ` of the fixed ring is a unit of the ring of all series. -/
theorem isUnit_coe_fixedMonomial (i : ℤ) :
    IsUnit (fixedMonomial R p n i : PuncturedDiscRing R) :=
  (isUnit_fixedMonomial R p n i).map (fixedRing R p n).subtype

variable {R} in
/-- Multiplication by `tⁱ` shifts the coefficients by `i`. -/
@[simp]
theorem coe_fixedMonomial_smul_apply (i : ℤ) (f : PuncturedDiscRing R) (j : ℤ) :
    ((fixedMonomial R p n i • f : PuncturedDiscRing R) : ℤ → R) j = (f : ℤ → R) (j - i) := by
  rw [Subring.smul_def, coe_fixedMonomial, smul_eq_mul, coe_monomial_mul_apply, one_mul]

/-- The coefficient Frobenius as an endomorphism of the module `PuncturedDiscRing R` over its fixed
ring: the Frobenius of the unit linearized Frobenius module, whose underlying module is
`PuncturedDiscRing R`. -/
noncomputable abbrev coeffFrobeniusEnd : Module.End (fixedRing R p n) (PuncturedDiscRing R) :=
  FrobeniusModuleCat.unitFrobenius (coeffFrobenius R p n)

variable {R}

/-- The `k`-th iterate of the `p ^ n`-power coefficient Frobenius is the coefficient Frobenius for
the power `p ^ (n * k)`. -/
@[simp]
theorem coeffFrobeniusEnd_pow_apply (k : ℕ) (f : PuncturedDiscRing R) :
    (coeffFrobeniusEnd R p n ^ k) f = coeffFrobenius R p (n * k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, FrobeniusModuleCat.unitFrobenius_apply, mul_add_one,
      add_comm, coeffFrobenius_coeffFrobenius]

variable (R) in
/-- For a perfect `R` with a power-multiplicative norm, the coefficient Frobenius is a linear
automorphism over its fixed ring. -/
noncomputable def coeffFrobeniusLinearEquiv [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ)) :
    PuncturedDiscRing R ≃ₗ[fixedRing R p n] PuncturedDiscRing R :=
  .ofBijective (coeffFrobeniusEnd R p n) <| by
    have he : ⇑(coeffFrobeniusEnd R p n) = ⇑(coeffFrobeniusEquiv R p n hR) := funext fun f ↦ by simp
    exact he ▸ (coeffFrobeniusEquiv R p n hR).bijective

@[simp]
theorem coeffFrobeniusLinearEquiv_apply [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ))
    (f : PuncturedDiscRing R) :
    coeffFrobeniusLinearEquiv R p n hR f = coeffFrobenius R p n f := by
  rw [coeffFrobeniusLinearEquiv, LinearEquiv.ofBijective_apply,
    FrobeniusModuleCat.unitFrobenius_apply]

@[simp]
theorem coeffFrobeniusLinearEquiv_symm_apply [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ))
    (f : PuncturedDiscRing R) :
    (coeffFrobeniusLinearEquiv R p n hR).symm f = (coeffFrobeniusEquiv R p n hR).symm f := by
  rw [LinearEquiv.symm_apply_eq, coeffFrobeniusLinearEquiv_apply,
    ← coeffFrobeniusEquiv_apply R p n hR, RingEquiv.apply_symm_apply]

/-- The `k`-th iterate of the `p ^ n`-power coefficient Frobenius raises the coefficients to the
power `(p ^ n) ^ k`. -/
@[simp]
theorem coe_coeffFrobeniusLinearEquiv_iterate [PerfectRing R p] (hR : IsPowMul (‖·‖ : R → ℝ))
    (k : ℕ) (f : PuncturedDiscRing R) :
    ((coeffFrobeniusLinearEquiv R p n hR)^[k] f : ℤ → R) = (f : ℤ → R) ^ (p ^ n) ^ k := by
  have he : ⇑(coeffFrobeniusLinearEquiv R p n hR) = ⇑(coeffFrobeniusEnd R p n) :=
    funext fun f ↦ by simp
  rw [he, ← pow_apply_eq_iterate, coeffFrobeniusEnd_pow_apply, coe_coeffFrobenius, pow_mul]

/-- The coefficients of the `k`-th iterate of the inverse of the `p ^ n`-power coefficient Frobenius
are the roots of order `(p ^ n) ^ k` of the coefficients. -/
theorem coe_coeffFrobeniusLinearEquiv_symm_iterate_pow [PerfectRing R p]
    (hR : IsPowMul (‖·‖ : R → ℝ)) (k : ℕ) (f : PuncturedDiscRing R) :
    ((coeffFrobeniusLinearEquiv R p n hR).symm^[k] f : ℤ → R) ^ (p ^ n) ^ k = (f : ℤ → R) := by
  rw [← coe_coeffFrobeniusLinearEquiv_iterate p n hR,
    Function.RightInverse.iterate (coeffFrobeniusLinearEquiv R p n hR).apply_symm_apply k f]

end PuncturedDiscRing

end TauCeti
