/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Derivative
public import TauCeti.RingTheory.Robba.Amice.Basic
public import TauCeti.RingTheory.Robba.OpenDisc
public import TauCeti.RingTheory.Robba.Primitive
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# The derivation `d / dt` on the Robba and Amice rings

The termwise derivative `∑ aₙ tⁿ ↦ ∑ n aₙ tⁿ⁻¹` of two-sided coefficient families
(`TauCeti.laurentDerivative`) satisfies the Leibniz rule for the convolution product whenever the
convolution sums involved converge (`TauCeti.laurentDerivative_addRingConvolution`): the
coefficient `(n + 1) aᵢ bⱼ` of `tⁿ` in `d (ab) / dt`, with `i + j = n + 1`, splits as
`i aᵢ bⱼ + j aᵢ bⱼ`. Hence on every convolution ring of Laurent series (`TauCeti.IsConvolutionRing`)
that is closed under termwise differentiation, `d / dt` is an `R`-linear derivation
(`TauCeti.IsConvolutionRing.derivative`). It sends `c tⁿ` to `n c tⁿ⁻¹`, it maps series with
coefficients in the closed unit ball to such series when the norm is ultrametric, and, when `R`
has no additive torsion, its kernel consists of the constants.

Over a complete ultrametric normed commutative ring the termwise derivative preserves convergence
on every annulus, boundedness of the coefficients, and decay of the coefficients at `-∞`. This
gives the derivation `d / dt` of

* the Robba ring `R` (`TauCeti.RobbaRing.derivative`), preserving each annular subalgebra
  `r < |t| < 1`, the bounded Robba ring `R^bd = E†` and the integral subring `R^int`;
* the bounded Robba ring itself (`TauCeti.RobbaRing.boundedDerivative`);
* the Amice ring `E` (`TauCeti.AmiceRing.derivative`), preserving its integral subring `O_E`;

and the embedding `R^bd → E` intertwines the derivations of the bounded Robba ring and the Amice
ring, while on the power series converging on the open unit disc `d / dt` is the formal
derivative. These are the derivations of the coefficient rings over which differential modules, and
modules with both a connection and a Frobenius structure, are defined.

Over a complete ultrametric field of characteristic zero, a series of the Robba ring is a
derivative exactly when its residue, the coefficient of `t⁻¹`, vanishes
(`TauCeti.RobbaRing.exists_derivative_eq_iff`): the cokernel of `d / dt` on the Robba ring is
spanned by `t⁻¹`. This is the exactness of differentials on an annulus,
`TauCeti.exists_laurentDerivative_eq_iff`, read in the ring. Over the Amice ring the residue is not
the only obstruction, since the termwise primitive of a bounded family can be unbounded.

## Main definitions

* `TauCeti.IsConvolutionRing.derivative`: `d / dt` on a convolution ring closed under termwise
  differentiation.
* `TauCeti.RobbaRing.derivative`, `TauCeti.RobbaRing.boundedDerivative`,
  `TauCeti.AmiceRing.derivative`: `d / dt` on the Robba ring, the bounded Robba ring and the Amice
  ring.

## Main results

* `TauCeti.laurentDerivative_addRingConvolution`: the Leibniz rule for the termwise derivative of a
  convolution.
* `TauCeti.IsConvolutionRing.derivative_monomial`: `d (c tⁿ) / dt = n c tⁿ⁻¹`.
* `TauCeti.IsConvolutionRing.iterate_derivative_monomial`:
  `dⁿ (c tᵐ) / dtⁿ = m (m - 1) ⋯ (m - n + 1) c tᵐ⁻ⁿ`.
* `TauCeti.IsConvolutionRing.derivative_mem_integral`: `d / dt` preserves integral series.
* `TauCeti.IsConvolutionRing.derivative_eq_zero_iff`: without additive torsion, the series killed
  by `d / dt` are the constants.
* `TauCeti.RobbaRing.derivative_mem_annulus`, `TauCeti.RobbaRing.derivative_mem_bounded`:
  `d / dt` preserves the annular subalgebras and the bounded Robba ring.
* `TauCeti.RobbaRing.boundedToAmice_boundedDerivative`: the embedding of the bounded Robba ring in
  the Amice ring commutes with `d / dt`.
* `TauCeti.RobbaRing.ofOnOpenDisc_derivative`: on power series converging on the open unit disc,
  `d / dt` is the formal derivative.
* `TauCeti.RobbaRing.exists_derivative_eq_iff`: a Robba series is a derivative exactly when its
  residue vanishes.

## References

* K. S. Kedlaya, *Local monodromy of p-adic differential equations: an overview*, Int. J. Number
  Theory 1 (2005), Example 4.1.11 and Definition 5.1.1.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), Example 7.1.3.
-/

public section

open Filter Topology
open scoped DiscreteConvolution

namespace TauCeti

open DiscreteConvolution

variable {R : Type*}

/-! ### The Leibniz rule for the termwise derivative -/

section Leibniz

variable {S : Type*} [Semiring S] [Ring R] [Module S R] [TopologicalSpace R]
  [IsTopologicalAddGroup R] [T2Space R]

/-- **The Leibniz rule for the termwise derivative of a convolution**: if the convolutions
`a ⋆ b`, `a' ⋆ b` and `a ⋆ b'` of two-sided coefficient families and of their termwise derivatives
converge, then `(a ⋆ b)' = a' ⋆ b + a ⋆ b'`. -/
theorem laurentDerivative_addRingConvolution {a b : ℤ → R}
    (hab : AddConvolutionExists (.mul ℕ R) a b)
    (ha : AddConvolutionExists (.mul ℕ R) (laurentDerivative S a) b)
    (hb : AddConvolutionExists (.mul ℕ R) a (laurentDerivative S b)) :
    laurentDerivative S (a ⋆ᵣ₊ b) =
      laurentDerivative S a ⋆ᵣ₊ b + a ⋆ᵣ₊ laurentDerivative S b := by
  funext n
  -- Shift the summation index of `a ⋆ b'` so that both sums run over `aᵢ bⱼ` with `i + j = n + 1`.
  have hb' := ((Equiv.subRight (1 : ℤ)).hasSum_iff).2 (hb n).hasSum_sub
  rw [laurentDerivative_apply, Pi.add_apply]
  refine ((hab (n + 1)).hasSum_sub.const_smul (n + 1)).unique ?_
  convert (ha n).hasSum_sub.add hb' using 1
  · funext y
    simp only [Function.comp_apply, laurentDerivative_apply, Equiv.subRight_apply,
      LinearMap.mul_apply', smul_mul_assoc, mul_smul_comm]
    rw [show n - (y - 1) = n + 1 - y by ring, show y - 1 + 1 = y by ring,
      show n - y + 1 = n + 1 - y by ring, ← add_smul]
    congr 1
    ring
  -- `⋆ᵣ₊` is by definition the convolution `⋆₊[.mul ℕ R]` whose sums `hasSum_sub` computes.
  · rfl

end Leibniz

/-! ### `d / dt` on a convolution ring -/

namespace IsConvolutionRing

section CommRing

variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T3Space R]
  {S : Submodule R (ℤ → R)} [IsConvolutionRing S]

/-- **The derivation `d / dt`** of a convolution ring `S` of Laurent series that is closed under
termwise differentiation: `∑ aₙ tⁿ ↦ ∑ n aₙ tⁿ⁻¹`. -/
noncomputable def derivative (hS : ∀ a ∈ S, laurentDerivative R a ∈ S) : Derivation R S S :=
  Derivation.mk' ((laurentDerivative R).restrict hS) fun f g ↦ Subtype.ext <| by
    simp only [LinearMap.coe_restrict_apply, coe_mul, smul_eq_mul, Submodule.coe_add]
    rw [laurentDerivative_addRingConvolution (addConvolutionExists f.property g.property)
      (addConvolutionExists (hS f f.property) g.property)
      (addConvolutionExists f.property (hS g g.property)), add_comm,
      addRingConvolution_comm (laurentDerivative R (f : ℤ → R))]

variable (hS : ∀ a ∈ S, laurentDerivative R a ∈ S)

/-- The coefficient family of `df / dt` is the termwise derivative of that of `f`. -/
@[simp, norm_cast]
theorem coe_derivative (f : S) : (derivative hS f : ℤ → R) = laurentDerivative R f :=
  (rfl)

/-- The coefficient family of `dⁿf / dtⁿ` is the `n`-th termwise derivative of that of `f`. -/
@[simp, norm_cast]
theorem coe_iterate_derivative (f : S) (n : ℕ) :
    ((derivative hS)^[n] f : ℤ → R) = (laurentDerivative R)^[n] f :=
  Function.Semiconj.iterate_right (f := Subtype.val) (coe_derivative hS) n f

/-- **`d (c tⁿ) / dt = n c tⁿ⁻¹`.** -/
@[simp]
theorem derivative_monomial (n : ℤ) (c : R) :
    derivative hS (monomial n c) = monomial (n - 1) (n • c) :=
  Subtype.ext <| by simp

/-- `dⁿ (c tᵐ) / dtⁿ = m (m - 1) ⋯ (m - n + 1) c tᵐ⁻ⁿ`. -/
@[simp]
theorem iterate_derivative_monomial (m : ℤ) (c : R) (n : ℕ) :
    (derivative hS)^[n] (monomial m c) =
      monomial (m - n) ((∏ i ∈ Finset.range n, (m - i)) • c) :=
  Subtype.ext <| by simp

open scoped Nat in
/-- `dⁿ (c t⁻¹) / dtⁿ = (-1)ⁿ n! c t⁻¹⁻ⁿ`. -/
theorem iterate_derivative_monomial_neg_one (c : R) (n : ℕ) :
    (derivative hS)^[n] (monomial (-1) c) = monomial (-1 - n) ((-1) ^ n * n ! * c) := by
  have h : ∏ i ∈ Finset.range n, ((-1 : ℤ) - i) = (-1) ^ n * n ! := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  simp [h]

/-- **The kernel of `d / dt` consists of the constants** when `R` has no additive torsion, for
instance over a field of characteristic zero. -/
theorem derivative_eq_zero_iff [IsAddTorsionFree R] {f : S} :
    derivative hS f = 0 ↔ f = algebraMap R S ((f : ℤ → R) 0) := by
  simp [Subtype.ext_iff, laurentDerivative_eq_zero_iff_eq_single]

end CommRing

section Integral

variable [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  {S : Submodule R (ℤ → R)} [IsConvolutionRing S]

/-- **`d / dt` preserves integral series**: over an ultrametric ring, the coefficients
`(n + 1) aₙ₊₁` of the derivative of a series with coefficients in the closed unit ball lie there
too. -/
theorem derivative_mem_integral (hS : ∀ a ∈ S, laurentDerivative R a ∈ S) {f : S}
    (hf : f ∈ integral S) : derivative hS f ∈ integral S :=
  mem_integral.2 fun n ↦ by
    rw [coe_derivative]
    exact (norm_laurentDerivative_apply_le (f : ℤ → R) n).trans (mem_integral.1 hf (n + 1))

end Integral

end IsConvolutionRing

/-! ### Termwise differentiation of Robba and Amice coefficient families -/

section Coeff

variable {S : Type*} [Semiring S] [SeminormedRing R] [IsUltrametricDist R] [Module S R]
  {a : ℤ → R}

/-- The termwise derivative of a series converging on the annulus `r < |t| < 1` converges there. -/
theorem laurentDerivative_mem_annularCoeff {r : ℝ} (ha : a ∈ annularCoeff R r) :
    laurentDerivative S a ∈ annularCoeff R r :=
  mem_annularCoeff.2 fun ρ h₀ hr h₁ ↦ (mem_annularCoeff.1 ha ρ h₀ hr h₁).laurentDerivative h₀

/-- The termwise derivative of a Robba coefficient family is a Robba coefficient family. -/
theorem laurentDerivative_mem_robbaCoeff (ha : a ∈ robbaCoeff R) :
    laurentDerivative S a ∈ robbaCoeff R :=
  let ⟨r, hr, ha⟩ := mem_robbaCoeff.1 ha
  mem_robbaCoeff.2 ⟨r, hr, laurentDerivative_mem_annularCoeff ha⟩

/-- The termwise derivative of a family with bounded coefficients has bounded coefficients. -/
theorem bddAbove_laurentDerivative (ha : BddAbove (Set.range fun n ↦ ‖a n‖)) :
    BddAbove (Set.range fun n ↦ ‖laurentDerivative S a n‖) :=
  let ⟨A, hA⟩ := ha
  ⟨A, Set.forall_mem_range.2 fun n ↦
    (norm_laurentDerivative_apply_le a n).trans (hA ⟨n + 1, rfl⟩)⟩

/-- The termwise derivative of an Amice coefficient family is an Amice coefficient family. -/
theorem laurentDerivative_mem_amiceCoeff (ha : a ∈ amiceCoeff R) :
    laurentDerivative S a ∈ amiceCoeff R := by
  rw [mem_amiceCoeff] at ha ⊢
  refine ⟨bddAbove_laurentDerivative ha.1,
    squeeze_zero_norm (norm_laurentDerivative_apply_le a) ?_⟩
  simpa using (ha.2.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)).norm

end Coeff

/-! ### `d / dt` on the Amice ring -/

namespace AmiceRing

variable [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

variable (R) in
/-- **The derivation `d / dt` of the Amice ring** `E`, `∑ aₙ tⁿ ↦ ∑ n aₙ tⁿ⁻¹`. -/
noncomputable abbrev derivative : Derivation R (AmiceRing R) (AmiceRing R) :=
  IsConvolutionRing.derivative fun _ ↦ laurentDerivative_mem_amiceCoeff

end AmiceRing

/-! ### `d / dt` on the Robba ring -/

namespace RobbaRing

open IsConvolutionRing

variable [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

variable (R) in
/-- **The derivation `d / dt` of the Robba ring**, `∑ aₙ tⁿ ↦ ∑ n aₙ tⁿ⁻¹`. -/
noncomputable abbrev derivative : Derivation R (RobbaRing R) (RobbaRing R) :=
  IsConvolutionRing.derivative fun _ ↦ laurentDerivative_mem_robbaCoeff

/-- `d / dt` preserves the annular subalgebra of series converging on `r < |t| < 1`. -/
theorem derivative_mem_annulus {r : ℝ} {f : RobbaRing R} (hf : f ∈ annulus R r) :
    derivative R f ∈ annulus R r := by
  rw [mem_annulus, coe_derivative]
  exact laurentDerivative_mem_annularCoeff (mem_annulus.1 hf)

/-- `d / dt` preserves the bounded Robba ring. -/
theorem derivative_mem_bounded {f : RobbaRing R} (hf : f ∈ bounded R) :
    derivative R f ∈ bounded R := by
  rw [mem_bounded, coe_derivative]
  exact bddAbove_laurentDerivative (mem_bounded.1 hf)

variable (R) in
/-- **The derivation `d / dt` of the bounded Robba ring** `R^bd = E†`, the restriction of that of
the Robba ring. -/
noncomputable def boundedDerivative : Derivation R (bounded R) (bounded R) where
  toFun f := ⟨derivative R (f : RobbaRing R), derivative_mem_bounded f.property⟩
  map_add' f g := Subtype.ext <| map_add (derivative R) (f : RobbaRing R) g
  map_smul' c f := Subtype.ext <| (derivative R).map_smul c (f : RobbaRing R)
  map_one_eq_zero' := Subtype.ext <| (derivative R).map_one_eq_zero
  leibniz' f g := Subtype.ext <| (derivative R).leibniz (f : RobbaRing R) g

/-- The derivative of a bounded Robba series is its derivative in the Robba ring. -/
theorem coe_boundedDerivative (f : bounded R) :
    (boundedDerivative R f : RobbaRing R) = derivative R f :=
  (rfl)

/-- **The embedding of the bounded Robba ring in the Amice ring commutes with `d / dt`.** -/
theorem boundedToAmice_boundedDerivative (f : bounded R) :
    boundedToAmice R (boundedDerivative R f) = AmiceRing.derivative R (boundedToAmice R f) :=
  Subtype.ext <| by simp [coe_boundedDerivative]

/-- **On power series converging on the open unit disc, `d / dt` is the formal derivative**: the
inclusion into the Robba ring intertwines `TauCeti.PowerSeries.OnOpenDisc.derivative` with
`d / dt`. -/
theorem ofOnOpenDisc_derivative (f : PowerSeries.OnOpenDisc.subring R 1) :
    ofOnOpenDisc R (PowerSeries.OnOpenDisc.derivative f) = derivative R (ofOnOpenDisc R f) :=
  Subtype.ext <| by simp [coe_ofOnOpenDisc, laurentDerivative_coeff]

section Field

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- **The cokernel of `d / dt` on the Robba ring is spanned by `t⁻¹`**: over a complete ultrametric
field of characteristic zero, a series of the Robba ring is the derivative of another one exactly
when its residue, its coefficient of `t⁻¹`, vanishes. -/
theorem exists_derivative_eq_iff {f : RobbaRing K} :
    (∃ g, derivative K g = f) ↔ (f : ℤ → K) (-1) = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ by rw [← hg, coe_derivative]; exact laurentDerivative_apply_neg_one _,
    fun h ↦ ?_⟩
  obtain ⟨r, hr, hf⟩ := mem_robbaCoeff.1 f.property
  -- Integrate termwise on the open annulus `max r 0 < |t| < 1`.
  obtain ⟨g, hgI, hg⟩ := (exists_laurentDerivative_eq_iff (K := K) (I := Set.Ioo (max r 0) 1)
    isOpen_Ioo (fun ρ hρ ↦ (le_max_right r 0).trans_lt hρ.1)
    (fun ρ hρ ↦ mem_annularCoeff.1 hf ρ ((le_max_right r 0).trans_lt hρ.1)
      ((le_max_left r 0).trans_lt hρ.1) hρ.2)).2 h
  exact ⟨⟨g, mem_robbaCoeff.2 ⟨r, hr, mem_annularCoeff.2 fun ρ h₀ hrρ h₁ ↦
    hgI ρ ⟨max_lt hrρ h₀, h₁⟩⟩⟩, Subtype.ext <| by rw [coe_derivative]; exact hg⟩

end Field

end RobbaRing

end TauCeti
