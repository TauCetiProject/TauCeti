/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.WittVector.Cyclotomic.Basic

/-!
# The cyclotomic generator of the kernel of Fontaine's map

Let `A` be a `p`-adically complete ring with tilt `A♭ = PreTilt A p`, let `ε ∈ A♭`, and let
`ζ = (ε ^ (1 / p))♯ ∈ A` be the untilt of its `p`-th root. Suppose that
`1 + ζ + ⋯ + ζ ^ (p - 1) = 0`; this holds whenever `ζ` is a primitive `p`-th root of unity
(`IsPrimitiveRoot.geom_sum_eq_zero`). In the main example `A = O_C` is the ring of
integers of a complete algebraically closed extension `C` of `ℚ_p` and
`ε = (1, ζ_p, ζ_{p²}, …)`.

Then `ε♯ = ζ ^ p = 1`, so Fontaine's map `θ : W(A♭) → A` sends the cyclotomic period elements
`μ = [ε] - 1`, `ξ = ∑_{j < p} [ε ^ (1 / p)] ^ j` and `ξ' = φ(ξ)` (`TauCeti.WittVector.cyclotomicMu`,
`TauCeti.WittVector.cyclotomicXi`, `TauCeti.WittVector.cyclotomicXiTilde`) to `0`, `0` and `p`.
Moreover `ε - 1` lies in the Jacobson radical of `A♭`, because its zeroth coordinate in `A ⧸ p`
vanishes, so `ξ` is distinguished. When `A` is integral perfectoid, for instance in the regular
`π`-adic sense of `TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow` or when `A`
is a ring of integral elements of a perfectoid Tate ring, a distinguished element of `ker θ`
generates it (by
`TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_isDistinguished`), so

* `ker θ = (ξ)`,
* `ker θ' = (ξ')`, where `θ' = θ ∘ φ⁻¹` is the Frobenius-shifted Fontaine map
  (`TauCeti.WittVector.fontaineThetaShifted A p 1`),
* an element of `W(A♭)` generates `ker θ` if and only if it is associated to `ξ`, and
* when `A` is a domain, `ξ` is a prime element of `W(A♭)`.

The shifted map sends `μ` to `ζ - 1` rather than to `0`, and `ξ'` to `0` rather than to `p`.

## Main results

* `PreTilt.untilt_eq_one_of_isPrimitiveRoot`, `PreTilt.ne_one_of_isPrimitiveRoot`: if `ζ` is a
  primitive `p`-th root of unity, then `ε♯ = 1` and `ε ≠ 1`.
* `TauCeti.WittVector.fontaineTheta_cyclotomicMu_eq_zero`,
  `TauCeti.WittVector.fontaineTheta_cyclotomicXi_eq_zero`,
  `TauCeti.WittVector.fontaineTheta_cyclotomicXiTilde_eq_natCast`,
  `TauCeti.WittVector.fontaineTheta_frobeniusEquiv_symm_cyclotomicMu_ne_zero`,
  `TauCeti.WittVector.fontaineTheta_iterate_frobeniusEquiv_cyclotomicMu_eq_zero`,
  `TauCeti.WittVector.fontaineTheta_iterate_frobeniusEquiv_succ_cyclotomicXi`: values of `θ` and
  `θ ∘ φʲ` on the cyclotomic period elements.
* `TauCeti.WittVector.fontaineThetaShifted_one_cyclotomicMu`,
  `TauCeti.WittVector.fontaineThetaShifted_one_cyclotomicXiTilde`,
  `TauCeti.WittVector.fontaineThetaShifted_one_cyclotomicXiTilde_eq_zero`: values of `θ_1` on `μ`
  and `ξ'`.
* `TauCeti.WittVector.isDistinguished_cyclotomicXi_of_untilt_eq_one`: `ξ` is distinguished.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_cyclotomicXi`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_associated_cyclotomicXi`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineThetaShifted_one_eq_span_cyclotomicXiTilde`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.prime_cyclotomicXi`: `ker θ = (ξ)`, `ker θ_1 = (ξ')`,
  the associated-generator criterion, and primality of `ξ` (for domains) for any integral
  perfectoid ring.

## Provenance

`TauCeti.WittVector.fontaineTheta_frobeniusEquiv_symm_cyclotomicMu_ne_zero` is adapted from
`New.Period.theta_tau_ne_zero` in `src/Lib/PadicHodge/PeriodRings/Ainf.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The statement of
`TauCeti.Perfectoid.IsIntegralPerfectoid.prime_cyclotomicXi` follows `New.Period.Ainf.prime_xi` in
the same file, where it is proved for `C = ℂ_p`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Example 3.16 and
  Proposition 3.17.
-/

public section

open Ideal _root_.WittVector
open scoped nonZeroDivisors

namespace PreTilt

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, then `ε♯ = 1`. -/
theorem untilt_eq_one_of_isPrimitiveRoot (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    ε.untilt = 1 := by
  rw [← untilt_iterate_frobeniusEquiv_symm_pow ε 1, pow_one, Function.iterate_one,
    hε.pow_eq_one]

/-- If the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, then `ε ≠ 1`. -/
theorem ne_one_of_isPrimitiveRoot (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    ε ≠ 1 := by
  rintro rfl
  exact hε.ne_one hp.out.one_lt (by rw [map_one, map_one])

end PreTilt

namespace TauCeti.WittVector

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

local notation "A♭" => PreTilt A p

/-- Fontaine's map sends `μ = [ε] - 1` to `ε♯ - 1`. -/
@[simp]
theorem fontaineTheta_cyclotomicMu (ε : A♭) :
    fontaineTheta A p (cyclotomicMu p ε) = ε.untilt - 1 := by
  simp [cyclotomicMu_def, fontaineTheta_teichmuller]

/-- Fontaine's map sends `ξ = ∑_{j < p} [ε ^ (1 / p)] ^ j` to `∑_{j < p} ζ ^ j`, where
`ζ = (ε ^ (1 / p))♯`. -/
@[simp]
theorem fontaineTheta_cyclotomicXi (ε : A♭) :
    fontaineTheta A p (cyclotomicXi p ε) =
      ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j := by
  simp [cyclotomicXi_def, fontaineTheta_teichmuller]

/-- Fontaine's map sends `ξ' = ∑_{j < p} [ε] ^ j` to `∑_{j < p} (ε♯) ^ j`. -/
@[simp]
theorem fontaineTheta_cyclotomicXiTilde (ε : A♭) :
    fontaineTheta A p (cyclotomicXiTilde p ε) = ∑ j ∈ Finset.range p, ε.untilt ^ j := by
  simp [cyclotomicXiTilde_def, fontaineTheta_teichmuller]

/-- The Frobenius-shifted Fontaine map sends `μ = [ε] - 1` to `ζ - 1`, where
`ζ = (ε ^ (1 / p))♯`. -/
@[simp]
theorem fontaineThetaShifted_one_cyclotomicMu (ε : A♭) :
    fontaineThetaShifted A p 1 (cyclotomicMu p ε) =
      ((_root_.frobeniusEquiv A♭ p).symm ε).untilt - 1 := by
  simp [cyclotomicMu_def]

/-- The Frobenius-shifted Fontaine map sends `ξ' = φ(ξ)` to `∑_{j < p} ζ ^ j`, where
`ζ = (ε ^ (1 / p))♯`. -/
@[simp]
theorem fontaineThetaShifted_one_cyclotomicXiTilde (ε : A♭) :
    fontaineThetaShifted A p 1 (cyclotomicXiTilde p ε) =
      ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j := by
  rw [← frobenius_cyclotomicXi, fontaineThetaShifted_one_frobenius, fontaineTheta_cyclotomicXi]

/-- If `ε♯ = 1`, then Fontaine's map kills `μ = [ε] - 1`. -/
@[simp high]
theorem fontaineTheta_cyclotomicMu_eq_zero {ε : A♭} (hε : ε.untilt = 1) :
    fontaineTheta A p (cyclotomicMu p ε) = 0 := by
  rw [fontaineTheta_cyclotomicMu, hε, sub_self]

/-- Over a domain, if `(ε ^ (1 / p))♯` is a primitive `p`-th root of unity, then Fontaine's map
kills `ξ`. -/
@[simp high]
theorem fontaineTheta_cyclotomicXi_eq_zero [IsDomain A] {ε : A♭}
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv A♭ p).symm ε)) p) :
    fontaineTheta A p (cyclotomicXi p ε) = 0 := by
  rw [fontaineTheta_cyclotomicXi]
  exact hε.geom_sum_eq_zero hp.out.one_lt

/-- If `ε♯ = 1`, then Fontaine's map sends `ξ' = φ(ξ)` to `p`. -/
theorem fontaineTheta_cyclotomicXiTilde_eq_natCast {ε : A♭} (hε : ε.untilt = 1) :
    fontaineTheta A p (cyclotomicXiTilde p ε) = p := by
  simp [hε]

/-- Over a domain, if `(ε ^ (1 / p))♯` is a primitive `p`-th root of unity, then the
Frobenius-shifted Fontaine map kills `ξ'`. -/
@[simp high]
theorem fontaineThetaShifted_one_cyclotomicXiTilde_eq_zero [IsDomain A] {ε : A♭}
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv A♭ p).symm ε)) p) :
    fontaineThetaShifted A p 1 (cyclotomicXiTilde p ε) = 0 := by
  rw [← frobenius_cyclotomicXi, fontaineThetaShifted_one_frobenius,
    fontaineTheta_cyclotomicXi_eq_zero hε]

/-- If the sharp `ζ` of `ε ^ (1 / p)` is not `1`, then Fontaine's map does not kill
`φ⁻¹(μ) = [ε ^ (1 / p)] - 1`. -/
theorem fontaineTheta_frobeniusEquiv_symm_cyclotomicMu_ne_zero {ε : A♭}
    (hε : ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ≠ 1) :
    fontaineTheta A p ((frobeniusEquiv p A♭).symm (cyclotomicMu p ε)) ≠ 0 := by
  rw [← fontaineThetaShifted_one_apply, fontaineThetaShifted_one_cyclotomicMu, sub_ne_zero]
  exact hε

/-- If `ε♯ = 1`, then Fontaine's map kills every Frobenius iterate `φʲ(μ)`. -/
theorem fontaineTheta_iterate_frobeniusEquiv_cyclotomicMu_eq_zero {ε : A♭} (hε : ε.untilt = 1)
    (j : ℕ) : fontaineTheta A p (((frobeniusEquiv p A♭)^[j]) (cyclotomicMu p ε)) = 0 := by
  rw [iterate_frobeniusEquiv_cyclotomicMu]
  exact fontaineTheta_cyclotomicMu_eq_zero (by rw [map_pow, hε, one_pow])

/-- If `ε♯ = 1`, then Fontaine's map sends `φʲ⁺¹(ξ)` to `p`. -/
theorem fontaineTheta_iterate_frobeniusEquiv_succ_cyclotomicXi {ε : A♭} (hε : ε.untilt = 1)
    (j : ℕ) : fontaineTheta A p (((frobeniusEquiv p A♭)^[j + 1]) (cyclotomicXi p ε)) = p := by
  rw [← frobeniusEquiv_symm_cyclotomicXiTilde, Function.iterate_succ_apply,
    RingEquiv.apply_symm_apply, _root_.WittVector.frobeniusEquiv_apply,
    iterate_frobenius_cyclotomicXiTilde]
  exact fontaineTheta_cyclotomicXiTilde_eq_natCast (by rw [map_pow, hε, one_pow])

/-- **`ξ` is distinguished** (Bhatt–Morrow–Scholze, Example 3.16). If `ε♯ = 1`, then the zeroth
coordinate of `ε - 1` in `A ⧸ p` vanishes; hence `ε - 1` lies in the Jacobson radical of `A♭` and
`ξ` is distinguished. -/
theorem isDistinguished_cyclotomicXi_of_untilt_eq_one {ε : A♭} (hε : ε.untilt = 1) :
    (cyclotomicXi p ε).IsDistinguished :=
  isDistinguished_cyclotomicXi p (PreTilt.sub_one_mem_jacobson_of_untilt_eq_one hε)

/-- If `ζ = (ε ^ (1 / p))♯` satisfies `∑_{j < p} ζ ^ j = 0`, then `ξ` lies in the kernel of
Fontaine's map. -/
theorem cyclotomicXi_mem_ker_fontaineTheta {ε : A♭}
    (hε : ∑ j ∈ Finset.range p, ((_root_.frobeniusEquiv A♭ p).symm ε).untilt ^ j = 0) :
    cyclotomicXi p ε ∈ RingHom.ker (fontaineTheta A p) := by
  rw [RingHom.mem_ker, fontaineTheta_cyclotomicXi, hε]

end TauCeti.WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- **The cyclotomic generator of `ker θ`** (Bhatt–Morrow–Scholze, Example 3.16 and
Proposition 3.17). For an integral perfectoid ring `A` and `ε ∈ A♭` such that
`ζ = (ε ^ (1 / p))♯` satisfies `∑_{j < p} ζ ^ j = 0` (for instance, `ζ` is a primitive `p`-th root
of unity), the kernel of Fontaine's map `θ : W(A♭) → A` is generated by
`ξ = ∑_{j < p} [ε ^ (1 / p)] ^ j`. -/
theorem ker_fontaineTheta_eq_span_cyclotomicXi {ε : PreTilt A p}
    (hε : ∑ j ∈ Finset.range p,
      ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε).untilt ^ j = 0) :
    RingHom.ker (fontaineTheta A p) = span {cyclotomicXi p ε} :=
  (ker_fontaineTheta_eq_span_iff_isDistinguished (cyclotomicXi_mem_ker_fontaineTheta hε)).mpr
    (isDistinguished_cyclotomicXi_of_untilt_eq_one (PreTilt.untilt_eq_one_of_geom_sum_eq_zero hε))

/-- An element of `W(A♭)` generates `ker θ` if and only if it is associated to `ξ`. -/
theorem ker_fontaineTheta_eq_span_iff_associated_cyclotomicXi {ε : PreTilt A p}
    (hε : ∑ j ∈ Finset.range p,
      ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε).untilt ^ j = 0)
    {y : _root_.WittVector p (PreTilt A p)} :
    RingHom.ker (fontaineTheta A p) = span {y} ↔ Associated y (cyclotomicXi p ε) := by
  have hker := ker_fontaineTheta_eq_span_cyclotomicXi hε
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hy : y ∈ span {cyclotomicXi p ε} := hker ▸ h ▸ mem_span_singleton_self y
    have hξ : cyclotomicXi p ε ∈ span {y} := h ▸ hker ▸ mem_span_singleton_self _
    obtain ⟨a, ha⟩ := mem_span_singleton'.mp hy
    obtain ⟨b, hb⟩ := mem_span_singleton'.mp hξ
    have hreg := mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hker
    have hab : (1 - b * a) * cyclotomicXi p ε = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ha, hb, sub_self]
    have hba : b * a = 1 :=
      (sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hreg).mp hab)).symm
    exact ⟨⟨b, a, hba, mul_comm a b ▸ hba⟩, by rw [mul_comm, hb]⟩
  · rw [hker, ← hu, span_singleton_mul_right_unit u.isUnit]

/-- **The cyclotomic generator of the kernel of `θ_1`.** Under the hypotheses of
`ker_fontaineTheta_eq_span_cyclotomicXi`, the kernel of the Frobenius-shifted Fontaine map
`θ_1 = θ ∘ φ⁻¹ : W(A♭) → A` is generated by `ξ' = φ(ξ) = ∑_{j < p} [ε] ^ j`. -/
theorem ker_fontaineThetaShifted_one_eq_span_cyclotomicXiTilde {ε : PreTilt A p}
    (hε : ∑ j ∈ Finset.range p,
      ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε).untilt ^ j = 0) :
    RingHom.ker (fontaineThetaShifted A p 1) = span {cyclotomicXiTilde p ε} := by
  rw [← frobenius_cyclotomicXi]
  exact ker_fontaineThetaShifted_one_eq_span_frobenius
    (ker_fontaineTheta_eq_span_cyclotomicXi hε)

/-- **`ξ` is a prime element of `W(A♭)`** whenever `A` is an integral perfectoid domain and
`∑_{j < p} ζ ^ j = 0`: `ξ ≠ 0` and `(ξ) = ker θ` is a prime ideal. -/
theorem prime_cyclotomicXi [IsDomain A] {ε : PreTilt A p}
    (hε : ∑ j ∈ Finset.range p,
      ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε).untilt ^ j = 0) :
    Prime (cyclotomicXi p ε) := by
  have hker := ker_fontaineTheta_eq_span_cyclotomicXi hε
  have : Nontrivial (_root_.WittVector p (PreTilt A p)) := (fontaineTheta A p).domain_nontrivial
  have hne : cyclotomicXi p ε ≠ 0 :=
    nonZeroDivisors.ne_zero (mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hker)
  rw [← Ideal.span_singleton_prime hne, ← hker]
  exact RingHom.ker_isPrime _

end TauCeti.Perfectoid.IsIntegralPerfectoid
