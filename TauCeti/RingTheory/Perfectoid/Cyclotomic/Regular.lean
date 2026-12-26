/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level
public import TauCeti.RingTheory.WittVector.RegularSequence

import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

/-!
# Regularity of the cyclotomic periods

Let `S` be a perfect domain of characteristic `p` and `ε ≠ 1` in `S`. The cyclotomic periods `μ`,
`ξ`, `xiTilde = φ(ξ)` and their finite Frobenius products `ξ_r` and `xiTilde_r` are
nonzerodivisors of `W(S)`, and `p` is a nonzerodivisor on `W(S) ⧸ (ξ)`. For `ξ` and `xiTilde`
this holds over every perfect ring `S` of characteristic `p` and for every `ε`. For a `p`-adically
complete domain `A` and `ε ∈ A♭` such that the sharp of `ε ^ (1 / p)` is a primitive `p`-th root
of unity, the pairs `(p, μ)`, `(p, ξ)`, `(p, xiTilde)`, `(p, ξ_r)` and `(p, xiTilde_r)` for
`r ≥ 1` are regular sequences of `W(A♭)`.

Everything is read off from zeroth Witt coordinates: the zeroth coordinate of `μ` is
`ε - 1 ≠ 0`, and the factorizations `μ = ξ_r * φ^(-r)(μ)` and `φ^r(ξ_r) = xiTilde_r` propagate
this to the other periods. Each of them is killed by `θ` or by the shifted map `θ ∘ φ^(-1)`, so
it is not a unit.

## Main results

* `TauCeti.Perfectoid.xi_mem_nonZeroDivisors`, `TauCeti.Perfectoid.xiTilde_mem_nonZeroDivisors`:
  `ξ` and `xiTilde` are nonzerodivisors over every perfect ring of characteristic `p`.
* `TauCeti.Perfectoid.mu_mem_nonZeroDivisors`, `TauCeti.Perfectoid.xiLevel_mem_nonZeroDivisors`,
  `TauCeti.Perfectoid.xiTildeLevel_mem_nonZeroDivisors`: over a perfect domain these periods
  are nonzerodivisors.
* `TauCeti.Perfectoid.mk_natCast_mem_nonZeroDivisors_quotient_span_xi`: `p` is a nonzerodivisor
  on `W(S) ⧸ (ξ)`.
* `TauCeti.Perfectoid.isWeaklyRegular_natCast_xi`: over any perfect ring `S` of characteristic `p`,
  if `ξ` is regular modulo `p` in `W(S)`, then `[p, ξ]` is a weakly regular sequence on `W(S)`.
* `TauCeti.Perfectoid.isSMulRegular_xi`: `ξ` is regular modulo `p` when `ε ^ (1 / p) - 1` is a
  nonzerodivisor of `S`.
* `PreTilt.isSMulRegular_xi_of_ker`: `ξ` is regular modulo `p` when it generates the kernel of `θ`
  and `p ≠ 0` in the base ring.
* `PreTilt.isRegular_natCast_mu`, `PreTilt.isRegular_natCast_xi`,
  `PreTilt.isRegular_natCast_xiTilde`, `PreTilt.isRegular_natCast_xiLevel`,
  `PreTilt.isRegular_natCast_xiTildeLevel`: the regular pairs.
* `PreTilt.prime_xi`: for a complete perfectoid nonarchimedean field `C`, `ξ` is a prime element
  of `A_inf = W(O_C♭)`, since it generates the kernel of Fontaine's map onto the domain `O_C`.

## Provenance

The statement of `PreTilt.prime_xi` follows `New.Period.Ainf.prime_xi` in
`src/Lib/PadicHodge/PeriodRings/Ainf.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), where it is proved for `C = ℂ_p`.

## References

* Bhatt, Morrow and Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3, Lemma 3.10,
  Proposition 3.17 and Lemma 3.23.
-/

public section

open _root_.WittVector RingTheory.Sequence
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

section Domain

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [IsDomain S] [CharP S p]
  [PerfectRing S p] {ε : S}

omit [PerfectRing S p] in
/-- Over a perfect domain, `μ` is a nonzerodivisor of `W(S)` for `ε ≠ 1`. -/
theorem mu_mem_nonZeroDivisors (hε : ε ≠ 1) : mu p ε ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (mu_ne_zero p hε)

/-- Over a perfect domain, every finite product `ξ_r` is a nonzerodivisor of `W(S)` for
`ε ≠ 1`. -/
theorem xiLevel_mem_nonZeroDivisors (hε : ε ≠ 1) (r : ℕ) : xiLevel p ε r ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (xiLevel_ne_zero p hε r)

/-- Over a perfect domain, every twisted product `xiTilde_r` is a nonzerodivisor of `W(S)` for
`ε ≠ 1`. -/
theorem xiTildeLevel_mem_nonZeroDivisors (hε : ε ≠ 1) (r : ℕ) :
    xiTildeLevel p ε r ∈ (WittVector p S)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (xiTildeLevel_ne_zero p hε r)

/-- Over a perfect domain, `p` is a nonzerodivisor on `W(S) ⧸ (ξ)` for `ε ≠ 1`. -/
theorem mk_natCast_mem_nonZeroDivisors_quotient_span_xi (hε : ε ≠ 1) :
    Ideal.Quotient.mk (Ideal.span {xi p ε}) (p : WittVector p S) ∈
      (WittVector p S ⧸ Ideal.span {xi p ε})⁰ :=
  mk_natCast_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (coeff_zero_xi_ne_zero p hε))

end Domain

section PerfectRing

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- Over any perfect ring of characteristic `p`, and for every `ε`, `xiTilde` is a nonzerodivisor of
`W(S)`. Modulo a prime `q` of `S`, either `ε = 1` and `xiTilde = p`, or `ε ≠ 1` and `xiTilde` is
nonzero in the domain `W(S ⧸ q)`; and `S` is reduced. -/
theorem xiTilde_mem_nonZeroDivisors : xiTilde p ε ∈ (WittVector p S)⁰ := by
  have : IsReduced S := isReduced_of_perfectRing S p
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ WittVector.ext fun n ↦ ?_
  rw [zero_coeff]
  refine (mem_nilradical.mp ?_ : IsNilpotent (x.coeff n)).eq_zero
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro q (hq : q.IsPrime)
  have : CharP (S ⧸ q) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk q), CharP.cast_eq_zero, map_zero])
  have : PerfectRing (S ⧸ q) p := hq.isRadical.perfectRing_quotient p
  have hmap : WittVector.map (Ideal.Quotient.mk q) (xiTilde p ε) =
      xiTilde p (Ideal.Quotient.mk q ε) := by
    simp only [xiTilde_eq_sum, map_sum, map_pow, map_teichmuller]
  have hne : xiTilde p (Ideal.Quotient.mk q ε) ≠ 0 := by
    by_cases h : Ideal.Quotient.mk q ε = 1
    · rw [h, xiTilde_eq_sum]
      simpa using (WittVector.isRegular_natCast (p := p) (R := S ⧸ q)).ne_zero
    · exact xiTilde_ne_zero p h
  have h0 : WittVector.map (Ideal.Quotient.mk q) x = 0 :=
    (mul_eq_zero.mp (by rw [← map_mul, hx, map_zero])).resolve_right (hmap ▸ hne)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using congrArg (coeff · n) h0)

/-- Over any perfect ring of characteristic `p`, and for every `ε`, `ξ` is a nonzerodivisor of
`W(S)`. -/
theorem xi_mem_nonZeroDivisors : xi p ε ∈ (WittVector p S)⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ (frobeniusEquiv p S).injective ?_
  rw [map_zero]
  refine mem_nonZeroDivisors_iff_right.mp (xiTilde_mem_nonZeroDivisors p ε) _ ?_
  rw [xiTilde_eq, ← map_mul, hx, map_zero]

end PerfectRing

/-- If `ξ` is regular modulo `p` in `W(S)`, then `[p, ξ]` is a weakly regular sequence on `W(S)`. -/
theorem isWeaklyRegular_natCast_xi (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] (ε : S)
    (hξ : IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)}) (xi p ε)) :
    IsWeaklyRegular (WittVector p S) [(p : WittVector p S), xi p ε] :=
  isWeaklyRegular_pair_of_dvd_mul_left
    WittVector.isRegular_natCast.left.isSMulRegular fun x h ↦
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hξ (by
        dsimp only
        rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact h)))

/-- `ξ` is regular modulo `p` when `ε ^ (1 / p) - 1` is a nonzerodivisor of `S`. Under
`W(S) ⧸ p ≃+* S` the image of `ξ` is `∑_{j < p} ε ^ (j / p)`, and multiplying it by
`ε ^ (1 / p) - 1` gives `(ε ^ (1 / p) - 1) ^ p`. -/
theorem isSMulRegular_xi (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    [PerfectRing S p] (ε : S)
    (hε : (_root_.frobeniusEquiv S p).symm ε - 1 ∈ nonZeroDivisors S) :
    IsSMulRegular (WittVector p S ⧸ Ideal.span {(p : WittVector p S)})
      (xi p ε) := by
  set x := (_root_.frobeniusEquiv S p).symm ε
  have hc : constantCoeff (xi p ε) = ∑ j ∈ Finset.range p, x ^ j := by
    simp only [xi_eq, map_sum, map_pow]
    simp [x, teichmuller_coeff_zero]
  have hmem : ∑ j ∈ Finset.range p, x ^ j ∈ nonZeroDivisors S := by
    have h : (x - 1) * ∑ j ∈ Finset.range p, x ^ j = (x - 1) ^ p := by
      rw [mul_geom_sum, sub_pow_char, one_pow]
    exact (mul_mem_nonZeroDivisors.mp (h ▸ pow_mem hε p)).2
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hab
  have h : constantCoeff (xi p ε * a) = constantCoeff (xi p ε * b) :=
    congrArg (quotientPEquiv (p := p) (k := S)) hab
  rw [map_mul, map_mul, hc, mul_cancel_left_mem_nonZeroDivisors hmem] at h
  exact (quotientPEquiv (p := p) (k := S)).injective h

end TauCeti.Perfectoid

namespace PreTilt

open TauCeti.Perfectoid

section RegularPairs

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- In the tilt of a domain, `ξ` is regular modulo `p` if the inverse Frobenius
of `ε` does not untilt to one. -/
theorem isSMulRegular_xi_of_untilt_ne_one (ε : PreTilt A p)
    (hε : untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε) :=
  isSMulRegular_xi p ε (mem_nonZeroDivisors_of_ne_zero
    (sub_ne_zero.mpr fun h ↦ hε (by rw [h, map_one])))

/-- If `ξ = xi p ε` generates the kernel of `θ : W(A♭) → A` and `p ≠ 0` in `A`, then `ξ` is regular
modulo `p`. -/
theorem isSMulRegular_xi_of_ker {ε : PreTilt A p} (hp : (p : A) ≠ 0)
    (hker : RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε}) :
    IsSMulRegular (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))})
      (xi p ε) :=
  ε.isSMulRegular_xi_of_untilt_ne_one (untilt_frobeniusEquiv_symm_ne_one_of_ker hp hker)

/-- **The regular pair `(p, μ)`.** -/
theorem isRegular_natCast_mu (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), mu p ε] :=
  isRegular_natCast_cons_singleton_of_map_eq_zero _
    (mem_nonZeroDivisors_of_ne_zero (coeff_zero_mu_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)))
    (fontaineTheta A p) (fontaineTheta_mu_eq_zero ε (ε.untilt_eq_one_of_isPrimitiveRoot hε))

/-- **The regular pair `(p, ξ)`.** -/
theorem isRegular_natCast_xi (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), xi p ε] :=
  isRegular_natCast_cons_singleton_of_map_eq_zero _
    (mem_nonZeroDivisors_of_ne_zero (coeff_zero_xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)))
    (fontaineTheta A p) (fontaineTheta_xi_eq_zero ε hε)

/-- **The regular pairs `(p, ξ_r)`**, for `r ≥ 1`. -/
theorem isRegular_natCast_xiLevel (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) {r : ℕ} (hr : 1 ≤ r) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), xiLevel p ε r] := by
  refine isRegular_natCast_cons_singleton_of_map_eq_zero _ (mem_nonZeroDivisors_of_ne_zero
    (coeff_zero_xiLevel_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε) r)) (fontaineTheta A p) ?_
  obtain ⟨c, hc⟩ := xi_dvd_xiLevel p ε hr
  rw [hc, map_mul, fontaineTheta_xi_eq_zero ε hε, zero_mul]

/-- **The regular pair `(p, xiTilde)`.** -/
theorem isRegular_natCast_xiTilde (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    IsRegular (WittVector p (PreTilt A p)) [(p : WittVector p (PreTilt A p)), xiTilde p ε] := by
  refine isRegular_natCast_cons_singleton_of_map_eq_zero _ (mem_nonZeroDivisors_of_ne_zero ?_)
    (TauCeti.WittVector.fontaineThetaShifted A p 1) (fontaineThetaShifted_one_xiTilde_eq_zero ε hε)
  rw [xiTilde_eq, WittVector.frobeniusEquiv_apply, coeff_frobenius_charP]
  exact pow_ne_zero p (coeff_zero_xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε))

/-- **The regular pairs `(p, xiTilde_r)`**, for `r ≥ 1`. -/
theorem isRegular_natCast_xiTildeLevel (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) {r : ℕ} (hr : 1 ≤ r) :
    IsRegular (WittVector p (PreTilt A p))
      [(p : WittVector p (PreTilt A p)), xiTildeLevel p ε r] := by
  refine isRegular_natCast_cons_singleton_of_map_eq_zero _ (mem_nonZeroDivisors_of_ne_zero ?_)
    (TauCeti.WittVector.fontaineThetaShifted A p 1) ?_
  · rw [← iterate_frobeniusEquiv_xiLevel, WittVector.frobeniusEquiv_apply, iterate_frobenius_coeff]
    exact pow_ne_zero _ (coeff_zero_xiLevel_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε) r)
  · obtain ⟨c, hc⟩ := xiTilde_dvd_xiTildeLevel p ε hr
    rw [hc, map_mul, fontaineThetaShifted_one_xiTilde_eq_zero ε hε, zero_mul]

end RegularPairs

section PerfectoidField

open scoped NormedField Valued

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsPerfectoidTateRing p C]
  [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])]

/-- **`ξ` is a prime element of `A_inf`.** For a complete perfectoid nonarchimedean field `C`
and `ε ∈ O_C♭` such that the sharp of `ε ^ (1 / p)` is a primitive `p`-th root of unity, the
cyclotomic period `ξ` generates the kernel of Fontaine's map onto the domain `O_C`. -/
theorem prime_xi (ε : PreTilt (𝒪[C]) p)
    (hε : IsPrimitiveRoot
      (untilt ((_root_.frobeniusEquiv (PreTilt (𝒪[C]) p) p).symm ε)) p) :
    Prime (xi p ε) := by
  rw [← Ideal.span_singleton_prime (xi_ne_zero p (ε.ne_one_of_isPrimitiveRoot hε)),
    ← ker_fontaineTheta_eq_span_xi ε hε]
  exact RingHom.ker_isPrime _

end PerfectoidField

end PreTilt
