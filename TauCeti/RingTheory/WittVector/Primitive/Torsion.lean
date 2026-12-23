/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic
import TauCeti.RingTheory.DeltaRing.Distinguished.Quotient
import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.RingTheory.DeltaRing.WittVector

/-!
# Nonzerodivisors and `p`-power torsion modulo a distinguished Witt vector

Let `S` be a perfect ring of characteristic `p` and let `ξ : 𝕎 S` be distinguished, that is, its
first Witt coordinate `ξ₁` is a unit. This file shows that `ξ` is a nonzerodivisor of `𝕎 S` and
that every `p`-power torsion element of `𝕎 S ⧸ (ξ)` is killed by `p`. Nothing else is assumed:
`S` may have zero divisors (a product of perfect fields, say).

These are the Witt-vector cases of the corresponding results for `δ`-rings
(`TauCeti.DeltaRing.IsDistinguished.natCast_dvd_of_natCast_sq_dvd_mul`,
`TauCeti.DeltaRing.IsDistinguished.mem_nonZeroDivisors`,
`TauCeti.DeltaRing.IsDistinguished.dvd_natCast_mul_of_dvd_natCast_pow_mul`,
`TauCeti.DeltaRing.IsDistinguished.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero` and
`TauCeti.DeltaRing.IsDistinguished.torsion'_powers_eq_torsionBy`). Indeed
`𝕎 S` is a `δ`-ring in which `ξ` is distinguished in the `δ`-ring sense
(`TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector`), `p` is a nonzerodivisor
(`WittVector.isRegular_natCast`), `𝕎 S` is `p`-adically complete
(`WittVector.isAdicCompleteIdealSpanP`), and `𝕎 S ⧸ (p)` is reduced, since `𝕎 S` is a perfect
`δ`-ring (`TauCeti.isPerfect_wittVector`, `TauCeti.DeltaRing.IsPerfect.isReduced_quotient`).

For a nonzero integral perfectoid ring `R`, the generators `ξ` of the kernel of Fontaine's map
`θ : 𝕎 R♭ → R` are distinguished (Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*,
Remark 3.11), and `θ` is surjective, so `R ≃ 𝕎 R♭ ⧸ (ξ)`. These results are the Witt-vector
input to the fact that the `p`-power torsion of an integral perfectoid ring is killed by `p`.

The hypothesis on `ξ₁` cannot be dropped: in `𝕎 𝔽₂ ⧸ (4)`, the class of `1` is killed by `4` but
not by `2`, and the first Witt coordinate of `4` is `0`.

## Main results

* `WittVector.IsDistinguished.p_dvd_of_p_sq_dvd_mul`: if `p ^ 2 ∣ ξ g`, then `p ∣ g`.
* `WittVector.IsDistinguished.mem_nonZeroDivisors`: distinguished elements are nonzerodivisors.
* `WittVector.IsDistinguished.dvd_p_mul_of_dvd_p_pow_mul`: if `ξ ∣ p ^ n f`, then `ξ ∣ p f`.
* `WittVector.IsDistinguished.p_mul_eq_zero_of_p_pow_mul_eq_zero`: in `𝕎 S ⧸ (ξ)`, if
  `p ^ n x = 0`, then `p x = 0`.
* `WittVector.IsDistinguished.torsion'_powers_eq_torsionBy`: the `p`-power torsion of
  `𝕎 S ⧸ (ξ)` is its `p`-torsion.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Topological Hochschild homology and integral p-adic Hodge
  theory*, Proposition 4.19(3) and its proof.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.10 and Remark 3.11.
* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.16.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.34.
-/

public section

namespace WittVector

open Ideal
open scoped nonZeroDivisors

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ξ : WittVector p S}

local notation "𝕎" => WittVector p

/-- `𝕎 S ⧸ (p)` is reduced, as the reduction of a perfect `δ`-ring. -/
private instance isReduced_quotient_span_p : IsReduced (𝕎 S ⧸ span {(p : 𝕎 S)}) :=
  TauCeti.isPerfect_wittVector.isReduced_quotient

namespace IsDistinguished

/-- A distinguished Witt vector is distinguished in the `δ`-ring `𝕎 S`. -/
private theorem deltaRing (hξ : ξ.IsDistinguished) : TauCeti.DeltaRing.IsDistinguished p ξ :=
  (TauCeti.DeltaRing.isDistinguished_iff_isDistinguished_wittVector ξ).2 hξ

/-- Over a perfect ring of characteristic `p`, let `ξ` be distinguished. If `p ^ 2` divides
`ξ g`, then `p` divides `g` (Bhatt–Morrow–Scholze, *Topological Hochschild homology and integral
p-adic Hodge theory*, proof of Proposition 4.19(3); Bhatt and Scholze, proof of Lemma 2.34). -/
theorem p_dvd_of_p_sq_dvd_mul (hξ : ξ.IsDistinguished) {g : 𝕎 S}
    (h : (p : 𝕎 S) ^ 2 ∣ ξ * g) : (p : 𝕎 S) ∣ g :=
  hξ.deltaRing.natCast_dvd_of_natCast_sq_dvd_mul h

/-- **Distinguished Witt vectors are nonzerodivisors.** Over a perfect ring `S` of characteristic
`p`, every distinguished `ξ : 𝕎 S` is a nonzerodivisor (Bhatt and Scholze, Lemma 2.34; Scholze,
*Étale cohomology of diamonds*, Lemma 3.16; Bhatt–Morrow–Scholze, *Integral p-adic Hodge
theory*, Lemma 3.10). This applies over perfect rings with zero divisors. -/
theorem mem_nonZeroDivisors (hξ : ξ.IsDistinguished) : ξ ∈ (𝕎 S)⁰ :=
  hξ.deltaRing.mem_nonZeroDivisors

/-- **`p`-power torsion modulo a distinguished element.** Over a perfect ring of characteristic
`p`, let `ξ` be distinguished. If `ξ` divides `p ^ n f`, then `ξ` divides `p f`
(Bhatt–Morrow–Scholze, *Topological Hochschild homology and integral p-adic Hodge theory*, proof of
Proposition 4.19(3); Bhatt and Scholze, Lemma 2.34). -/
theorem dvd_p_mul_of_dvd_p_pow_mul (hξ : ξ.IsDistinguished) {f : 𝕎 S} {n : ℕ}
    (h : ξ ∣ (p : 𝕎 S) ^ n * f) : ξ ∣ (p : 𝕎 S) * f :=
  hξ.deltaRing.dvd_natCast_mul_of_dvd_natCast_pow_mul isRegular_natCast h

/-- **The `p`-power torsion of `𝕎 S ⧸ (ξ)` is killed by `p`.** Over a perfect ring `S` of
characteristic `p`, let `ξ` be distinguished. If `p ^ n x = 0` in `𝕎 S ⧸ (ξ)`, then `p x = 0`
(Bhatt–Morrow–Scholze, *Topological Hochschild homology and integral p-adic Hodge theory*,
Proposition 4.19(3)). -/
theorem p_mul_eq_zero_of_p_pow_mul_eq_zero (hξ : ξ.IsDistinguished)
    {x : 𝕎 S ⧸ span {ξ}} {n : ℕ} (h : (p : 𝕎 S ⧸ span {ξ}) ^ n * x = 0) :
    (p : 𝕎 S ⧸ span {ξ}) * x = 0 :=
  hξ.deltaRing.natCast_mul_eq_zero_of_natCast_pow_mul_eq_zero isRegular_natCast h

/-- **The `p`-power torsion of `𝕎 S ⧸ (ξ)` is its `p`-torsion.** Over a perfect ring `S` of
characteristic `p`, let `ξ` be distinguished. The submodule of `𝕎 S ⧸ (ξ)` of elements killed by
some power of `p` is the submodule of elements killed by `p`. -/
theorem torsion'_powers_eq_torsionBy (hξ : ξ.IsDistinguished) :
    Submodule.torsion' (𝕎 S ⧸ span {ξ}) (𝕎 S ⧸ span {ξ})
        (Submonoid.powers (p : 𝕎 S ⧸ span {ξ})) =
      Submodule.torsionBy (𝕎 S ⧸ span {ξ}) (𝕎 S ⧸ span {ξ}) (p : 𝕎 S ⧸ span {ξ}) :=
  hξ.deltaRing.torsion'_powers_eq_torsionBy isRegular_natCast

end IsDistinguished

end WittVector
