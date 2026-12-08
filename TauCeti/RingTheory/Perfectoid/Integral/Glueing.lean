/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Quotient.Pullback
public import TauCeti.RingTheory.Perfectoid.Integral.Pullback
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced

import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfectoid.Integral.RadicalQuotient

/-!
# Glueing an integral perfectoid ring along a reduced quotient

If `A` is integral perfectoid and `p ∈ √I`, the reduced quotient `A ⧸ √I` is perfect. For an
integral perfectoid ring `B` with a map to that quotient, the fibre product `A ×_{A ⧸ √I} B` is
therefore integral perfectoid (`IsIntegralPerfectoid.pullback_quotient_radical`). In particular,
one can take `I = (ϖ)` for a divisor `ϖ` of `p`, and `B` a perfect ring of characteristic `p`.

Conversely, every integral perfectoid ring `A` is glued in this way from a `ϖ`-torsion-free one
and a perfect one. Let `A` be `ϖ`-adically complete with `ϖ ^ p ∣ p`, and let
`A_tf = A ⧸ A[ϖ^∞]` be its `ϖ`-torsion-free quotient, which is integral perfectoid
(`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsion'_powers`). Then

```text
A ≃ A_tf ×_{(A_tf ⧸ ϖ)_red} (A ⧸ ϖ)_red
```

(`IsIntegralPerfectoid.quotientTorsion'PullbackEquiv`), where `(B ⧸ ϖ)_red = B ⧸ √(ϖ)`. The two
facts behind it are the following.

* **`A[ϖ^∞] ∩ √(ϖ) = 0`.** This holds in every reduced ring
  (`Submodule.torsion'_powers_inf_radical_span_singleton_eq_bot`), and integral perfectoid rings
  are reduced.
* **`A[ϖ^∞] + √(ϖ)` is radical** (`IsIntegralPerfectoid.isRadical_radical_sup_torsion'_powers`),
  so it is the preimage of `√(ϖ)` from `A_tf`. If `y ^ p = r + w` with `r ∈ √(ϖ)` and `ϖ w = 0`,
  write `w = v ^ p` with `ϖ v = 0` (`IsIntegralPerfectoid.exists_pow_eq_of_mul_eq_zero`). As `p`
  kills `v`, `(y - v) ^ p = y ^ p - v ^ p = r`, so `y - v ∈ √(ϖ)` and `y ∈ A[ϖ^∞] + √(ϖ)`.

The first fact makes `A → A_tf × A ⧸ √(ϖ)` injective, and the second makes it onto the fibre
product (`RingHom.quotientPullbackEquiv`).

## Main results

* `TauCeti.Perfectoid.IsIntegralPerfectoid.pullback_quotient_radical`: glueing integral perfectoid
  rings along a reduced quotient containing `p` gives an integral perfectoid ring.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.isRadical_radical_sup_torsion'_powers`: the ideal
  `√(ϖ) + A[ϖ^∞]` is radical.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.comap_radical_span_singleton_mk_torsion'_powers`: the
  preimage in `A` of `√(ϖ)` from `A_tf` is `√(ϖ) + A[ϖ^∞]`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.quotientTorsion'PullbackEquiv`: the decomposition
  `A ≃ A_tf ×_{(A_tf ⧸ ϖ)_red} (A ⧸ ϖ)_red`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.1.3 and Example 2.1.5.
-/

public section

open Ideal

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
  [IsIntegralPerfectoid p A] [IsIntegralPerfectoid p B]

/-- Glueing an integral perfectoid ring `A` to an integral perfectoid ring `B` along the reduced
quotient `A ⧸ √I` gives an integral perfectoid ring when `p ∈ √I`. -/
theorem pullback_quotient_radical {I : Ideal A} (hpI : (p : A) ∈ I.radical)
    (g : B →+* A ⧸ I.radical) : IsIntegralPerfectoid p ((Ideal.Quotient.mk I.radical).pullback g) :=
  have : IsIntegralPerfectoid p (A ⧸ I.radical) := isIntegralPerfectoid_quotient_radical_of_mem hpI
  pullback Ideal.Quotient.mk_surjective g

/-! ### The torsion-free decomposition -/

variable {ϖ : A}

/-- In an integral perfectoid ring `A` that is `ϖ`-adically complete with `ϖ ^ p ∣ p`, the sum
`√(ϖ) + A[ϖ^∞]` of the radical of `ϖ` and the `ϖ`-power torsion is a radical ideal. Equivalently
(`comap_radical_span_singleton_mk_torsion'_powers`), it is the preimage of `√(ϖ)` from the
`ϖ`-torsion-free quotient `A ⧸ A[ϖ^∞]`. -/
theorem isRadical_radical_sup_torsion'_powers (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    ((span {ϖ}).radical ⊔ Submodule.torsion' A A (Submonoid.powers ϖ)).IsRadical := by
  have := isReduced p (A := A)
  rw [Submodule.torsion'_powers_eq_torsionBy_of_isReduced,
    Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt]
  intro y hy
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim y 0 ▸ zero_mem _
  have : Fact ¬IsUnit (p : A) := ⟨not_isUnit_natCast⟩
  obtain ⟨r, hr, w, hw, hrw⟩ := Submodule.mem_sup.mp hy
  -- Write the `ϖ`-torsion part `w` of `y ^ p` as `v ^ p` with `ϖ v = 0`.
  obtain ⟨t, -, ht⟩ := exists_associated_untilt hϖ
  have hϖp : ϖ ∣ (p : A) := (dvd_pow_self ϖ hp.out.ne_zero).trans hϖ
  obtain ⟨v, hv, rfl⟩ :=
    exists_pow_eq_of_mul_eq_zero ht.symm hϖp (Submodule.mem_torsionBy_self_iff.mp hw)
  have hpv : (p : A) * v = 0 := by
    obtain ⟨d, hd⟩ := hϖp
    rw [hd, mul_right_comm, hv, zero_mul]
  -- As `p` kills `v`, `(y - v) ^ p = y ^ p - v ^ p = r` lies in `√(ϖ)`.
  have hyv : y - v ∈ (span {ϖ}).radical := mem_radical_of_pow_mem (m := p) <| by
    rwa [sub_pow_eq_pow_sub_pow_of_natCast_mul_eq_zero hp.out hpv, ← hrw, add_sub_cancel_right]
  rw [← sub_add_cancel y v]
  exact Submodule.add_mem_sup hyv (Submodule.mem_torsionBy_self_iff.mpr hv)

/-- In an integral perfectoid ring `A` that is `ϖ`-adically complete with `ϖ ^ p ∣ p`, the preimage
of `√(ϖ)` under the quotient map `A → A ⧸ A[ϖ^∞]` is `√(ϖ) + A[ϖ^∞]`. Thus the reduced special fibre
`(A ⧸ A[ϖ^∞]) ⧸ √(ϖ)` of the `ϖ`-torsion-free quotient is `A ⧸ (√(ϖ) + A[ϖ^∞])`. -/
theorem comap_radical_span_singleton_mk_torsion'_powers (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    (span {Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)) ϖ}).radical.comap
        (Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ))) =
      (span {ϖ}).radical ⊔ Submodule.torsion' A A (Submonoid.powers ϖ) := by
  set T := Submodule.torsion' A A (Submonoid.powers ϖ)
  have hcomap : (span {Ideal.Quotient.mk T ϖ}).comap (Ideal.Quotient.mk T) = span {ϖ} ⊔ T := by
    rw [← Set.image_singleton, ← map_span, comap_map_of_surjective _ Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, mk_ker]
  rw [comap_radical, hcomap]
  refine le_antisymm ?_ (sup_le (radical_mono le_sup_left) (le_sup_right.trans le_radical))
  exact (radical_mono (sup_le_sup_right le_radical T)).trans
    (isRadical_radical_sup_torsion'_powers hϖ)

variable (p) in
/-- **The torsion-free decomposition of an integral perfectoid ring** (Česnavičius–Scholze,
*Purity for flat cohomology*, §2.1.3). Let `A` be integral perfectoid and `ϖ`-adically complete
with `ϖ ^ p ∣ p`, and let `A_tf = A ⧸ A[ϖ^∞]` be its `ϖ`-torsion-free quotient. Then
`a ↦ ([a], [a])` identifies `A` with the fibre product `A_tf ×_{A_tf ⧸ √(ϖ)} A ⧸ √(ϖ)` of the
`ϖ`-torsion-free quotient and the reduced special fibre `(A ⧸ ϖ)_red`, over the reduced special
fibre `(A_tf ⧸ ϖ)_red` of `A_tf`. -/
noncomputable def quotientTorsion'PullbackEquiv (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] :
    A ≃+* (Ideal.Quotient.mk
        (span {Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)) ϖ}).radical).pullback
      (quotientMap _ (Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)))
        ((comap_radical_span_singleton_mk_torsion'_powers hϖ).symm ▸ le_sup_left)) :=
  RingHom.quotientPullbackEquiv _ _ _
    (by
      have := isReduced p (A := A)
      rw [mk_ker, Submodule.torsion'_powers_inf_radical_span_singleton_eq_bot])
    (by
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp
        ((comap_radical_span_singleton_mk_torsion'_powers hϖ).le hx)
      exact ⟨r, hr, Ideal.Quotient.eq.mpr (by rw [sub_add_cancel_left]; exact neg_mem hw)⟩)

/-- The class in `A ⧸ A[ϖ^∞]` of the preimage of a point of the fibre product under
`quotientTorsion'PullbackEquiv` is its first coordinate. -/
@[simp]
theorem mk_quotientTorsion'PullbackEquiv_symm_torsion' (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] (x) :
    Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ))
        ((quotientTorsion'PullbackEquiv p hϖ).symm x) =
      (x : (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) × (A ⧸ (span {ϖ}).radical)).1 :=
  RingHom.apply_quotientPullbackEquiv_symm _ _ x

/-- The class in `A ⧸ √(ϖ)` of the preimage of a point of the fibre product under
`quotientTorsion'PullbackEquiv` is its second coordinate. -/
@[simp]
theorem mk_quotientTorsion'PullbackEquiv_symm_radical (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] (x) :
    Ideal.Quotient.mk (span {ϖ}).radical ((quotientTorsion'PullbackEquiv p hϖ).symm x) =
      (x : (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) × (A ⧸ (span {ϖ}).radical)).2 :=
  RingHom.mk_quotientPullbackEquiv_symm _ _ x

/-- `quotientTorsion'PullbackEquiv` sends `a` to its classes in `A ⧸ A[ϖ^∞]` and `A ⧸ √(ϖ)`. -/
@[simp]
theorem coe_quotientTorsion'PullbackEquiv_apply (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A] (a : A) :
    (quotientTorsion'PullbackEquiv p hϖ a :
        (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) × (A ⧸ (span {ϖ}).radical)) =
      (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a) := by
  set e := quotientTorsion'PullbackEquiv p hϖ
  have h₁ := mk_quotientTorsion'PullbackEquiv_symm_torsion' hϖ (e a)
  have h₂ := mk_quotientTorsion'PullbackEquiv_symm_radical hϖ (e a)
  rw [RingEquiv.symm_apply_apply] at h₁ h₂
  exact Prod.ext h₁.symm h₂.symm

end TauCeti.Perfectoid.IsIntegralPerfectoid
