/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Map
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced

import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Perfect.Basic

/-!
# The tilt of the torsion-free quotient

Let `A` be an integral perfectoid ring that is `ϖ`-adically complete with `ϖ ^ p ∣ p`, and let
`A_tf = A ⧸ A[ϖ^∞]` be its `ϖ`-torsion-free quotient, which is again integral perfectoid
(`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsion'_powers`). Let `t` be an element of the
tilt `A♭ = PreTilt A p` whose sharp `t♯` is a unit multiple of `ϖ`; such `t` exist by
`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt`. This file identifies the tilt
of `A_tf` with the `t`-torsion-free quotient of the tilt of `A`:

```text
A♭ ⧸ A♭[t^∞] ≃ (A ⧸ A[ϖ^∞])♭.
```

The kernel of `A♭ → (A ⧸ A[ϖ^∞])♭` is `A♭[t^∞]` for every reduced `p`-adically complete ring `A` in
which `p` stays a nonunit modulo `A[ϖ^∞]`, and every `t : A♭` with `t♯` associated to `ϖ`. Only
surjectivity uses that `A` is integral perfectoid.

## Main definitions

* `PreTilt.quotientTorsion'Equiv`: the ring isomorphism `A♭ ⧸ A♭[t^∞] ≃+* (A ⧸ A[ϖ^∞])♭`.

## Main results

* `PreTilt.ker_map_mk_torsion'_powers`: the kernel of `A♭ → (A ⧸ A[ϖ^∞])♭` is `A♭[t^∞]`.
* `PreTilt.torsion'_powers_le_comap_map`: the tilt of a ring homomorphism that maps `A[ϖ^∞]` into
  `A'[ϖ'^∞]` maps `A♭[t^∞]` into `A'♭[t'^∞]`.
* `PreTilt.quotientTorsion'Equiv_mk` and `PreTilt.quotientTorsion'Equiv_symm_map_mk`: the
  isomorphism and its inverse are induced by the tilt of the projection `A → A ⧸ A[ϖ^∞]`.
* `PreTilt.quotientTorsion'Equiv_quotientMap`: the isomorphism is natural in `A`.

## References

* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.1.3.
-/

public section

open Ideal TauCeti.Perfectoid

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  {t : PreTilt A p} {ϖ : A}

/-- **The kernel of the tilted projection to the torsion-free quotient.** Let `A` be a reduced
`p`-adically complete ring, and let `t : A♭` have sharp `t♯` associated to `ϖ`. If `p` is not a
unit in `A ⧸ A[ϖ^∞]`, the kernel of the map of tilts `A♭ → (A ⧸ A[ϖ^∞])♭` is the ideal `A♭[t^∞]`
of elements killed by a power of `t`. -/
theorem ker_map_mk_torsion'_powers [IsReduced A] [IsAdicComplete (span {(p : A)}) A]
    (ht : Associated t.untilt ϖ)
    [Fact ¬IsUnit (p : A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ))] :
    RingHom.ker (map p (Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)))) =
      Submodule.torsion' (PreTilt A p) (PreTilt A p) (Submonoid.powers t) := by
  have : IsReduced (PreTilt A p) := TauCeti.isReduced_of_perfectRing _ p
  have hT := Submodule.torsion'_powers_eq_torsionBy_of_isReduced ϖ
  -- Multiplication by `ϖ` embeds `A ⧸ A[ϖ^∞]` in `A`, so the quotient is `p`-adically separated.
  have hker : Submodule.torsion' A A (Submonoid.powers ϖ) =
      LinearMap.ker (LinearMap.lsmul A A ϖ) := by
    ext x
    rw [hT, Submodule.mem_torsionBy_iff, LinearMap.mem_ker, LinearMap.lsmul_apply]
  have : IsHausdorff (span {(p : A)}) (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) :=
    .of_injective _ (Submodule.liftQ _ _ hker.le) (LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot _ _ _ hker.ge))
  have := (IsHausdorff.span_natCast_iff
    (S := A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) p).mp this
  -- The sharp of `y` vanishes in the quotient exactly when `t` kills `y`.
  have key (y : PreTilt A p) :
      Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)) y.untilt = 0 ↔
        t * y = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, hT, Submodule.mem_torsionBy_self_iff,
      ← untilt_eq_zero_iff, map_mul]
    exact (ht.mul_right y.untilt).eq_zero_iff.symm
  ext x
  rw [Submodule.torsion'_powers_eq_torsionBy_of_isReduced t,
    Submodule.mem_torsionBy_self_iff, RingHom.mem_ker]
  refine ⟨fun hx ↦ (key x).mp ?_, fun hx ↦ ext fun n ↦ ?_⟩
  · simpa using apply_untilt_eq_of_map_eq (v := (0 : PreTilt A p))
      (g := Ideal.Quotient.mk (Submodule.torsion' A A (Submonoid.powers ϖ)))
      (hx.trans (map_zero _).symm)
  · -- `t` also kills the `p ^ n`-th root of `x`, because the tilt is reduced.
    have hn := (key ((frobeniusEquiv (PreTilt A p) p).symm^[n] x)).mpr <|
      TauCeti.mul_eq_zero_of_mul_pow_eq_zero (k := p ^ n) <| by
        rw [iterate_frobeniusEquiv_symm_pow_p_pow, hx]
    simp only [coeff_map, coeff_eq_mk_untilt_iterate, ModP.map_mk, hn, map_zero]

/-- Let `t : A♭` and `t' : A'♭` have sharps associated to `ϖ` and `ϖ'`. If a ring homomorphism
`f : A →+* A'` maps `A[ϖ^∞]` into `A'[ϖ'^∞]`, then its tilt maps `A♭[t^∞]` into `A'♭[t'^∞]`. -/
theorem torsion'_powers_le_comap_map [IsReduced A] [IsAdicComplete (span {(p : A)}) A]
    {A' : Type*} [CommRing A'] [Fact ¬IsUnit (p : A')] [IsReduced A']
    [IsAdicComplete (span {(p : A')}) A'] {t' : PreTilt A' p} {ϖ' : A'}
    (ht : Associated t.untilt ϖ) (ht' : Associated t'.untilt ϖ')
    [Fact ¬IsUnit (p : A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ))]
    [Fact ¬IsUnit (p : A' ⧸ Submodule.torsion' A' A' (Submonoid.powers ϖ'))] {f : A →+* A'}
    (hf : Submodule.torsion' A A (Submonoid.powers ϖ) ≤
      Ideal.comap f (Submodule.torsion' A' A' (Submonoid.powers ϖ'))) :
    Submodule.torsion' (PreTilt A p) (PreTilt A p) (Submonoid.powers t) ≤
      Ideal.comap (map p f)
        (Submodule.torsion' (PreTilt A' p) (PreTilt A' p) (Submonoid.powers t')) := by
  intro x hx
  rw [← ker_map_mk_torsion'_powers ht, RingHom.mem_ker] at hx
  rw [Ideal.mem_comap, ← ker_map_mk_torsion'_powers ht', RingHom.mem_ker, ← RingHom.comp_apply,
    ← map_comp, ← quotientMap_comp_mk hf, map_comp, RingHom.comp_apply, hx, map_zero]

variable [IsIntegralPerfectoid p A]

/-- **The tilt of the torsion-free quotient** (Česnavičius–Scholze, *Purity for flat cohomology*,
§2.1.3). Let `A` be integral perfectoid and `ϖ`-adically complete with `ϖ ^ p ∣ p`, and let
`t : A♭` have sharp `t♯` associated to `ϖ`. If `p` is not a unit in `A ⧸ A[ϖ^∞]`, the projection
`A → A ⧸ A[ϖ^∞]` induces a ring isomorphism `A♭ ⧸ A♭[t^∞] ≃+* (A ⧸ A[ϖ^∞])♭`. -/
noncomputable def quotientTorsion'Equiv (ht : Associated t.untilt ϖ) (hϖ : ϖ ^ p ∣ (p : A))
    [IsAdicComplete (span {ϖ}) A]
    [Fact ¬IsUnit (p : A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ))] :
    PreTilt A p ⧸ Submodule.torsion' (PreTilt A p) (PreTilt A p) (Submonoid.powers t) ≃+*
      PreTilt (A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ)) p :=
  have := IsIntegralPerfectoid.isReduced p (A := A)
  have := isIntegralPerfectoid_quotient_torsion'_powers hϖ
  (quotEquivOfEq (ker_map_mk_torsion'_powers ht).symm).trans
    (RingHom.quotientKerEquivOfSurjective (map_surjective Ideal.Quotient.mk_surjective))

section

variable (ht : Associated t.untilt ϖ) (hϖ : ϖ ^ p ∣ (p : A)) [IsAdicComplete (span {ϖ}) A]
  [Fact ¬IsUnit (p : A ⧸ Submodule.torsion' A A (Submonoid.powers ϖ))]

/-- `PreTilt.quotientTorsion'Equiv` sends the class of `x : A♭` to the image of `x` under the tilt
of the projection `A → A ⧸ A[ϖ^∞]`. -/
@[simp]
theorem quotientTorsion'Equiv_mk (x : PreTilt A p) :
    quotientTorsion'Equiv ht hϖ (Ideal.Quotient.mk _ x) = map p (Ideal.Quotient.mk _) x := by
  rw [quotientTorsion'Equiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- The inverse of `PreTilt.quotientTorsion'Equiv` sends the image of `x : A♭` under the tilt of
the projection `A → A ⧸ A[ϖ^∞]` to the class of `x`. -/
@[simp]
theorem quotientTorsion'Equiv_symm_map_mk (x : PreTilt A p) :
    (quotientTorsion'Equiv ht hϖ).symm (map p (Ideal.Quotient.mk _) x) =
      Ideal.Quotient.mk _ x := by
  rw [RingEquiv.symm_apply_eq, quotientTorsion'Equiv_mk]

/-- **Naturality of `PreTilt.quotientTorsion'Equiv`.** Let `f : A →+* A'` map `A[ϖ^∞]` into
`A'[ϖ'^∞]`; for `ϖ' = f ϖ` this holds by `RingHom.mapsTo_torsion'_powers`. Then the isomorphisms for
`A` and `A'` are compatible with the maps induced by `f` on the quotients. -/
theorem quotientTorsion'Equiv_quotientMap {A' : Type*} [CommRing A'] [Fact ¬IsUnit (p : A')]
    [IsIntegralPerfectoid p A'] {t' : PreTilt A' p} {ϖ' : A'} (ht' : Associated t'.untilt ϖ')
    (hϖ' : ϖ' ^ p ∣ (p : A')) [IsAdicComplete (span {ϖ'}) A']
    [Fact ¬IsUnit (p : A' ⧸ Submodule.torsion' A' A' (Submonoid.powers ϖ'))] (f : A →+* A')
    (hf : Submodule.torsion' A A (Submonoid.powers ϖ) ≤
      Ideal.comap f (Submodule.torsion' A' A' (Submonoid.powers ϖ')))
    (x : PreTilt A p ⧸ Submodule.torsion' (PreTilt A p) (PreTilt A p) (Submonoid.powers t)) :
    quotientTorsion'Equiv ht' hϖ' (quotientMap _ (map p f)
        (have := IsIntegralPerfectoid.isReduced p (A := A)
        have := IsIntegralPerfectoid.isReduced p (A := A')
        torsion'_powers_le_comap_map ht ht' hf) x) =
      map p (quotientMap _ f hf) (quotientTorsion'Equiv ht hϖ x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientMap_mk, quotientTorsion'Equiv_mk, quotientTorsion'Equiv_mk]
  simp only [← RingHom.comp_apply, ← map_comp, quotientMap_comp_mk]

end

end PreTilt
