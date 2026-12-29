/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Map
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced
public import TauCeti.RingTheory.Perfectoid.PreTilt.Torsion

/-!
# The tilt of the torsion-free quotient

Let `A` be an integral perfectoid ring that is `ϖ`-adically complete with `ϖ ^ p ∣ p`, and let
`A_tf = A ⧸ A[ϖ^∞]` be its `ϖ`-torsion-free quotient, which is again integral perfectoid
(`TauCeti.Perfectoid.isIntegralPerfectoid_quotient_torsion'_powers`). Let `t` be an element of the
tilt `A♭ = PreTilt A p` whose sharp `t♯` is a unit multiple of `ϖ`; such `t` exist by
`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt`. Assume that `p` is not a unit in
`A_tf`; this can fail, for example `A_tf = 0` for `A = 𝔽ₚ` and `ϖ = 0`. This file identifies the
tilt of `A_tf` with the `t`-torsion-free quotient of the tilt of `A`:

```text
A♭ ⧸ A♭[t^∞] ≃ (A ⧸ A[ϖ^∞])♭.
```

The kernel of `A♭ → (A ⧸ A[ϖ^∞])♭` is computed in `TauCeti.RingTheory.Perfectoid.PreTilt.Torsion`
for reduced `p`-adically complete rings. It therefore needs from `A` only that it is reduced and
`p`-adically complete, as every integral perfectoid ring is. Surjectivity uses that both `A` and
`A ⧸ A[ϖ^∞]` are integral perfectoid (`PreTilt.map_surjective`).

## Main definitions

* `PreTilt.quotientTorsion'Equiv`: the ring isomorphism `A♭ ⧸ A♭[t^∞] ≃+* (A ⧸ A[ϖ^∞])♭`.

## Main results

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
        (have := IsIntegralPerfectoid.isReduced p (A := A')
        torsion'_powers_le_comap_map ht ht' hf) x) =
      map p (quotientMap _ f hf) (quotientTorsion'Equiv ht hϖ x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientMap_mk, quotientTorsion'Equiv_mk, quotientTorsion'Equiv_mk]
  simp only [← RingHom.comp_apply, ← map_comp, quotientMap_comp_mk]

end

end PreTilt
