/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.Basic

import Mathlib.Algebra.CharP.Algebra

/-!
# Reduction invariance of twisted pretilts

Let `R` be `I`-adically complete, where `I` contains `p ^ f` and `Q ≡ X ^ (p ^ f)` modulo `I`, and
let `J` be a further ideal of `R`. Reducing every coordinate modulo `J` sends a `Q`-compatible
system over `R` to a compatible system for the image of `Q` over `R ⧸ J`. If `R` is moreover
complete for `I ⊔ J` and `R ⧸ J` is complete for the image of `I` (as `R` is `I`-adically
complete, this says that `J` is closed in the `I`-adic topology), this reduction is a ring
isomorphism of twisted pretilts.

Both twisted pretilts carry the ring structure of the perfection of their residue rings `R ⧸ I` and
`(R ⧸ J) ⧸ I`, and the second residue ring is `R ⧸ (I ⊔ J)`. The isomorphism is therefore the
change of ideal `Perfection.quotientRingEquiv` for `I ≤ I ⊔ J`, read through these
identifications.

Completeness for `I ⊔ J` cannot be dropped. For `R = ℤ_[2]⟨T⟩` (the `2`-adic completion of
`ℤ_[2][T]`), `I = (2)`, `X ^ 2` as `Q` and `J = (T ^ 2 - T)`, both `R` and `R ⧸ J ≅ ℤ_[2] × ℤ_[2]`
are `2`-adically complete, but the twisted pretilt of `R` is the perfection `𝔽₂` of `𝔽₂[T]` while
that of `R ⧸ J` is `𝔽₂ × 𝔽₂`.

## Main definitions

* `TauCeti.TwistedPreTilt.quotientEquiv J`: the reduction isomorphism modulo `J`.

## Main results

* `TauCeti.TwistedPreTilt.bijective_map_quotientMk`: coordinatewise reduction modulo `J` is
  bijective.
* `TauCeti.TwistedPreTilt.coeff_quotientEquiv`: the isomorphism reduces every coordinate.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge `p`-adique*,
  Astérisque 406 (2018), Proposition 2.1.2, Lemma 2.1.3 and Remark 2.1.5.
-/

public section

namespace TauCeti

open Polynomial

namespace TwistedPreTilt

variable {R : Type*} [CommRing R] {I J : Ideal R} {p f : ℕ} {Q : R[X]}

/-- If `Q ≡ X ^ (p ^ f)` modulo `I`, then the image of `Q` over `R ⧸ J` is congruent to
`X ^ (p ^ f)` modulo the image of `I`. -/
instance instFactMapQuotientMk [hQ : Fact (Q.map (Ideal.Quotient.mk I) = X ^ (p ^ f))] :
    Fact ((Q.map (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk (I.map (Ideal.Quotient.mk J))) =
      X ^ (p ^ f)) :=
  ⟨by rw [Polynomial.map_map, ← Ideal.quotientMap_comp_mk Ideal.le_comap_map,
    ← Polynomial.map_map, hQ.out, Polynomial.map_pow, Polynomial.map_X]⟩

variable [Fact p.Prime] [Fact (f ≠ 0)] [CharP (R ⧸ I) p] [IsAdicComplete I R]
  [Fact (Q.map (Ideal.Quotient.mk I) = X ^ (p ^ f))]
  [CharP ((R ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) p]
  [IsAdicComplete (I.map (Ideal.Quotient.mk J)) (R ⧸ J)]

local notation "T" => TwistedPreTilt I p f Q
local notation "T'" =>
  TwistedPreTilt (I.map (Ideal.Quotient.mk J)) p f (Q.map (Ideal.Quotient.mk J))

/-- **Reduction invariance.** If `R` is complete for `I ⊔ J` and `R ⧸ J` is complete for the
image of `I`, reducing every coordinate modulo `J` is a bijection from the twisted pretilt of `R`
to that of `R ⧸ J`. -/
theorem bijective_map_quotientMk [IsAdicComplete (I ⊔ J) R] :
    Function.Bijective
      (map (P := Q.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) Ideal.le_comap_map :
        T → T') := by
  set e := DoubleQuot.quotQuotEquivQuotSup J I
  set g := Ideal.quotientMap (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J)
    Ideal.le_comap_map
  have : IsAdicComplete (J ⊔ I) R := sup_comm I J ▸ inferInstance
  have : CharP (R ⧸ (J ⊔ I)) p := charP_of_injective_ringHom e.injective p
  have hle : I ≤ J ⊔ I := le_sup_right
  -- On residue perfections, `g` followed by `e` is the change of ideal for `I ≤ J ⊔ I`.
  have key (z : Perfection (R ⧸ I) p) : Perfection.map p e.toRingHom (Perfection.map p g z) =
      Perfection.quotientRingEquiv p hle z :=
    Perfection.ext fun n ↦ by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n z)
      simp only [Perfection.coeff_map, Perfection.coeff_quotientRingEquiv,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← hx, g, e, Ideal.quotientMap_mk,
        Ideal.Quotient.factor_mk]
      exact DoubleQuot.quotQuotEquivQuotSup_quotQuotMk J I x
  have he : Function.Injective (Perfection.map p e.toRingHom) := fun a b h ↦
    Perfection.ext fun n ↦ e.injective <| by
      simpa only [Perfection.coeff_map, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
        congrArg (Perfection.coeff _ p n) h
  have hg : Function.Bijective (Perfection.map p g) := by
    refine ⟨fun a b h ↦ (Perfection.quotientRingEquiv p hle).injective ?_, fun z ↦ ?_⟩
    · rw [← key, ← key, h]
    · obtain ⟨w, hw⟩ := (Perfection.quotientRingEquiv p hle).surjective
        (Perfection.map p e.toRingHom z)
      exact ⟨w, he (by rw [key, hw])⟩
  have hmap : ⇑(map (P := Q.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J)
      Ideal.le_comap_map : T →+* T') =
      equivPerfection.symm ∘ Perfection.map p g ∘ equivPerfection := by
    funext x
    rw [Function.comp_apply, Function.comp_apply,
      ← equivPerfection_map (P := Q.map (Ideal.Quotient.mk J)), RingEquiv.symm_apply_apply]
  rw [hmap]
  exact equivPerfection.symm.bijective.comp (hg.comp equivPerfection.bijective)

variable (J) in
/-- **Reduction modulo a closed ideal.** If `R` is complete for `I ⊔ J` and `R ⧸ J` is complete
for the image of `I`, coordinatewise reduction modulo `J` is a ring isomorphism from the twisted
pretilt of `R` for `Q` to that of `R ⧸ J` for the image of `Q`. -/
noncomputable def quotientEquiv [IsAdicComplete (I ⊔ J) R] : T ≃+* T' :=
  RingEquiv.ofBijective _ bijective_map_quotientMk

/-- The reduction isomorphism reduces every coordinate modulo `J`. -/
@[simp]
theorem coeff_quotientEquiv [IsAdicComplete (I ⊔ J) R] (x : T) (n : ℕ) :
    (quotientEquiv J x : T').coeff n = Ideal.Quotient.mk J (x.coeff n) :=
  coeff_map _ _ rfl x n

/-- The inverse reduction isomorphism lifts every coordinate from `R ⧸ J` to `R`. -/
@[simp]
theorem mk_coeff_quotientEquiv_symm [IsAdicComplete (I ⊔ J) R] (y : T') (n : ℕ) :
    Ideal.Quotient.mk J (((quotientEquiv J).symm y : T).coeff n) = y.coeff n := by
  rw [← coeff_quotientEquiv, RingEquiv.apply_symm_apply]

end TwistedPreTilt

end TauCeti
