/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Perfectoid.PreTilt.Twisted.Basic

import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.Perfection.MapEquiv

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

The change of ideal itself is recorded for any ideals `I ≤ J` for which `R` is complete and such
that `R ⧸ I` and `R ⧸ J` have characteristic `p`, as an isomorphism from the twisted pretilt of `R`
for `I` to the one for `J` (`TauCeti.TwistedPreTilt.changeIdeal`). The two may use different
polynomials and different exponents `f`.

Completeness for `I ⊔ J` cannot be dropped. For `R = ℤ_[2]⟨T⟩` (the `2`-adic completion of
`ℤ_[2][T]`), `I = (2)`, `X ^ 2` as `Q` and `J = (T ^ 2 - T)`, both `R` and `R ⧸ J ≅ ℤ_[2] × ℤ_[2]`
are `2`-adically complete, but the twisted pretilt of `R` is the perfection `𝔽₂` of `𝔽₂[T]` while
that of `R ⧸ J` is `𝔽₂ × 𝔽₂`.

## Main definitions

* `TauCeti.TwistedPreTilt.quotientEquiv J`: the reduction isomorphism modulo `J`.
* `TauCeti.TwistedPreTilt.changeIdeal`: the isomorphism between the twisted pretilts of `R` for two
  ideals `I ≤ J`.

## Main results

* `TauCeti.TwistedPreTilt.map_quotientMk_bijective`: coordinatewise reduction modulo `J` is
  bijective.
* `TauCeti.TwistedPreTilt.coeff_quotientEquiv`: the isomorphism reduces every coordinate.
* `TauCeti.TwistedPreTilt.mk_coeff_changeIdeal`, `TauCeti.TwistedPreTilt.changeIdeal_map`: the
  coordinates of the change of ideal modulo `J`, and its naturality in `R`.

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

section ChangeIdeal

variable [Fact p.Prime] [Fact (f ≠ 0)] [CharP (R ⧸ I) p] [IsAdicComplete I R]
  [Fact (Q.map (Ideal.Quotient.mk I) = X ^ (p ^ f))]
  {f' : ℕ} {P : R[X]} [Fact (f' ≠ 0)] [CharP (R ⧸ J) p] [IsAdicComplete J R]
  [Fact (P.map (Ideal.Quotient.mk J) = X ^ (p ^ f'))]

/-- **Change of the ideal.** If `R` is complete for two ideals `I ≤ J` whose quotients have
characteristic `p`, the twisted pretilts of `R` for `I` and for `J` are canonically isomorphic, for
any polynomials `Q ≡ X ^ (p ^ f)` modulo `I` and `P ≡ X ^ (p ^ f')` modulo `J`. The exponents
`f` and `f'` are independent, since both rings are identified with the perfection of `R ⧸ J`. -/
noncomputable def changeIdeal (h : I ≤ J) : TwistedPreTilt I p f Q ≃+* TwistedPreTilt J p f' P :=
  equivPerfection.trans ((Perfection.quotientRingEquiv p h).trans equivPerfection.symm)

/-- On the residue perfections, the change of ideal is `Perfection.quotientRingEquiv`. -/
@[simp]
theorem equivPerfection_changeIdeal (h : I ≤ J) (x : TwistedPreTilt I p f Q) :
    equivPerfection (changeIdeal (P := P) (f' := f') h x) =
      Perfection.quotientRingEquiv p h (equivPerfection x) := by
  simp [changeIdeal]

/-- If `f' = m * f`, the `n`-th coordinate of the image of `x` reduces modulo `J` to the
`n * m`-th coordinate of `x`. -/
theorem mk_coeff_changeIdeal (h : I ≤ J) {m : ℕ} (hf : f' = m * f)
    (x : TwistedPreTilt I p f Q) (n : ℕ) :
    Ideal.Quotient.mk J ((changeIdeal h x : TwistedPreTilt J p f' P).coeff n) =
      Ideal.Quotient.mk J (x.coeff (n * m)) := by
  rw [← coeff_equivPerfection, equivPerfection_changeIdeal, Perfection.coeff_quotientRingEquiv,
    hf, ← mul_assoc, coeff_equivPerfection, Ideal.Quotient.factor_mk]

/-- The change of ideal preserves the zeroth coordinate modulo `J`. -/
@[simp]
theorem mk_coeff_zero_changeIdeal (h : I ≤ J) (x : TwistedPreTilt I p f Q) :
    Ideal.Quotient.mk J ((changeIdeal h x : TwistedPreTilt J p f' P).coeff 0) =
      Ideal.Quotient.mk J (x.coeff 0) := by
  have hx := congrArg (Ideal.Quotient.factor h) (coeff_equivPerfection x 0)
  rw [← coeff_equivPerfection, equivPerfection_changeIdeal, Perfection.coeff_quotientRingEquiv]
  simpa using hx

/-- If `f' = m * f`, the `n * m`-th coordinate of the preimage of `x` reduces modulo `J` to the
`n`-th coordinate of `x`. -/
theorem mk_coeff_changeIdeal_symm (h : I ≤ J) {m : ℕ} (hf : f' = m * f)
    (x : TwistedPreTilt J p f' P) (n : ℕ) :
    Ideal.Quotient.mk J (((changeIdeal h).symm x : TwistedPreTilt I p f Q).coeff (n * m)) =
      Ideal.Quotient.mk J (x.coeff n) := by
  rw [← mk_coeff_changeIdeal (P := P) h hf, RingEquiv.apply_symm_apply]

/-- The inverse of the change of ideal preserves the zeroth coordinate modulo `J`. -/
@[simp]
theorem mk_coeff_zero_changeIdeal_symm (h : I ≤ J) (x : TwistedPreTilt J p f' P) :
    Ideal.Quotient.mk J (((changeIdeal h).symm x : TwistedPreTilt I p f Q).coeff 0) =
      Ideal.Quotient.mk J (x.coeff 0) := by
  rw [← mk_coeff_zero_changeIdeal (P := P) (f' := f') h, RingEquiv.apply_symm_apply]

/-- For the ideal `I` itself, the change of ideal is the change of polynomial. In particular it is
the identity for the same polynomial, by `changePolynomial_refl`. -/
@[simp]
theorem changeIdeal_le_rfl {P' : R[X]} [Fact (P'.map (Ideal.Quotient.mk I) = X ^ (p ^ f))]
    (x : TwistedPreTilt I p f Q) : changeIdeal (P := P') (f' := f) le_rfl x = changePolynomial x :=
  equivPerfection.injective <| Perfection.ext fun n ↦ by simp

/-- The change of ideal is transitive. -/
@[simp]
theorem changeIdeal_changeIdeal {K : Ideal R} {f'' : ℕ} {P' : R[X]} [Fact (f'' ≠ 0)]
    [CharP (R ⧸ K) p] [IsAdicComplete K R] [Fact (P'.map (Ideal.Quotient.mk K) = X ^ (p ^ f''))]
    (h : I ≤ J) (h' : J ≤ K) (x : TwistedPreTilt I p f Q) :
    changeIdeal (P := P') (f' := f'') h' (changeIdeal (P := P) (f' := f') h x) =
      changeIdeal (h.trans h') x :=
  equivPerfection.injective <| Perfection.ext fun n ↦ by simp

/-- The change of ideal is natural: it commutes with the maps of twisted pretilts induced by a ring
map `g : R → S` that carries `I` into `I'` and `J` into `J'`. -/
theorem changeIdeal_map {S : Type*} [CommRing S] {I' J' : Ideal S} {Q' P' : S[X]}
    [CharP (S ⧸ I') p] [IsAdicComplete I' S] [Fact (Q'.map (Ideal.Quotient.mk I') = X ^ (p ^ f))]
    [CharP (S ⧸ J') p] [IsAdicComplete J' S] [Fact (P'.map (Ideal.Quotient.mk J') = X ^ (p ^ f'))]
    (h : I ≤ J) (h' : I' ≤ J') (g : R →+* S) (hI : I ≤ I'.comap g) (hJ : J ≤ J'.comap g)
    (x : TwistedPreTilt I p f Q) :
    changeIdeal (P := P') (f' := f') h' (map (P := Q') g hI x) =
      map g hJ (changeIdeal (P := P) (f' := f') h x) :=
  equivPerfection.injective <| Perfection.ext fun n ↦ by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      (Perfection.coeff (R ⧸ I) p n (equivPerfection x))
    simp [← hr]

end ChangeIdeal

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
theorem map_quotientMk_bijective [IsAdicComplete (I ⊔ J) R] :
    Function.Bijective
      (map (P := Q.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) Ideal.le_comap_map :
        T → T') := by
  set e := DoubleQuot.quotQuotEquivQuotSup J I
  set g := Ideal.quotientMap (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J)
    Ideal.le_comap_map
  have : IsAdicComplete (J ⊔ I) R := sup_comm I J ▸ inferInstance
  have : CharP (R ⧸ (J ⊔ I)) p := charP_of_injective_ringHom e.injective p
  have hle : I ≤ J ⊔ I := le_sup_right
  -- On residue perfections, `g` is the change of ideal for `I ≤ J ⊔ I` followed by `e⁻¹`.
  have key : ⇑(Perfection.map p g) =
      ⇑((Perfection.quotientRingEquiv p hle).trans (Perfection.mapEquiv p e).symm) :=
    funext fun z ↦ by
      rw [RingEquiv.trans_apply, (Perfection.mapEquiv p e).eq_symm_apply,
        Perfection.mapEquiv_quotQuotEquivQuotSup_map_quotientMap]
      exact Perfection.ext fun n ↦ by simp
  have hg : Function.Bijective (Perfection.map p g) := key ▸ RingEquiv.bijective _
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
  RingEquiv.ofBijective _ map_quotientMk_bijective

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
