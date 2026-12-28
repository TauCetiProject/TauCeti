/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Dwork

import TauCeti.RingTheory.DeltaRing.WittVector

/-!
# Witt lifting along a Frobenius lift

Let `A` be a commutative ring in which `p` is a nonzerodivisor, and let `φ` be a ring endomorphism
of `A` lifting the `p`-th power map modulo `p`. For every commutative ring `R`, a ring
homomorphism `f : A →+* R` lifts to the ring homomorphism `u = W(f) ∘ s : A →+* W(R)`, where `s` is
the Dwork lift of `φ` (`TauCeti.WittVector.dworkLift`). Its zeroth Witt coordinate is `f`, and it
intertwines `φ` with the Witt vector Frobenius `F`: `F ∘ u = u ∘ φ`.

If `p` is also a nonzerodivisor of `W(R)`, then `u` is the only ring homomorphism with these two
properties (`TauCeti.WittVector.eq_map_comp_dworkLift`). So `f ↦ W(f) ∘ s` is a bijection from the
ring homomorphisms `A →+* R` onto the ring homomorphisms `A →+* W(R)` that intertwine `φ` with `F`,
with inverse the zeroth Witt coordinate (`TauCeti.WittVector.dworkLiftEquiv`). The hypothesis on
`W(R)` holds when `R` is reduced (`WittVector.p_mem_nonZeroDivisors_of_isReduced`). If `R` is
moreover of characteristic `p`, then `F` is injective (`WittVector.frobenius_injective`). This is
the Witt lifting property that identifies degree zero of a strict Dieudonné algebra
(Bhatt–Lurie–Mathew, Proposition 3.6.2).

Uniqueness comes from the cofree `δ`-ring property of Witt vectors. Since `p` is a nonzerodivisor
of `A` and of `W(R)`, the Frobenius lifts `φ` and `F` determine `δ`-structures on them. A ring
homomorphism intertwining the two Frobenius lifts is then a `δ`-map
(`TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius`). A `δ`-map into `W(R)` is determined by its
zeroth Witt coordinate (`TauCeti.WittVector.isDeltaMap_ext`).

Both hypotheses on `p` matter. For `A = ℤ ⧸ p²ℤ`, `φ = id` and `R = 𝔽_p`, the reduction map has no
lift at all: `W(𝔽_p) ≅ ℤ_p` receives no ring homomorphism from `ℤ ⧸ p²ℤ`. For `A = ℤ[x]` with
`φ x = x ^ p`, `R = 𝔽_p[ε] ⧸ (ε²)` and `f x = ε`, uniqueness fails: `x ↦ [ε]` and
`x ↦ [ε] + V[ε]` both define lifts, since both elements have zeroth coordinate `ε`, square zero
and are killed by `F`.

## Main results

* `TauCeti.WittVector.frobenius_comp_map_comp_dworkLift`: `W(f) ∘ s` intertwines `φ` with `F`.
* `TauCeti.WittVector.eq_map_comp_dworkLift`: if `p` is a nonzerodivisor of `W(R)`, then every ring
  homomorphism `u : A →+* W(R)` with `F ∘ u = u ∘ φ` is `W(w₀ ∘ u) ∘ s`.
* `TauCeti.WittVector.existsUnique_constantCoeff_comp_eq_and_frobenius_comp_eq`: Witt lifting,
  there is a unique `u : A →+* W(R)` with `w₀ ∘ u = f` and `F ∘ u = u ∘ φ`.
* `TauCeti.WittVector.dworkLiftEquiv`: the resulting bijection between `A →+* R` and the ring
  homomorphisms `A →+* W(R)` that intertwine `φ` with `F`.

## References

* B. Bhatt, J. Lurie and A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  §3.6, Proposition 3.6.2 and its proof.
* A. Joyal, *δ-anneaux et vecteurs de Witt*, C. R. Math. Rep. Acad. Sci. Canada 7 (1985).
-/

public section

open scoped nonZeroDivisors

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {A R : Type*} [CommRing A] [CommRing R]
  (hA : (p : A) ∈ A⁰) (φ : A →+* A) (hφ : ∀ a, (p : A) ∣ φ a - a ^ p)

local notation "𝕎" => _root_.WittVector p

/-- The lift `W(f) ∘ s` of `f : A →+* R`, with `s` the Dwork lift of `φ`, intertwines `φ` with the
Witt vector Frobenius. No hypothesis on `R` is needed. -/
theorem frobenius_comp_map_comp_dworkLift (f : A →+* R) :
    frobenius.comp ((map f).comp (dworkLift hA φ hφ)) =
      ((map f).comp (dworkLift hA φ hφ)).comp φ :=
  RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, ← map_frobenius, frobenius_dworkLift]

/-- **Uniqueness of Witt lifts.** If `p` is a nonzerodivisor of `W(R)`, for instance if `R` is
reduced, then a ring homomorphism `u : A →+* W(R)` intertwining `φ` with the Witt vector Frobenius
is determined by its zeroth Witt coordinate: it is `W(w₀ ∘ u) ∘ s`, with `s` the Dwork lift
of `φ`. -/
theorem eq_map_comp_dworkLift (hR : (p : 𝕎 R) ∈ (𝕎 R)⁰) {u : A →+* 𝕎 R}
    (hu : frobenius.comp u = u.comp φ) :
    u = (map (constantCoeff.comp u)).comp (dworkLift hA φ hφ) := by
  -- With the `δ`-structure on `A` determined by `φ`, both sides are `δ`-maps into the cofree
  -- `δ`-ring `W(R)` with the same zeroth Witt coordinate.
  let : DeltaRing p A :=
    DeltaRing.ofFrobeniusLift (isRegular_iff_mem_nonZeroDivisors.2 hA) φ ⟨hφ⟩
  have isDeltaMap {g : A →+* 𝕎 R} (hg : frobenius.comp g = g.comp φ) : DeltaRing.IsDeltaMap p g :=
    (DeltaRing.isDeltaMap_iff_comp_frobenius (isRegular_iff_mem_nonZeroDivisors.2 hR) g).2 <| by
      rw [DeltaRing.frobenius_ofFrobeniusLift, frobenius_wittVector, hg]
  exact isDeltaMap_ext (isDeltaMap hu) (isDeltaMap (frobenius_comp_map_comp_dworkLift hA φ hφ _))
    fun a ↦ by simp

include hA hφ in
/-- **Witt lifting** (Bhatt–Lurie–Mathew, Proposition 3.6.2). Let `p` be a nonzerodivisor of `A`
and of `W(R)`, for instance with `R` reduced. Every ring homomorphism `f : A →+* R` has a unique
lift `u : A →+* W(R)` along the zeroth Witt coordinate which intertwines `φ` with the Witt vector
Frobenius. -/
theorem existsUnique_constantCoeff_comp_eq_and_frobenius_comp_eq (hR : (p : 𝕎 R) ∈ (𝕎 R)⁰)
    (f : A →+* R) :
    ∃! u : A →+* 𝕎 R, constantCoeff.comp u = f ∧ frobenius.comp u = u.comp φ := by
  refine ⟨(map f).comp (dworkLift hA φ hφ),
    ⟨RingHom.ext fun a ↦ by simp, frobenius_comp_map_comp_dworkLift hA φ hφ f⟩, ?_⟩
  rintro u ⟨rfl, hu⟩
  exact eq_map_comp_dworkLift hA φ hφ hR hu

/-- **Witt lifting as a bijection.** If `p` is a nonzerodivisor of `A` and of `W(R)`, then
`f ↦ W(f) ∘ s`, with `s` the Dwork lift of `φ`, is a bijection from the ring homomorphisms
`A →+* R` onto the ring homomorphisms `A →+* W(R)` that intertwine `φ` with the Witt vector
Frobenius. Its inverse takes the zeroth Witt coordinate. -/
noncomputable def dworkLiftEquiv (hR : (p : 𝕎 R) ∈ (𝕎 R)⁰) :
    (A →+* R) ≃ {u : A →+* 𝕎 R // frobenius.comp u = u.comp φ} where
  toFun f := ⟨(map f).comp (dworkLift hA φ hφ), frobenius_comp_map_comp_dworkLift hA φ hφ f⟩
  invFun u := constantCoeff.comp u.val
  left_inv f := RingHom.ext fun a ↦ by simp
  right_inv u := Subtype.ext (eq_map_comp_dworkLift hA φ hφ hR u.property).symm

/-- The Witt lift of `f` is `W(f) ∘ s`, with `s` the Dwork lift of `φ`. -/
@[simp]
theorem dworkLiftEquiv_apply_coe (hR : (p : 𝕎 R) ∈ (𝕎 R)⁰) (f : A →+* R) :
    (dworkLiftEquiv hA φ hφ hR f : A →+* 𝕎 R) = (map f).comp (dworkLift hA φ hφ) :=
  (rfl)

/-- The inverse of `dworkLiftEquiv` takes the zeroth Witt coordinate. -/
@[simp]
theorem dworkLiftEquiv_symm_apply (hR : (p : 𝕎 R) ∈ (𝕎 R)⁰)
    (u : {u : A →+* 𝕎 R // frobenius.comp u = u.comp φ}) :
    (dworkLiftEquiv hA φ hφ hR).symm u = constantCoeff.comp u.val :=
  (rfl)

end TauCeti.WittVector
