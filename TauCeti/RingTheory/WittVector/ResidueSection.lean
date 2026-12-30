/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.WittVector.AdicLift
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The canonical section `W(k) → W(R)`

Let `k` be a perfect ring of characteristic `p`, and let `π : R →+* k` be a surjection along whose
kernel the ring `R` is complete; the main example is a complete local ring with perfect residue
field `k`. The reduction `W(π) : W(R) → W(k)` has a canonical section, a ring homomorphism

  `s : W(k) →+* W(R)`

(`RingHom.residueSection π hπ`, `RingHom.map_residueSection`). No ring section `k → R` is needed;
for `R = W(k)` and `k ≠ 0` there is none, as `W(k)` does not have characteristic `p`. The
construction composes two canonical maps:

* the coefficient diagonal `Δ : W(k) → W(W(k))`, the unit of the cofree `δ`-ring on the `δ`-ring
  `W(k)` (`TauCeti.DeltaRing.toWittVector`), whose ghost components are the iterates of the
  Frobenius;
* `W(λ)`, for the unique ring homomorphism `λ : W(k) → R` over `k` (`RingHom.residueLift`).

In other words `s` is the `δ`-map corresponding to `λ` under the universal property
`TauCeti.WittVector.deltaLift` of the cofree `δ`-ring `W(R)`.

So the `n`-th ghost component of `s x` is `λ (F^n x)` (`RingHom.ghostComponent_residueSection`), `s`
commutes with the Frobenius (`RingHom.frobenius_residueSection`) and sends `[a]` to the Teichmüller
representative of `λ [a]` (`RingHom.residueSection_teichmuller`). That `W(π) ∘ s` is the identity is
the counit law `W(w₀) ∘ Δ = id` of the coefficient diagonal
(`WittVector.map_constantCoeff_toWittVector`).

## Main definitions

* `RingHom.residueSection π hπ`: the canonical section `W(k) →+* W(R)` of `W(π)`.

## Main results

* `RingHom.isDeltaMap_residueSection`, `RingHom.eq_residueSection`: `s` is the unique `δ`-map
  `W(k) → W(R)` with zeroth coordinate `λ` (`RingHom.deltaLift_residueLift`).
* `RingHom.map_residueSection`: `s` is a section of the reduction `W(R) → W(k)`.
* `RingHom.map_residueSection_of_comp_eq`: `s` is natural in `R` and `k`.

## References

* T. Zink, *A Dieudonné theory for p-divisible groups*, in: Class Field Theory – Its Centenary and
  Prospect, Adv. Stud. Pure Math. 30 (2001), §2.
* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B.
-/

public section

noncomputable section

namespace RingHom

open WittVector TauCeti TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k R : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing R] (π : R →+* k) (hπ : Function.Surjective π) [IsAdicComplete (ker π) R]

local notation "𝕎" => WittVector p

/-- **The canonical section** `s : W(k) →+* W(R)` of the reduction `W(π) : W(R) → W(k)`, for a
surjection `π : R →+* k` onto a perfect ring of characteristic `p` along whose kernel `R` is
complete. Let `λ : W(k) →+* R` be the unique ring homomorphism over `k` (`RingHom.residueLift`).
Then `s` is the `δ`-map attached to `λ` by the universal property `TauCeti.WittVector.deltaLift` of
the cofree `δ`-ring `W(R)`, that is, `W(λ) ∘ Δ` for the coefficient diagonal
`Δ : W(k) →+* W(W(k))` (`TauCeti.DeltaRing.toWittVector`). Its `n`-th ghost component is `λ ∘ F^n`
(`ghostComponent_residueSection`). -/
def residueSection : 𝕎 k →+* 𝕎 R :=
  (deltaLift p (𝕎 k) R (residueLift π hπ)).val

/-- `s` is a `δ`-map: it commutes with the `δ`-structures of `W(k)` and `W(R)`. -/
theorem isDeltaMap_residueSection : DeltaRing.IsDeltaMap p (residueSection π hπ) :=
  (deltaLift p (𝕎 k) R (residueLift π hπ)).property

/-- `residueSection π hπ` is the `δ`-map attached to `residueLift π hπ` by the universal property
`TauCeti.WittVector.deltaLift` of the cofree `δ`-ring `W(R)`. -/
theorem deltaLift_residueLift :
    deltaLift p (𝕎 k) R (residueLift π hπ) =
      ⟨residueSection π hπ, isDeltaMap_residueSection π hπ⟩ :=
  (rfl)

/-- Conversely, `residueLift π hπ` is the zeroth coordinate of the `δ`-map `residueSection π hπ`
under the universal property `TauCeti.WittVector.deltaLift`. -/
theorem deltaLift_symm_residueSection :
    (deltaLift p (𝕎 k) R).symm ⟨residueSection π hπ, isDeltaMap_residueSection π hπ⟩ =
      residueLift π hπ := by
  rw [← deltaLift_residueLift, Equiv.symm_apply_apply]

/-- The defining formula of `residueSection π hπ`: `s x = W(λ) (Δ x)`. -/
theorem residueSection_apply (x : 𝕎 k) :
    residueSection π hπ x = map (residueLift π hπ) (DeltaRing.toWittVector p (𝕎 k) x) :=
  deltaLift_apply _ _

/-- The `n`-th ghost component of `s x` is `λ (F^n x)`. -/
@[simp]
theorem ghostComponent_residueSection (n : ℕ) (x : 𝕎 k) :
    ghostComponent n (residueSection π hπ x) = residueLift π hπ (frobenius^[n] x) := by
  rw [residueSection_apply, ghostComponent_map, DeltaRing.ghostComponent_toWittVector,
    frobenius_wittVector]

/-- The zeroth coordinate of `s x` is `λ x`. -/
@[simp]
theorem coeff_zero_residueSection (x : 𝕎 k) :
    (residueSection π hπ x).coeff 0 = residueLift π hπ x := by
  rw [residueSection_apply, map_coeff, DeltaRing.coeff_zero_toWittVector]

variable {π hπ} in
/-- `s` is the only `δ`-map `W(k) → W(R)` whose zeroth coordinate is `λ = residueLift π hπ`. -/
theorem eq_residueSection {g : 𝕎 k →+* 𝕎 R} (hg : DeltaRing.IsDeltaMap p g)
    (h : ∀ x, (g x).coeff 0 = residueLift π hπ x) : g = residueSection π hπ :=
  isDeltaMap_ext hg (isDeltaMap_residueSection π hπ) fun x ↦ by
    rw [h, coeff_zero_residueSection]

/-- `s` is a section of the reduction `W(π) : W(R) → W(k)`: by the counit law
`W(w₀) ∘ Δ = id` of the coefficient diagonal. -/
@[simp]
theorem map_residueSection (x : 𝕎 k) : map π (residueSection π hπ x) = x := by
  rw [residueSection_apply, ← comp_apply (map π), ← map_comp, comp_residueLift,
    map_constantCoeff_toWittVector]

/-- `s` is a section of the reduction `W(π) : W(R) → W(k)`; the bundled form of
`map_residueSection`. -/
@[simp]
theorem map_comp_residueSection : (map π).comp (residueSection π hπ) = .id (𝕎 k) :=
  ext (map_residueSection π hπ)

/-- `s` is injective, being a section of `W(π)`. -/
theorem residueSection_injective : Function.Injective (residueSection π hπ) :=
  Function.LeftInverse.injective (map_residueSection π hπ)

/-- `s` commutes with the Frobenius. -/
@[simp]
theorem frobenius_residueSection (x : 𝕎 k) :
    frobenius (residueSection π hπ x) = residueSection π hπ (frobenius x) := by
  have h := (isDeltaMap_residueSection π hπ).map_frobenius x
  rw [frobenius_wittVector, frobenius_wittVector] at h
  exact h.symm

/-- `s` sends the Teichmüller representative `[a]` to the Teichmüller representative of
`λ [a] ∈ R`, the multiplicative lift of `a`. -/
@[simp]
theorem residueSection_teichmuller (a : k) :
    residueSection π hπ (teichmuller p a) = teichmuller p (residueLift π hπ (teichmuller p a)) := by
  rw [residueSection_apply,
    DeltaRing.toWittVector_eq_teichmuller (delta_teichmuller_wittVector a), map_teichmuller]

variable {π hπ} in
/-- `s` is natural in `R` and `k`: for a commutative square `π' ∘ f = g ∘ π` with `f : R →+* R'` and
`g : k →+* k'`, the sections satisfy `W(f) ∘ s = s' ∘ W(g)`. For `g` the identity, `W(f)` carries
the section for `R` to the section for `R'`. -/
theorem map_residueSection_of_comp_eq {R' k' : Type*} [CommRing R'] [CommRing k'] [CharP k' p]
    [PerfectRing k' p] {π' : R' →+* k'} (hπ' : Function.Surjective π')
    [IsAdicComplete (ker π') R'] {f : R →+* R'} {g : k →+* k'} (hf : π'.comp f = g.comp π)
    (x : 𝕎 k) :
    map f (residueSection π hπ x) = residueSection π' hπ' (map g x) := by
  rw [residueSection_apply, residueSection_apply, ← comp_apply (map f),
    ← WittVector.map_comp, comp_residueLift_of_comp_eq hπ hπ' hf, WittVector.map_comp, comp_apply,
    (isDeltaMap_map g).map_toWittVector]

end RingHom
