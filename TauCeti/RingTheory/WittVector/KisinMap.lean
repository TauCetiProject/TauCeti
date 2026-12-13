/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# The Kisin map `W(k)⟦u⟧ → W(R)`, `u ↦ [ϖ]`

Let `R` be a perfect ring of characteristic `p`, complete for the `ϖ`-adic filtration of some
`ϖ ∈ R`, and let `σ : k →+* R` be a ring homomorphism. Then `W(R)` is complete for the ideal
`(p, [ϖ])` (`WittVector.isAdicComplete_span_p_teichmuller`), so power series over `W(k)` can be
evaluated at the Teichmüller representative `[ϖ]`. This gives the *Kisin map*

`ι₀ = TauCeti.WittVector.kisinMap p σ ϖ : W(k)⟦u⟧ →+* W(R)`, `∑ aₙ uⁿ ↦ ∑ W(σ)(aₙ) [ϖ] ^ n`.

The main case is that of a complete discretely valued field `K` of mixed characteristic with
perfect residue field `k`, a uniformizer `π` and a compatible system `π♭ = (π, π ^ (1 / p), …)` of
`p`-power roots of `π` in the tilt `O_C♭` of the completion `C` of an algebraic closure of `K`:
then `R = O_C♭`, `ϖ = π♭`, `σ : k → O_C♭` lifts the inclusion of `k` into the residue field
of `O_C♭`, and `ι₀` is Kisin's map from the Breuil–Kisin ring `𝔖 = W(k)⟦u⟧` to
`A_inf = W(O_C♭)`. Breuil–Kisin modules and Breuil–Kisin cohomology are compared with
`A_inf`-modules and `A_inf`-cohomology by base change along this map and its Frobenius twist.

The map `ι₀` is the only ring homomorphism with `C a ↦ W(σ)(a)` and `u ↦ [ϖ]`, continuous or not
(`TauCeti.WittVector.eq_kisinMap`). It intertwines the Frobenius `φ` of `W(R)` with the Frobenius
`φ_𝔖` of `W(k)⟦u⟧` that is the Witt vector Frobenius on coefficients and sends `u` to `u ^ p`
(`TauCeti.WittVector.frobenius_kisinMap`). The common composite
`ι₁ = φ ∘ ι₀ = ι₀ ∘ φ_𝔖` sends `u` to `[ϖ] ^ p` and uses the Witt vector Frobenius on
coefficients; it is the map along which Bhatt–Morrow–Scholze compare Breuil–Kisin modules with
`A_inf`-modules.

Two specializations are recorded. Reducing coefficients along any `ρ : R →+* R'` killing `ϖ`, for
instance the residue map of `O_C♭`, turns `ι₀` into evaluation at `u = 0` followed by `W(ρ ∘ σ)`
(`TauCeti.WittVector.map_kisinMap`); composing with the Witt vector Frobenius, the same holds for
`ι₁` with evaluation at `u = 0` followed by the Frobenius of `W(k)`. For `R = A♭` the tilt of a
`p`-adically complete ring `A`, Fontaine's map `θ : W(A♭) → A` turns `ι₀` into evaluation at the
untilt `ϖ♯` of `ϖ` along `θ ∘ W(σ)`, in any ring complete for an ideal containing `ϖ♯`
(`TauCeti.WittVector.fontaineTheta_comp_kisinMap`); in the main case this is the evaluation
`𝔖 → O_K`, `u ↦ π`. Since `θ ∘ φ⁻¹ ∘ φ = θ`, the twisted Fontaine map `θ' = θ ∘ φ⁻¹` turns `ι₁`
into the same evaluation.

## Main definitions

* `TauCeti.WittVector.kisinMap p σ ϖ`: the ring homomorphism `W(k)⟦u⟧ →+* W(R)` with
  `C a ↦ W(σ)(a)` and `u ↦ [ϖ]`.

## Main results

* `TauCeti.WittVector.kisinMap_C`, `TauCeti.WittVector.kisinMap_X`: its values on generators.
* `TauCeti.WittVector.eq_kisinMap`: it is the only ring homomorphism with these values.
* `TauCeti.WittVector.frobenius_kisinMap`: `φ ∘ ι₀ = ι₀ ∘ φ_𝔖`.
* `TauCeti.WittVector.map_kisinMap`: reduction along `ρ` with `ρ ϖ = 0` is evaluation at `u = 0`.
* `TauCeti.WittVector.kisinMap_comp`, `TauCeti.WittVector.range_kisinMap_comp_of_surjective`:
  functoriality of `kisinMap` under precomposition with `τ : k →+* k'` and range invariance under a
  surjective `τ : k →+* k'`.
* `TauCeti.WittVector.fontaineTheta_comp_kisinMap`: `θ ∘ ι₀` is evaluation at `ϖ♯`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §1.1.1 and §2.1.1.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.4.
-/

public section

open PowerSeries Ideal
open _root_.WittVector (teichmuller frobenius fontaineTheta fontaineTheta_teichmuller)

namespace TauCeti.WittVector

variable (p : ℕ) [hp : Fact p.Prime] {k : Type*} [CommRing k]

section General

variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- The *Kisin map* `W(k)⟦u⟧ →+* W(R)` of a ring homomorphism `σ : k →+* R` into a perfect ring of
characteristic `p` which is `ϖ`-adically complete: it sends `∑ aₙ uⁿ` to the `(p, [ϖ])`-adically
convergent sum `∑ W(σ)(aₙ) [ϖ] ^ n`. For a complete discretely valued field `K` of mixed
characteristic with perfect residue field `k`, a lift `σ : k → O_C♭` of the inclusion of `k` into
the residue field of `O_C♭` and a compatible system `π♭` of `p`-power roots of a uniformizer `π`,
this is Kisin's map `u ↦ [π♭]` from the Breuil–Kisin ring `W(k)⟦u⟧` to `A_inf = W(O_C♭)`. -/
noncomputable def kisinMap (σ : k →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    (_root_.WittVector p k)⟦X⟧ →+* _root_.WittVector p R :=
  adicEval₂Hom (_root_.WittVector.map σ) (span {(p : _root_.WittVector p R), teichmuller p ϖ})
    (a := teichmuller p ϖ) (subset_span (by simp))

variable {p} (σ : k →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R]

/-- The Kisin map sends a constant `a ∈ W(k)` to `W(σ)(a)`. -/
@[simp]
theorem kisinMap_C {a : _root_.WittVector p k} :
    kisinMap p σ ϖ (C a) = _root_.WittVector.map σ a :=
  adicEval₂Hom_C _ _ _ a

/-- The Kisin map restricts to `W(σ)` on the constants. -/
theorem kisinMap_comp_C : (kisinMap p σ ϖ).comp C = _root_.WittVector.map σ :=
  adicEval₂Hom_comp_C _ _ _

/-- The Kisin map sends `u` to the Teichmüller representative `[ϖ]`. -/
@[simp]
theorem kisinMap_X : kisinMap p σ ϖ X = teichmuller p ϖ :=
  adicEval₂Hom_X _ _ _

/-- On polynomials, the Kisin map is evaluation at `[ϖ]` along `W(σ)`. -/
@[simp]
theorem kisinMap_coe (f : Polynomial (_root_.WittVector p k)) :
    kisinMap p σ ϖ (f : (_root_.WittVector p k)⟦X⟧) =
      f.eval₂ (_root_.WittVector.map σ) (teichmuller p ϖ) :=
  adicEval₂Hom_coe _ _ _ f

/-- **Uniqueness of the Kisin map.** A ring homomorphism `W(k)⟦u⟧ →+* W(R)` restricting to `W(σ)`
on the constants and sending `u` to `[ϖ]` is the Kisin map. No continuity is assumed. -/
theorem eq_kisinMap {ψ : (_root_.WittVector p k)⟦X⟧ →+* _root_.WittVector p R}
    (hC : ψ.comp C = _root_.WittVector.map σ) (hX : ψ X = teichmuller p ϖ) :
    ψ = kisinMap p σ ϖ :=
  eq_adicEval₂Hom _ _ _ hC hX

/-- **The Kisin map is Frobenius-equivariant.** The Witt vector Frobenius of `W(R)` composed with
the Kisin map is the Kisin map composed with the Frobenius of `W(k)⟦u⟧`, which applies the Witt
vector Frobenius to the coefficients and sends `u` to `u ^ p`. The common composite sends `u` to
`[ϖ] ^ p`. -/
theorem frobenius_kisinMap (f : (_root_.WittVector p k)⟦X⟧) :
    frobenius (kisinMap p σ ϖ f) =
      kisinMap p σ ϖ (PowerSeries.map frobenius (expand p hp.out.ne_zero f)) := by
  have h := ringHom_ext_of_mem (I := span {(p : _root_.WittVector p R), teichmuller p ϖ})
    (ψ := frobenius.comp (kisinMap p σ ϖ))
    (χ := (kisinMap p σ ϖ).comp ((PowerSeries.map frobenius).comp
      (expand p hp.out.ne_zero : (_root_.WittVector p k)⟦X⟧ →ₐ[_] _).toRingHom))
    (RingHom.ext fun a ↦ by simp [expand_C, _root_.WittVector.map_frobenius])
    (by simp) (by
      rw [RingHom.comp_apply, kisinMap_X, _root_.WittVector.frobenius_teichmuller]
      exact pow_mem_of_mem _ (subset_span (by simp)) p hp.out.pos)
  exact DFunLike.congr_fun h f

/-- **Reduction of the Kisin map.** For a ring homomorphism `ρ : R →+* R'` killing `ϖ`, such as the
residue map of `O_C♭`, reducing the Witt coordinates of the Kisin map along `ρ` is evaluation at
`u = 0` followed by `W(ρ ∘ σ)`. -/
theorem map_kisinMap {R' : Type*} [CommRing R'] (ρ : R →+* R') (hρ : ρ ϖ = 0)
    (f : (_root_.WittVector p k)⟦X⟧) :
    _root_.WittVector.map ρ (kisinMap p σ ϖ f) =
      _root_.WittVector.map (ρ.comp σ) (constantCoeff f) := by
  have hX : _root_.WittVector.map ρ (teichmuller p ϖ) = 0 := by
    rw [_root_.WittVector.map_teichmuller, hρ, _root_.WittVector.teichmuller_zero]
  have h := ringHom_ext_of_mem (I := (⊥ : Ideal (_root_.WittVector p R')))
    (ψ := (_root_.WittVector.map ρ).comp (kisinMap p σ ϖ))
    (χ := (_root_.WittVector.map (ρ.comp σ)).comp constantCoeff)
    (RingHom.ext fun a ↦ by simp [_root_.WittVector.map_comp])
    (by simp [hX]) (by simp [hX])
  exact DFunLike.congr_fun h f

/-- Functoriality of `kisinMap` under precomposition with a ring homomorphism `τ : k →+* k'`. -/
theorem kisinMap_comp {k' : Type*} [CommRing k'] (τ : k →+* k') (σ' : k' →+* R)
    (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    kisinMap p (σ'.comp τ) ϖ =
      (kisinMap p σ' ϖ).comp (PowerSeries.map (_root_.WittVector.map τ)) := by
  refine (eq_kisinMap (σ'.comp τ) ϖ ?_ ?_).symm
  · ext a
    simp [kisinMap_C, _root_.WittVector.map_comp]
  · simp [kisinMap_X]

/-- Precomposing with a surjective ring homomorphism `τ : k →+* k'` preserves the range of
`kisinMap`. -/
theorem range_kisinMap_comp_of_surjective {k' : Type*} [CommRing k'] {τ : k →+* k'}
    (hτ : Function.Surjective τ) (σ' : k' →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    Set.range (kisinMap p (σ'.comp τ) ϖ) = Set.range (kisinMap p σ' ϖ) := by
  rw [kisinMap_comp]
  exact (PowerSeries.map_surjective _
    (_root_.WittVector.map_surjective _ hτ)).range_comp (kisinMap p σ' ϖ)

end General

section FontaineTheta

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A]
  (σ : k →+* PreTilt A p) (ϖ : PreTilt A p) [IsAdicComplete (span {ϖ}) (PreTilt A p)]
  (J : Ideal A) [IsAdicComplete J A] (hϖ : ϖ.untilt ∈ J)

/-- **Fontaine's map on the image of the Kisin map.** For the tilt `A♭` of a `p`-adically complete
ring `A` and any ideal `J` of `A` containing the untilt `ϖ♯` of `ϖ` for which `A` is complete,
Fontaine's map `θ : W(A♭) → A` turns the Kisin map into evaluation at `ϖ♯` along `θ ∘ W(σ)`. In
the Breuil–Kisin case this is the evaluation `W(k)⟦u⟧ → O_K`, `u ↦ π`. -/
theorem fontaineTheta_comp_kisinMap :
    (fontaineTheta A p).comp (kisinMap p σ ϖ) =
      adicEval₂Hom ((fontaineTheta A p).comp (_root_.WittVector.map σ)) J hϖ :=
  eq_adicEval₂Hom _ J hϖ (by rw [RingHom.comp_assoc, kisinMap_comp_C])
    (by rw [RingHom.comp_apply, kisinMap_X, fontaineTheta_teichmuller])

end FontaineTheta

end TauCeti.WittVector
