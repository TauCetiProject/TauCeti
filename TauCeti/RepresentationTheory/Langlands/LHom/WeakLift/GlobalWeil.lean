/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Frobenius
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.HeckeCharacter
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Unipotent

import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Weak lifts over the global Weil group, and functoriality to `GL₁`

Let `K` be a number field with global Weil group `W_K`. This file treats weak lifts along
L-homomorphisms from `GL_n` to `GL_m` for the Weil form of the L-group, with the Frobenius elements
`globalWeilFrobeniusSet v ⊆ W_K` that come from the local Weil maps `W_{K_v} → W_K`.

Every L-homomorphism `φ` from `GL_n` to `GL₁` has the form `(t, w) ↦ (det(t) ^ k χ(w), w)` for an
integer `k` and a quasicharacter `χ` of `W_K`. Let `π` be a representation of `GL_n(𝔸ᶠ)` that has
Satake parameters at almost all places and on which the scalar matrices act through the finite part
of a Hecke character `ω`. Then exactly one Hecke character of `K` is a weak lift of `π` along `φ`,
namely `ω ^ k ν`, where `ν` corresponds to `χ` under the reciprocity map `W_K → C_K`, which sends
Frobenius elements to uniformizers.

The automorphic representations of `GL₁` are the Hecke characters. So these are cases of Langlands'
functoriality conjecture, at the finite places. For the one-dimensional representations
`π = ω ∘ det`, and so for the Hecke characters themselves if `n = 1`, no hypothesis is left. For
`n = 0` the source is the trivial group, and the lift of the trivial representation is `ν`. Nothing
is claimed here about the archimedean places.

Weak lifts do not exist along every L-homomorphism. Along the one given by
`w ↦ !![1, log ‖w‖; 0, 1]`, which is not admissible, no representation has a weak lift.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_iff_eq_zpow_mul_globalWeilHomEquiv_symm`: the
  weak lift to `GL₁` over `W_K`.
* `TauCeti.Langlands.LHom.existsUnique_isWeakLift_globalWeilFrobeniusSet_detRepresentation`:
  **functoriality from `GL_n` to `GL₁`** over `W_K`. For `π = ω ∘ det` this is
  `existsUnique_isWeakLift_globalWeilFrobeniusSet_detRepresentation_of_heckeCharacter` in the same
  namespace.
* `TauCeti.Langlands.LHom.isWeakLift_detRepresentation_iff_eq_globalWeilHomEquiv_symm`: the weak
  lift along a quasicharacter of `W_K`.
* `TauCeti.Langlands.LHom.isWeakLift_globalWeilFrobeniusSet_detRepresentation_iff_eq_normPow`: along
  `‖·‖ ^ s` it is `|·| ^ (-s)`.
* `TauCeti.Langlands.LHom.not_isWeakLift_of_apply_eq_transvectionUnit_log_globalWeilAbsNorm`: there
  is no weak lift along `w ↦ !![1, log ‖w‖; 0, 1]`. This homomorphism exists
  (`TauCeti.Langlands.LHom.exists_apply_eq_transvectionUnit_log_globalWeilAbsNorm`) and is not
  admissible
  (`TauCeti.Langlands.LHom.not_isAdmissible_of_apply_eq_transvectionUnit_log_globalWeilAbsNorm`).

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* J. Arthur, *The principle of functoriality*, §4.
* J. Tate, *Number theoretic background*, §1.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open TauCeti.GeneralLinear (coordinateHopfAlgebra)
open scoped NNReal

namespace TauCeti.Langlands.LHom

variable {K : Type} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V} {μ ω : HeckeCharacter K}

/-! ### Weak lifts to `GL₁` -/

variable
  {φ : LHom (1 : GlobalWeilGroup K →* Aut (coordinateHopfAlgebra ℂ n))
    (1 : GlobalWeilGroup K →* Aut (coordinateHopfAlgebra ℂ 1))}
  {χ : GlobalWeilGroup K →ₜ* ℂˣ}

/-- **The weak lift to `GL₁` over the global Weil group.** Let `φ` be the L-homomorphism
`(t, w) ↦ (det(t) ^ k χ(w), w)` from `GL_n` to `GL₁`. If `π` has Satake parameters at almost all
places and the scalar matrices act on `π` through the finite part of `ω`, then the only Hecke
character that is a weak lift of `π` along `φ` is the product of `ω ^ k` and the Hecke character
that corresponds to `χ`. -/
theorem isWeakLift_detRepresentation_iff_eq_zpow_mul_globalWeilHomEquiv_symm {k : ℤ}
    (hφ : ∀ t w, GeneralLinearGroup.det (φ.generalLinearHom (t, w)) =
      GeneralLinearGroup.det t ^ k * χ w)
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω.finitePart z : ℂ) • x) :
    φ.IsWeakLift globalWeilFrobeniusSet π (μ.detRepresentation (Fin 1)) ↔
      μ = ω ^ k * (globalWeilHomEquiv K ℂˣ).symm χ := by
  refine IsWeakLift.detRepresentation_iff_eq
    (isWeakLift_detRepresentation_zpow_mul hφ hπ hω <| .of_forall fun v w hw ↦ ?_)
    (.of_forall globalWeilFrobeniusSet_nonempty)
  obtain ⟨ϖ, hϖ, h⟩ := exists_globalWeilToIdeleClass_eq_of_mem_globalWeilFrobeniusSet hw
  exact ⟨ϖ, hϖ, by rw [← h, globalWeilHomEquiv_symm_apply]⟩

/-- **Functoriality from `GL_n` to `GL₁` over the global Weil group.** Let `φ` be any L-homomorphism
from the L-group of `GL_n` to that of `GL₁`. If `π` has Satake parameters at almost all places and
the scalar matrices act on `π` through the finite part of a Hecke character, then exactly one Hecke
character is a weak lift of `π` along `φ`. -/
theorem existsUnique_isWeakLift_globalWeilFrobeniusSet_detRepresentation
    (φ : LHom (1 : GlobalWeilGroup K →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : GlobalWeilGroup K →* Aut (coordinateHopfAlgebra ℂ 1)))
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω.finitePart z : ℂ) • x) :
    ∃! μ : HeckeCharacter K,
      φ.IsWeakLift globalWeilFrobeniusSet π (μ.detRepresentation (Fin 1)) := by
  obtain ⟨k, hk⟩ := φ.exists_det_generalLinearHom_eq
  exact ⟨_, (isWeakLift_detRepresentation_iff_eq_zpow_mul_globalWeilHomEquiv_symm hk hπ hω).2 rfl,
    fun _ ↦ (isWeakLift_detRepresentation_iff_eq_zpow_mul_globalWeilHomEquiv_symm hk hπ hω).1⟩

/-- **Functoriality to `GL₁` for one-dimensional representations**: along every L-homomorphism from
the L-group of `GL_n` to that of `GL₁`, the representation `ω ∘ det` of a Hecke character `ω` has
exactly one weak lift to a Hecke character. For `n = 1` the representation is `ω` itself. -/
theorem existsUnique_isWeakLift_globalWeilFrobeniusSet_detRepresentation_of_heckeCharacter
    (φ : LHom (1 : GlobalWeilGroup K →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : GlobalWeilGroup K →* Aut (coordinateHopfAlgebra ℂ 1))) (ω : HeckeCharacter K) :
    ∃! μ : HeckeCharacter K, φ.IsWeakLift globalWeilFrobeniusSet (ω.detRepresentation (Fin n))
      (μ.detRepresentation (Fin 1)) :=
  φ.existsUnique_isWeakLift_globalWeilFrobeniusSet_detRepresentation (ω := ω ^ n)
    (eventually_exists_hasSatakeParameterAt_detRepresentation ω n) fun z x ↦ by simp

/-- **The weak lift along a quasicharacter of the global Weil group.** Let `r : W_K → GL₁(ℂ)` be the
homomorphism of a quasicharacter `χ`. If `π` has Satake parameters at almost all places, for example
if `π` is a nonzero representation of the trivial group `GL₀(𝔸ᶠ)`, then the only Hecke character
that is a weak lift of `π` along `r` is the one that corresponds to `χ`. -/
theorem isWeakLift_detRepresentation_iff_eq_globalWeilHomEquiv_symm
    {r : GlobalWeilGroup K →ₜ* GL (Fin 1) ℂ}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hr : ∀ w, GeneralLinearGroup.det (r w) = χ w) :
    (ofContinuousMonoidHom n r).IsWeakLift globalWeilFrobeniusSet π
      (μ.detRepresentation (Fin 1)) ↔ μ = (globalWeilHomEquiv K ℂˣ).symm χ := by
  refine IsWeakLift.detRepresentation_iff_eq
    (isWeakLift_detRepresentation_of_exists_ofAdicCompletion hπ <| .of_forall fun v w hw ↦ ?_)
    (.of_forall globalWeilFrobeniusSet_nonempty)
  obtain ⟨ϖ, hϖ, h⟩ := exists_globalWeilToIdeleClass_eq_of_mem_globalWeilFrobeniusSet hw
  exact ⟨ϖ, hϖ, by rw [← h, globalWeilHomEquiv_symm_apply, hr]⟩

/-- **The weak lift along a power of the norm of the global Weil group**: along `‖·‖ ^ s`, the only
Hecke character that is a weak lift of `π` is `|·| ^ (-s)`. The sign comes from the normalization:
`‖·‖` is `N(v)` at the Frobenius elements at `v`, and `|·|` is `N(v)⁻¹` at a uniformizer. -/
theorem isWeakLift_globalWeilFrobeniusSet_detRepresentation_iff_eq_normPow {s : ℂ}
    {r : GlobalWeilGroup K →ₜ* GL (Fin 1) ℂ}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hr : ∀ w, GeneralLinearGroup.det (r w) = globalWeilNormPow K s w) :
    (ofContinuousMonoidHom n r).IsWeakLift globalWeilFrobeniusSet π
      (μ.detRepresentation (Fin 1)) ↔ μ = HeckeCharacter.normPow K (-s) := by
  rw [isWeakLift_detRepresentation_iff_eq_globalWeilHomEquiv_symm hπ hr,
    globalWeilHomEquiv_symm_globalWeilNormPow]

/-! ### An L-homomorphism along which nothing has a weak lift -/

/-- The homomorphism `w ↦ !![1, log ‖w‖; 0, 1]` of `W_{K/K}` inflates to that of `W_K`. -/
private theorem comp_globalWeilToRelative_apply_eq_transvectionUnit_log
    {r : RelativeGlobalWeilGroup K K →ₜ* GL (Fin 2) ℂ}
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((relativeGlobalWeilAbsNorm K K w : ℝ≥0) : ℝ) : ℂ)) (w : GlobalWeilGroup K) :
    r.comp (Algebra.ofId K (SeparableClosure K)).globalWeilToRelative w =
      transvectionUnit (zero_ne_one' (Fin 2))
        (Real.log ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) : ℂ) := by
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, hr,
    AlgHom.relativeGlobalWeilAbsNorm_globalWeilToRelative]

variable (K) in
/-- There is a continuous homomorphism `W_K → GL₂(ℂ)` that sends `w` to `!![1, log ‖w‖; 0, 1]`. -/
theorem exists_apply_eq_transvectionUnit_log_globalWeilAbsNorm :
    ∃ r : GlobalWeilGroup K →ₜ* GL (Fin 2) ℂ, ∀ w, r w =
      transvectionUnit (zero_ne_one' (Fin 2))
        (Real.log ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) : ℂ) :=
  let ⟨_, hr⟩ := exists_apply_eq_transvectionUnit_log_relativeGlobalWeilAbsNorm K K
  ⟨_, comp_globalWeilToRelative_apply_eq_transvectionUnit_log hr⟩

/-- The homomorphism `w ↦ !![1, log ‖w‖; 0, 1]` of `W_K` is the inflation of that of `W_{K/K}`. -/
private theorem exists_comp_globalWeilToRelative_eq {r : GlobalWeilGroup K →ₜ* GL (Fin 2) ℂ}
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) : ℂ)) :
    ∃ r' : RelativeGlobalWeilGroup K K →ₜ* GL (Fin 2) ℂ,
      (∀ w, r' w = transvectionUnit (zero_ne_one' (Fin 2))
        (Real.log ((relativeGlobalWeilAbsNorm K K w : ℝ≥0) : ℝ) : ℂ)) ∧
      r'.comp (Algebra.ofId K (SeparableClosure K)).globalWeilToRelative = r :=
  let ⟨r', hr'⟩ := exists_apply_eq_transvectionUnit_log_relativeGlobalWeilAbsNorm K K
  ⟨r', hr', ContinuousMonoidHom.ext fun w ↦
    (comp_globalWeilToRelative_apply_eq_transvectionUnit_log hr' w).trans (hr w).symm⟩

/-- **The L-homomorphism of `w ↦ !![1, log ‖w‖; 0, 1]` over the global Weil group is not
admissible.** -/
theorem not_isAdmissible_of_apply_eq_transvectionUnit_log_globalWeilAbsNorm
    {r : GlobalWeilGroup K →ₜ* GL (Fin 2) ℂ}
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) : ℂ)) :
    ¬ (ofContinuousMonoidHom n r).IsAdmissible := by
  obtain ⟨r', hr', rfl⟩ := exists_comp_globalWeilToRelative_eq hr
  refine mt (fun h ↦ ?_) (not_isAdmissible_of_apply_eq_transvectionUnit_log (n := n) hr')
  rw [isAdmissible_ofContinuousMonoidHom_iff] at h ⊢
  exact (AlgHom.isOpenQuotientMap_globalWeilToRelative _).surjective.forall.2 h

/-- **No representation has a weak lift along the L-homomorphism of `w ↦ !![1, log ‖w‖; 0, 1]` over
the global Weil group.** -/
theorem not_isWeakLift_of_apply_eq_transvectionUnit_log_globalWeilAbsNorm
    {r : GlobalWeilGroup K →ₜ* GL (Fin 2) ℂ}
    (hr : ∀ w, r w = transvectionUnit (zero_ne_one' (Fin 2))
      (Real.log ((globalWeilAbsNorm K w : ℝ≥0) : ℝ) : ℂ))
    {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V)
    (P : Representation ℂ (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) V') :
    ¬ (ofContinuousMonoidHom n r).IsWeakLift globalWeilFrobeniusSet π P := by
  obtain ⟨r', hr', rfl⟩ := exists_comp_globalWeilToRelative_eq hr
  rw [← ofContinuousMonoidHom_comap]
  refine fun h ↦ not_isWeakLift_of_apply_eq_transvectionUnit_log hr' (.of_forall ?_)
    (.of_forall fun v ↦ (globalWeilFrobeniusSet_nonempty v).image _) π P (isWeakLift_comap_iff.1 h)
  rintro v _ ⟨w, hw, rfl⟩
  obtain ⟨ϖ, hϖ, h⟩ := exists_globalWeilToIdeleClass_eq_of_mem_globalWeilFrobeniusSet hw
  exact ⟨ϖ, hϖ, by rw [AlgHom.relativeGlobalWeilToIdeleClass_globalWeilToRelative, h]⟩

end TauCeti.Langlands.LHom
