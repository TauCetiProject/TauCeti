/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Theta
public import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Fontaine's map of a Huber pair

Let `B` be a nonzero complete Hausdorff uniform Tate ring in which `p` is topologically nilpotent
and whose tilt `B♭` is a Tate ring, and let `(B, B⁺)` be a Huber pair with tilt `(B♭, B♭⁺)`.
Fontaine's map `θ : W(B♭⁺) → B⁺` of the tilted pair is
`TauCeti.Perfectoid.uniformTilt.theta`, read on the Witt vectors of the plus ring of the tilted
pair `TauCeti.Huber.Pair.tilt`, so that its kernel is an ideal of `W(P.tilt.plus)`. Under the
identification of `B♭⁺` with Mathlib's `PreTilt B⁺ p`, `θ` is Mathlib's `WittVector.fontaineTheta`,
so results about `fontaineTheta` transport to `θ`.

## Main definitions

* `TauCeti.Huber.Pair.tiltTheta`: Fontaine's map `θ : W(B♭⁺) →+* B⁺` of a Huber pair.
* `TauCeti.Huber.Pair.tiltPlusEquivPreTilt`: the identification `B♭⁺ ≃+* PreTilt B⁺ p`.

## Main results

* `TauCeti.Huber.Pair.tiltTheta_eq_zero_iff`: `θ` vanishes exactly when
  `TauCeti.Perfectoid.uniformTilt.theta` of an equal plus ring does.
* `TauCeti.Huber.Pair.coe_tiltTheta_teichmuller`: `θ [x] = x♯`.
* `TauCeti.Huber.Pair.tiltTheta_unique`: `θ` is the only ring homomorphism with this property.
* `TauCeti.Huber.Pair.tiltTheta_eq_fontaineTheta_comp`: `θ` is Mathlib's `fontaineTheta` after
  `TauCeti.Huber.Pair.tiltPlusEquivPreTilt`.
* `TauCeti.Huber.Pair.surjective_tiltTheta`: `θ` is surjective when Frobenius is surjective on
  `B⁺ ⧸ p`.
* `TauCeti.Huber.Pair.Hom.tiltTheta_map`: naturality, `θ_C ∘ W(f♭) = f ∘ θ_B` for a morphism
  `f : (B, B⁺) → (C, C⁺)` of Huber pairs.
* `TauCeti.Huber.Pair.Hom.ker_tiltTheta_le_comap`: `W(f♭)` carries `ker θ_B` into `ker θ_C`.
* `TauCeti.Huber.Pair.Hom.tilt_injective`: a morphism of Huber pairs is determined by its tilt
  when Frobenius is surjective on `B⁺ ⧸ p`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.14.
-/

public section

open TauCeti.Perfectoid WittVector

namespace TauCeti.Huber.Pair

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]
  [Nontrivial B] (P : Pair B)

variable (p) in
/-- **Fontaine's map of a Huber pair** `θ : W(B♭⁺) → B⁺`, on the plus ring of the tilted pair
`(B♭, B♭⁺)`: it is `TauCeti.Perfectoid.uniformTilt.theta` read through the equality
`TauCeti.Huber.Pair.tilt_plus` of `B♭⁺` with the integral tilt (`tiltTheta_def`), so that its
kernel is an ideal of the Witt vectors of the plus ring of `P.tilt`. It is characterised by
`θ [x] = x♯` (`coe_tiltTheta_teichmuller`, `tiltTheta_unique`). -/
noncomputable def tiltTheta : WittVector p (P.tilt (p := p)).plus →+* P.plus :=
  (uniformTilt.theta p P.isRingOfIntegralElements).comp
    (WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom)

/-- `θ` of a Huber pair is `TauCeti.Perfectoid.uniformTilt.theta` composed with the identification
of `W(B♭⁺)` with the Witt vectors of the integral tilt. -/
theorem tiltTheta_def : P.tiltTheta p = (uniformTilt.theta p P.isRingOfIntegralElements).comp
    (WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom) :=
  (rfl)

/-- `θ` of a Huber pair vanishes at `x` exactly when `TauCeti.Perfectoid.uniformTilt.theta`, for any
ring of integral elements `S` equal to the plus ring, vanishes at the Witt vector `y` with the same
coordinates in `B♭`. -/
theorem tiltTheta_eq_zero_iff {S : Subring B} (hS : IsRingOfIntegralElements S) (e : P.plus = S)
    (x : WittVector p (P.tilt (p := p)).plus) (y : WittVector p (uniformTilt.plusSubring p hS))
    (hxy : ∀ n, (x.coeff n : uniformTilt p B) = y.coeff n) :
    P.tiltTheta p x = 0 ↔ uniformTilt.theta p hS y = 0 := by
  subst e
  have h : WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom x = y :=
    WittVector.ext fun n ↦ Subtype.ext <| by
      rw [WittVector.map_coeff, RingEquiv.coe_toRingHom, RingEquiv.coe_subringCongr_apply]
      exact hxy n
  rw [tiltTheta_def, RingHom.comp_apply, h]

omit [Fact p.Prime] [IsUniformAddGroup B] [CompleteSpace B] [IsUniform B]
  [IsTateRing (uniformTilt p B)] in
/-- `p` is not a unit of the plus ring of a Huber pair on a nonzero Hausdorff Tate ring in which
`p` is topologically nilpotent; this is the instance argument of Mathlib's `PreTilt` in
`tiltPlusEquivPreTilt` and `tiltTheta_eq_fontaineTheta_comp`. -/
instance fact_not_isUnit_natCast : Fact ¬IsUnit (p : P.plus) :=
  ⟨P.isRingOfIntegralElements.not_isUnit_natCast_of_isTopologicallyNilpotent p Fact.out⟩

variable (p) in
/-- The identification of the plus ring `B♭⁺` of the tilted pair with Mathlib's `PreTilt B⁺ p`:
`uniformTilt.plusEquivPreTilt`, which reduces every coordinate modulo `p`, for the plus ring
`P.plus`. -/
noncomputable def tiltPlusEquivPreTilt [Fact ¬IsUnit (p : P.plus)] :
    (P.tilt (p := p)).plus ≃+* PreTilt P.plus p :=
  (RingEquiv.subringCongr P.tilt_plus).trans
    (uniformTilt.plusEquivPreTilt p P.isRingOfIntegralElements)

omit [Nontrivial B] in
/-- `tiltPlusEquivPreTilt` is `uniformTilt.plusEquivPreTilt` for the plus ring `P.plus`. -/
theorem tiltPlusEquivPreTilt_apply [Fact ¬IsUnit (p : P.plus)] (x : (P.tilt (p := p)).plus) :
    tiltPlusEquivPreTilt p P x = uniformTilt.plusEquivPreTilt p P.isRingOfIntegralElements
      (RingEquiv.subringCongr P.tilt_plus x) :=
  (rfl)

omit [Nontrivial B] in
/-- The zeroth coordinate of `tiltPlusEquivPreTilt x`, read in `B⁺` through `PreTilt.untilt`, is
the sharp `x♯ = x⁽⁰⁾` of `x`. -/
@[simp]
theorem untilt_tiltPlusEquivPreTilt [Fact ¬IsUnit (p : P.plus)]
    [IsAdicComplete (Ideal.span {(p : P.plus)}) P.plus] (x : (P.tilt (p := p)).plus) :
    ((PreTilt.untilt (tiltPlusEquivPreTilt p P x) : P.plus) : B) = uniformTilt.coeff p B 0 x := by
  simp [tiltPlusEquivPreTilt_apply]

/-- **Fontaine's map of the pair is Mathlib's `fontaineTheta`** after the identification
`tiltPlusEquivPreTilt` of `B♭⁺` with `PreTilt B⁺ p`, applied coordinatewise to Witt vectors. -/
theorem tiltTheta_eq_fontaineTheta_comp [Fact ¬IsUnit (p : P.plus)]
    [IsAdicComplete (Ideal.span {(p : P.plus)}) P.plus] :
    P.tiltTheta p = (fontaineTheta P.plus p).comp
      (mapEquiv (p := p) (tiltPlusEquivPreTilt p P) : _ →+* _) := by
  rw [tiltTheta_def, uniformTilt.theta_eq_fontaineTheta, RingHom.comp_assoc]
  congr 1
  exact RingHom.ext fun w ↦ WittVector.ext fun n ↦ by simp [tiltPlusEquivPreTilt_apply, map_coeff]

/-- **`θ [x] = x♯`**: Fontaine's map sends the Teichmüller representative of `x ∈ B♭⁺` to its
sharp, the zeroth coordinate `x⁽⁰⁾`. -/
@[simp]
theorem coe_tiltTheta_teichmuller (x : (P.tilt (p := p)).plus) :
    (P.tiltTheta p (teichmuller p x) : B) = uniformTilt.coeff p B 0 x := by
  simp [tiltTheta_def, WittVector.map_teichmuller]

/-- **Uniqueness of Fontaine's map of a Huber pair**: `θ` is the only ring homomorphism
`W(B♭⁺) → B⁺` sending the Teichmüller representative `[x]` to `x♯ = x⁽⁰⁾` for every `x ∈ B♭⁺`. -/
theorem tiltTheta_unique (f : WittVector p (P.tilt (p := p)).plus →+* P.plus)
    (hf : ∀ x, (f (teichmuller p x) : B) = uniformTilt.coeff p B 0 x) : f = P.tiltTheta p := by
  let e := RingEquiv.subringCongr (P.tilt_plus (p := p))
  have he : (WittVector.map (p := p) e.symm.toRingHom).comp (WittVector.map e.toRingHom) =
      RingHom.id _ :=
    RingHom.ext fun w ↦ WittVector.ext fun n ↦ by simp
  have hg := uniformTilt.theta_unique P.isRingOfIntegralElements
    (f.comp (WittVector.map e.symm.toRingHom))
    fun x ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, WittVector.map_teichmuller, uniformTilt.coe_plusSharp]
      exact hf (e.symm x)
  rw [tiltTheta_def, ← hg, RingHom.comp_assoc, he, RingHom.comp_id]

/-- Fontaine's map of a Huber pair is surjective when Frobenius is surjective on `B⁺ ⧸ p`, for
instance when `B` is perfectoid. -/
theorem surjective_tiltTheta (hF : ∀ x : P.plus, ∃ y, (p : P.plus) ∣ x - y ^ p) :
    Function.Surjective (P.tiltTheta p) :=
  (uniformTilt.surjective_theta _ hF).comp
    (WittVector.map_surjective _ (RingEquiv.subringCongr P.tilt_plus).surjective)

variable {P} {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)] [Nontrivial C]
  {Q : Pair C}

/-- **Naturality of Fontaine's map of a Huber pair**: for a morphism of Huber pairs
`f : (B, B⁺) → (C, C⁺)` with tilt `f♭ : (B♭, B♭⁺) → (C♭, C♭⁺)`, `θ_C ∘ W(f♭) = f ∘ θ_B` on
`W(B♭⁺)`. -/
theorem Hom.tiltTheta_map (f : Hom P Q) (w : WittVector p (P.tilt (p := p)).plus) :
    (Q.tiltTheta p (WittVector.map ((f.tilt (p := p)).toRingHom.restrict _ _
      (f.tilt (p := p)).map_mem_plus) w) : C) =
      f.toRingHom (P.tiltTheta p w) := by
  have hw : WittVector.map (RingEquiv.subringCongr Q.tilt_plus).toRingHom
      (WittVector.map ((f.tilt (p := p)).toRingHom.restrict _ _ (f.tilt (p := p)).map_mem_plus) w) =
      WittVector.map ((uniformTilt.map f.toRingHom f.continuous_toRingHom).restrict _ _
        fun _ hy ↦ uniformTilt.map_mem_plusSubring _ _ f.map_mem_plus hy)
        (WittVector.map (RingEquiv.subringCongr P.tilt_plus).toRingHom w) :=
    WittVector.ext fun n ↦ Subtype.ext <| by simp [WittVector.map_coeff]
  rw [tiltTheta_def, tiltTheta_def, RingHom.comp_apply, RingHom.comp_apply, hw]
  exact uniformTilt.theta_map _ _ _ _ f.map_mem_plus _

/-- For a morphism `f : (B, B⁺) → (C, C⁺)` of Huber pairs, `W(f♭)` carries the kernel of `θ_B`
into the kernel of `θ_C`. -/
theorem Hom.ker_tiltTheta_le_comap (f : Hom P Q) :
    RingHom.ker (P.tiltTheta p) ≤ (RingHom.ker (Q.tiltTheta p)).comap
      (WittVector.map ((f.tilt (p := p)).toRingHom.restrict _ _ (f.tilt (p := p)).map_mem_plus)) :=
  fun w hw ↦ by
    rw [Ideal.mem_comap, RingHom.mem_ker]
    exact Subtype.ext <| by
      rw [f.tiltTheta_map w, RingHom.mem_ker.mp hw, ZeroMemClass.coe_zero, map_zero,
        ZeroMemClass.coe_zero]

omit [Nontrivial B] [Nontrivial C] in
/-- **A morphism of Huber pairs is determined by its tilt** when Frobenius is surjective on
`B⁺ ⧸ p`, for instance when `B` is perfectoid: if `f♭ = g♭` then `f = g`. Indeed `f` and `g`
agree on `B⁺ = θ_B(W(B♭⁺))` by the naturality `f ∘ θ_B = θ_C ∘ W(f♭)`, and `B` is a localisation
of `B⁺`. Neither ring needs to be nonzero. -/
theorem Hom.tilt_injective (hF : ∀ x : P.plus, ∃ y, (p : P.plus) ∣ x - y ^ p) :
    Function.Injective (Hom.tilt (p := p) : Hom P Q → Hom (P.tilt (p := p)) (Q.tilt (p := p))) := by
  intro f g h
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact Hom.ext (RingHom.ext fun _ ↦ Subsingleton.elim _ _)
  have := f.toRingHom.domain_nontrivial
  have := P.isRingOfIntegralElements.isLocalization
  refine Hom.ext (IsLocalization.ringHom_ext ((IsUnit.submonoid B).comap P.plus.subtype)
    (RingHom.ext fun b ↦ ?_))
  obtain ⟨w, hw⟩ := P.surjective_tiltTheta hF b
  have hf := f.tiltTheta_map w
  rw [h, hw, g.tiltTheta_map w, hw] at hf
  -- `algebraMap P.plus B b` is the coercion `(b : B)`
  exact hf.symm

end TauCeti.Huber.Pair
