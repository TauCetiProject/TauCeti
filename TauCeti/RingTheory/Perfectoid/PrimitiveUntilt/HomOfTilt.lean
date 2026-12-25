/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.OfTilt

/-!
# Morphisms of Huber pairs from morphisms of their tilts

Let `(B, B⁺)` and `(C, C⁺)` be Huber pairs on nonzero complete Hausdorff uniform Tate rings in
which `p` is topologically nilpotent and whose tilts are Tate rings, and suppose that Frobenius is
surjective on `B⁺ ⧸ p` and on `C⁺ ⧸ p`, as it is when `B` and `C` are perfectoid. A morphism of
Huber pairs `f : (B, B⁺) → (C, C⁺)` has a tilt `f♭ : (B♭, B♭⁺) → (C♭, C♭⁺)`, and `W(f♭)` carries
the kernel of Fontaine's map `θ_B : W(B♭⁺) → B⁺` into that of `θ_C`.

This file proves the converse: a morphism `g : (B♭, B♭⁺) → (C♭, C♭⁺)` with
`W(g)(ker θ_B) ⊆ ker θ_C` is the tilt of exactly one morphism `(B, B⁺) → (C, C⁺)`. Under the
isomorphisms `untilt p (B♭, B♭⁺) (ker θ_B) ≃+* B` and `untilt p (C♭, C♭⁺) (ker θ_C) ≃+* C` of
`TauCeti.Huber.Pair.untiltTiltEquiv`, it is the map of untilts `untilt.map g` induced by `g`. So
morphisms `(B, B⁺) → (C, C⁺)` are in bijection with morphisms of tilts compatible with the
kernels of `θ` (`TauCeti.Huber.Pair.tiltHomEquiv`), compatibly with identities and composition.
This is the full faithfulness of the functor `(S, S⁺) ↦ (S♭, S♭⁺, ker θ_S)` from perfectoid Tate
pairs to triples `(R, R⁺, J)`, through which Scholze classifies the untilts of a perfectoid Tate
pair of characteristic `p` by primitive ideals of `W(R⁺)`.

The tilt of the lift is identified through the sharp maps: the lift sends `x♯ = x⁽⁰⁾` to
`(g x)♯` (`TauCeti.Huber.Pair.Hom.ofTilt_coeff_zero`), and a multiplicative map between tilts is
determined by the zeroth coordinates of its values, since `x⁽ⁿ⁾` is the zeroth coordinate of the
`pⁿ`-th root of `x` (`TauCeti.Perfectoid.uniformTilt.monoidHom_ext`).

## Main definitions

* `TauCeti.Huber.Pair.Hom.ofTilt`: the morphism `(B, B⁺) → (C, C⁺)` whose tilt is a given
  morphism `g` of tilts with `W(g)(ker θ_B) ⊆ ker θ_C`.
* `TauCeti.Huber.Pair.tiltHomEquiv`: morphisms `(B, B⁺) → (C, C⁺)` are equivalent to the morphisms
  of tilts carrying `ker θ_B` into `ker θ_C`.

## Main results

* `TauCeti.Perfectoid.uniformTilt.monoidHom_ext`: two multiplicative maps between tilts
  agree if the zeroth coordinates of their values do.
* `TauCeti.Huber.Pair.Hom.ofTilt_tiltTheta`, `TauCeti.Huber.Pair.Hom.ofTilt_coeff_zero`: the lift
  sends `θ_B w` to `θ_C (W(g) w)` and `x♯` to `(g x)♯`.
* `TauCeti.Huber.Pair.Hom.tilt_ofTilt`, `TauCeti.Huber.Pair.Hom.ofTilt_tilt`: `ofTilt` and `tilt`
  are mutually inverse.
* `TauCeti.Huber.Pair.Hom.exists_tilt_eq_iff`: a morphism of tilts is the tilt of a morphism
  exactly when `W(g)` carries `ker θ_B` into `ker θ_C`.
* `TauCeti.Huber.Pair.Hom.ofTilt_id`, `TauCeti.Huber.Pair.Hom.ofTilt_comp`: `ofTilt` preserves
  identities and composition.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.14 and Theorem 3.17.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 6.2.11.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes,
  Theorem 2.3.9.
-/

public section

open TauCeti.Perfectoid WittVector

namespace TauCeti.Perfectoid.uniformTilt

open TauCeti.Huber

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
  [Fact (IsTopologicallyNilpotent (p : B))] {C : Type*} [CommRing C] [UniformSpace C]
  [IsUniformAddGroup C] [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
  [IsUniform C] [Fact (IsTopologicallyNilpotent (p : C))]

/-- **A multiplicative map between tilts is determined by the zeroth coordinates of its values.**
The coordinate `x⁽ⁿ⁾` is the zeroth coordinate of the `pⁿ`-th root `y` of `x`, and `f` and `g`
commute with `pⁿ`-th powers, so `(f x)⁽ⁿ⁾ = (f y)⁽⁰⁾ = (g y)⁽⁰⁾ = (g x)⁽ⁿ⁾`. -/
theorem monoidHom_ext {f g : uniformTilt p B →* uniformTilt p C}
    (h : ∀ x, coeff p C 0 (f x) = coeff p C 0 (g x)) : f = g := by
  refine MonoidHom.ext fun x ↦ ext fun n ↦ ?_
  -- the `pⁿ`-th root of `x`, obtained by shifting its coordinates
  let y : uniformTilt p B := mk (fun k ↦ coeff p B (k + n) x) fun k ↦ by
    rw [Nat.add_right_comm]
    exact coeff_pow_p x (k + n)
  have hy : y ^ p ^ n = x := ext fun k ↦ by
    rw [map_pow, coeff_mk, coeff_pow_p_pow]
  have hz (z : uniformTilt p C) : coeff p C n (z ^ p ^ n) = coeff p C 0 z := by
    rw [map_pow, ← coeff_pow_p_pow z 0 n, zero_add]
  rw [← hy, map_pow f, map_pow g, hz, hz, h]

end TauCeti.Perfectoid.uniformTilt

namespace TauCeti.Huber.Pair

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]
  [Nontrivial B] {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
  [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)] [Nontrivial C]
  {P : Pair B} {Q : Pair C}

namespace Hom

variable (hF : ∀ x : P.plus, ∃ y, (p : P.plus) ∣ x - y ^ p)
  (hG : ∀ x : Q.plus, ∃ y, (p : Q.plus) ∣ x - y ^ p)
  (g : Hom (P.tilt (p := p)) (Q.tilt (p := p)))
  (hg : RingHom.ker (P.tiltTheta p) ≤ (RingHom.ker (Q.tiltTheta p)).comap
    (WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus)))

/-- **The morphism of Huber pairs with a given tilt.** For a morphism
`g : (B♭, B♭⁺) → (C♭, C♭⁺)` of tilts such that `W(g)` carries `ker θ_B` into `ker θ_C`, this is
the morphism `(B, B⁺) → (C, C⁺)` obtained from the map of untilts `untilt.map g` through the
isomorphisms `untiltTiltEquiv` of `B` and `C` with the untilts of their tilts along `ker θ`. Its
tilt is `g` (`tilt_ofTilt`). -/
noncomputable def ofTilt : Hom P Q where
  toRingHom := (Q.untiltTiltEquiv hG : _ →+* C).comp
    ((untilt.map g.toRingHom g.map_mem_plus hg).comp
      ((P.untiltTiltEquiv hF).symm : B →+* _))
  continuous_toRingHom :=
    (Q.isHomeomorph_untiltTiltEquiv hG).continuous.comp
      ((untilt.continuous_map _ g.continuous_toRingHom _ hg).comp
        ((P.untiltTiltEquiv hF).toEquiv.continuous_symm_iff.mpr
          (P.isHomeomorph_untiltTiltEquiv hF).isOpenMap))
  map_mem_plus b hb := by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe,
      ← mem_untiltPlus_iff_untiltTiltEquiv_mem]
    refine untilt.map_mem_untiltPlus _ _ hg ?_
    rwa [mem_untiltPlus_iff_untiltTiltEquiv_mem, RingEquiv.apply_symm_apply]

/-- The underlying ring homomorphism of `ofTilt` is the map of untilts induced by `g`, read through
the isomorphisms `untiltTiltEquiv`. -/
theorem toRingHom_ofTilt_apply (b : B) :
    (ofTilt hF hG g hg).toRingHom b = Q.untiltTiltEquiv hG
      (untilt.map g.toRingHom g.map_mem_plus hg ((P.untiltTiltEquiv hF).symm b)) :=
  (rfl)

/-- **The lift is compatible with `θ`**: it sends `θ_B w` to `θ_C (W(g) w)` for every
`w ∈ W(B♭⁺)`. -/
@[simp]
theorem ofTilt_tiltTheta (w : WittVector p (P.tilt (p := p)).plus) :
    (ofTilt hF hG g hg).toRingHom (P.tiltTheta p w) =
      Q.tiltTheta p (WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus) w) := by
  rw [toRingHom_ofTilt_apply, untiltTiltEquiv_symm_tiltTheta, untilt.algebraMap_apply,
    untilt.map_algebraMap, ← untilt.algebraMap_apply, untiltTiltEquiv_algebraMap]

/-- **The lift is compatible with the sharp maps**: it sends `x♯ = x⁽⁰⁾` to `(g x)♯` for every
`x ∈ B♭`. -/
@[simp]
theorem ofTilt_coeff_zero (x : uniformTilt p B) :
    (ofTilt hF hG g hg).toRingHom (uniformTilt.coeff p B 0 x) =
      uniformTilt.coeff p C 0 (g.toRingHom x) := by
  rw [toRingHom_ofTilt_apply, untiltTiltEquiv_symm_coeff_zero, untilt.map_sharp,
    untiltTiltEquiv_sharp]

/-- **The tilt of `ofTilt g` is `g`.** Both are multiplicative maps `B♭ → C♭` sending `x` to an
element with zeroth coordinate `(g x)♯`, by `ofTilt_coeff_zero`. -/
@[simp]
theorem tilt_ofTilt : (ofTilt hF hG g hg).tilt (p := p) = g := by
  refine Hom.ext (RingHom.toMonoidHom_injective
    (uniformTilt.monoidHom_ext fun x ↦ ?_))
  simp [uniformTilt.coeff_map]

/-- **A morphism of Huber pairs is `ofTilt` of its tilt.** -/
@[simp]
theorem ofTilt_tilt (f : Hom P Q) : ofTilt hF hG (f.tilt (p := p)) f.ker_tiltTheta_le_comap = f :=
  tilt_injective hF (tilt_ofTilt hF hG _ _)

include hF hG in
/-- **The morphisms of tilts that come from morphisms of Huber pairs**: a morphism
`g : (B♭, B♭⁺) → (C♭, C♭⁺)` is the tilt of a morphism `(B, B⁺) → (C, C⁺)` exactly when `W(g)`
carries `ker θ_B` into `ker θ_C`. -/
theorem exists_tilt_eq_iff :
    (∃ f : Hom P Q, f.tilt (p := p) = g) ↔ RingHom.ker (P.tiltTheta p) ≤
      (RingHom.ker (Q.tiltTheta p)).comap
        (WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus)) := by
  refine ⟨?_, fun hg ↦ ⟨ofTilt hF hG g hg, tilt_ofTilt hF hG g hg⟩⟩
  rintro ⟨f, rfl⟩
  exact f.ker_tiltTheta_le_comap

/-- **`ofTilt` preserves identities**: the lift of the identity of `(B♭, B♭⁺)` is the identity
of `(B, B⁺)`. -/
@[simp]
theorem ofTilt_id :
    ofTilt hF hF (Hom.id (P.tilt (p := p)))
      (tilt_id (p := p) P ▸ (Hom.id P).ker_tiltTheta_le_comap) = Hom.id P :=
  tilt_injective hF (by rw [tilt_ofTilt, tilt_id])

variable {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D] [IsUniform D]
  [Fact (IsTopologicallyNilpotent (p : D))] [IsTateRing (uniformTilt p D)] [Nontrivial D]
  {R : Pair D}

/-- **`ofTilt` preserves composition**: the lift of a composite of morphisms of tilts is the
composite of their lifts. -/
theorem ofTilt_comp (hH : ∀ x : R.plus, ∃ y, (p : R.plus) ∣ x - y ^ p)
    (g₁ : Hom (P.tilt (p := p)) (Q.tilt (p := p)))
    (h₁ : RingHom.ker (P.tiltTheta p) ≤ (RingHom.ker (Q.tiltTheta p)).comap
      (WittVector.map (g₁.toRingHom.restrict _ _ g₁.map_mem_plus)))
    (g₂ : Hom (Q.tilt (p := p)) (R.tilt (p := p)))
    (h₂ : RingHom.ker (Q.tiltTheta p) ≤ (RingHom.ker (R.tiltTheta p)).comap
      (WittVector.map (g₂.toRingHom.restrict _ _ g₂.map_mem_plus))) :
    ofTilt hF hH (g₂.comp g₁) (by
        have h := ((ofTilt hG hH g₂ h₂).comp (ofTilt hF hG g₁ h₁)).ker_tiltTheta_le_comap (p := p)
        rwa [tilt_comp, tilt_ofTilt, tilt_ofTilt] at h) =
      (ofTilt hG hH g₂ h₂).comp (ofTilt hF hG g₁ h₁) :=
  tilt_injective hF (by rw [tilt_ofTilt, tilt_comp, tilt_ofTilt, tilt_ofTilt])

end Hom

variable (hF : ∀ x : P.plus, ∃ y, (p : P.plus) ∣ x - y ^ p)
  (hG : ∀ x : Q.plus, ∃ y, (p : Q.plus) ∣ x - y ^ p)

/-- **Morphisms of Huber pairs are morphisms of tilts compatible with `θ`**: tilting is a
bijection from the morphisms `(B, B⁺) → (C, C⁺)` onto the morphisms
`g : (B♭, B♭⁺) → (C♭, C♭⁺)` such that `W(g)` carries `ker θ_B` into `ker θ_C`. Its inverse is
`TauCeti.Huber.Pair.Hom.ofTilt`. -/
noncomputable def tiltHomEquiv :
    Hom P Q ≃ {g : Hom (P.tilt (p := p)) (Q.tilt (p := p)) // RingHom.ker (P.tiltTheta p) ≤
      (RingHom.ker (Q.tiltTheta p)).comap
        (WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus))} where
  toFun f := ⟨f.tilt, f.ker_tiltTheta_le_comap⟩
  invFun g := Hom.ofTilt hF hG g.val g.property
  left_inv := Hom.ofTilt_tilt hF hG
  right_inv g := Subtype.ext (Hom.tilt_ofTilt hF hG g.val g.property)

/-- `tiltHomEquiv` sends a morphism of Huber pairs to its tilt. -/
@[simp]
theorem coe_tiltHomEquiv_apply (f : Hom P Q) : (tiltHomEquiv hF hG f : Hom _ _) = f.tilt (p := p) :=
  (rfl)

/-- The inverse of `tiltHomEquiv` is `TauCeti.Huber.Pair.Hom.ofTilt`. -/
@[simp]
theorem tiltHomEquiv_symm_apply (g : {g : Hom (P.tilt (p := p)) (Q.tilt (p := p)) //
    RingHom.ker (P.tiltTheta p) ≤ (RingHom.ker (Q.tiltTheta p)).comap
      (WittVector.map (g.toRingHom.restrict _ _ g.map_mem_plus))}) :
    (tiltHomEquiv hF hG).symm g = Hom.ofTilt hF hG g.val g.property :=
  (rfl)

end TauCeti.Huber.Pair
