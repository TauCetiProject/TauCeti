/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic

import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Witt vectors of products

Witt vectors are computed coordinatewise: for an arbitrary family of commutative rings `R i`,
the Witt vectors of the projections give a ring isomorphism `W(∏ R i) ≃+* ∏ W(R i)`, under which
the `n`-th Witt coordinate of a family is the family of `n`-th Witt coordinates.

## Main definitions

* `WittVector.piEquiv`: `WittVector p (∀ i, R i) ≃+* ∀ i, WittVector p (R i)`.
* `WittVector.prodEquiv`: `WittVector p (A × B) ≃+* WittVector p A × WittVector p B`.

## Main results

* `WittVector.coeff_piEquiv_apply`, `WittVector.coeff_piEquiv_symm`: Witt coordinates under
  `WittVector.piEquiv`.
* `WittVector.bijective_prod_map`: if `x ↦ (f₁ x, f₂ x)` is bijective, then
  `x ↦ (WittVector.map f₁ x, WittVector.map f₂ x)` is bijective.
* `WittVector.bijective_pi_map`: the same for a family of ring homomorphisms `f i`.
-/

public section

variable {ι : Type*}

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {R : ι → Type*} [∀ i, CommRing (R i)]

/-- **Witt vectors commute with products**: `W(∏ R i) ≃+* ∏ W(R i)`, by the Witt vectors of the
projections; Witt coordinates are taken coordinatewise. -/
noncomputable def piEquiv : WittVector p (∀ i, R i) ≃+* ∀ i, WittVector p (R i) :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ map (Pi.evalRingHom R i)) <| by
    refine ⟨fun x y hxy ↦ ext fun n ↦ funext fun i ↦ ?_, fun y ↦
      ⟨mk p fun n i ↦ (y i).coeff n, funext fun i ↦ ext fun n ↦ by
        rw [RingHom.pi_apply, map_coeff, coeff_mk, Pi.evalRingHom_apply]⟩⟩
    simpa [map_coeff] using congr(($hxy i).coeff n)

variable {p}

@[simp]
theorem piEquiv_apply (x : WittVector p (∀ i, R i)) (i : ι) :
    piEquiv p x i = map (Pi.evalRingHom R i) x :=
  (rfl)

theorem coeff_piEquiv_apply (x : WittVector p (∀ i, R i)) (i : ι) (n : ℕ) :
    (piEquiv p x i).coeff n = x.coeff n i := by
  rw [piEquiv_apply, map_coeff, Pi.evalRingHom_apply]

@[simp]
theorem coeff_piEquiv_symm (y : ∀ i, WittVector p (R i)) (n : ℕ) :
    ((piEquiv p).symm y).coeff n = fun i ↦ (y i).coeff n :=
  funext fun i ↦ by rw [← coeff_piEquiv_apply, RingEquiv.apply_symm_apply]

/-- **Witt vectors commute with binary products**: `W(A × B) ≃+* W(A) × W(B)`, by the Witt vectors
of the two projections. -/
noncomputable def prodEquiv (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] :
    WittVector p (A × B) ≃+* WittVector p A × WittVector p B :=
  RingEquiv.ofBijective ((map (RingHom.fst A B)).prod (map (RingHom.snd A B))) <| by
    refine ⟨fun x y hxy ↦ ext fun n ↦ Prod.ext ?_ ?_, fun q ↦
      ⟨mk p fun n ↦ (q.1.coeff n, q.2.coeff n),
        by refine Prod.ext ?_ ?_ <;> (ext n; simp [map_coeff])⟩⟩
    · simpa [map_coeff] using congrArg (fun w ↦ w.coeff n) (congrArg Prod.fst hxy)
    · simpa [map_coeff] using congrArg (fun w ↦ w.coeff n) (congrArg Prod.snd hxy)

@[simp]
theorem prodEquiv_apply {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    (x : WittVector p (A × B)) :
    prodEquiv p x = (map (RingHom.fst A B) x, map (RingHom.snd A B) x) :=
  (rfl)

@[simp]
theorem coeff_prodEquiv_symm {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    (q : WittVector p A × WittVector p B) (n : ℕ) :
    ((prodEquiv p).symm q).coeff n = (q.1.coeff n, q.2.coeff n) := by
  have h1 := congrArg (fun w ↦ w.coeff n) (congrArg Prod.fst ((prodEquiv p).apply_symm_apply q))
  have h2 := congrArg (fun w ↦ w.coeff n) (congrArg Prod.snd ((prodEquiv p).apply_symm_apply q))
  rw [prodEquiv_apply, map_coeff] at h1 h2
  exact Prod.ext h1 h2

/-- If two ring homomorphisms `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂`,
then `WittVector.map f₁` and `WittVector.map f₂` identify `WittVector p A` with
`WittVector p B₁ × WittVector p B₂`. -/
theorem bijective_prod_map {p : ℕ} [Fact p.Prime] {A B₁ B₂ : Type*} [CommRing A] [CommRing B₁]
    [CommRing B₂] (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    (h : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun x : WittVector p A ↦ (map f₁ x, map f₂ x) := by
  have h' : Function.Bijective (f₁.prod f₂) := h
  let e : A ≃+* B₁ × B₂ := RingEquiv.ofBijective (f₁.prod f₂) h'
  have hcomp : (fun x : WittVector p A ↦ (map f₁ x, map f₂ x)) =
      (prodEquiv p) ∘ mapEquiv e := funext fun x ↦ by
    simp only [Function.comp_apply, prodEquiv_apply, mapEquiv_apply, ← RingHom.comp_apply,
      ← map_comp]
    exact Prod.ext
      (congrArg (fun g ↦ map g x) (RingHom.fst_comp_prod f₁ f₂).symm)
      (congrArg (fun g ↦ map g x) (RingHom.snd_comp_prod f₁ f₂).symm)
  rw [hcomp]
  exact (prodEquiv p).bijective.comp (mapEquiv e).bijective

/-- If ring homomorphisms `f i : A →+* B i` identify `A` with `∀ i, B i`, then the maps
`WittVector.map (f i)` identify `WittVector p A` with `∀ i, WittVector p (B i)`. -/
theorem bijective_pi_map {p : ℕ} [Fact p.Prime] {ι A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] {f : ∀ i, A →+* B i} (h : Function.Bijective (RingHom.pi f)) :
    Function.Bijective (RingHom.pi fun i ↦ map (p := p) (f i)) := by
  have hcomp : ⇑(RingHom.pi fun i ↦ map (p := p) (f i)) =
      piEquiv p ∘ mapEquiv (RingEquiv.ofBijective _ h) := funext fun x ↦ funext fun i ↦ by
    simp only [Function.comp_apply, piEquiv_apply, mapEquiv_apply, ← RingHom.comp_apply,
      ← map_comp]
    exact congrArg (fun g ↦ map g x) (RingHom.ext fun _ ↦ rfl)
  rw [hcomp]
  exact (piEquiv p).bijective.comp (mapEquiv _).bijective

end WittVector
