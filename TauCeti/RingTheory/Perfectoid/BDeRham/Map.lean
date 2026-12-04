/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Localization.Action

import TauCeti.Algebra.Group.Submonoid.Membership

/-!
# Functoriality of the de Rham period rings and their Galois actions

Let `p` be a prime and `R` a `p`-adically complete ring in which `p` is not a unit. Mathlib's
de Rham period ring `B_dR⁺(R)` (`BDeRhamPlus R p`) is the completion of `A_inf(R)[1/p]`, where
`A_inf(R) = W(R♭)`, along the kernel of Fontaine's map `θ`, and `B_dR(R)` (`BDeRham R p`) inverts
the generators of that kernel. A ring homomorphism `f : R →+* S` induces `f♭ : R♭ → S♭`
(`PreTilt.map`) and `W(f♭) : W(R♭) → W(S♭)`, which commutes with `θ` (`WittVector.theta_natural`).
After inverting `p` it therefore carries `ker θ_R` into `ker θ_S`, and so extends to the
completions. This makes `B_dR⁺` a functor of `R`, compatible with `θ` and, for valuation rings of
characteristic-zero fields, with the residue map `B_dR⁺(O) → C`.

In particular a monoid acting on `R` by ring endomorphisms acts on `B_dR⁺(R)`, and a group acting
by ring automorphisms also acts on `B_dR(R)`, since an automorphism permutes the generators of
`ker θ`. For `R` the valuation ring of `ℂ_p` and the absolute Galois group of a `p`-adic field,
this is Fontaine's Galois action on the de Rham period rings, the action through which the
semilinear `B_dR⁺`-representations of a `p`-adic Galois group are defined.

## Main definitions

* `BDeRhamPlus.map p f : BDeRhamPlus R p →+* BDeRhamPlus S p`: the map induced by `f : R →+* S`.
* `BDeRhamPlus.mapEquiv p e : BDeRhamPlus R p ≃+* BDeRhamPlus S p`: the isomorphism induced by
  `e : R ≃+* S`.
* `BDeRhamPlus.instMulSemiringAction`: a monoid `G` acting on `R` by ring endomorphisms acts on
  `BDeRhamPlus R p`, `g` acting by `BDeRhamPlus.map p g` (`BDeRhamPlus.smul_def`).
* `BDeRham.mapEquiv p e : BDeRham R p ≃+* BDeRham S p`: the isomorphism induced by `e : R ≃+* S`.
* `BDeRham.instMulSemiringAction`: a group `G` acting on `R` by ring automorphisms acts on
  `BDeRham R p`, `g` acting by `BDeRham.mapEquiv` of its action on `R`
  (`BDeRham.smul_eq_mapEquiv`).

## Main results

* `BDeRhamPlus.map_algebraMap`: on the image of `A_inf(R)`, `BDeRhamPlus.map p f` is `W(f♭)`.
* `BDeRhamPlus.map_id`, `BDeRhamPlus.map_comp`: functoriality; likewise
  `BDeRhamPlus.mapEquiv_refl`, `BDeRhamPlus.mapEquiv_trans`, `BDeRham.mapEquiv_refl` and
  `BDeRham.mapEquiv_trans` for the induced isomorphisms.
* `TauCeti.fontaineThetaBDeRhamPlus_map`: naturality of `θ : B_dR⁺(R) → R[1/p]`.
* `TauCeti.bDeRhamPlusResidue_map` and `TauCeti.bDeRhamPlusResidue_smul`: naturality and
  Galois equivariance of the residue map `B_dR⁺(O) → C`.
* `BDeRham.map_bDeRhamDenominators`: a ring isomorphism `R ≃+* S` carries the denominators of
  `B_dR(R)` onto those of `B_dR(S)`; `BDeRham.mapEquiv_algebraMap`: `BDeRham.mapEquiv p e`
  extends `BDeRhamPlus.map p e`.
* `BDeRham.isUnit_algebraMap_smul`: a group action on `R` preserves the denominators of `B_dR(R)`.
* `BDeRham.smul_algebraMap`: the map `B_dR⁺(R) → B_dR(R)` is equivariant.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.5.1–1.5.7,
  pp. 71–74.
-/

public section

open Ideal WittVector

namespace BDeRhamPlus

/-- A ring homomorphism sends the powers of `p` to powers of `p`. -/
private theorem powers_le_comap (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    Submonoid.powers (p : A) ≤ (Submonoid.powers (p : B)).comap f := by
  simpa using Submonoid.powers_le_comap_powers f (p : A)

/-- The map `A[1/p] → B[1/p]` induced by a ring homomorphism `f : A →+* B`. -/
private noncomputable def invertPMap (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) : Localization.Away (p : A) →+* Localization.Away (p : B) :=
  IsLocalization.map _ f (powers_le_comap p f)

private theorem invertPMap_algebraMap (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) : invertPMap p f (algebraMap A _ a) = algebraMap B _ (f a) :=
  IsLocalization.map_eq _ _

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]

/-- The map `A_inf(R)[1/p] → A_inf(S)[1/p]` induced by `f : R →+* S`. -/
private noncomputable abbrev ainfMap (f : R →+* S) :
    Localization.Away (p : WittVector p (PreTilt R p)) →+*
      Localization.Away (p : WittVector p (PreTilt S p)) :=
  invertPMap p (WittVector.map (p := p) (PreTilt.map p f))

/-- Fontaine's map inverting `p` is natural: `θ_S ∘ ainfMap f = f ∘ θ_R` after inverting `p`. -/
private theorem fontaineThetaInvertP_ainfMap (f : R →+* S)
    (F : Localization.Away (p : R) →+* Localization.Away (p : S))
    (hF : ∀ r, F (algebraMap R _ r) = algebraMap S _ (f r))
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThetaInvertP S p (ainfMap p f x) = F (fontaineThetaInvertP R p x) := by
  have h : (fontaineThetaInvertP S p).comp (ainfMap p f) = F.comp (fontaineThetaInvertP R p) :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p))) <|
      RingHom.ext fun w ↦ by
        simp [invertPMap_algebraMap, hF]
  exact congr($h x)

private theorem ker_le_comap_ainfMap (f : R →+* S) :
    RingHom.ker (fontaineThetaInvertP R p) ≤
      (RingHom.ker (fontaineThetaInvertP S p)).comap (ainfMap p f) := fun x hx ↦ by
  rw [mem_comap, RingHom.mem_ker,
    fontaineThetaInvertP_ainfMap p f (invertPMap p f) (invertPMap_algebraMap p f)]
  rw [RingHom.mem_ker] at hx
  rw [hx, map_zero]

/-- `ainfMap p f` as a `ℤ`-algebra homomorphism, for the functoriality of adic completions. -/
private noncomputable def ainfAlgHom (f : R →+* S) :
    Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ]
      Localization.Away (p : WittVector p (PreTilt S p)) :=
  { ainfMap p f with commutes' := fun n ↦ by simp }

/-- The map of de Rham period rings `B_dR⁺(R) → B_dR⁺(S)` induced by `f : R →+* S`. -/
noncomputable def map (f : R →+* S) : BDeRhamPlus R p →+* BDeRhamPlus S p :=
  (AdicCompletion.mapₐ (ainfAlgHom p f) (ker_le_comap_ainfMap p f)).toRingHom

omit [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
private theorem ainfAlgHom_apply (f : R →+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) : ainfAlgHom p f x = ainfMap p f x :=
  (rfl)

omit [IsAdicComplete (span {(p : R)}) R] in
private theorem ainfMap_id (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    ainfMap p (RingHom.id R) x = x := by
  simp [invertPMap, PreTilt.map_id, WittVector.map_id, IsLocalization.map_id]

omit [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S]
  [IsAdicComplete (span {(p : T)}) T] in
private theorem ainfMap_comp (g : S →+* T) (f : R →+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    ainfMap p (g.comp f) x = ainfMap p g (ainfMap p f x) := by
  simp only [ainfMap, invertPMap, PreTilt.map_comp, WittVector.map_comp]
  exact (IsLocalization.map_map _ _ x).symm

variable (R) in
/-- The first truncation `B_dR⁺(R) → A_inf(R)[1/p] ⧸ ker θ`. -/
private noncomputable def evalOne :
    BDeRhamPlus R p →+* Localization.Away (p : WittVector p (PreTilt R p)) ⧸
      RingHom.ker (fontaineThetaInvertP R p) :=
  (AdicCompletion.evalOneₐ _).toRingHom

-- `AdicCompletion.evalOneₐ_of` restated across the synonym `BDeRhamPlus R p` of the adic
-- completion: `rw` with it fails at instance transparency, which does not unfold `BDeRhamPlus`.
private theorem evalOne_algebraMap (y : Localization.Away (p : WittVector p (PreTilt R p))) :
    evalOne p R (algebraMap _ (BDeRhamPlus R p) y) = Ideal.Quotient.mk _ y :=
  AdicCompletion.evalOneₐ_of _ y

/-- Every element of `B_dR⁺(R)` is congruent modulo `ker θ` to an element of `A_inf(R)[1/p]`, namely
to any representative of its first truncation. -/
private theorem sub_algebraMap_mem_ker {x : BDeRhamPlus R p}
    {y : Localization.Away (p : WittVector p (PreTilt R p))}
    (hy : Ideal.Quotient.mk _ y = evalOne p R x) :
    x - algebraMap _ (BDeRhamPlus R p) y ∈ RingHom.ker (TauCeti.fontaineThetaBDeRhamPlus R p) := by
  rw [TauCeti.ker_fontaineThetaBDeRhamPlus]
  exact (RingHom.mem_ker (f := evalOne p R)).mpr (by rw [map_sub, evalOne_algebraMap, hy, sub_self])

private theorem evalOne_map (f : R →+* S) (x : BDeRhamPlus R p) :
    evalOne p S (map p f x) =
      Ideal.quotientMap _ (ainfMap p f) (ker_le_comap_ainfMap p f) (evalOne p R x) :=
  AdicCompletion.evalOneₐ_mapₐ (ainfAlgHom p f) (ker_le_comap_ainfMap p f) x

-- `TauCeti.fontaineThetaBDeRhamPlus_apply` restated through `evalOne`, so that it can be
-- combined by `rw` with `evalOne_map`: `rw` does not unfold `evalOne` to `AdicCompletion.evalOneₐ`.
/-- `θ` on `B_dR⁺(R)` factors through the first truncation. -/
private theorem fontaineThetaBDeRhamPlus_eq_kerLift (x : BDeRhamPlus R p) :
    TauCeti.fontaineThetaBDeRhamPlus R p x =
      (fontaineThetaInvertP R p).kerLift (evalOne p R x) :=
  TauCeti.fontaineThetaBDeRhamPlus_apply R p x

/-- On the image of `A_inf(R)[1/p]`, the map of de Rham period rings is `ainfMap p f`. -/
private theorem map_algebraMap_localization (f : R →+* S)
    (y : Localization.Away (p : WittVector p (PreTilt R p))) :
    map p f (algebraMap _ (BDeRhamPlus R p) y) = algebraMap _ (BDeRhamPlus S p) (ainfMap p f y) :=
  AdicCompletion.mapₐ_of _ _ y

/-- On the image of `A_inf(R) = W(R♭)`, the map of de Rham period rings is the map of Witt vectors
of the tilts induced by `f`. -/
@[simp]
theorem map_algebraMap (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    map p f (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) (BDeRhamPlus R p)
      (algebraMap _ _ w)) =
      algebraMap (Localization.Away (p : WittVector p (PreTilt S p))) (BDeRhamPlus S p)
        (algebraMap _ _ (WittVector.map (p := p) (PreTilt.map p f) w)) :=
  (map_algebraMap_localization p f _).trans (congrArg _ (invertPMap_algebraMap p _ w))

/-- The identity of `R` induces the identity of `B_dR⁺(R)`. -/
@[simp]
theorem map_id : map p (RingHom.id R) = RingHom.id (BDeRhamPlus R p) := by
  have h : ainfAlgHom p (RingHom.id R) = AlgHom.id ℤ _ :=
    AlgHom.ext fun y ↦ (ainfAlgHom_apply p _ y).trans (ainfMap_id p y)
  -- `BDeRhamPlus R p` is by definition the adic completion, so both sides are its identity.
  simp only [map, h, AdicCompletion.mapₐ_id]
  rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (g : S →+* T) (f : R →+* S) :
    map p (g.comp f) = (map p g).comp (map p f) := by
  have h : ainfAlgHom p (g.comp f) = (ainfAlgHom p g).comp (ainfAlgHom p f) :=
    AlgHom.ext fun y ↦ (ainfAlgHom_apply p _ y).trans (ainfMap_comp p g f y)
  simp only [map, h]
  exact congrArg AlgHom.toRingHom (AdicCompletion.mapₐ_comp _ _ _ _).symm

/-- Pointwise form of `BDeRhamPlus.map_comp`. -/
@[simp]
theorem map_map (g : S →+* T) (f : R →+* S) (x : BDeRhamPlus R p) :
    map p g (map p f x) = map p (g.comp f) x := by
  rw [map_comp, RingHom.comp_apply]

/-- **Naturality of Fontaine's map.** For `f : R →+* S` and the map `F : R[1/p] → S[1/p]` it
induces, `θ_S (map f x) = F (θ_R x)` on `B_dR⁺(R)`. -/
theorem _root_.TauCeti.fontaineThetaBDeRhamPlus_map (f : R →+* S)
    (F : Localization.Away (p : R) →+* Localization.Away (p : S))
    (hF : ∀ r, F (algebraMap R _ r) = algebraMap S _ (f r)) (x : BDeRhamPlus R p) :
    TauCeti.fontaineThetaBDeRhamPlus S p (map p f x) =
      F (TauCeti.fontaineThetaBDeRhamPlus R p x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalOne p R x)
  rw [fontaineThetaBDeRhamPlus_eq_kerLift, fontaineThetaBDeRhamPlus_eq_kerLift, evalOne_map, ← hy,
    Ideal.quotientMap_mk, RingHom.kerLift_mk, RingHom.kerLift_mk]
  exact fontaineThetaInvertP_ainfMap p f F hF y

/-- The isomorphism of de Rham period rings `B_dR⁺(R) ≃+* B_dR⁺(S)` induced by `e : R ≃+* S`. -/
noncomputable def mapEquiv (e : R ≃+* S) : BDeRhamPlus R p ≃+* BDeRhamPlus S p :=
  RingEquiv.ofRingHom (map p e) (map p e.symm)
    (by rw [← map_comp, RingEquiv.comp_symm, map_id])
    (by rw [← map_comp, RingEquiv.symm_comp, map_id])

@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : BDeRhamPlus R p) : mapEquiv p e x = map p e x :=
  (rfl)

@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv p e).symm = mapEquiv p e.symm :=
  (rfl)

/-- The identity of `R` induces the identity of `B_dR⁺(R)`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv p (RingEquiv.refl R) = RingEquiv.refl (BDeRhamPlus R p) :=
  RingEquiv.ext fun x ↦ by rw [mapEquiv_apply, RingEquiv.toRingHom_refl, map_id]; rfl

/-- The isomorphism induced by a composite is the composite of the induced isomorphisms. -/
theorem mapEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) :
    mapEquiv p (e.trans e') = (mapEquiv p e).trans (mapEquiv p e') :=
  RingEquiv.ext fun x ↦ by rw [mapEquiv_apply, RingEquiv.toRingHom_trans, map_comp]; rfl

/-- `map p f` carries the kernel of Fontaine's map on `B_dR⁺(R)` into that on `B_dR⁺(S)`. -/
theorem map_mem_ker_fontaineThetaBDeRhamPlus (f : R →+* S) {x : BDeRhamPlus R p}
    (hx : x ∈ RingHom.ker (TauCeti.fontaineThetaBDeRhamPlus R p)) :
    map p f x ∈ RingHom.ker (TauCeti.fontaineThetaBDeRhamPlus S p) := by
  rw [RingHom.mem_ker] at hx ⊢
  rw [TauCeti.fontaineThetaBDeRhamPlus_map p f (invertPMap p f) (invertPMap_algebraMap p f), hx,
    map_zero]

section Action

variable (G : Type*) [Monoid G] [MulSemiringAction G R]

/-- **The Galois action on `B_dR⁺`.** A monoid `G` acting on `R` by ring endomorphisms acts on
`B_dR⁺(R)` by ring endomorphisms, `g` acting by `BDeRhamPlus.map p g`. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (BDeRhamPlus R p) :=
  MulSemiringAction.compHom _
    { toFun g := map p (MulSemiringAction.toRingHom G R g)
      map_one' := by
        rw [(RingHom.ext (one_smul G) : MulSemiringAction.toRingHom G R 1 = RingHom.id R), map_id,
          RingHom.one_def]
      map_mul' g h := by
        rw [(RingHom.ext (mul_smul g h) : MulSemiringAction.toRingHom G R (g * h) =
          (MulSemiringAction.toRingHom G R g).comp (MulSemiringAction.toRingHom G R h)), map_comp,
          RingHom.mul_def] }

variable {G}

/-- An element `g` of `G` acts on `B_dR⁺(R)` by the map induced by its action on `R`. -/
theorem smul_def (g : G) (x : BDeRhamPlus R p) :
    g • x = map p (MulSemiringAction.toRingHom G R g) x :=
  (rfl)

end Action

/-- Two ring homomorphisms out of `B_dR⁺(R)` that kill `ker θ` agree as soon as they agree on the
image of `A_inf(R) = W(R♭)`. -/
private theorem ringHom_ext_of_ker_le {A : Type*} [CommRing A] {ψ₁ ψ₂ : BDeRhamPlus R p →+* A}
    (h₁ : RingHom.ker (TauCeti.fontaineThetaBDeRhamPlus R p) ≤ RingHom.ker ψ₁)
    (h₂ : RingHom.ker (TauCeti.fontaineThetaBDeRhamPlus R p) ≤ RingHom.ker ψ₂)
    (h : ∀ w : WittVector p (PreTilt R p),
      ψ₁ (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) _ (algebraMap _ _ w)) =
      ψ₂ (algebraMap (Localization.Away (p : WittVector p (PreTilt R p))) _ (algebraMap _ _ w))) :
    ψ₁ = ψ₂ := by
  have hloc : ψ₁.comp (algebraMap (Localization.Away (p : WittVector p (PreTilt R p)))
      (BDeRhamPlus R p)) = ψ₂.comp (algebraMap _ _) :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p))) <|
      RingHom.ext fun w ↦ h w
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalOne p R x)
  have hk₁ := h₁ (sub_algebraMap_mem_ker p hy)
  have hk₂ := h₂ (sub_algebraMap_mem_ker p hy)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hk₁ hk₂
  rw [hk₁, hk₂]
  exact congr($hloc y)

section Residue

variable {C C' : Type*} [Field C] [CharZero C] [Field C'] [CharZero C']
  {O : ValuationSubring C} {O' : ValuationSubring C'}
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
  [Fact ¬IsUnit (p : O')] [IsAdicComplete (span {(p : O')}) O']

-- `TauCeti.bDeRhamPlusResidue_of` restated with `toBDeRhamPlus` unfolded to the composite of
-- algebra maps, the form in which `map_algebraMap` states its result.
omit [IsAdicComplete (span {(p : O')}) O'] [Fact ¬IsUnit (p : O')] in
private theorem residue_algebraMap (w : WittVector p (PreTilt O p)) :
    TauCeti.bDeRhamPlusResidue p C O
        (algebraMap (Localization.Away (p : WittVector p (PreTilt O p))) _ (algebraMap _ _ w)) =
      (WittVector.fontaineTheta O p w : C) := by
  rw [← TauCeti.toBDeRhamPlus_apply]
  exact TauCeti.bDeRhamPlusResidue_of p C O w

/-- **Naturality of the residue map.** If `f : O →+* O'` is the restriction of `φ : C →+* C'` to
valuation subrings, then `B_dR⁺(O) → C` and `B_dR⁺(O') → C'` intertwine `map p f` and `φ`. -/
theorem _root_.TauCeti.bDeRhamPlusResidue_map (φ : C →+* C') (f : O →+* O')
    (hf : ∀ r, (f r : C') = φ r) (x : BDeRhamPlus O p) :
    TauCeti.bDeRhamPlusResidue p C' O' (map p f x) = φ (TauCeti.bDeRhamPlusResidue p C O x) := by
  refine congr($(ringHom_ext_of_ker_le p
    (ψ₁ := (TauCeti.bDeRhamPlusResidue p C' O').comp (map p f))
    (ψ₂ := φ.comp (TauCeti.bDeRhamPlusResidue p C O)) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun w ↦ ?_)) x)
  · rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, TauCeti.ker_bDeRhamPlusResidue]
    exact map_mem_ker_fontaineThetaBDeRhamPlus p f hk
  · rw [← TauCeti.ker_bDeRhamPlusResidue] at hk
    rw [RingHom.mem_ker] at hk ⊢
    rw [RingHom.comp_apply, hk, map_zero]
  · rw [RingHom.comp_apply, RingHom.comp_apply, map_algebraMap, residue_algebraMap,
      residue_algebraMap, WittVector.theta_natural, hf]

/-- **The residue map is Galois-equivariant.** If a monoid `G` acts on `C` and on the valuation
subring `O` compatibly, then `B_dR⁺(O) → C` is `G`-equivariant. -/
theorem _root_.TauCeti.bDeRhamPlusResidue_smul {G : Type*} [Monoid G] [MulSemiringAction G C]
    [MulSemiringAction G O] (h : ∀ (g : G) (r : O), ((g • r : O) : C) = g • (r : C)) (g : G)
    (x : BDeRhamPlus O p) :
    TauCeti.bDeRhamPlusResidue p C O (g • x) = g • TauCeti.bDeRhamPlusResidue p C O x :=
  TauCeti.bDeRhamPlusResidue_map p (MulSemiringAction.toRingHom G C g)
    (MulSemiringAction.toRingHom G O g) (h g) x

end Residue

omit [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] in
private theorem ainfMap_symm_apply (e : R ≃+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    ainfMap p (e.symm : S →+* R) (ainfMap p (e : R →+* S) x) = x := by
  rw [← ainfMap_comp, RingEquiv.symm_comp, ainfMap_id]

/-- A ring isomorphism `e : R ≃+* S` carries `ker θ_R` onto `ker θ_S` after inverting `p`. -/
private theorem ker_fontaineThetaInvertP_eq_map (e : R ≃+* S) :
    RingHom.ker (fontaineThetaInvertP S p) =
      (RingHom.ker (fontaineThetaInvertP R p)).map (ainfMap p (e : R →+* S)) := by
  have hsurj : Function.Surjective (ainfMap p (e : R →+* S)) := fun y ↦
    ⟨ainfMap p (e.symm : S →+* R) y, ainfMap_symm_apply p e.symm y⟩
  have hcomap : (RingHom.ker (fontaineThetaInvertP S p)).comap (ainfMap p (e : R →+* S)) =
      RingHom.ker (fontaineThetaInvertP R p) := by
    refine le_antisymm (fun x hx ↦ ?_) (ker_le_comap_ainfMap p _)
    have h := ker_le_comap_ainfMap p (e.symm : S →+* R) hx
    rwa [mem_comap, ainfMap_symm_apply] at h
  rw [← hcomap, Ideal.map_comap_of_surjective _ hsurj]

end BDeRhamPlus

namespace BDeRham

open BDeRhamPlus TauCeti

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (span {(p : T)}) T]

/-- A ring isomorphism `e : R ≃+* S` permutes the generators of `ker θ`, so `B_dR⁺(R) ≃+* B_dR⁺(S)`
carries the denominators of `B_dR(R)` into those of `B_dR(S)`. -/
private theorem bDeRhamDenominators_le_comap (e : R ≃+* S) :
    bDeRhamDenominators R p ≤
      (bDeRhamDenominators S p).comap (BDeRhamPlus.mapEquiv p e).toMonoidHom :=
  bDeRhamDenominators_le_iff.mpr fun a ha ↦ by
    -- `RingEquiv.toMonoidHom` is an abbreviation, so membership in the comap is this statement.
    change BDeRhamPlus.map p (e : R →+* S) (algebraMap _ _ a) ∈ bDeRhamDenominators S p
    rw [map_algebraMap_localization]
    refine algebraMap_mem_bDeRhamDenominators ?_
    rw [ker_fontaineThetaInvertP_eq_map p e, ha, Ideal.map_span, Set.image_singleton]

/-- The isomorphism `B_dR⁺(R) ≃+* B_dR⁺(S)` induced by `e : R ≃+* S` carries the denominators of
`B_dR(R)` onto those of `B_dR(S)`. -/
theorem map_bDeRhamDenominators (e : R ≃+* S) :
    (bDeRhamDenominators R p).map (BDeRhamPlus.mapEquiv p e).toMonoidHom =
      bDeRhamDenominators S p :=
  le_antisymm (Submonoid.map_le_iff_le_comap.mpr (bDeRhamDenominators_le_comap p e)) fun s hs ↦
    ⟨BDeRhamPlus.mapEquiv p e.symm s, bDeRhamDenominators_le_comap p e.symm hs,
      (BDeRhamPlus.mapEquiv p e).apply_symm_apply s⟩

/-- The isomorphism of de Rham period rings `B_dR(R) ≃+* B_dR(S)` induced by `e : R ≃+* S`. -/
noncomputable def mapEquiv (e : R ≃+* S) : BDeRham R p ≃+* BDeRham S p :=
  IsLocalization.ringEquivOfRingEquiv (BDeRham R p) (BDeRham S p) (BDeRhamPlus.mapEquiv p e)
    (map_bDeRhamDenominators p e)

/-- `BDeRham.mapEquiv p e` extends `BDeRhamPlus.map p e` along `B_dR⁺ → B_dR`. -/
@[simp]
theorem mapEquiv_algebraMap (e : R ≃+* S) (x : BDeRhamPlus R p) :
    mapEquiv p e (algebraMap (BDeRhamPlus R p) (BDeRham R p) x) =
      algebraMap _ (BDeRham S p) (BDeRhamPlus.map p (e : R →+* S) x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv p e).symm = mapEquiv p e.symm :=
  (rfl)

/-- The identity of `R` induces the identity of `B_dR(R)`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv p (RingEquiv.refl R) = RingEquiv.refl (BDeRham R p) :=
  RingEquiv.toRingHom_injective <| IsLocalization.ringHom_ext (bDeRhamDenominators R p) <|
    RingHom.ext fun x ↦ by simp

/-- The isomorphism induced by a composite is the composite of the induced isomorphisms. -/
theorem mapEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) :
    mapEquiv p (e.trans e') = (mapEquiv p e).trans (mapEquiv p e') :=
  RingEquiv.toRingHom_injective <| IsLocalization.ringHom_ext (bDeRhamDenominators R p) <|
    RingHom.ext fun x ↦ by simp

/-- The ring automorphism by which `g` acts on `R`, viewed as a ring homomorphism, is the ring
endomorphism by which `g` acts. -/
private theorem toRingHom_toRingEquiv {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    ((MulSemiringAction.toRingEquiv G R g : R ≃+* R) : R →+* R) =
      MulSemiringAction.toRingHom G R g :=
  RingHom.ext fun _ ↦ by simp

/-- **The Galois action preserves the denominators of `B_dR`.** For a group `G` acting on `R` by
ring automorphisms, `g • s` is invertible in `B_dR(R)` for every element `s` of the submonoid of
`B_dR⁺(R)` generated by the generators of `ker θ`, which `B_dR(R)` inverts. -/
theorem isUnit_algebraMap_smul (G : Type*) [Group G] [MulSemiringAction G R] (g : G)
    (s : bDeRhamDenominators R p) :
    IsUnit (algebraMap (BDeRhamPlus R p) (BDeRham R p) (g • (s : BDeRhamPlus R p))) := by
  rw [smul_def, ← toRingHom_toRingEquiv]
  exact IsLocalization.map_units (M := bDeRhamDenominators R p) (BDeRham R p)
    ⟨_, bDeRhamDenominators_le_comap p (MulSemiringAction.toRingEquiv G R g) s.property⟩

section Action

variable (G : Type*) [Group G] [MulSemiringAction G R]

/-- **The Galois action on `B_dR`.** A group `G` acting on `R` by ring automorphisms acts on
`B_dR(R)` by ring automorphisms, extending its action on `B_dR⁺(R)` through the localization. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (BDeRham R p) :=
  MulSemiringAction.compHom _ <|
    TauCeti.IsLocalization.localizationRingEnd (BDeRham R p) (isUnit_algebraMap_smul p G)

variable {G}

/-- The localization map `B_dR⁺(R) → B_dR(R)` is `G`-equivariant. -/
@[simp]
theorem smul_algebraMap (g : G) (x : BDeRhamPlus R p) :
    g • algebraMap (BDeRhamPlus R p) (BDeRham R p) x = algebraMap _ _ (g • x) :=
  TauCeti.IsLocalization.localizationRingEnd_algebraMap _ _ g x

/-- An element `g` of `G` acts on `B_dR(R)` by the isomorphism induced by its action on `R`. -/
theorem smul_eq_mapEquiv (g : G) (x : BDeRham R p) :
    g • x = mapEquiv p (MulSemiringAction.toRingEquiv G R g) x := by
  refine congr($(IsLocalization.ringHom_ext (bDeRhamDenominators R p)
    (j := MulSemiringAction.toRingHom G (BDeRham R p) g)
    (k := (mapEquiv p (MulSemiringAction.toRingEquiv G R g)).toRingHom) <|
      RingHom.ext fun y ↦ ?_) x)
  simp [smul_def, ← toRingHom_toRingEquiv]

end Action

end BDeRham
