/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Action
import TauCeti.Algebra.Ring.Action.Invariant
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.Invariant.AdicCompletion

/-!
# Group actions on tilts and on Fontaine's map

Let a monoid `G` act on a commutative ring `A` by ring endomorphisms, and let `p` be a prime that is
not a unit of `A`. By functoriality of the tilt (`PreTilt.map`), `G` acts on the tilt
`A♭ = PreTilt A p` by ring endomorphisms, `g` acting by `PreTilt.map p g`, that is on every
coordinate of a compatible system of `p`-th roots in `A ⧸ p`. Then `G` acts on the Witt vectors
`W(A♭)` (`WittVector.mulSemiringAction`), and when `G` is a group and `A♭` a domain (for instance
when `A` is a `p`-adically complete domain), on the fraction field `Frac(A♭)` and on
`W(Frac(A♭))`, compatibly with `W(A♭) → W(Frac(A♭))`. In the main example the absolute Galois
group `Gal(PadicAlgCl p / ℚ_p)` of `ℚ_p` acts on the valuation ring `A = O_C` of `C = ℂ_p`, and
these are its actions on `O_C♭`, on `C♭ = Frac(O_C♭)`, on `A_inf = W(O_C♭)` and on `W(C♭)`.

By naturality, when `A` is `p`-adically complete the sharp map `x ↦ x♯` and Fontaine's map
`θ : W(A♭) → A` are `G`-equivariant. As for any action on a perfect ring, the action commutes
with the inverse of the Frobenius of `A♭` (`MulSemiringAction.frobeniusEquiv_symm_smul`).

## Main definitions

* `PreTilt.mapMonoidHom`: `g ↦ PreTilt.map p g`, a monoid homomorphism from `G` to the ring
  endomorphisms of `A♭`.
* `PreTilt.instMulSemiringAction`: the action of `G` on `A♭`.
* `PreTilt.instMulSemiringActionFractionRing`: for a group `G` and a domain `A♭`, the action of
  `G` on `Frac(A♭)`.

## Main results

* `PreTilt.coeff_smul`: `G` acts on the coordinates of `A♭` through the reduction modulo `p` of its
  action on `A`.
* `PreTilt.toRingHom_eq_map`, `PreTilt.toRingHom_wittVector_eq_map`: `g` acts on `A♭` by the map
  of tilts induced by `g`, and on `W(A♭)` by the Witt vector map of that map.
* `PreTilt.map_smul_of_map_smul`: an equivariant ring homomorphism `f` induces an equivariant map
  of tilts.
* `PreTilt.untilt_smul`: the sharp map is equivariant, `(g • x)♯ = g • x♯`.
* `WittVector.fontaineTheta_smul`: Fontaine's map is equivariant, `θ (g • w) = g • θ w`.
* `WittVector.exists_forall_smul_eq_and_fontaineTheta_eq`: if the Frobenius is surjective modulo `p`
  on the invariants `Aᴳ`, then every element of `Aᴳ` is `θ (w)` for some `G`-invariant `w`.
* `WittVector.map_algebraMap_fractionRing_smul`: the inclusion `W(A♭) → W(Frac(A♭))` is
  equivariant (that `A♭ → Frac(A♭)` is equivariant is Mathlib's `algebraMap.coe_smul'`).

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, §3.
* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
-/

public section

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {G A : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A]
  [Fact ¬IsUnit (p : A)]

variable (p G A) in
/-- A monoid acting on `A` by ring endomorphisms maps to the ring endomorphisms of the tilt
`A♭ = PreTilt A p`: `g` goes to the map of tilts `PreTilt.map p g` induced by `g`. -/
noncomputable def mapMonoidHom : G →* (PreTilt A p →+* PreTilt A p) where
  toFun g := map p (MulSemiringAction.toRingHom G A g)
  map_one' := by
    rw [RingHom.one_def, ← map_id]
    exact congrArg (map p) (RingHom.ext (one_smul G))
  map_mul' g h := by
    rw [RingHom.mul_def, ← map_comp]
    exact congrArg (map p) (RingHom.ext (mul_smul g h))

@[simp]
theorem mapMonoidHom_apply (g : G) :
    mapMonoidHom p G A g = map p (MulSemiringAction.toRingHom G A g) :=
  (rfl)

/-- A monoid acting on `A` by ring endomorphisms acts on the tilt `A♭ = PreTilt A p` by ring
endomorphisms: `g` acts by the map of tilts `PreTilt.map p g` induced by `g`. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (PreTilt A p) :=
  MulSemiringAction.compHom (PreTilt A p) (mapMonoidHom p G A)

theorem smul_def (g : G) (x : PreTilt A p) :
    g • x = map p (MulSemiringAction.toRingHom G A g) x :=
  (rfl)

/-- The ring endomorphism of `A♭` by which `g` acts is the map of tilts induced by `g`. -/
theorem toRingHom_eq_map (g : G) :
    MulSemiringAction.toRingHom G (PreTilt A p) g = map p (MulSemiringAction.toRingHom G A g) :=
  RingHom.ext fun _ ↦ (rfl)

/-- The ring endomorphism of `W(A♭)` by which `g` acts is the Witt vector map of the map of tilts
induced by `g`. -/
theorem toRingHom_wittVector_eq_map (g : G) :
    MulSemiringAction.toRingHom G (WittVector p (PreTilt A p)) g =
      WittVector.map (map p (MulSemiringAction.toRingHom G A g)) := by
  ext1 x
  rw [MulSemiringAction.toRingHom_apply, WittVector.smul_def, toRingHom_eq_map]

/-- `G` acts on the coordinates of `A♭` by the reduction modulo `p` of its action on `A`. -/
@[simp]
theorem coeff_smul (g : G) (x : PreTilt A p) (n : ℕ) :
    coeff n (g • x) = ModP.map p (MulSemiringAction.toRingHom G A g) (coeff n x) :=
  coeff_map _ x n

/-- The map of tilts `PreTilt.map p f` intertwines the actions of `G` on `A♭` and `B♭` when the
ring homomorphism `f` intertwines its actions on `A` and `B`. -/
theorem map_smul_of_map_smul {B : Type*} [CommRing B] [MulSemiringAction G B]
    [Fact ¬IsUnit (p : B)] {f : A →+* B} (hf : ∀ (g : G) (a : A), f (g • a) = g • f a) (g : G)
    (x : PreTilt A p) : map p f (g • x) = g • map p f x := by
  rw [smul_def, smul_def, ← RingHom.comp_apply, ← RingHom.comp_apply, ← map_comp, ← map_comp]
  exact congrArg (fun φ ↦ map p φ x) (RingHom.ext (hf g))

/-- **The sharp map is equivariant**: `(g • x)♯ = g • x♯` for a `p`-adically complete ring `A`. -/
@[simp]
theorem untilt_smul [IsAdicComplete (Ideal.span {(p : A)}) A] (g : G) (x : PreTilt A p) :
    (g • x).untilt = g • x.untilt :=
  untilt_natural _ x

section FractionRing

variable {G : Type*} [Group G] [MulSemiringAction G A] [IsDomain (PreTilt A p)]

/-- A group acting on `A` by ring automorphisms acts on the fraction field `Frac(A♭)` of its tilt
by field automorphisms, extending its action on `A♭` (Mathlib's
`IsFractionRing.mulSemiringAction`), when `A♭` is a domain, for instance when `A` is a `p`-adically
complete domain (`PreTilt.instIsDomain`). -/
noncomputable instance instMulSemiringActionFractionRing :
    MulSemiringAction G (FractionRing (PreTilt A p)) :=
  IsFractionRing.mulSemiringAction G (PreTilt A p) (FractionRing (PreTilt A p))

end FractionRing

end PreTilt

namespace WittVector

section FractionRing

variable {G A : Type*} [Group G] [CommRing A] [MulSemiringAction G A] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : A)] [IsDomain (PreTilt A p)]

/-- The inclusion `W(A♭) → W(Frac(A♭))` is equivariant. -/
theorem map_algebraMap_fractionRing_smul (g : G) (x : WittVector p (PreTilt A p)) :
    map (algebraMap (PreTilt A p) (FractionRing (PreTilt A p))) (g • x) =
      g • map (algebraMap (PreTilt A p) (FractionRing (PreTilt A p))) x :=
  map_smul_of_map_smul (fun g x ↦ algebraMap.coe_smul' g x _) g x

end FractionRing

variable {G A : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- **Fontaine's map is equivariant**: `θ (g • w) = g • θ w` for `w ∈ W(A♭)`, where `G` acts on
the `p`-adically complete ring `A` by ring endomorphisms. -/
@[simp]
theorem fontaineTheta_smul (g : G) (w : WittVector p (PreTilt A p)) :
    fontaineTheta A p (g • w) = g • fontaineTheta A p w := by
  rw [smul_def, PreTilt.toRingHom_eq_map, theta_natural, MulSemiringAction.toRingHom_apply]

open Ideal in
/-- **Lifting invariants along Fontaine's map.** Let a group `G` act on a `p`-adically complete and
`p`-torsion free ring `A`, and suppose that every `G`-invariant element of `A` is congruent modulo
`p` to the `p`-th power of a `G`-invariant element. Then every `G`-invariant element of `A` is the
image under `θ` of a `G`-invariant element of `W(A♭)`. -/
theorem exists_forall_smul_eq_and_fontaineTheta_eq {G : Type*} [Group G] [MulSemiringAction G A]
    (hp : (p : A) ∈ nonZeroDivisors A)
    (hF : ∀ x : A, (∀ g : G, g • x = x) → ∃ y : A, (∀ g : G, g • y = y) ∧ (p : A) ∣ x - y ^ p)
    {x : A} (hx : ∀ g : G, g • x = x) :
    ∃ w : WittVector p (PreTilt A p), (∀ g : G, g • w = w) ∧ fontaineTheta A p w = x := by
  -- The Fontaine map of the ring of invariants `R` is surjective, and `G` acts trivially on the
  -- image of `W(R♭)` in `W(A♭)`.
  let R := FixedPoints.subring A G
  have hpR : ((p : R) : A) = p := Subring.coe_natCast _ _
  have : IsAdicComplete (span {(p : R)}) A :=
    (IsAdicComplete.map_algebraMap_iff (S := A) (span {(p : R)}) A).mp <| by
      rwa [Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsAdicComplete (span {(p : R)}) R :=
    TauCeti.Algebra.IsInvariant.isAdicComplete (A := A) G (Submodule.fg_span_singleton _)
  have : Fact ¬IsUnit (p : R) :=
    ⟨fun h ↦ (Fact.out : ¬IsUnit (p : A)) (by simpa using h.map R.subtype)⟩
  have hsurj := (TauCeti.surjective_frobenius_modP_iff (p := p) R).mpr fun y ↦ by
    obtain ⟨z, hz, h⟩ := hF y (FixedPoints.mem_subring.mp y.property)
    refine ⟨⟨z, FixedPoints.mem_subring.mpr hz⟩, ?_⟩
    rw [← TauCeti.coe_dvd_coe_fixedPoints_subring_iff_of_isLeftRegular
      (by simpa [hpR] using (isRegular_iff_mem_nonZeroDivisors.mpr hp).left)]
    simpa using h
  obtain ⟨v, hv⟩ := surjective_fontaineTheta hsurj ⟨x, FixedPoints.mem_subring.mpr hx⟩
  refine ⟨map (PreTilt.map p R.subtype) v, fun g ↦ ?_,
    by rw [theta_natural, hv, Subring.subtype_apply]⟩
  have h : (MulSemiringAction.toRingHom G A g).comp R.subtype = R.subtype :=
    RingHom.ext fun a ↦ FixedPoints.mem_subring.mp a.property g
  rw [smul_def, PreTilt.toRingHom_eq_map, ← RingHom.comp_apply, ← map_comp, ← PreTilt.map_comp, h]

end WittVector
