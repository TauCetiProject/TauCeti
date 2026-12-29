/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.PeriodLine
public import TauCeti.RingTheory.Perfectoid.PeriodRing.UnramifiedConstants

/-!
# The crystalline period ring `B_cris`

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The ring `B_cris` is the
localization of `B⁺_cris` at the nonzero elements of the cyclotomic period line. This file extends
to `B_cris` the structure of `B⁺_cris`: functoriality in `R`, Frobenius, the action of a group
acting on `R`, and the unramified constants `K₀ = W(k)[1/p]`.

Frobenius multiplies the period line by `p`, and a group acting on `R` permutes the nonzero elements
of the line. So Frobenius and the action are defined for every `R`. The map induced by a ring
homomorphism `R → S` needs the hypothesis that nonzero periods go to nonzero periods.

If `R` is a domain with principal `ker θ`, then `B⁺_cris` embeds in `B_cris`, and `B_cris` is
`B⁺_cris[1/t]` for every nonzero element `t` of the period line, for instance for `t = log [ε]` with
`ε` a primitive compatible system of `p`-power roots of unity.

## Main definitions

* `BCris.map p f hf`: the map induced by `f : R →+* S`.
* `BCris.frobenius p R`: the Frobenius endomorphism.
* `BCris.instMulSemiringAction`: the action of a group acting on `R`.
* `BCris.equivAway`: the presentation `B_cris ≃ B⁺_cris[1/t]`.
* `BCris.unramifiedConstants p ι`: the map `K₀ →+* B_cris`.

## Main results

* `BCris.isLocalization_away`, `BCris.algebraMap_injective`: `B_cris = B⁺_cris[1/t]`, and `B⁺_cris`
  embeds in it.
* `BCris.isUnit_algebraMap_frobenius`, `BCris.isUnit_algebraMap_smul`: the images of a nonzero
  period under Frobenius and under the action are units of `B_cris`.
* `BCris.eq_map`, `BCris.eq_frobenius`, `BCris.toRingHom_eq_of_algebraMap`: uniqueness.
* `BCris.frobenius_smul`: Frobenius commutes with the action.
* `BCris.frobenius_unramifiedConstants`, `BCris.smul_unramifiedConstants`,
  `BCris.unramifiedConstants_injective`: `K₀` embeds in `B_cris`, compatibly with Frobenius, and is
  fixed by a group fixing it in `R`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical.BCris

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (Ideal.span {(p : T)}) T]

variable {p} in
/-- The nonzero elements of the period line of `B⁺_cris` are units of `B_cris`. -/
theorem isUnit_algebraMap {x : BCrisPlus p R} (hx : x ∈ BCrisPlus.periodLine p R) (h0 : x ≠ 0) :
    IsUnit (algebraMap (BCrisPlus p R) (BCris p R) x) :=
  IsLocalization.isUnit_algebraMap_of_mem_of_ne_zero (BCris p R) hx h0

section Domain

variable [IsDomain R] (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal)

include h

/-- Let `R` be a domain such that the kernel of Fontaine's map is principal, and let `t` be any
nonzero element of the period line of `B⁺_cris`. Then `B_cris` is the localization of `B⁺_cris` away
from `t`. -/
theorem isLocalization_away {t : BCrisPlus p R} (ht : t ∈ BCrisPlus.periodLine p R) (h0 : t ≠ 0) :
    IsLocalization.Away t (BCris p R) :=
  (IsLocalization.nonzeroClosure_iff_away (BCrisPlus.finrank_periodLine_of_mem p h ht h0) ht h0
    (BCris p R)).mp inferInstance

/-- The presentation `B_cris ≃ B⁺_cris[1/t]` attached to a nonzero element `t` of the period line of
`B⁺_cris`, for a domain `R` such that the kernel of Fontaine's map is principal.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.1 at `ece7efb69`: "By §3.3 it is a
localization away from the period `t` of any Tate basis, giving the canonical `BCrisPlus`-algebra
presentation `BCris ≃ BCrisPlus[1/t]`." -/
def equivAway {t : BCrisPlus p R} (ht : t ∈ BCrisPlus.periodLine p R) (h0 : t ≠ 0) :
    BCris p R ≃ₐ[BCrisPlus p R] Localization.Away t :=
  IsLocalization.nonzeroClosureEquivAway (BCrisPlus.finrank_periodLine_of_mem p h ht h0) ht h0
    (BCris p R) (Localization.Away t)

/-- If `R` is a domain such that the kernel of Fontaine's map is principal, `B⁺_cris` embeds in
`B_cris`. -/
theorem algebraMap_injective : Function.Injective (algebraMap (BCrisPlus p R) (BCris p R)) :=
  IsLocalization.injective _ (BCrisPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p h)

/-- If `R` is a domain such that the kernel of Fontaine's map is principal, `B_cris` is not the zero
ring. -/
theorem nontrivial : Nontrivial (BCris p R) := (algebraMap_injective p h).nontrivial

end Domain

section Map

/-- The map `B_cris(R) → B_cris(S)` induced by a ring homomorphism `f : R →+* S`, if the map
`B⁺_cris(R) → B⁺_cris(S)` sends nonzero elements of the period line to nonzero elements. This holds
for an isomorphism `f` (`BCrisPlus.mapsTo_map_periodLine`), and for an injective `f` if `S` is a
domain with principal `ker θ` (`BCrisPlus.mapsTo_map_periodLine_of_injective`).

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.1 at `ece7efb69`: "Frobenius
and Galois act on the whole period line and therefore extend canonically." -/
def map (f : R →+* S) (hf : Set.MapsTo (BCrisPlus.map p f)
    {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0}) :
    BCris p R →ₐ[ℚ_[p]] BCris p S :=
  Localization.nonzeroClosureMap (BCrisPlus.map p f) hf

variable (f : R →+* S) (hf : Set.MapsTo (BCrisPlus.map p f)
  {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0})

/-- The map induced by `f` on `B_cris` is the localization of the map induced on `B⁺_cris`. -/
theorem map_def : map p f hf = Localization.nonzeroClosureMap (BCrisPlus.map p f) hf := (rfl)

/-- The induced map extends the map of the plus rings. This is not a simp lemma, because `simp`
times out on its left-hand side while searching for unrelated instances. -/
theorem map_algebraMap (x : BCrisPlus p R) :
    map p f hf (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BCrisPlus p S) (BCris p S) (BCrisPlus.map p f x) :=
  Localization.nonzeroClosureMap_algebraMap ..

@[simp]
theorem map_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    map p f hf (algebraMap (WittVector p (PreTilt R p)) (BCris p R) w) =
      algebraMap (WittVector p (PreTilt S p)) (BCris p S) (WittVector.map (PreTilt.map p f) w) := by
  rw [IsScalarTower.algebraMap_apply _ (BCrisPlus p R), map_algebraMap,
    BCrisPlus.map_algebraMap_wittVector, ← IsScalarTower.algebraMap_apply]

/-- `map p f hf` is the only ring homomorphism which extends the map induced by `f` on
`B⁺_cris`. -/
theorem eq_map {g : BCris p R →+* BCris p S}
    (hg : ∀ x, g (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BCrisPlus p S) (BCris p S) (BCrisPlus.map p f x)) : g = map p f hf :=
  Localization.eq_nonzeroClosureMap _ hf hg

@[simp]
theorem map_id (h : Set.MapsTo (BCrisPlus.map p (RingHom.id R))
    {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p R ∧ y ≠ 0}) :
    map p (RingHom.id R) h = AlgHom.id ℚ_[p] (BCris p R) :=
  AlgHom.toRingHom_injective (eq_map p (RingHom.id R) h (g := RingHom.id _) fun _ ↦ by simp).symm

theorem map_comp (g : S →+* T) (hg : Set.MapsTo (BCrisPlus.map p g)
    {x | x ∈ BCrisPlus.periodLine p S ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p T ∧ y ≠ 0})
    (hgf : Set.MapsTo (BCrisPlus.map p (g.comp f))
      {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p T ∧ y ≠ 0}) :
    map p (g.comp f) hgf = (map p g hg).comp (map p f hf) :=
  AlgHom.ext fun x ↦ (Localization.nonzeroClosureMap_apply_eq hf hg hgf
    (fun a ↦ by rw [BCrisPlus.map_comp, AlgHom.comp_apply]) x).symm

/-- If `S` is a domain with principal `ker θ`, the map `B_cris(R) → B_cris(S)` is injective as soon
as `B⁺_cris(R) → B⁺_cris(S)` is. -/
theorem map_injective [IsDomain S] (h : (RingHom.ker (fontaineTheta S p)).IsPrincipal)
    (hinj : Function.Injective (BCrisPlus.map p f)) : Function.Injective (map p f hf) :=
  Localization.nonzeroClosureMap_injective hf hinj
    (BCrisPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p h)

end Map

section Frobenius

variable (R) in
/-- The Frobenius endomorphism of `B_cris`. It extends the Frobenius of `B⁺_cris`, which multiplies
the period line by `p`. No hypothesis on `R` is needed.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.1 at `ece7efb69`: "Frobenius
and Galois act on the whole period line and therefore extend canonically." -/
def frobenius : BCris p R →ₐ[ℚ_[p]] BCris p R :=
  Localization.nonzeroClosureMap (BCrisPlus.frobenius p R) BCrisPlus.mapsTo_frobenius_periodLine

variable (R) in
/-- The Frobenius of `B_cris` is the localization of the Frobenius of `B⁺_cris`. -/
theorem frobenius_def : frobenius p R = Localization.nonzeroClosureMap (BCrisPlus.frobenius p R)
    BCrisPlus.mapsTo_frobenius_periodLine := (rfl)

@[simp]
theorem frobenius_algebraMap (x : BCrisPlus p R) :
    frobenius p R (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BCrisPlus p R) (BCris p R) (BCrisPlus.frobenius p R x) :=
  Localization.nonzeroClosureMap_algebraMap ..

/-- The Frobenius of `B_cris` extends the Witt vector Frobenius. -/
@[simp]
theorem frobenius_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    frobenius p R (algebraMap (WittVector p (PreTilt R p)) (BCris p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BCris p R) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ (BCrisPlus p R), frobenius_algebraMap,
    BCrisPlus.frobenius_algebraMap_wittVector, ← IsScalarTower.algebraMap_apply]

/-- The iterates of the Frobenius of `B_cris` extend those of the Witt vector Frobenius. -/
@[simp]
theorem iterate_frobenius_algebraMap_wittVector (k : ℕ) (w : WittVector p (PreTilt R p)) :
    (frobenius p R)^[k] (algebraMap (WittVector p (PreTilt R p)) (BCris p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BCris p R) (WittVector.frobenius^[k] w) :=
  (Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap_wittVector p x).symm) k w).symm

/-- The Frobenius of `B_cris` is the only ring endomorphism which extends the Frobenius of
`B⁺_cris`. -/
theorem eq_frobenius {g : BCris p R →+* BCris p R}
    (hg : ∀ x, g (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BCrisPlus p R) (BCris p R) (BCrisPlus.frobenius p R x)) : g = frobenius p R :=
  Localization.eq_nonzeroClosureMap _ BCrisPlus.mapsTo_frobenius_periodLine hg

/-- The Frobenius of `B_cris` multiplies the periods by `p`. -/
theorem frobenius_eq_of_mem_periodLine {x : BCrisPlus p R} (hx : x ∈ BCrisPlus.periodLine p R) :
    frobenius p R (algebraMap (BCrisPlus p R) (BCris p R) x) =
      p * algebraMap (BCrisPlus p R) (BCris p R) x := by
  rw [frobenius_algebraMap, BCrisPlus.frobenius_eq_of_mem_periodLine hx, map_mul, map_natCast]

variable {p} in
/-- The Frobenius of `B⁺_cris` sends the nonzero elements of the period line to units of
`B_cris`. -/
theorem isUnit_algebraMap_frobenius {x : BCrisPlus p R} (hx : x ∈ BCrisPlus.periodLine p R)
    (h0 : x ≠ 0) : IsUnit (algebraMap (BCrisPlus p R) (BCris p R) (BCrisPlus.frobenius p R x)) :=
  have h := BCrisPlus.mapsTo_frobenius_periodLine ⟨hx, h0⟩
  isUnit_algebraMap h.1 h.2

/-- The Frobenius of `B_cris` is natural in the ring. -/
theorem frobenius_map (f : R →+* S) (hf : Set.MapsTo (BCrisPlus.map p f)
    {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0})
    (x : BCris p R) : frobenius p S (map p f hf x) = map p f hf (frobenius p R x) :=
  Localization.nonzeroClosureMap_comm hf BCrisPlus.mapsTo_frobenius_periodLine
    BCrisPlus.mapsTo_frobenius_periodLine hf (BCrisPlus.frobenius_map p f) x

end Frobenius

section Action

variable {G H : Type*} [Group G] [MulSemiringAction G R] [Group H] [MulSemiringAction H S]

/-- An element `g` of a group acting on `R` acts on `B_cris(R)` by the map induced by `r ↦ g • r`.
It permutes the nonzero elements of the period line, so nothing is assumed about `R`. For a monoid
the map induced by `r ↦ g • r` need not extend to `B_cris`.

This is a separate instance because otherwise the search for `SMul G (BCris p R)` first tries the
algebra structures of the localization and of the completion.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.1 at `ece7efb69`: "Frobenius
and Galois act on the whole period line and therefore extend canonically." -/
instance instSMul : SMul G (BCris p R) where
  smul g := map p (MulSemiringAction.toRingHom G R g) (BCrisPlus.mapsTo_smul_periodLine g)

variable {p}

theorem smul_def (g : G) (x : BCris p R) :
    g • x = map p (MulSemiringAction.toRingHom G R g) (BCrisPlus.mapsTo_smul_periodLine g) x :=
  (rfl)

theorem smul_algebraMap (g : G) (x : BCrisPlus p R) :
    g • algebraMap (BCrisPlus p R) (BCris p R) x = algebraMap (BCrisPlus p R) (BCris p R) (g • x) :=
  map_algebraMap ..

/-- A group acting on `R` by ring automorphisms acts on `B_cris(R)` by functoriality. -/
instance instMulSemiringAction : MulSemiringAction G (BCris p R) where
  one_smul x := by
    refine RingHom.congr_fun (eq_map p (MulSemiringAction.toRingHom G R 1)
      (BCrisPlus.mapsTo_smul_periodLine 1) (g := RingHom.id _) fun x ↦ ?_).symm x
    rw [RingHom.id_apply, ← BCrisPlus.smul_def, one_smul]
  mul_smul g h x := by
    rw [smul_def, smul_def, smul_def, map_def, map_def, map_def]
    exact (Localization.nonzeroClosureMap_apply_eq (BCrisPlus.mapsTo_smul_periodLine h)
      (BCrisPlus.mapsTo_smul_periodLine g) (BCrisPlus.mapsTo_smul_periodLine (g * h))
      (fun a ↦ (mul_smul g h a).symm) x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- On the Witt vectors, the action on `B_cris` is the map induced by the action on `R`. -/
theorem smul_algebraMap_wittVector (g : G) (w : WittVector p (PreTilt R p)) :
    g • algebraMap (WittVector p (PreTilt R p)) (BCris p R) w =
      algebraMap (WittVector p (PreTilt R p)) (BCris p R)
        (WittVector.map (PreTilt.map p (MulSemiringAction.toRingHom G R g)) w) :=
  map_algebraMap_wittVector ..

instance : SMulDistribClass G (BCrisPlus p R) (BCris p R) :=
  ⟨fun g a x ↦ by simp only [Algebra.smul_def, smul_mul', smul_algebraMap]⟩

instance : SMulCommClass G ℚ_[p] (BCris p R) :=
  ⟨fun g c x ↦ by simp only [smul_def, map_smul]⟩

instance : SMulCommClass G ℤ_[p] (BCris p R) :=
  ⟨fun g c x ↦ by simp only [← algebraMap_smul ℚ_[p] c, smul_comm g]⟩

variable (p) in
/-- An action of `G` on `B_cris(R)` by ring endomorphisms which extends the action on `B⁺_cris(R)`
is the given one. -/
theorem toRingHom_eq_of_algebraMap (ρ : G →* (BCris p R →+* BCris p R))
    (hρ : ∀ (g : G) (x : BCrisPlus p R), ρ g (algebraMap (BCrisPlus p R) (BCris p R) x) =
      algebraMap (BCrisPlus p R) (BCris p R) (g • x)) (g : G) (x : BCris p R) : ρ g x = g • x :=
  RingHom.congr_fun (eq_map p _ (BCrisPlus.mapsTo_smul_periodLine g) (hρ g)) x

/-- The action of `g` on a fraction `x / s` of `B_cris` is the element `v` with `g x = (g s) v`. -/
theorem smul_mk'_eq_iff (g : G) (x : BCrisPlus p R) (s : (BCrisPlus.periodLine p R).nonzeroClosure)
    (v : BCris p R) :
    g • IsLocalization.mk' (BCris p R) x s = v ↔ algebraMap (BCrisPlus p R) (BCris p R) (g • x) =
      algebraMap (BCrisPlus p R) (BCris p R) (g • (s : BCrisPlus p R)) * v := by
  have hs := (IsLocalization.map_units (BCris p R) s).map (MulSemiringAction.toRingHom G _ g)
  rw [MulSemiringAction.toRingHom_apply, smul_algebraMap] at hs
  rw [← hs.mul_right_inj, ← smul_algebraMap g (s : BCrisPlus p R), ← smul_mul',
    IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right,
    smul_algebraMap]

/-- An element of a group acting on `R` sends the nonzero elements of the period line of `B⁺_cris`
to units of `B_cris`. -/
theorem isUnit_algebraMap_smul (g : G) {x : BCrisPlus p R} (hx : x ∈ BCrisPlus.periodLine p R)
    (h0 : x ≠ 0) : IsUnit (algebraMap (BCrisPlus p R) (BCris p R) (g • x)) :=
  have h := BCrisPlus.mapsTo_smul_periodLine g ⟨hx, h0⟩
  isUnit_algebraMap h.1 h.2

/-- A ring homomorphism which intertwines actions on `R` and `S` induces a map which intertwines the
actions on `B_cris(R)` and `B_cris(S)`. -/
theorem map_smul_of_map_smul {f : R →+* S} (hf : Set.MapsTo (BCrisPlus.map p f)
    {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0})
    {g : G} {h : H} (hgh : ∀ r, f (g • r) = h • f r) (x : BCris p R) :
    map p f hf (g • x) = h • map p f hf x :=
  Localization.nonzeroClosureMap_comm (BCrisPlus.mapsTo_smul_periodLine g) hf hf
    (BCrisPlus.mapsTo_smul_periodLine h) (BCrisPlus.map_smul_of_map_smul hgh) x

/-- The Frobenius of `B_cris` commutes with the action. -/
@[simp]
theorem frobenius_smul (g : G) (x : BCris p R) : frobenius p R (g • x) = g • frobenius p R x :=
  frobenius_map p _ _ x

end Action

section UnramifiedConstants

open scoped Isocrystal

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (ι : WittVector p k →+* R)

/-- The map `K₀ = W(k)[1/p] →+* B_cris(R)` which extends a ring homomorphism `ι : W(k) →+* R`: the
constants of `B⁺_cris`, viewed in `B_cris`.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.1 at `ece7efb69`: "Embed `K₀` in
`B_cris` with `σ`-semilinear Frobenius." -/
def unramifiedConstants : K(p, k) →+* BCris p R :=
  (algebraMap (BCrisPlus p R) (BCris p R)).comp (BCrisPlus.unramifiedConstants p ι)

theorem unramifiedConstants_apply (x : K(p, k)) : unramifiedConstants p ι x =
    algebraMap (BCrisPlus p R) (BCris p R) (BCrisPlus.unramifiedConstants p ι x) := (rfl)

/-- The constants extend the rational `p`-adic scalars. -/
@[simp]
theorem unramifiedConstants_padicMap (q : ℚ_[p]) :
    unramifiedConstants p ι (TauCeti.WittVector.FractionRing.padicMap p k q) =
      algebraMap ℚ_[p] (BCris p R) q := by
  rw [unramifiedConstants_apply, BCrisPlus.unramifiedConstants_padicMap,
    ← IsScalarTower.algebraMap_apply]

/-- The Frobenius of `B_cris` restricts to the Frobenius of `K₀`. -/
@[simp]
theorem frobenius_unramifiedConstants (x : K(p, k)) :
    frobenius p R (unramifiedConstants p ι x) = unramifiedConstants p ι (φ(p, k) x) := by
  rw [unramifiedConstants_apply, frobenius_algebraMap, BCrisPlus.frobenius_unramifiedConstants,
    unramifiedConstants_apply]

/-- The constants are natural in the ring `R`. -/
@[simp]
theorem map_unramifiedConstants (f : R →+* S) (hf : Set.MapsTo (BCrisPlus.map p f)
    {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0})
    (x : K(p, k)) :
    map p f hf (unramifiedConstants p ι x) = unramifiedConstants p (f.comp ι) x := by
  rw [unramifiedConstants_apply, map_algebraMap, BCrisPlus.map_unramifiedConstants,
    unramifiedConstants_apply]

/-- An element of a group acting on `R` which fixes the image of `ι` fixes the constants. -/
theorem smul_unramifiedConstants {G : Type*} [Group G] [MulSemiringAction G R] {g : G}
    (hg : ∀ x, g • ι x = ι x) (x : K(p, k)) :
    g • unramifiedConstants p ι x = unramifiedConstants p ι x := by
  rw [unramifiedConstants_apply, smul_algebraMap, BCrisPlus.smul_unramifiedConstants p ι hg]

/-- If `R` is a domain such that the kernel of Fontaine's map is principal, the field `K₀` embeds in
every localization of `B⁺_cris` at the nonzero elements of the period line. -/
theorem _root_.TauCeti.Perfectoid.Canonical.BCrisPlus.algebraMap_comp_unramifiedConstants_injective
    [IsDomain R] (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal) (B : Type*) [CommRing B]
    [Algebra (BCrisPlus p R) B] [IsLocalization (BCrisPlus.periodLine p R).nonzeroClosure B] :
    Function.Injective ((algebraMap (BCrisPlus p R) B).comp (BCrisPlus.unramifiedConstants p ι)) :=
  have : Nontrivial B := (IsLocalization.injective B
    (BCrisPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p h)).nontrivial
  RingHom.injective _

/-- If `R` is a domain such that the kernel of Fontaine's map is principal, the field `K₀` embeds in
`B_cris`. -/
theorem unramifiedConstants_injective [IsDomain R]
    (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal) :
    Function.Injective (unramifiedConstants p ι) :=
  BCrisPlus.algebraMap_comp_unramifiedConstants_injective p ι h (BCris p R)

end UnramifiedConstants

end TauCeti.Perfectoid.Canonical.BCris
