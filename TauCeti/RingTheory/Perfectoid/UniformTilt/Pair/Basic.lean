/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.CharP
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient
import TauCeti.RingTheory.Huber.Pair.Reduction

/-!
# Tilting Huber pairs

For a complete Hausdorff uniform Tate ring `B` in which `p` is topologically nilpotent,
the integral tilt of a ring of integral elements `B⁺` is again a ring of integral elements,
provided the tilt is Tate. A compatible system with a pseudouniformiser as zeroth coordinate
supplies this Tate hypothesis.

The main issue is integral closedness: the sharp map is not additive. Modulo the ideal of
topologically nilpotent elements of `B°`, it is a ring homomorphism. That ideal lies in every
ring of integral elements, so integral closedness descends to the reduction and can be pulled
back along sharp. This constructs the plus ring needed to regard tilting as a construction
on Huber pairs. `Huber.Pair.tilt` and `Huber.Pair.Hom.tilt` give that construction and its
functoriality on continuous plus-preserving maps. For a perfect ring `B` of characteristic `p`,
`Huber.Pair.tiltPairHomOfCharP` and `Huber.Pair.tiltPairHomOfCharPSymm` lift
`uniformTilt.equivOfCharP` and its inverse to mutually inverse morphisms of Huber pairs. The Tate
hypotheses can be supplied by `RingHom.isTateRing_uniformTilt` for algebras over a perfectoid
Tate ring.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.11.
* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Lemma 6.2.5.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]
  {Bplus : Subring B}

/-- If the tilt is Tate, the integral tilt of any ring of integral elements is integrally closed
in it. Perfectoidness of the original ring is not needed. -/
theorem isIntegrallyClosedIn_plusSubring [IsTateRing (uniformTilt p B)]
    (h : IsRingOfIntegralElements Bplus) :
    IsIntegrallyClosedIn (plusSubring p h) (uniformTilt p B) := by
  classical
  let h₀ := isRingOfIntegralElements_powerBoundedSubring B
  let A₀ := plusSubring p h₀
  let A := plusSubring p h
  let D := Bplus.comap (powerBoundedSubring B).subtype
  let I := topologicallyNilpotentIdeal B
  let q := Ideal.Quotient.mk I
  -- Integral closedness descends because every topologically nilpotent element lies in `B⁺`.
  have hD : IsIntegrallyClosedIn (D.map q) (CanonicalReduction B) := h.isIntegrallyClosedIn_map_mk
  have hA : A ≤ A₀ := plusSubring_mono h h₀ h.le_powerBoundedSubring
  -- `A₀` is the power-bounded subring of the tilt, so it is integrally closed there.
  have : IsIntegrallyClosedIn A₀ (uniformTilt p B) := by
    rw [show A₀ = _ from plusSubring_powerBoundedSubring]
    exact (isRingOfIntegralElements_powerBoundedSubring (uniformTilt p B)).isIntegrallyClosedIn
  have hpI : (p : powerBoundedSubring B) ∈ I := natCast_mem_topologicallyNilpotentIdeal Fact.out
  let s := sharpQuot (p := p) h₀ I hpI
  refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ ?_
  -- Sharp is additive after reduction, so an integral element lies in `A₀` and has sharp in the
  -- image of `B⁺` in that reduction.
  obtain ⟨hx₀, hmem⟩ := Subring.exists_map_mem_of_isIntegral hA (S := D.map q) s (fun a ha ↦ by
    refine ⟨plusSharp p h₀ a, ?_, (sharpQuot_apply h₀ I hpI a).symm⟩
    apply Subring.mem_comap.mpr
    simpa only [Subring.subtype_apply, coe_plusSharp] using mem_plusSubring_iff_coeff_zero.mp ha) hx
  have hsharp := (h.mk_mem_map_comap_iff (plusSharp p h₀ ⟨x, hx₀⟩)).mp
    (sharpQuot_apply h₀ I hpI ⟨x, hx₀⟩ ▸ hmem)
  exact mem_plusSubring_iff_coeff_zero.mpr (by simpa only [coe_plusSharp] using hsharp)

/-- The integral tilt is a ring of integral elements whenever the tilt is Tate. -/
theorem isRingOfIntegralElements_plusSubring [IsTateRing (uniformTilt p B)]
    (h : IsRingOfIntegralElements Bplus) :
    IsRingOfIntegralElements (plusSubring p h) where
  isOpen := isOpen_plusSubring h
  isIntegrallyClosedIn := isIntegrallyClosedIn_plusSubring h
  le_powerBoundedSubring := plusSubring_le_powerBoundedSubring h

end TauCeti.Perfectoid.uniformTilt

namespace TauCeti.Huber.Pair

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]
  [IsTateRing (uniformTilt p B)]

/-- The tilt of a Huber pair whose underlying uniform Tate ring has a Tate tilt. Its plus ring
consists of compatible sequences with zeroth coordinate in the original plus ring. -/
noncomputable def tilt (P : Pair B) : Pair (uniformTilt p B) where
  plus := uniformTilt.plusSubring p P.isRingOfIntegralElements
  isRingOfIntegralElements :=
    uniformTilt.isRingOfIntegralElements_plusSubring P.isRingOfIntegralElements

/-- The plus ring of the tilted pair is the integral tilt of the original plus ring. -/
@[simp]
theorem tilt_plus (P : Pair B) : (P.tilt (p := p)).plus =
    uniformTilt.plusSubring p P.isRingOfIntegralElements := (rfl)

/-- The tilt of the largest Huber pair `(B, B°)` is the largest Huber pair `(B♭, B♭°)`. -/
@[simp]
theorem tilt_powerBounded :
    (powerBounded B).tilt (p := p) = powerBounded (uniformTilt p B) :=
  Pair.ext <| by
    simp only [tilt_plus, powerBounded_plus, uniformTilt.plusSubring_powerBoundedSubring]

variable {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
  [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
  [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)]

/-- A continuous plus-preserving ring homomorphism induces a morphism of tilted Huber pairs. -/
noncomputable def Hom.tilt {P : Pair B} {Q : Pair C} (f : Hom P Q) :
    Hom (P.tilt (p := p)) (Q.tilt (p := p)) where
  toRingHom := uniformTilt.map f.toRingHom f.continuous_toRingHom
  continuous_toRingHom := uniformTilt.continuous_map f.toRingHom f.continuous_toRingHom
  map_mem_plus _ hx :=
    uniformTilt.map_mem_plusSubring _ _ (fun _ ↦ f.map_mem_plus _) hx

/-- The underlying homomorphism of a tilted pair morphism acts coordinatewise. -/
@[simp]
theorem Hom.toRingHom_tilt {P : Pair B} {Q : Pair C} (f : Hom P Q) :
    (f.tilt (p := p)).toRingHom = uniformTilt.map f.toRingHom f.continuous_toRingHom := (rfl)

/-- Tilting preserves the identity morphism of a Huber pair. -/
@[simp]
theorem Hom.tilt_id (P : Pair B) : (Hom.id P).tilt (p := p) = Hom.id (P.tilt (p := p)) := by
  apply Hom.ext
  simp

variable {D : Type*} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D] [IsUniform D]
  [Fact (IsTopologicallyNilpotent (p : D))] [IsTateRing (uniformTilt p D)]

/-- Tilting preserves composition of Huber-pair morphisms. -/
@[simp]
theorem Hom.tilt_comp {P : Pair B} {Q : Pair C} {R : Pair D} (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).tilt (p := p) = (g.tilt (p := p)).comp (f.tilt (p := p)) := by
  apply Hom.ext
  simpa only [Hom.toRingHom_tilt, Hom.toRingHom_comp] using
    uniformTilt.map_comp f.toRingHom f.continuous_toRingHom g.toRingHom g.continuous_toRingHom

section CharP

variable [CharP B p] [PerfectRing B p]

/-- For a perfect ring `B` of characteristic `p`, the self-identification
`uniformTilt.equivOfCharP p B` as a morphism of Huber pairs `(B♭, B♭⁺) → (B, B⁺)`. -/
noncomputable def tiltPairHomOfCharP (P : Pair B) : Hom (P.tilt (p := p)) P where
  toRingHom := (uniformTilt.equivOfCharP p B).toRingHom
  continuous_toRingHom := uniformTilt.continuous_equivOfCharP p B
  map_mem_plus _ hx := by simpa using hx

/-- The inverse of `tiltPairHomOfCharP` as a morphism of Huber pairs `(B, B⁺) → (B♭, B♭⁺)`. -/
noncomputable def tiltPairHomOfCharPSymm (P : Pair B) : Hom P (P.tilt (p := p)) where
  toRingHom := (uniformTilt.equivOfCharP p B).symm.toRingHom
  continuous_toRingHom := uniformTilt.continuous_equivOfCharP_symm p B
  map_mem_plus _ hx := by simpa using hx

/-- The underlying ring homomorphism of `tiltPairHomOfCharP` is `uniformTilt.equivOfCharP`. -/
@[simp]
theorem toRingHom_tiltPairHomOfCharP (P : Pair B) :
    (tiltPairHomOfCharP (p := p) P).toRingHom = (uniformTilt.equivOfCharP p B).toRingHom :=
  (rfl)

/-- The underlying ring homomorphism of `tiltPairHomOfCharPSymm` is the inverse of
`uniformTilt.equivOfCharP`. -/
@[simp]
theorem toRingHom_tiltPairHomOfCharPSymm (P : Pair B) :
    (tiltPairHomOfCharPSymm (p := p) P).toRingHom =
      (uniformTilt.equivOfCharP p B).symm.toRingHom :=
  (rfl)

/-- Composing `tiltPairHomOfCharP` with `tiltPairHomOfCharPSymm` gives the identity morphism. -/
@[simp]
theorem tiltPairHomOfCharP_comp_symm (P : Pair B) :
    (tiltPairHomOfCharP (p := p) P).comp (tiltPairHomOfCharPSymm (p := p) P) = Hom.id P := by
  apply Hom.ext
  ext b
  simp

/-- Composing `tiltPairHomOfCharPSymm` with `tiltPairHomOfCharP` gives the identity morphism. -/
@[simp]
theorem tiltPairHomOfCharPSymm_comp (P : Pair B) :
    (tiltPairHomOfCharPSymm (p := p) P).comp (tiltPairHomOfCharP (p := p) P) =
      Hom.id (P.tilt (p := p)) := by
  apply Hom.ext
  ext x
  simp

end CharP

end TauCeti.Huber.Pair
