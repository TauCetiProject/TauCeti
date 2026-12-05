/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.Integral.FullyFaithful
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.RingTheory.Perfectoid.PadicTest
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# Tilting `p`-adic tests: perfection, divisibility and full faithfulness

Let `c` be a `p`-adic test over a commutative ring `R` (see
`TauCeti.RingTheory.Perfectoid.PadicTest`), with ring `S = ∏ i, Cell i` and tilt
`S♭ = TauCeti.PadicTest.TiltRing`.

This file proves the remaining tilting statements for `p`-adic tests that are
specializations of the general integral-perfectoid theory already in the library:

* The ring of a test is integral perfectoid
  (`TauCeti.PadicTest.isIntegralPerfectoid_prodRing`): each cell is, by
  `TauCeti.Perfectoid.IsIntegralPerfectoid.of_isAbsolutelyIntegrallyClosed`, and
  integral perfectoid rings are stable under products.
* The tilt `S♭` is perfect (`TauCeti.PadicTest.perfectRing_tilt`), and it contains
  an element `t` — a choice of `p♭` — whose untilt `t♯` is a unit multiple of `p`
  and which is a non-zero-divisor on `S♭`
  (`TauCeti.PadicTest.isPerfectTorsionFree_tilt`). Over the ring of integers
  `O_C` of `ℂ_p` of the references, `p♭` is the fixed element `ξ mod p`; over a
  general base there is no chosen `ξ`, so the statement is made for every element
  of `S♭` whose untilt is associated to `p`, and such an element exists by
  `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_natCast`.
* Divisibility in `S♭` is detected by the untilt map
  (`TauCeti.PadicTest.dvd_of_untilt_dvd`): if `x♯ ∣ y♯` in `S` then `x ∣ y` in
  `S♭`. This is the specialization of `TauCeti.PreTilt.untilt_dvd_untilt_iff_pi`
  to the family of cells.
* Tilting is faithful on `p`-adic tests (`TauCeti.PadicTest.tiltFaithful`), and
  it is full when the base `R` is integral perfectoid
  (`TauCeti.PadicTest.tiltFull`): a map of tilts compatible with the tilts of the
  structure maps is the tilt of a map of tests, by
  `TauCeti.PreTilt.algHomEquiv`. The base `O_C` of the references is integral
  perfectoid, so this recovers full faithfulness of tilting for tests over `O_C`.

The statements of this file are the specializations to tests of the
general-base theory of Fontaine's map: the tensor-product isomorphism
`TauCeti.PreTilt.tensorWittVectorEquiv` and the bijection on algebra maps
`TauCeti.PreTilt.wittVectorAlgHomEquiv` are the general forms of the
isomorphism `O_C ⊗_{A_inf} W(S♭) ≅ S` and of the bijection of (d) for the
base `O_C` with its chosen generator `ξ` of `ker θ`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Publ. Math.
  IHÉS 128 (2018), Lemma 3.10.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), Theorem 5.2.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Descent/TestCovers.lean` (declarations
  `New.Variety.PadicTest.isPerfectTorsionFree_tilt`,
  `New.Variety.PadicTest.dvd_of_untilt_dvd`, and the instances `tilt.Full` and
  `tilt.Faithful`); Apache 2.0, Copyright 2026 Anthropic, PBC. The statements
  are adapted from there, with the base `O_C` generalized to a commutative
  ring `R`, following `TauCeti.PadicTest`.
-/

public section

universe u

open CategoryTheory Ideal
open scoped nonZeroDivisors

namespace TauCeti

namespace PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (c : PadicTest p R)

attribute [instance] nonempty commRing isCell

/-- A cell of a `p`-adic test is integral perfectoid: it is a domain, absolutely
integrally closed and `p`-adically complete, so
`TauCeti.Perfectoid.IsIntegralPerfectoid.of_isAbsolutelyIntegrallyClosed`
applies. (A theorem rather than an instance: the prime is an explicit argument
of `TauCeti.IsCell`, so its parent projections are not available to typeclass
synthesis.) -/
theorem isIntegralPerfectoid_cell (i : c.Index) :
    Perfectoid.IsIntegralPerfectoid p (c.Cell i) := by
  have : IsDomain (c.Cell i) := IsCell.toIsDomain (p := p)
  have : IsAbsolutelyIntegrallyClosed (c.Cell i) :=
    IsCell.toIsAbsolutelyIntegrallyClosed (p := p)
  have : IsAdicComplete (span {(p : c.Cell i)}) (c.Cell i) := IsCell.toIsAdicComplete (p := p)
  infer_instance

/-- The ring of a `p`-adic test is integral perfectoid: a product of integral
perfectoid rings is integral perfectoid, and each cell is integral perfectoid by
`TauCeti.PadicTest.isIntegralPerfectoid_cell`. -/
theorem isIntegralPerfectoid_prodRing : Perfectoid.IsIntegralPerfectoid p c.ProdRing := by
  have : ∀ i, Perfectoid.IsIntegralPerfectoid p (c.Cell i) :=
    fun i ↦ c.isIntegralPerfectoid_cell i
  infer_instance

/-! ### The tilt: perfection and the divisibility test -/

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- The tilt of a `p`-adic test is perfect: it is the perfection of the reduction
of its ring modulo `p`. -/
theorem perfectRing_tilt : PerfectRing c.TiltRing p :=
  inferInstance

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- **Divisibility in the tilt of a test is detected by the untilt map.** For
`x, y ∈ S♭`, `x♯ ∣ y♯` in `S` if and only if `x ∣ y` in `S♭`: both sides are
read off componentwise through the identification of `S♭` with the product of
the tilts of the cells, where it is
`TauCeti.PreTilt.untilt_dvd_untilt_iff` for the integrally closed domain
`Cell i`. -/
theorem untilt_dvd_untilt_iff {x y : c.TiltRing} :
    x.untilt ∣ y.untilt ↔ x ∣ y := by
  have : ∀ i, IsDomain (c.Cell i) := fun _ ↦ IsCell.toIsDomain (p := p)
  have : ∀ i, IsAdicComplete (span {(p : c.Cell i)}) (c.Cell i) :=
    fun _ ↦ IsCell.toIsAdicComplete (p := p)
  exact PreTilt.untilt_dvd_untilt_iff_pi

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- If `x♯ ∣ y♯` in the ring of a `p`-adic test, then `x ∣ y` in its tilt. -/
theorem dvd_of_untilt_dvd {x y : c.TiltRing} (h : x.untilt ∣ y.untilt) : x ∣ y :=
  c.untilt_dvd_untilt_iff.mp h

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- `p` is a non-zero-divisor on the ring of a `p`-adic test: each cell is a
domain in which `p ≠ 0`. -/
theorem mem_nonZeroDivisors_p : (p : c.ProdRing) ∈ c.ProdRing⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro b hb
  funext i
  have hi := congrFun hb i
  simp only [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply] at hi
  rcases mul_eq_zero.mp hi with h | h
  · exact absurd h (IsCell.p_ne_zero (p := p) (V := c.Cell i))
  · exact h

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- An element of the tilt of a `p`-adic test whose untilt is a unit multiple of
`p` is a non-zero-divisor on the tilt: its untilt is a non-zero-divisor on the
ring of the test, and non-zero-divisors lift along the untilt map. -/
theorem mem_nonZeroDivisors_of_associated_untilt {t : c.TiltRing}
    (ht : Associated t.untilt (p : c.ProdRing)) : t ∈ (c.TiltRing)⁰ := by
  apply PreTilt.mem_nonZeroDivisors_of_untilt
  obtain ⟨u, hu⟩ := ht
  have hmem : (t.untilt * ↑u) ∈ c.ProdRing⁰ := hu ▸ c.mem_nonZeroDivisors_p
  exact (mul_mem_nonZeroDivisors.mp hmem).1

omit [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] in
/-- **The tilt of a `p`-adic test is perfect and `p♭`-torsion-free.** The tilt
`S♭` is a perfect ring, and it contains an element `t` — a choice of `p♭` —
whose untilt `t♯` is a unit multiple of `p` in `S` and which is regular
(a non-zero-divisor) on `S♭`. Such a `t` exists because `S` is integral
perfectoid (`TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_natCast`),
and every such `t` is regular by
`TauCeti.PadicTest.mem_nonZeroDivisors_of_associated_untilt`. -/
theorem isPerfectTorsionFree_tilt :
    PerfectRing c.TiltRing p ∧
      ∃ t : c.TiltRing, Associated t.untilt (p : c.ProdRing) ∧ IsLeftRegular t := by
  have : Perfectoid.IsIntegralPerfectoid p c.ProdRing := c.isIntegralPerfectoid_prodRing
  obtain ⟨t, ht⟩ :=
    Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_natCast (p := p) (A := c.ProdRing)
  refine ⟨c.perfectRing_tilt, t, ht, ?_⟩
  intro b c' hbc
  have hbc' : t * b = t * c' := hbc
  have h0 : t * (b - c') = 0 := by rw [mul_sub, hbc', sub_self]
  have h1 : b - c' = 0 :=
    (mem_nonZeroDivisors_iff_left.mp (c.mem_nonZeroDivisors_of_associated_untilt ht)) _ h0
  exact eq_of_sub_eq_zero h1

/-! ### Full faithfulness of tilting -/

/-- Tilting is faithful on `p`-adic tests: a map of tests is determined by its
tilt, since Fontaine's map `θ` of the ring of the source test is surjective
(that ring being integral perfectoid) and `θ` intertwines a map with its tilt. -/
instance tiltFaithful : Functor.Faithful (tilt (p := p) (R := R)) where
  map_injective {X Y} {f g} h := by
    have : Perfectoid.IsIntegralPerfectoid p X.ProdRing := X.isIntegralPerfectoid_prodRing
    have hfg : tiltAlgHom (c := X) f = tiltAlgHom (c := X) g :=
      congrArg CommAlgCat.Hom.hom h
    have hmap : PreTilt.map p f.toRingHom = PreTilt.map p g.toRingHom := by
      have h' := congrArg
        (fun φ : X.TiltRing →ₐ[PreTilt R p] Y.TiltRing => (φ : X.TiltRing →+* Y.TiltRing)) hfg
      rwa [coe_tiltAlgHom, coe_tiltAlgHom] at h'
    have hfg : f.toRingHom = g.toRingHom :=
      (PreTilt.map_eq_map_iff
        Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta).mp hmap
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun hfg x

/-- Tilting is full on `p`-adic tests over an integral perfectoid base: a map of
tilts compatible with the tilts of the structure maps — which is what being a
map over the tilt of the base means — is the tilt of a map of tests, by
`TauCeti.PreTilt.algHomEquiv` applied to the rings of the tests, themselves
integral perfectoid. -/
instance tiltFull [Perfectoid.IsIntegralPerfectoid p R] :
    Functor.Full (tilt (p := p) (R := R)) where
  map_surjective {X Y} φ := by
    have : Perfectoid.IsIntegralPerfectoid p X.ProdRing := X.isIntegralPerfectoid_prodRing
    have hg : φ.hom.toRingHom.comp (PreTilt.map p (algebraMap R X.ProdRing)) =
        PreTilt.map p (algebraMap R Y.ProdRing) := by
      apply RingHom.ext
      intro r
      have hr : φ.hom.toRingHom (algebraMap (PreTilt R p) X.TiltRing r) =
          algebraMap (PreTilt R p) Y.TiltRing r := φ.hom.commutes r
      -- Unfold the application of the composite ring hom: the goal is
      -- `φ.hom.toRingHom` applied to the tilt of the structure map at `r`.
      change φ.hom.toRingHom (PreTilt.map p (algebraMap R X.ProdRing) r) =
        PreTilt.map p (algebraMap R Y.ProdRing) r
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
        ← algebraMap_tiltRing (c := X), ← algebraMap_tiltRing (c := Y)]
      exact hr
    let h : X.ProdRing →ₐ[R] Y.ProdRing :=
      (PreTilt.algHomEquiv p R X.ProdRing Y.ProdRing).symm ⟨φ.hom.toRingHom, hg⟩
    refine ⟨h, CommAlgCat.hom_ext ?_⟩
    have hmap : PreTilt.map p h.toRingHom = φ.hom.toRingHom :=
      PreTilt.map_algHomEquiv_symm_apply ⟨φ.hom.toRingHom, hg⟩
    have htilt : tiltAlgHom (c := X) h = φ.hom :=
      AlgHom.toRingHom_injective (by rw [coe_tiltAlgHom]; exact hmap)
    exact htilt

end PadicTest

end TauCeti
