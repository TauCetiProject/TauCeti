/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import TauCeti.Topology.Homotopy.SerreFibration.Simplex
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import TauCeti.Topology.MappingSpace.Contractible

/-!
# The space of lifts of a simplex through a Serre fibration

The lifts to `E` of a map `τ : K → B`, through a map `p : E → B`, form a space
`TopCat.Hom.lifts p τ`, the fibre over `τ` of composition with `p`. Evaluation at a point `x` of `K`
is a map to the fibre of `p` over `τ x`. When `p` is a Serre fibration and `K` is a simplex, this
map is a weak homotopy equivalence (`TauCeti.TopCat.isWeakHomotopyEquivalence_liftsEval`):
composition with `p` is a Serre fibration between the spaces of maps out of the simplex, and
evaluation at `x` is a homotopy equivalence from each of these to the target, since the simplex is
contractible.

## Main definitions

* `TopCat.Hom.lifts`: the space of the lifts of a map to the base.
* `TopCat.Hom.liftsEval`: evaluation of the lifts at a point, with values in a fibre.
* `TopCat.Hom.liftsRestrict`: restriction of the lifts along a map.

## Main results

* `TauCeti.TopCat.isWeakHomotopyEquivalence_liftsEval`: evaluation of the lifts of a simplex through
  a Serre fibration is a weak homotopy equivalence.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2.
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, for the spaces of
  lifts of the simplices of the base and their comparison with the fibres.
-/

public section

open CategoryTheory Convexity TauCeti TauCeti.TopCat

universe u

namespace TopCat.Hom

variable {E B : TopCat.{u}}

/-- The space of lifts to `E` of a map `τ` from a space `K` to `B`, a subspace of the space of maps
`K → E`. -/
abbrev lifts (p : E ⟶ B) {K : Type} [TopologicalSpace K] (τ : C(K, B)) : TopCat.{u} :=
  TopCat.of {s : C(K, E) // p.hom.comp s = τ}

/-- Evaluation of the lifts of `τ : K → B` at a point `x` of `K`, with values in the fibre
over `b = τ x`. -/
def liftsEval (p : E ⟶ B) {K : Type} [TopologicalSpace K] (τ : C(K, B)) {x : K} {b : B}
    (hx : τ x = b) : p.lifts τ ⟶ p.fiber b :=
  TopCat.ofHom ⟨fun s ↦ ⟨s.val x, (DFunLike.congr_fun s.property x).trans hx⟩, by fun_prop⟩

/-- The value of a lift at a point. -/
@[simp]
lemma coe_liftsEval_apply (p : E ⟶ B) {K : Type} [TopologicalSpace K] (τ : C(K, B)) {x : K}
    {b : B} (hx : τ x = b) (s : p.lifts τ) : (p.liftsEval τ hx s : E) = s.val x :=
  (rfl)

/-- Restriction of the lifts of `τ : K → B` along a map `φ : K' → K`. -/
def liftsRestrict (p : E ⟶ B) {K K' : Type} [TopologicalSpace K] [TopologicalSpace K']
    (τ : C(K, B)) (φ : C(K', K)) : p.lifts τ ⟶ p.lifts (τ.comp φ) :=
  TopCat.ofHom ⟨fun s ↦ ⟨s.val.comp φ, by rw [← ContinuousMap.comp_assoc, s.property]⟩,
    by fun_prop⟩

/-- The restriction of a lift, as a map to `E`. -/
@[simp]
lemma coe_liftsRestrict_apply (p : E ⟶ B) {K K' : Type} [TopologicalSpace K]
    [TopologicalSpace K'] (τ : C(K, B)) (φ : C(K', K)) (s : p.lifts τ) :
    (p.liftsRestrict τ φ s : C(K', E)) = s.val.comp φ :=
  (rfl)

/-- Evaluation after restriction is evaluation at the image point. -/
@[reassoc (attr := simp)]
lemma liftsRestrict_comp_liftsEval (p : E ⟶ B) {K K' : Type} [TopologicalSpace K]
    [TopologicalSpace K'] (τ : C(K, B)) (φ : C(K', K)) {x : K'} {b : B}
    (hx : τ (φ x) = b) :
    p.liftsRestrict τ φ ≫ p.liftsEval (τ.comp φ) (x := x) hx =
      p.liftsEval τ (x := φ x) hx :=
  (rfl)

/-- Restricting twice is restriction along the composite. -/
@[reassoc (attr := simp)]
lemma liftsRestrict_comp_liftsRestrict (p : E ⟶ B) {K K' K'' : Type} [TopologicalSpace K]
    [TopologicalSpace K'] [TopologicalSpace K''] (τ : C(K, B)) (φ : C(K', K)) (ψ : C(K'', K')) :
    p.liftsRestrict τ φ ≫ p.liftsRestrict (τ.comp φ) ψ = p.liftsRestrict τ (φ.comp ψ) :=
  (rfl)

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- **Lifts of a simplex.** For a Serre fibration `p : E → B` and a map `τ` from a simplex to `B`,
evaluation at a point `x` is a weak homotopy equivalence from the space of lifts of `τ` to `E` to
the fibre of `p` over `b = τ x`. -/
theorem isWeakHomotopyEquivalence_liftsEval (hp : serreFibrations p) {ι : Type}
    [Finite ι] (τ : C(StdSimplex ℝ ι, B)) {x : StdSimplex ℝ ι} {b : B} (hx : τ x = b) :
    (p.liftsEval τ hx).hom.IsWeakHomotopyEquivalence := by
  subst hx
  have := x.nonempty
  have h (X : _root_.TopCat.{u}) :
      (⟨fun f ↦ f x, by fun_prop⟩ : C(C(StdSimplex ℝ ι, X), X)).IsWeakHomotopyEquivalence := by
    convert isWeakHomotopyEquivalence_mappingSpaceEval (X := X) x using 1
    ext f
    simp
  have sq : CommSq (_root_.TopCat.ofHom ⟨fun f : C(StdSimplex ℝ ι, E) ↦ f x, by fun_prop⟩)
      (_root_.TopCat.ofHom ⟨fun f : C(StdSimplex ℝ ι, E) ↦ p.hom.comp f, by fun_prop⟩) p
      (_root_.TopCat.ofHom ⟨fun f : C(StdSimplex ℝ ι, B) ↦ f x, by fun_prop⟩) := ⟨rfl⟩
  -- This typechecks since `p.lifts τ` is by definition the fibre over `τ` of composition with `p`.
  have heq : (sq.fiberMap τ).hom = (p.liftsEval τ rfl).hom :=
    ContinuousMap.ext fun s ↦ Subtype.ext (sq.fiberMap_apply_coe τ s)
  exact heq ▸ isWeakHomotopyEquivalence_fiberMap (mem_serreFibrations_postcomp_stdSimplex hp ι) hp
    sq (h E) (h B) τ

end TauCeti.TopCat
