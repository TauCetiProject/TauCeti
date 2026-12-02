/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Orientation.Basic
import TauCeti.Topology.VectorBundle.Orientation.Comap
import TauCeti.Topology.VectorBundle.ModelFiber
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Thom classes of oriented vector bundles

Let `E → B` be a real vector bundle with model fibre `F` of finite dimension `r`, and let `o` be
an orientation of `E` (`TauCeti.VectorBundleOrientation`). Fix an orientation `ω` of `F` and a
class `g ∈ Hʳ(F, F ∖ {0}; R, M)`. A linear trivialization `e` whose base set contains `b`
identifies the fibre pair `(E_b, E_b ∖ {0})` with `(F, F ∖ {0})`, and so reads `g` as a class of
the fibre pair. Two trivializations read `g` as classes differing by the sign of the determinant
of their coordinate change at `b`
(`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`), and this sign
is `+1` exactly when they read the orientation `o b` as the same orientation of `F`
(`Bundle.Trivialization.sign_det_coordChangeL_eq_one_of_mapOrientation_eq`,
`Bundle.Trivialization.sign_det_coordChangeL_eq_neg_one_of_mapOrientation_eq_neg`). So the class
read off along any trivialization carrying `o b` to `ω`, or the negative of the class read off
along one carrying `o b` to `-ω`, is a class of the fibre pair that depends only on `o b`.

These fibre classes glue to a class of the Thom pair `(E, E₀)` over an arbitrary base, and the
glued class is unique
(`TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`): near each
point the orientation reads as a constant orientation of `F` in the preferred trivialization, so
the local classes over the trivializing sets obtained by pulling back `±g` agree on every fibre
where two of the sets meet. The fibrewise gluing theorem
(`TauCeti.exists_singularCohomology_thomPair_fiber`) assembles them into a global class,
and fibrewise extensionality gives uniqueness.
The glued class is `TauCeti.VectorBundleOrientation.thomClassOfModel`. When `g` generates
`Hʳ(F, F ∖ {0})` it is a Thom class, the Thom class compatible with `o`. In particular **every
oriented real vector bundle has a Thom class with coefficients in any commutative ring**, integral
coefficients included (`TauCeti.VectorBundleOrientation.exists_isThomClass`), for a model fibre
in any universe: the gluing takes place for a model fibre in the universe of the base, to which the
model fibre (`VectorBundle.exists_modelFiber_of_continuousLinearEquiv`) and the orientation
(`TauCeti.VectorBundleOrientation.comap`) are moved. Without an
orientation the existence is established for coefficient rings in which `2 = 0`
(`TauCeti.exists_isThomClass_of_two_eq_zero`), and the uniqueness for coefficient rings with a
single unit, such as `ZMod 2` (`TauCeti.existsUnique_isThomClass_of_subsingleton_units`). For an
oriented plane bundle the Euler class of this Thom class (`TauCeti.eulerClass`) is the Euler class
in `H²(B; ℤ)`.

For a bundle of positive rank `n + 1` with integral coefficients, the generators of the fibre
pairs can be named directly: an orientation of `F` selects a generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)`
(`Orientation.localCohomologyClass`), and its pull-back along the isomorphism of fibre pairs given
by a linear trivialization does not depend on the trivialization
(`Orientation.singularCohomologyMap_localCohomologyClass_map_eq`). The *Thom class* of the oriented
bundle (`TauCeti.VectorBundleOrientation.thomClass`) is the class `U ∈ Hⁿ⁺¹(E, E₀; ℤ)` restricting
to these generators on all fibres. It is characterized by its restrictions to the fibres
(`TauCeti.VectorBundleOrientation.eq_thomClass_iff`), it is a Thom class in the sense of
`TauCeti.IsThomClass` (`TauCeti.VectorBundleOrientation.isThomClass_thomClass`), and the opposite
orientation has the opposite Thom class (`TauCeti.VectorBundleOrientation.thomClass_neg`). It lives
in degree `n + 1`, the degree in which the fibre generators are indexed; `TauCeti.IsThomClass` is
stated in degree `finrank ℝ F`, so `isThomClass_thomClass` transports it along
`finrank ℝ F = n + 1`. Integral coefficients are `ULift ℤ`, as for the fibre generators.

## Main definitions

* `TauCeti.VectorBundleOrientation.thomClassOfModel`: the class normalized by an orientation `ω`
  of the model fibre and a class `g ∈ Hʳ(F, F ∖ {0})`.
* `TauCeti.VectorBundleOrientation.thomClass`: the integral Thom class of an oriented real vector
  bundle of positive rank.
* `TauCeti.orientedFiberGenerator`: the generator of `Hᵣ(E_b, E_b ∖ {0}; K)` over any ring `K`
  attached to an orientation of the fibre `E_b`, normalized by an orientation `ω` of the model
  fibre.
* `TauCeti.VectorBundleOrientation.fiberCoord`: the fibre coordinate `x ↦ (e (s x)).2` of a
  section `s` in a linear trivialization `e`, on a set `U` inside its base set.
* `TauCeti.VectorBundleOrientation.sectionThomPairOverMap`: a section nonzero off a set `S ⊆ U`,
  as a map of pairs `(U, U ∖ S) ⟶ (E|_U, E₀|_U)` into the Thom pair of `E` over `U`.

## Main results

* In `Bundle.Trivialization`, the lemmas
  `singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq`,
  `singularCohomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg` and
  `singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq_or_eq_neg` describe
  the effect of equal or opposite orientation readings in every degree.
* In `Bundle.Trivialization`, the lemmas
  `singularHomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq` and
  `singularHomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg` are their homology
  counterparts: equal readings induce the same map `Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})`, and
  opposite readings opposite maps;
  `singularHomologyMap_complZeroPairIso_inv_eq_of_mapOrientation_eq` and
  `singularHomologyMap_complZeroPairIso_inv_eq_neg_of_mapOrientation_eq_neg` state the same
  for the inverse maps `Hₙ(F, F ∖ {0}) ⟶ Hₙ(E_b, E_b ∖ {0})`.
* `TauCeti.orientedFiberGenerator_of_mapOrientation_eq` and
  `TauCeti.orientedFiberGenerator_of_mapOrientation_eq_neg`: a linear trivialization reading the
  fibre orientation as `ω` carries its generator to the point class of `1`
  (`TauCeti.complZeroPairPointHom`), and one reading it as `-ω` to the negative; reversing the
  orientation negates the generator (`TauCeti.orientedFiberGenerator_neg`), as does reversing `ω`
  (`TauCeti.orientedFiberGenerator_neg_left`), and the generator spans the fibre homology
  (`TauCeti.span_orientedFiberGenerator`, `TauCeti.orientedFiberGenerator_hom_ext`).
* `TauCeti.singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator`: a continuous linear
  isomorphism of fibres carries the generator attached to an orientation to the generator attached
  to the transported orientation.
* `TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`: there is a
  unique class of `Hʳ(E, E₀)` restricting on every fibre to the class read off from `g` along
  trivializations carrying the orientation of the fibre to `ω`, and to its negative along those
  carrying it to `-ω`.
* `TauCeti.VectorBundleOrientation.thomClassOfModel`: this class, with fibre restrictions
  `singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq` and
  `singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg`;
  `eq_thomClassOfModel_of_forall` characterizes it, as does
  `eq_thomClassOfModel_of_forall_exists` reading each fibre in a single trivialization, with
  `exists_singularCohomologyMap_fiberThomPairMap_thomClassOfModel` its reading in any one; and
  `isThomClass_thomClassOfModel` shows that normalization by a generator gives a Thom class, and
  `thomClassOfModel_neg` that reversing the orientation negates it.
* `TauCeti.VectorBundleOrientation.exists_isThomClass`: an oriented real vector bundle has a Thom
  class with coefficients in any commutative ring, for a model fibre in any universe.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClass`: the integral
  Thom class restricts on each fibre to the generator selected by the fibre orientation, read in
  any linear trivialization.
* `TauCeti.VectorBundleOrientation.eq_thomClass_iff`: this property characterizes it.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairOver_thomClass`: over a set on
  which a linear trivialization reads the orientation as a single orientation `ω` of the model
  fibre, the Thom class restricts to the pull-back of the generator selected by `ω` along the
  projection to the fibre.
* `TauCeti.VectorBundleOrientation.thomClass_neg`: reversing the orientation negates it.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_pullbackThomPairMap_thomClass`: it is
  natural under pullback of bundles.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_negThomPairMap_thomClass`: in odd rank,
  fibrewise negation carries it to the Thom class of the opposite orientation.
* `TauCeti.VectorBundleOrientation.isThomClass_thomClass`: it is a Thom class.
* `TauCeti.VectorBundleOrientation.sectionThomPairOverMap_comp`: followed by the inclusion into
  the Thom pair of `E`, the section on `U` is `TauCeti.thomPairMapOfNeZero` of its restriction;
  `TauCeti.VectorBundleOrientation.sectionThomPairOverMap_comp_thomPairOverIso`: read in a linear
  trivialization `e`, it is the fibre coordinate of the section.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10, Lemma 10.3 and the proof of Theorem 10.4 (the Thom class of an oriented
  bundle, glued over finite trivializing covers and then over directed unions).
* A. Hatcher, *Algebraic Topology*, Section 4.D, Theorem 4D.10 and its proof.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Module Set
open scoped Topology

universe w v u

namespace Bundle.Trivialization

open TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ] {b : B}
  (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
  {K : Type*} [CommRing K] {R' M' : ModuleCat.{w} K} [Module.Projective K R']

variable {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  {o : Orientation ℝ (E b) ι}

include hι in
/-- Two linear trivializations reading an orientation of the fibre over `b` as the same
orientation of the model fibre pull back every class of `Hⁿ(F, F ∖ {0})` to the same class of the
fibre pair. -/
theorem singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq
    (h : e'.mapOrientation ι hb' o = e.mapOrientation ι hb o) {n : ℕ}
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M' n) :
    TopPair.singularCohomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom n g =
      TopPair.singularCohomologyMap
        (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom n g := by
  rw [e.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul e' hb hb',
    e.sign_det_coordChangeL_eq_one_of_mapOrientation_eq e' hb hb' hι h, SignType.coe_one, one_smul]

include hι in
/-- Two linear trivializations reading an orientation of the fibre over `b` as opposite
orientations of the model fibre pull back every class of `Hⁿ(F, F ∖ {0})` to opposite classes of
the fibre pair. -/
theorem singularCohomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg
    (h : e'.mapOrientation ι hb' o = -e.mapOrientation ι hb o) {n : ℕ}
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M' n) :
    TopPair.singularCohomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom n g =
      -TopPair.singularCohomologyMap
        (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom n g := by
  rw [e.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul e' hb hb',
    e.sign_det_coordChangeL_eq_neg_one_of_mapOrientation_eq_neg e' hb hb' hι h,
    SignType.coe_neg_one, neg_one_smul]

include hι in
/-- Pulling back `g` along a linear trivialization that reads an orientation of the fibre over `b`
as `ω`, or `-g` along one that reads it as `-ω`, gives a class of the fibre pair that does not
depend on the trivialization. -/
theorem singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq_or_eq_neg
    {ω : Orientation ℝ F ι} {n : ℕ}
    {g g₁ g₂ : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M' n}
    (h₁ : e.mapOrientation ι hb o = ω ∧ g₁ = g ∨ e.mapOrientation ι hb o = -ω ∧ g₁ = -g)
    (h₂ : e'.mapOrientation ι hb' o = ω ∧ g₂ = g ∨ e'.mapOrientation ι hb' o = -ω ∧ g₂ = -g) :
    TopPair.singularCohomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom n g₂ =
      TopPair.singularCohomologyMap
        (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom n g₁ := by
  rcases h₁ with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> rcases h₂ with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
  · exact e.singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq e' hb hb' hι
      (h₂.trans h₁.symm) _
  · rw [map_neg, e.singularCohomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg e' hb
      hb' hι (by rw [h₁, h₂]), neg_neg]
  · rw [map_neg, e.singularCohomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg e' hb
      hb' hι (by rw [h₁, h₂]; exact (neg_neg ω).symm)]
  · exact e.singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq e' hb hb' hι
      (h₂.trans h₁.symm) _

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)

include hι in
/-- Two linear trivializations reading an orientation of the fibre over `b` as the same
orientation of the model fibre induce the same map `Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})`. This is
the homology counterpart of
`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq`. -/
theorem singularHomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq
    (h : e'.mapOrientation ι hb' o = e.mapOrientation ι hb o) (n : ℕ) :
    TopPair.singularHomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom R n =
      TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom R n := by
  rw [e.singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul e' hb hb',
    e.sign_det_coordChangeL_eq_one_of_mapOrientation_eq e' hb hb' hι h, SignType.coe_one, one_smul]

include hι in
/-- Two linear trivializations reading an orientation of the fibre over `b` as opposite
orientations of the model fibre induce opposite maps `Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})`. This
is the homology counterpart of
`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg`.
-/
theorem singularHomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg
    (h : e'.mapOrientation ι hb' o = -e.mapOrientation ι hb o) (n : ℕ) :
    TopPair.singularHomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.hom R n =
      -TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom R n := by
  rw [e.singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul e' hb hb',
    e.sign_det_coordChangeL_eq_neg_one_of_mapOrientation_eq_neg e' hb hb' hι h,
    SignType.coe_neg_one, neg_one_zsmul]

include hι in
/-- Two linear trivializations reading an orientation of the fibre over `b` as the same
orientation of the model fibre induce the same map `Hₙ(F, F ∖ {0}) ⟶ Hₙ(E_b, E_b ∖ {0})`. -/
theorem singularHomologyMap_complZeroPairIso_inv_eq_of_mapOrientation_eq
    (h : e'.mapOrientation ι hb' o = e.mapOrientation ι hb o) (n : ℕ) :
    TopPair.singularHomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.inv R n =
      TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.inv R n :=
  Iso.inv_ext (f := TopPair.singularHomologyMapIso R
    (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso n) (by
      dsimp only [TopPair.singularHomologyMapIso]
      rw [e.singularHomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq e' hb hb' hι R h,
        ← TopPair.singularHomologyMap_comp, Iso.hom_inv_id, TopPair.singularHomologyMap_id])

include hι in
/-- Two linear trivializations reading an orientation of the fibre over `b` as opposite
orientations of the model fibre induce opposite maps `Hₙ(F, F ∖ {0}) ⟶ Hₙ(E_b, E_b ∖ {0})`. -/
theorem singularHomologyMap_complZeroPairIso_inv_eq_neg_of_mapOrientation_eq_neg
    (h : e'.mapOrientation ι hb' o = -e.mapOrientation ι hb o) (n : ℕ) :
    TopPair.singularHomologyMap (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso.inv R n =
      -TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.inv R n :=
  Iso.inv_ext (f := TopPair.singularHomologyMapIso R
    (e'.continuousLinearEquivAt ℝ b hb').complZeroPairIso n) (by
      dsimp only [TopPair.singularHomologyMapIso]
      rw [e.singularHomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg e' hb hb' hι R
        h, Preadditive.neg_comp_neg, ← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
        TopPair.singularHomologyMap_id])

end Bundle.Trivialization

namespace TauCeti

section OrientedFiberGenerator

variable {K : Type w} [Ring K] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {ι : Type*} [Fintype ι]
  (ω : Orientation ℝ F ι)

variable (K) in
open scoped Classical in
/-- The generator of `Hᵣ(E_b, E_b ∖ {0}; K)`, `r = dim F`, attached to an orientation `o` of the
fibre `E_b` and normalized by an orientation `ω` of the model fibre: the preferred trivialization
at `b` carries it to the point class of `1` (`TauCeti.complZeroPairPointHom`) if it reads `o` as
`ω`, and to its negative otherwise. Any linear trivialization reads it the same way
(`TauCeti.orientedFiberGenerator_of_mapOrientation_eq`,
`TauCeti.orientedFiberGenerator_of_mapOrientation_eq_neg`). -/
def orientedFiberGenerator {b : B} (o : Orientation ℝ (E b) ι) :
    ((TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularHomology
      (ModuleCat.of K K) (finrank ℝ F) : ModuleCat.{w} K) :=
  TopPair.singularHomologyMap ((trivializationAt F E b).continuousLinearEquivAt ℝ b
      (mem_baseSet_trivializationAt F E b)).complZeroPairIso.inv (ModuleCat.of K K) (finrank ℝ F)
    (if (trivializationAt F E b).mapOrientation ι (mem_baseSet_trivializationAt F E b) o = ω then
      complZeroPairPointHom (ModuleCat.of K K) F (finrank ℝ F) rfl (1 : K)
    else -complZeroPairPointHom (ModuleCat.of K K) F (finrank ℝ F) rfl (1 : K))

variable (hι : Fintype.card ι = finrank ℝ F)
include hι

/-- Reversing the orientation negates its generator. -/
@[simp]
theorem orientedFiberGenerator_neg {b : B} (o : Orientation ℝ (E b) ι) :
    orientedFiberGenerator K ω (-o) = -orientedFiberGenerator K ω o := by
  rcases ((trivializationAt F E b).mapOrientation ι (mem_baseSet_trivializationAt F E b) o
    ).eq_or_eq_neg ω (Nat.card_eq_fintype_card.trans hι) with h | h
  · simp [orientedFiberGenerator, Trivialization.mapOrientation_neg, h,
      (Module.Ray.ne_neg_self ω).symm]
  · simp [orientedFiberGenerator, Trivialization.mapOrientation_neg, h, neg_neg ω,
      (Module.Ray.ne_neg_self ω).symm]

/-- **The generator of an orientation in any linear trivialization**: a linear trivialization
reading `o` as `ω` carries the generator of `o` to the point class of `1`. -/
theorem orientedFiberGenerator_of_mapOrientation_eq (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) {o : Orientation ℝ (E b) ι} (h : e.mapOrientation ι hb o = ω) :
    orientedFiberGenerator K ω o =
      TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.inv
        (ModuleCat.of K K) (finrank ℝ F)
        (complZeroPairPointHom (ModuleCat.of K K) F (finrank ℝ F) rfl (1 : K)) := by
  have he := mem_baseSet_trivializationAt F E b
  rcases ((trivializationAt F E b).mapOrientation ι he o).eq_or_eq_neg ω
      (Nat.card_eq_fintype_card.trans hι) with h' | h'
  · simp only [orientedFiberGenerator, h', ↓reduceIte]
    rw [e.singularHomologyMap_complZeroPairIso_inv_eq_of_mapOrientation_eq _ hb he hι _
        (h'.trans h.symm)]
  · simp only [orientedFiberGenerator, h', (Module.Ray.ne_neg_self ω).symm, ↓reduceIte]
    rw [e.singularHomologyMap_complZeroPairIso_inv_eq_neg_of_mapOrientation_eq_neg _ hb he hι _
        (by rw [h', h])]
    simp

/-- A linear trivialization reading `o` as `-ω` carries the generator of `o` to the negative of
the point class of `1`. -/
theorem orientedFiberGenerator_of_mapOrientation_eq_neg (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) {o : Orientation ℝ (E b) ι}
    (h : e.mapOrientation ι hb o = -ω) :
    orientedFiberGenerator K ω o =
      -TopPair.singularHomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.inv
        (ModuleCat.of K K) (finrank ℝ F)
        (complZeroPairPointHom (ModuleCat.of K K) F (finrank ℝ F) rfl (1 : K)) := by
  rw [← orientedFiberGenerator_of_mapOrientation_eq ω hι e hb
      (by rw [Trivialization.mapOrientation_neg, h]; exact neg_neg ω),
    orientedFiberGenerator_neg ω hι, neg_neg]

/-- Reversing the orientation of the model fibre negates the generator of every orientation. -/
@[simp]
theorem orientedFiberGenerator_neg_left {b : B} (o : Orientation ℝ (E b) ι) :
    orientedFiberGenerator K (-ω) o = -orientedFiberGenerator K ω o := by
  have he := mem_baseSet_trivializationAt F E b
  rcases ((trivializationAt F E b).mapOrientation ι he o).eq_or_eq_neg ω
      (Nat.card_eq_fintype_card.trans hι) with h | h
  · rw [orientedFiberGenerator_of_mapOrientation_eq ω hι _ he h,
      orientedFiberGenerator_of_mapOrientation_eq_neg (-ω) hι _ he (h.trans (neg_neg ω).symm)]
  · rw [orientedFiberGenerator_of_mapOrientation_eq_neg ω hι _ he h,
      orientedFiberGenerator_of_mapOrientation_eq (-ω) hι _ he h, neg_neg]

section Map

variable {B' : Type w} [TopologicalSpace B'] {E' : B' → Type w}
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']

/-- The case of `TauCeti.singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator` for an
orientation which the preferred trivialization at `b'` reads as `ω`: read in the preferred
trivializations, `A` is an automorphism `T` of `F`, acting on `Hᵣ(F, F ∖ {0})` by the sign of its
determinant, and that sign tells whether the trivialization at `b` reads `A o` as `ω` or `-ω`. -/
private theorem singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator_of_mapOrientation_eq
    {b' : B'} {b : B} (A : E' b' ≃L[ℝ] E b) {o : Orientation ℝ (E' b') ι}
    (ho : (trivializationAt F E' b').mapOrientation ι
      (FiberBundle.mem_baseSet_trivializationAt' b') o = ω) :
    TopPair.singularHomologyMap A.complZeroPairIso.hom (ModuleCat.of K K) (finrank ℝ F)
        (orientedFiberGenerator K ω o) =
      orientedFiberGenerator K ω (Orientation.map ι A.toLinearEquiv o) := by
  set e' := trivializationAt F E' b'
  have he' : b' ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' b'
  set e := trivializationAt F E b
  have he : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  set T : F ≃L[ℝ] F := (e'.continuousLinearEquivAt ℝ b' he').symm.trans
    (A.trans (e.continuousLinearEquivAt ℝ b he))
  have hmap : e.mapOrientation ι he (Orientation.map ι A.toLinearEquiv o) =
      Orientation.map ι T.toLinearEquiv ω := by
    -- The trivializations read orientations through their linear equivalences at the fibre.
    rw [← ho, Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
      ← e.continuousLinearEquivAt_toLinearEquiv ℝ he,
      ← e'.continuousLinearEquivAt_toLinearEquiv ℝ he', ← Orientation.map_trans,
      ← Orientation.map_trans]
    congr 2
    ext x
    simp only [T, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hTH : TopPair.singularHomologyMap T.complZeroPairIso.hom (ModuleCat.of K K) (finrank ℝ F) =
      (SignType.sign (T : F →L[ℝ] F).det : ℤ) • 𝟙 _ := by
    rw [ContinuousLinearEquiv.complZeroPairIso_hom]
    exact singularHomologyMap_continuousLinearMap_compl_zero (f := (T : F →L[ℝ] F))
      (hf := T.mapsTo_compl_zero) ..
  -- `A` is the trivialization at `b'`, followed by `T` and the inverse trivialization at `b`.
  have hcomp : (e'.continuousLinearEquivAt ℝ b' he').complZeroPairIso.inv ≫
      A.complZeroPairIso.hom =
        T.complZeroPairIso.hom ≫ (e.continuousLinearEquivAt ℝ b he).complZeroPairIso.inv := by
    have hA : A = (e'.continuousLinearEquivAt ℝ b' he').trans
        (T.trans (e.continuousLinearEquivAt ℝ b he).symm) := by
      ext x
      simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hA, ContinuousLinearEquiv.complZeroPairIso_trans,
      ContinuousLinearEquiv.complZeroPairIso_trans, ContinuousLinearEquiv.complZeroPairIso_symm]
    simp
  rw [orientedFiberGenerator_of_mapOrientation_eq (K := K) ω hι e' he' ho,
    ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hcomp,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, hTH]
  have hdet : (T : F →L[ℝ] F).det ≠ 0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  rcases hdet.lt_or_gt with h | h
  · rw [orientedFiberGenerator_of_mapOrientation_eq_neg ω hι e he
      (hmap.trans ((Orientation.map_eq_neg_iff_det_neg _ _ hι).2 h)), sign_neg h]
    simp
  · rw [orientedFiberGenerator_of_mapOrientation_eq ω hι e he
      (hmap.trans ((Orientation.map_eq_iff_det_pos _ _ hι).2 h)), sign_pos h]
    simp

/-- **Linear isomorphisms of fibres carry oriented generators to oriented generators.** For
bundles `E'` and `E` with the same model fibre `F`, normalized by the same orientation `ω` of `F`,
a continuous linear isomorphism `A : E'_{b'} ≃ E_b` carries the generator of
`Hᵣ(E'_{b'}, E'_{b'} ∖ {0}; K)` attached to an orientation `o` to the generator of
`Hᵣ(E_b, E_b ∖ {0}; K)` attached to the transported orientation `A o`. -/
@[simp]
theorem singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator {b' : B'} {b : B}
    (A : E' b' ≃L[ℝ] E b) (o : Orientation ℝ (E' b') ι) :
    TopPair.singularHomologyMap A.complZeroPairIso.hom (ModuleCat.of K K) (finrank ℝ F)
        (orientedFiberGenerator K ω o) =
      orientedFiberGenerator K ω (Orientation.map ι A.toLinearEquiv o) := by
  have he' := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E') b'
  rcases ((trivializationAt F E' b').mapOrientation ι he' o).eq_or_eq_neg ω
    (Nat.card_eq_fintype_card.trans hι) with ho | ho
  · exact
      singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator_of_mapOrientation_eq ω hι A ho
  -- Otherwise `-o` is read as `ω`, and both sides change sign with the orientation.
  have ho' : (trivializationAt F E' b').mapOrientation ι he' (-o) = ω := by
    rw [Trivialization.mapOrientation_neg, ho]
    exact neg_neg ω
  have h := singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator_of_mapOrientation_eq
    (K := K) ω hι A ho'
  have hneg : Orientation.map ι A.toLinearEquiv (-o) = -Orientation.map ι A.toLinearEquiv o :=
    Module.Ray.map_neg _ o
  rw [orientedFiberGenerator_neg ω hι, map_neg, hneg, orientedFiberGenerator_neg ω hι] at h
  exact neg_injective h

end Map

omit hι

omit [Fintype ι] in
/-- The generator of an orientation spans `Hᵣ(E_b, E_b ∖ {0}; K)`. -/
theorem span_orientedFiberGenerator {b : B} (o : Orientation ℝ (E b) ι) :
    Submodule.span K {orientedFiberGenerator K ω o} = ⊤ := by
  rw [orientedFiberGenerator, ModuleCat.span_singleton_apply_eq_top_iff]
  split_ifs
  · exact span_complZeroPairPointHom_one F K
  · rw [← Set.neg_singleton, Submodule.span_neg]
    exact span_complZeroPairPointHom_one F K

omit [Fintype ι] in
/-- Morphisms out of `Hᵣ(E_b, E_b ∖ {0}; K)` are determined by their value on the generator of
one orientation. -/
theorem orientedFiberGenerator_hom_ext {b : B} (o : Orientation ℝ (E b) ι)
    {T : ModuleCat.{w} K}
    {g g' : (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularHomology
      (ModuleCat.of K K) (finrank ℝ F) ⟶ T}
    (h : g (orientedFiberGenerator K ω o) = g' (orientedFiberGenerator K ω o)) : g = g' :=
  ModuleCat.hom_ext (LinearMap.ext_on (span_orientedFiberGenerator ω o) fun _ hx ↦ by
    rw [Set.mem_singleton_iff.1 hx]
    exact h)

end OrientedFiberGenerator

end TauCeti

namespace TauCeti.VectorBundleOrientation

section ExistsThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {ι : Type*} [Fintype ι] {K : Type*} [CommRing K] {R' M' : ModuleCat.{w} K}
  [Module.Projective K R']

open scoped Classical in
/-- The class of the fibre pair `(E_b, E_b ∖ {0})` read off from `g` along a linear trivialization
`e`, with the sign `+1` if `e` carries the orientation `x` of `E_b` to `ω` and `-1` otherwise. -/
private def orientedFiberClass (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
      (finrank ℝ F))
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (x : Orientation ℝ (E b) ι) :
    (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomology R' K M'
      (finrank ℝ F) :=
  if e.mapOrientation ι hb x = ω then
    TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g
  else -TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g

/-- The oriented fibre class does not depend on the trivialization, by the signed transition
lemma for equal or opposite orientation readings. -/
private theorem orientedFiberClass_eq (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
      (finrank ℝ F))
    (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (hb' : b ∈ e'.baseSet) (x : Orientation ℝ (E b) ι) :
    orientedFiberClass ω g e' hb' x = orientedFiberClass ω g e hb x := by
  classical
  simp only [orientedFiberClass, ← map_neg, ← apply_ite]
  apply e.singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq_or_eq_neg
    (g := g) e' hb hb' hι
  all_goals
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr
        ⟨(Orientation.eq_or_eq_neg _ ω (Nat.card_eq_fintype_card.trans hι)).resolve_left h, rfl⟩

variable [VectorBundle ℝ F E]

omit [Module.Projective K R'] in
/-- A class of `Hʳ(E, E₀)` restricts on every fibre to the class read off from `g` along
trivializations carrying the fibre orientation to `ω`, and to its negative along those carrying it
to `-ω`, exactly when it restricts to the oriented fibre class along every trivialization. -/
private theorem fiber_eq_and_fiber_eq_neg_iff (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
      (finrank ℝ F))
    (u : (thomPair F E).singularCohomology R' K M' (finrank ℝ F)) :
    ((∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
        e.mapOrientation ι hb (o b) = ω →
          TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
            TopPair.singularCohomologyMap
              (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g) ∧
      ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
        e.mapOrientation ι hb (o b) = -ω →
          TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
            -TopPair.singularCohomologyMap
              (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g) ↔
      ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
          orientedFiberClass ω g e hb (o b) := by
  refine ⟨fun ⟨h₁, h₂⟩ e _ b hb ↦ ?_, fun h ↦ ⟨fun e _ b hb hω ↦ ?_, fun e _ b hb hω ↦ ?_⟩⟩
  · rcases Orientation.eq_or_eq_neg (e.mapOrientation ι hb (o b)) ω
      (Nat.card_eq_fintype_card.trans hι) with hω | hω
    · simp [orientedFiberClass, hω, h₁ e b hb hω]
    · simp [orientedFiberClass, hω, h₂ e b hb hω, (Module.Ray.ne_neg_self ω).symm]
  · simp [h e b hb, orientedFiberClass, hω]
  · simp [h e b hb, orientedFiberClass, hω, (Module.Ray.ne_neg_self ω).symm]

/-- **The fibre classes of an oriented bundle glue uniquely.** Let `o` be an orientation of a real
vector bundle `E`, with fibres of dimension `r = card ι`, `ω` an orientation of the model fibre `F`
and `g ∈ Hʳ(F, F ∖ {0}; R, M)`, with `R` projective. There is a unique class of `Hʳ(E, E₀; R, M)`
whose restriction to the fibre pair `(E_b, E_b ∖ {0})` is the pull-back of `g` along every linear
trivialization carrying the orientation `o b` of `E_b` to `ω`, and the negative of that pull-back
along every linear trivialization carrying `o b` to `-ω`. The base is arbitrary. -/
theorem existsUnique_singularCohomology_thomPair_fiber
    (hι : Fintype.card ι = finrank ℝ F) (o : VectorBundleOrientation F E ι) (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
      (finrank ℝ F)) :
    ∃! u : (thomPair F E).singularCohomology R' K M' (finrank ℝ F),
      (∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
        e.mapOrientation ι hb (o b) = ω →
          TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
            TopPair.singularCohomologyMap
              (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g) ∧
      ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
        e.mapOrientation ι hb (o b) = -ω →
          TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
            -TopPair.singularCohomologyMap
              (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g := by
  classical
  let e (c : B) := trivializationAt F E c
  have hc (c : B) : c ∈ (e c).baseSet := mem_baseSet_trivializationAt F E c
  obtain ⟨v, hv⟩ := exists_singularCohomology_thomPair_fiber
      (fun b ↦ orientedFiberClass ω g (e b) (hc b) (o b)) fun c ↦ by
    obtain ⟨t, ht, hto, hct⟩ := eventually_nhds_iff.1 (o.eventually_mapOrientation_eq' c)
    obtain ⟨u, hu⟩ := (e c).exists_singularCohomology_thomPairOver_fiber ℝ
      (W := t ∩ (e c).baseSet) inter_subset_right
      (if (e c).mapOrientation ι (hc c) (o c) = ω then g else -g)
    refine ⟨t ∩ (e c).baseSet, hto.inter (e c).open_baseSet, ⟨hct, hc c⟩,
      ⟨e c, inferInstance, inter_subset_right⟩, u, fun b hb ↦ ?_⟩
    have hω : (e c).mapOrientation ι hb.2 (o b) = (e c).mapOrientation ι (hc c) (o c) :=
      ht b hb.1 hb.2
    rw [hu, orientedFiberClass_eq hι ω g (e c) (e b) hb.2 (hc b), orientedFiberClass, hω]
    split_ifs <;> simp
  have hv' (e' : Trivialization F (π F E)) [e'.IsLinear ℝ] (b : B) (hb : b ∈ e'.baseSet) :
      TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ v =
        orientedFiberClass ω g e' hb (o b) :=
    (hv b).trans (orientedFiberClass_eq hι ω g e' (e b) hb (hc b) (o b))
  refine ⟨v, (fiber_eq_and_fiber_eq_neg_iff hι o ω g v).2 hv', fun w hw ↦
    singularCohomology_thomPair_ext fun b ↦ ?_⟩
  rw [(fiber_eq_and_fiber_eq_neg_iff hι o ω g w).1 hw (e b) b (hc b), hv b]

section ThomClass

variable (o : VectorBundleOrientation F E ι) (hι : Fintype.card ι = finrank ℝ F)
  (ω : Orientation ℝ F ι) {K : Type*} [CommRing K] {R' M' : ModuleCat.{w} K}
  [Module.Projective K R']
  (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
    (finrank ℝ F))

/-- **The Thom class of an oriented vector bundle**, normalized by an
orientation `ω` of the model fibre `F` and a class `g ∈ Hʳ(F, F ∖ {0}; R, M)`: the unique class of
`Hʳ(E, E₀; R, M)` whose restriction to the fibre pair over a point `b` of the base set of a linear
trivialization `e` is the pull-back of `g` along `e` if `e` reads `o b` as `ω`, and of `-g` if `e`
reads `o b` as `-ω`
(`TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`). When
`g` generates `Hʳ(F, F ∖ {0}; K, K) ≅ K` it is a Thom class
(`TauCeti.VectorBundleOrientation.isThomClass_thomClassOfModel`). -/
def thomClassOfModel : (thomPair F E).singularCohomology R' K M' (finrank ℝ F) :=
  (existsUnique_singularCohomology_thomPair_fiber hι o ω g).exists.choose

variable {hι ω g}

/-- Over a point where a linear trivialization `e` reads the orientation as `ω`, the restriction
of the Thom class `thomClassOfModel o hι ω g` to the fibre pair is the pull-back of `g` along
  `e`. -/
theorem singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (h : e.mapOrientation ι hb (o b) = ω) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ (o.thomClassOfModel hι ω g) =
      TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g :=
  (existsUnique_singularCohomology_thomPair_fiber hι o ω g).exists.choose_spec.1 e b hb h

/-- Over a point where a linear trivialization `e` reads the orientation as `-ω`, the restriction
of the Thom class `thomClassOfModel o hι ω g` to the fibre pair is the pull-back of `-g` along
  `e`. -/
theorem singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet)
    (h : e.mapOrientation ι hb (o b) = -ω) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ (o.thomClassOfModel hι ω g) =
      -TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g :=
  (existsUnique_singularCohomology_thomPair_fiber hι o ω g).exists.choose_spec.2 e b hb h

/-- A class of `Hʳ(E, E₀; R, M)` whose fibre restrictions are those prescribed by `o`, `ω` and `g`
is the Thom class `thomClassOfModel o hι ω g`. -/
theorem eq_thomClassOfModel_of_forall {u : (thomPair F E).singularCohomology R' K M' (finrank ℝ F)}
    (hu : ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B) (hb : b ∈ e.baseSet),
      (e.mapOrientation ι hb (o b) = ω →
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
          TopPair.singularCohomologyMap
            (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g) ∧
      (e.mapOrientation ι hb (o b) = -ω →
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
          -TopPair.singularCohomologyMap
            (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _ g)) :
    u = o.thomClassOfModel hι ω g :=
  (existsUnique_singularCohomology_thomPair_fiber hι o ω g).unique
    ⟨fun e _ b hb h ↦ (hu e b hb).1 h, fun e _ b hb h ↦ (hu e b hb).2 h⟩
    (existsUnique_singularCohomology_thomPair_fiber hι o ω g).exists.choose_spec

/-- **Reversing the orientation negates the Thom class** `thomClassOfModel o hι ω g`. -/
@[simp]
theorem thomClassOfModel_neg : (-o).thomClassOfModel hι ω g = -o.thomClassOfModel hι ω g := by
  refine (eq_thomClassOfModel_of_forall (-o) fun e _ b hb ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩).symm <;>
    rw [neg_apply, Trivialization.mapOrientation_neg] at h
  · have h' : e.mapOrientation ι hb (o b) = -ω := by
      rw [← h]; exact (neg_neg (G := Orientation ℝ F ι) _).symm
    rw [map_neg, o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg
      e hb h', neg_neg]
  · rw [map_neg, o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq e hb
      (neg_injective h)]

end ThomClass

/-- To identify a class with the Thom class `thomClassOfModel o hι ω g`, it suffices to read its
restriction to the fibre over each point in one linear trivialization at that point: as the
pull-back of `g` if the trivialization reads the orientation as `ω`, and of `-g` if it reads it as
`-ω`. -/
theorem eq_thomClassOfModel_of_forall_exists (o : VectorBundleOrientation F E ι)
    (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
      (finrank ℝ F))
    {u : (thomPair F E).singularCohomology R' K M' (finrank ℝ F)}
    (hu : ∀ b, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ) (hb : b ∈ e.baseSet)
      (g' : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
        (finrank ℝ F)),
      (e.mapOrientation ι hb (o b) = ω ∧ g' = g ∨ e.mapOrientation ι hb (o b) = -ω ∧ g' = -g) ∧
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
          TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _
            g') :
    u = o.thomClassOfModel hι ω g := by
  refine eq_thomClassOfModel_of_forall o fun e' _ b hb' ↦ ?_
  obtain ⟨e, _, hb, g', hg', hu'⟩ := hu b
  refine ⟨fun h ↦ hu'.trans ?_, fun h ↦ hu'.trans ?_⟩
  · exact (e.singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq_or_eq_neg e' hb hb'
      hι hg' (Or.inl ⟨h, rfl⟩)).symm
  · rw [← map_neg]
    exact (e.singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq_or_eq_neg e' hb hb'
      hι hg' (Or.inr ⟨h, rfl⟩)).symm

/-- On the fibre over a point `b` of the base set of a linear trivialization `e`, the Thom class
`thomClassOfModel o hι ω g` is the pull-back along `e` of `g` or of `-g`, according as `e` reads
the orientation as `ω` or as `-ω`. -/
theorem exists_singularCohomologyMap_fiberThomPairMap_thomClassOfModel
    (o : VectorBundleOrientation F E ι) (hι : Fintype.card ι = finrank ℝ F)
    (ω : Orientation ℝ F ι)
    (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
      (finrank ℝ F))
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    ∃ g' : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
        (finrank ℝ F),
      (e.mapOrientation ι hb (o b) = ω ∧ g' = g ∨ e.mapOrientation ι hb (o b) = -ω ∧ g' = -g) ∧
        TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ (o.thomClassOfModel hι ω g) =
          TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom _
            g' := by
  rcases Orientation.eq_or_eq_neg (e.mapOrientation ι hb (o b)) ω
    (Nat.card_eq_fintype_card.trans hι) with h | h
  · exact ⟨g, Or.inl ⟨h, rfl⟩,
      o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq e hb h⟩
  · exact ⟨-g, Or.inr ⟨h, rfl⟩,
      (o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg e hb
        h).trans (map_neg _ _).symm⟩

/-- **The Thom class of an oriented bundle normalized by a generator is a Thom class**: if `g`
generates `Hʳ(F, F ∖ {0}; K, K) ≅ K`, then `thomClassOfModel o hι ω g` restricts to a generator of
`Hʳ(E_b, E_b ∖ {0}; K, K)` on every fibre. -/
theorem isThomClass_thomClassOfModel (o : VectorBundleOrientation F E ι)
    (hι : Fintype.card ι = finrank ℝ F) (ω : Orientation ℝ F ι) {K : Type w} [CommRing K]
    {g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hg : Submodule.span K {g} = ⊤) : IsThomClass F E (o.thomClassOfModel hι ω g) := by
  refine isThomClass_iff.2 ⟨inferInstance, fun b ↦ ?_⟩
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F E b
  -- The pull-back of `g` along the isomorphism of fibre pairs given by `e` generates.
  have hge : Submodule.span K
      {TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
        (finrank ℝ F) g} = ⊤ := by
    let L := ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F)).mapIso (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.op).toLinearEquiv
    exact L.span_singleton_apply_eq_top_iff.2 hg
  rcases Orientation.eq_or_eq_neg (e.mapOrientation ι hb (o b)) ω
    (Nat.card_eq_fintype_card.trans hι) with h | h
  · rw [o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq e hb h]
    exact hge
  · rw [o.singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg e hb h,
      ← Set.neg_singleton, Submodule.span_neg]
    exact hge

/-- An oriented real vector bundle whose model fibre lies in the universe of the base has a Thom
class with coefficients in any commutative ring. -/
private theorem exists_isThomClass_of_univ (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (K : Type w) [CommRing K] :
    ∃ u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F),
      IsThomClass F E u := by
  classical
  -- A generator `g` of the local cohomology `Hʳ(F, F ∖ {0}; K) ≅ K`.
  obtain ⟨g, hg⟩ := exists_span_singularCohomology_complSingleton_eq_top (k := K)
    (OpenPartialHomeomorph.refl F) (mem_univ 0)
  -- An orientation of the model fibre, from a basis indexed by `ι`.
  let ω : Orientation ℝ F ι :=
    ((Module.finBasisOfFinrankEq ℝ F hι.symm).reindex (Fintype.equivFin ι).symm).orientation
  exact ⟨_, o.isThomClass_thomClassOfModel hι ω hg⟩

end ExistsThomClass

section ExistsThomClassOfModel

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type*} [Fintype ι]

/-- **An oriented real vector bundle has a Thom class** with coefficients in any commutative ring
`K`, in particular with integral coefficients: a class of `Hʳ(E, E₀; K, K)`, `r = dim F`,
restricting to a generator of `Hʳ(E_b, E_b ∖ {0}; K, K) ≅ K` on every fibre. The base is arbitrary,
and the model fibre may lie in any universe.
The class compatible with the orientation is unique by
`TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`. -/
theorem exists_isThomClass (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (K : Type w) [CommRing K] :
    ∃ u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F),
      IsThomClass F E u := by
  -- Read `E` with the model fibre `ULift (Fin r → ℝ)`, which lies in the universe of the base,
  -- and transport the orientation along the identity of the fibres.
  obtain ⟨_, h_ind, _, _⟩ := VectorBundle.exists_modelFiber_ulift_fin.{w} F (𝕜 := ℝ) (E := E)
  have hF : finrank ℝ F = finrank ℝ (ULift.{w} (Fin (finrank ℝ F) → ℝ)) := by simp
  have hφ : Continuous fun v : TotalSpace (ULift.{w} (Fin (finrank ℝ F) → ℝ)) E ↦
      TotalSpace.mk' F (ContinuousMap.id B v.proj)
        (ContinuousLinearEquiv.refl ℝ (E v.proj) v.snd) := by
    simpa using h_ind.continuous
  exact (exists_isThomClass_iff_of_isInducing h_ind hF.symm).2
    (exists_isThomClass_of_univ (hι.trans hF)
      (o.comap (g := ContinuousMap.id B) (φ := fun b ↦ .refl ℝ (E b)) (hι.trans hF) hφ) K)

end ExistsThomClassOfModel

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

/-- A class of `Hⁿ⁺¹(E, E₀; ℤ)` restricting on every fibre to the generator selected by the fibre
orientation, read in the trivialization at that point. -/
private theorem exists_thomClass :
    ∃ x : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1),
      ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
        TopPair.singularCohomologyMap ((trivializationAt F E b).continuousLinearEquivAt ℝ b
          (FiberBundle.mem_baseSet_trivializationAt' b)).complZeroPairIso.hom (n + 1)
          (((trivializationAt F E b).mapOrientation (Fin (n + 1))
            (FiberBundle.mem_baseSet_trivializationAt' b) (o b)).localCohomologyClass hF) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  refine (hF ▸ exists_singularCohomology_thomPair_fiber (F := F) (E := E)
    (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ (ULift.{w} ℤ))) _
    fun c ↦ ?_
  -- Near `c` the fibre orientations read in the trivialization `e` at `c` are a single
  -- orientation `ω` of `F`; pull back the generator it selects along `e`.
  let e := trivializationAt F E c
  have hc : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
  obtain ⟨t, ht, hto, hct⟩ := eventually_nhds_iff.1 (o.eventually_mapOrientation_eq' c)
  obtain ⟨u, hu⟩ := e.exists_singularCohomology_thomPairOver_fiber ℝ (W := t ∩ e.baseSet)
    inter_subset_right ((e.mapOrientation (Fin (n + 1)) hc (o c)).localCohomologyClass hF)
  refine ⟨t ∩ e.baseSet, hto.inter e.open_baseSet, ⟨hct, hc⟩,
    ⟨e, inferInstance, inter_subset_right⟩, u, fun b hb ↦ ?_⟩
  have hω : e.mapOrientation (Fin (n + 1)) hb.2 (o b) = e.mapOrientation (Fin (n + 1)) hc (o c) :=
    ht b hb.1 hb.2
  rw [hu b hb, ← hω, Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply]
  exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq (o b) _ _ hF hF

/-- **The integral Thom class of an oriented vector bundle.** For an orientation `o` of a real
vector bundle `E` over an arbitrary base, with model fibre `F` of dimension `n + 1`, this is the
class `U ∈ Hⁿ⁺¹(E, E₀; ℤ)` whose restriction to the fibre pair `(E_b, E_b ∖ {0})` over every
point `b` is the generator of `Hⁿ⁺¹(E_b, E_b ∖ {0}; ℤ)` selected by the orientation `o b`: the
pull-back, along any linear trivialization at `b`, of the generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)`
selected by `o b` read in that trivialization
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClass`). This
property determines it (`TauCeti.VectorBundleOrientation.eq_thomClass_iff`). -/
def thomClass :
    (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1) :=
  (exists_thomClass o hF).choose

/-- The Thom class of an oriented bundle restricts on the fibre pair over every point `b` to the
generator of `Hⁿ⁺¹(E_b, E_b ∖ {0}; ℤ)` selected by the orientation of `E_b`, read in any linear
trivialization `e` at `b`. -/
theorem singularCohomologyMap_fiberThomPairMap_thomClass (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ (o.thomClass hF) =
      TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
        (n + 1) ((e.mapOrientation (Fin (n + 1)) hb (o b)).localCohomologyClass hF) :=
  ((exists_thomClass o hF).choose_spec b).trans <| by
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply]
    exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq (o b) _ _ hF hF

/-- **Uniqueness of the Thom class.** A class of `Hⁿ⁺¹(E, E₀; ℤ)` is the Thom class of the oriented
bundle exactly when it restricts on every fibre to the generator selected by the fibre
orientation, read in a linear trivialization at that point. -/
theorem eq_thomClass_iff
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)) :
    u = o.thomClass hF ↔ ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B)
      (hb : b ∈ e.baseSet), TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
        TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
          (n + 1) ((e.mapOrientation (Fin (n + 1)) hb (o b)).localCohomologyClass hF) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  refine ⟨fun h e _ b hb ↦ h ▸ o.singularCohomologyMap_fiberThomPairMap_thomClass hF e hb,
    fun h ↦ (hF ▸ fun u v ↦ singularCohomology_thomPair_ext (F := F) (E := E)
      (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ (ULift.{w} ℤ)) (x := u)
      (y := v)) u _ fun b ↦ ?_⟩
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  rw [h _ b hb, o.singularCohomologyMap_fiberThomPairMap_thomClass hF _ hb]

/-- **The Thom class over an oriented trivializing set.** Over a set `W` inside the base set of a
linear trivialization `e` that reads the orientation of every fibre over `W` as the same
orientation `ω` of `F`, the Thom class restricts to the pull-back of the generator of
`Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω` along the projection `E|_W ≅ W × F → F`. -/
theorem singularCohomologyMap_thomPairOver_thomClass (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet) {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ b (hb : b ∈ W), e.mapOrientation (Fin (n + 1)) (hW hb) (o b) = ω) :
    TopPair.singularCohomologyMap
        (thomPairOverMap F E (subset_univ W) ≫ (thomPairOverUnivIso F E).hom) (n + 1)
        (o.thomClass hF) =
      TopPair.singularCohomologyMap ((e.thomPairOverIso ℝ hW).hom ≫ prodThomPairSnd W F) (n + 1)
        (ω.localCohomologyClass hF) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  refine (hF ▸ fun u v ↦ e.singularCohomology_thomPairOver_ext hW
    (R' := ModuleCat.of ℤ (ULift.{w} ℤ)) (K := ℤ) (M' := ModuleCat.of ℤ (ULift.{w} ℤ)) (u := u)
    (v := v)) _ _ fun b hb ↦ ?_
  -- Structural step: on the left the fibre over `b` includes into the Thom pair of `E`, and on
  -- the right it is carried by `e` at `b` onto `(F, F ∖ {0})`.
  simp only [← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairOverMap_comp_thomPairOverMap_assoc,
    fiberThomPairOverMap_comp_thomPairOverUnivIso_hom,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom_assoc ℝ hW hb,
    prodThomPairFiberMap_comp_prodThomPairSnd, Category.comp_id]
  -- Mathematical step: the Thom class restricts on that fibre to the generator selected by the
  -- fibre orientation, which `e` reads as `ω`.
  rw [o.singularCohomologyMap_fiberThomPairMap_thomClass hF e (hW hb), ho b hb]

/-- Reversing the orientation negates the Thom class. -/
@[simp]
theorem thomClass_neg : (-o).thomClass hF = -o.thomClass hF := by
  symm
  refine (eq_thomClass_iff (-o) hF _).2 fun e _ b hb ↦ ?_
  rw [map_neg, o.singularCohomologyMap_fiberThomPairMap_thomClass hF e hb, neg_apply,
    Trivialization.mapOrientation_neg, Orientation.localCohomologyClass_neg, map_neg]

/-- **Naturality of the Thom class.** Pulling the Thom class of an oriented bundle `E` back along
the map of Thom pairs `(f*E, (f*E)₀) ⟶ (E, E₀)` covering a continuous map `f : B' → B` gives the
Thom class of the pulled-back orientation of `f*E`. -/
theorem singularCohomologyMap_pullbackThomPairMap_thomClass {B' : Type w} [TopologicalSpace B']
    (f : C(B', B)) :
    TopPair.singularCohomologyMap (pullbackThomPairMap F E f) (n + 1) (o.thomClass hF) =
      (o.pullback f).thomClass hF := by
  refine ((eq_thomClass_iff (o.pullback f) hF _).2 fun e _ b' hb' ↦ ?_)
  -- Restricted to the fibre over `b'`, the pulled-back class is the Thom class of `E` on the fibre
  -- over `f b'`, read in the preferred trivialization at `f b'`; the reading does not depend on
  -- the trivialization.
  -- Term-mode steps: the zero of the fibres of `f*E` enters the Thom pair of `f*E` through
  -- `pullbackThomPairMap` and through the vector bundle structure of `f*E` as two instances that
  -- agree only up to unfolding, so `rw` cannot match the composite.
  refine (TopPair.singularCohomologyMap_comp_apply _ _ _ _).symm.trans <|
    (congrArg (fun φ ↦ TopPair.singularCohomologyMap φ (n + 1) (o.thomClass hF))
      (fiberThomPairMap_comp_pullbackThomPairMap F E f b')).trans ?_
  refine (o.singularCohomologyMap_fiberThomPairMap_thomClass hF (trivializationAt F E (f b'))
    (FiberBundle.mem_baseSet_trivializationAt' (f b'))).trans ?_
  rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply, pullback_apply]
  exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq (o (f b')) _ _ hF hF

/-- **Fibrewise negation in odd rank reverses the Thom class.** For an oriented bundle of odd rank
`n + 1`, pulling the Thom class back along `v ↦ -v` gives the Thom class of the opposite
orientation. -/
theorem singularCohomologyMap_negThomPairMap_thomClass (hn : Even n) :
    TopPair.singularCohomologyMap (negThomPairMap F E) (n + 1) (o.thomClass hF) =
      (-o).thomClass hF := by
  refine ((eq_thomClass_iff (-o) hF _).2 fun e _ b hb ↦ ?_)
  let t := e.continuousLinearEquivAt ℝ b hb
  rw [← TopPair.singularCohomologyMap_comp_apply, fiberThomPairMap_comp_negThomPairMap F E b t]
  simp only [TopPair.singularCohomologyMap_comp_apply]
  -- Restriction: on the fibre over `b`, the Thom class is the generator selected through `t`.
  rw [o.singularCohomologyMap_fiberThomPairMap_thomClass hF e hb]
  -- The inverse of `t` cancels against `t`.
  rw [← TopPair.singularCohomologyMap_comp_apply t.complZeroPairIso.inv, Iso.inv_hom_id,
    TopPair.singularCohomologyMap_id, ModuleCat.id_apply]
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have hneg : TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{w} ℤ))
      (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F).complZeroPairIso.hom (n + 1) = -𝟙 _ :=
    singularCohomologyMap_neg_complZeroPairIso_hom _ _ _ (hF ▸ hn.add_one)
  rw [hneg]
  -- Sign cleanup: the generator selected by the opposite orientation is the negative one.
  simp [t, Trivialization.mapOrientation_neg, Orientation.localCohomologyClass_neg]

/-- **The Thom class of an oriented bundle is a Thom class**: transported to the degree
`finrank ℝ F = n + 1`, it restricts to a generator of the integral cohomology of every fibre
pair. -/
theorem isThomClass_thomClass :
    IsThomClass F E (hF ▸ o.thomClass hF :
      (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (finrank ℝ F)) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  -- Transport along `finrank ℝ F = d` commutes with the fibre restrictions.
  have key {d : ℕ} (hd : finrank ℝ F = d)
      (x : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) d)
      (hx : ∀ b, Submodule.span ℤ
        {(TopPair.singularCohomologyMap (fiberThomPairMap F E b) d x)} = ⊤) :
      IsThomClass F E (hd ▸ x : (thomPair F E).singularCohomology
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (finrank ℝ F)) := by
    subst hd
    exact isThomClass_iff.2 ⟨inferInstance, hx⟩
  refine key hF _ fun b ↦ ?_
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  rw [o.singularCohomologyMap_fiberThomPairMap_thomClass hF _ hb]
  -- An isomorphism of pairs induces a linear isomorphism in cohomology, carrying generators to
  -- generators.
  exact ((TopPair.singularCohomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)).mapIso
      ((trivializationAt F E b).continuousLinearEquivAt ℝ b hb).complZeroPairIso.op
    ).toLinearEquiv.span_singleton_apply_eq_top_iff.2 (Orientation.span_localCohomologyClass _ _)

end ThomClass

section SectionThomPairOverMap

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

/-- The fibre coordinate `x ↦ (e (s x)).2` of a section `s` in a trivialization `e`, on a set `U`
inside the base set of `e`. -/
@[expose] def fiberCoord {U : Set B} (hUe : U ⊆ e.baseSet) : C(U, F) :=
  ⟨fun x ↦ (e (TotalSpace.mk' F x.val (s x.val))).2,
    continuous_snd.comp ((e.continuousOn.comp_continuous (hs.comp continuous_subtypeVal)
      fun x ↦ e.mem_source.2 (hUe x.property)))⟩

omit [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] [e.IsLinear ℝ] in
@[simp]
theorem fiberCoord_apply {U : Set B} (hUe : U ⊆ e.baseSet) (x : U) :
    fiberCoord hs e hUe x = (e (TotalSpace.mk' F x.val (s x.val))).2 :=
  (rfl)

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The fibre coordinate vanishes exactly where the section does. -/
theorem fiberCoord_eq_zero_iff {U : Set B} (hUe : U ⊆ e.baseSet) (x : U) :
    fiberCoord hs e hUe x = 0 ↔ s x.val = 0 :=
  e.snd_apply_eq_zero_iff ℝ (v := TotalSpace.mk' F x.val (s x.val)) (hUe x.property)

/-- The section `s` on `U`, nonzero off a set `S ⊆ U`, as a map of pairs
`(U, U ∖ S) ⟶ (E|_U, E₀|_U)` into the Thom pair of `E` over `U`. -/
def sectionThomPairOverMap {U : Set B} {S : Set U} (hS : ∀ x ∉ S, s x.val ≠ 0) :
    TopPair.ofSubset (Sᶜ : Set (TopCat.of U)) ⟶ thomPairOver F E U :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk' F x.val (s x.val), x.property⟩,
      (hs.comp continuous_subtypeVal).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨TotalSpace.mk' F x.val.val (s x.val.val), x.val.property,
      mem_zeroSectionCompl.2 (hS x.val x.property)⟩,
      ((hs.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)⟩)
    (by ext; rfl)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
@[simp]
theorem sectionThomPairOverMap_fst_apply {U : Set B} {S : Set U} (hS : ∀ x ∉ S, s x.val ≠ 0)
    (x : (TopPair.ofSubset (Sᶜ : Set (TopCat.of U))).fst) :
    TopPair.Hom.fst (sectionThomPairOverMap hs hS) x =
      ⟨TotalSpace.mk' F (Subtype.val x) (s (Subtype.val x)), Subtype.property x⟩ :=
  (rfl)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
@[simp]
theorem sectionThomPairOverMap_snd_apply {U : Set B} {S : Set U} (hS : ∀ x ∉ S, s x.val ≠ 0)
    (x : (TopPair.ofSubset (Sᶜ : Set (TopCat.of U))).snd) :
    TopPair.Hom.snd (sectionThomPairOverMap hs hS) x =
      ⟨TotalSpace.mk' F x.val.val (s x.val.val), x.val.property,
        mem_zeroSectionCompl.2 (hS x.val x.property)⟩ :=
  (rfl)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] in
/-- Followed by the inclusion of the Thom pair over `U` into the Thom pair of `E`, the section
`s` on `U` is the map of pairs `(U, U ∖ S) ⟶ (E, E₀)` of its restriction to `U`. -/
theorem sectionThomPairOverMap_comp {U : Set B} {S : Set U} (hS : ∀ x ∉ S, s x.val ≠ 0) :
    sectionThomPairOverMap hs hS ≫ thomPairOverMap F E (subset_univ U) ≫
        (thomPairOverUnivIso F E).hom =
      thomPairMapOfNeZero ⟨fun x : U ↦ TotalSpace.mk' F x.val (s x.val),
        hs.comp continuous_subtypeVal⟩ hS :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, sectionThomPairOverMap_fst_apply, thomPairOverMap_fst_apply,
      thomPairOverUnivIso_hom_fst_apply, thomPairMapOfNeZero_fst]
    rfl)

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- Read in the trivialization `e`, the section `s` on `U` is its fibre coordinate, as a map of
pairs `(U, U ∖ S) ⟶ (F, F ∖ {0})`. -/
theorem sectionThomPairOverMap_comp_thomPairOverIso {U : Set B} {S : Set U}
    (hS : ∀ x ∉ S, s x.val ≠ 0) (hUe : U ⊆ e.baseSet) :
    sectionThomPairOverMap hs hS ≫ (e.thomPairOverIso ℝ hUe).hom ≫ prodThomPairSnd U F =
      TopPair.ofSubsetMap (TopCat.ofHom (fiberCoord hs e hUe))
        fun x hx ↦ (fiberCoord_eq_zero_iff hs e hUe x).not.2 (hS x hx) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, sectionThomPairOverMap_fst_apply,
      Trivialization.thomPairOverIso_hom_fst_apply, prodThomPairSnd_fst_apply]
    exact (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom (fiberCoord hs e hUe)) _ x).symm)

end SectionThomPairOverMap

end TauCeti.VectorBundleOrientation
