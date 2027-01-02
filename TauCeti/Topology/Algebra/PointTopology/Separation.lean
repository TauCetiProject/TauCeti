/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteStability
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.Coalgebra.Convolution.Points
import TauCeti.Topology.Algebra.Group.Separation
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Separation, countability and local compactness of the point topology

Let `A` be a `k`-algebra and `R` a topological `k`-algebra. The point topology on the `R`-points
`A →ₐ[k] R` is induced from the product topology on `A → R`, and for `A` of finite type also from
`R ^ n` by evaluation at finitely many generators. Point-set properties of `R` therefore pass to the
points:

* if `R` is Hausdorff, so are the points;
* if `R` is an R₁ space, so are the points;
* if `R` is totally disconnected, so are the points;
* if `R` is second countable and `A` is of finite type, so are the points;
* if `R` is locally compact and T1 and `A` is of finite type, so are the points (this is
  `TauCeti.PointTopology.locallyCompactSpace_of_finiteType`);
* if `R` is `σ`-compact and T1 and `A` is of finite type, then the points are `σ`-compact.

For the last three it is enough that the base change `R ⊗[k] A` is of finite type over `R`, because
it has the same `R`-points as `A`.

All of these are instances, both on `A →ₐ[k] R` and on the convolution type `WithConv (A →ₐ[k] R)`
carrying the group of points of an affine group scheme. Over a nonarchimedean local field `E`, which
is Hausdorff, totally disconnected, locally compact and second countable
(`TauCeti/NumberTheory/LocalField/Topology.lean`), they make the group `G(E)` of points of an affine
group `G = Spec H` over `E` a Hausdorff and totally disconnected topological group, locally compact
and second countable when `H` is of finite type.

The group of `k`-points of an affine group scheme over `k` is an R₀ space for every topology on `k`,
since translations and inversion are continuous.

If `R` is Hausdorff, locally compact and `σ`-compact, then a homomorphism of affine groups of finite
type that is surjective on `R`-points is an open quotient map on them, by the open mapping theorem
for `σ`-compact groups.

## Main declarations

* `TauCeti.PointTopology.instT2Space`, `TauCeti.PointTopology.instT2SpaceWithConv`.
* `TauCeti.PointTopology.instR1Space`, `TauCeti.PointTopology.instR1SpaceWithConv`.
* `TauCeti.PointTopology.instTotallyDisconnectedSpace`,
  `TauCeti.PointTopology.instTotallyDisconnectedSpaceWithConv`.
* `TauCeti.PointTopology.instSecondCountableTopology`,
  `TauCeti.PointTopology.instSecondCountableTopologyWithConv`.
* `TauCeti.PointTopology.instSecondCountableTopologyOfFiniteTypeBaseChange`,
  `TauCeti.PointTopology.instSecondCountableTopologyWithConvOfFiniteTypeBaseChange`: the same when
  only `R ⊗[k] A` is of finite type over `R`.
* `TauCeti.PointTopology.instLocallyCompactSpaceOfFiniteTypeBaseChange`,
  `TauCeti.PointTopology.instLocallyCompactSpaceWithConvOfFiniteTypeBaseChange`: local compactness
  when `R ⊗[k] A` is of finite type over `R`. They apply when `A` is of finite type over `k`, since
  finite type is stable under base change.
* `TauCeti.PointTopology.instSigmaCompactSpaceOfFiniteTypeBaseChange`,
  `TauCeti.PointTopology.instSigmaCompactSpaceWithConvOfFiniteTypeBaseChange`: `σ`-compactness under
  the same hypothesis.
* `TauCeti.PointTopology.instR0SpaceWithConv`: the group of `k`-points is an R₀ space.
* `TauCeti.PointTopology.isClosed_setOf_commute_mapValue`: the centralizer of a point in the group
  of `k`-points of an affine group scheme is closed.
* `BialgHom.isOpenQuotientMap_mapDomain`: surjective homomorphisms on points are open quotient maps.
* `CommHopfAlgCat.Hom.isClosed_stabilizer`: the centralizer of a homomorphism of affine group
  schemes in the group of `k`-points of its target is closed.
* `CommHopfAlgCat.Hom.isClosed_setOf_smul_eq`: the set of `k`-points that conjugate one homomorphism
  of affine group schemes into another is closed.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2.
-/

public section

open Topology
open scoped TensorProduct

namespace TauCeti.PointTopology

section Semiring

variable {k A R : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring R] [Algebra k R]
  [TopologicalSpace R]

/-- Points with values in a Hausdorff ring form a Hausdorff space. -/
instance instT2Space [T2Space R] : T2Space (A →ₐ[k] R) :=
  isEmbedding_coeFn.t2Space

/-- The convolution type `WithConv (A →ₐ[k] R)` of points with values in a Hausdorff ring is a
Hausdorff space. -/
instance instT2SpaceWithConv [T2Space R] : T2Space (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.t2Space

/-- Points with values in a ring whose topology is R₁ form an R₁ space. -/
instance instR1Space [R1Space R] : R1Space (A →ₐ[k] R) :=
  isEmbedding_coeFn.isInducing.r1Space

/-- The convolution type `WithConv (A →ₐ[k] R)` of points with values in a ring whose topology is R₁
is an R₁ space. -/
instance instR1SpaceWithConv [R1Space R] : R1Space (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isInducing.r1Space

/-- Points with values in a totally disconnected ring form a totally disconnected space. -/
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (A →ₐ[k] R) :=
  isEmbedding_coeFn.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The convolution type `WithConv (A →ₐ[k] R)` of points with values in a totally disconnected
ring is a totally disconnected space. -/
instance instTotallyDisconnectedSpaceWithConv [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end Semiring

section CommSemiring

variable {k A R : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A] [CommSemiring R]
  [Algebra k R] [TopologicalSpace R] [IsTopologicalSemiring R]

/-- Points of a finite type algebra with values in a second countable ring form a second countable
space, since finitely many generators embed them in a finite power of the ring. -/
instance instSecondCountableTopology [SecondCountableTopology R] [Algebra.FiniteType k A] :
    SecondCountableTopology (A →ₐ[k] R) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  exact (isEmbedding_eval_generators (a := ((↑) : s → A))
    (by simpa using hs)).secondCountableTopology

/-- The convolution type `WithConv (A →ₐ[k] R)` of points of a finite type algebra with values in a
second countable ring is a second countable space. -/
instance instSecondCountableTopologyWithConv [SecondCountableTopology R]
    [Algebra.FiniteType k A] : SecondCountableTopology (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.secondCountableTopology

/-- Points with values in a second countable ring `R` form a second countable space when the base
change of the algebra to `R` is of finite type. -/
instance instSecondCountableTopologyOfFiniteTypeBaseChange [SecondCountableTopology R]
    [Algebra.FiniteType R (R ⊗[k] A)] : SecondCountableTopology (A →ₐ[k] R) :=
  (baseChangeHomeomorph k R A R).symm.secondCountableTopology

/-- The convolution type `WithConv (A →ₐ[k] R)` of points with values in a second countable ring `R`
is a second countable space when the base change of the algebra to `R` is of finite type. -/
instance instSecondCountableTopologyWithConvOfFiniteTypeBaseChange [SecondCountableTopology R]
    [Algebra.FiniteType R (R ⊗[k] A)] : SecondCountableTopology (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.secondCountableTopology

end CommSemiring

section CommRing

variable {k A R : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalSemiring R] [T1Space R]

section LocallyCompact

variable [LocallyCompactSpace R]

/-- Points with values in a locally compact T1 ring `R` form a locally compact space when the base
change of the algebra to `R` is of finite type, in particular when the algebra is. -/
instance instLocallyCompactSpaceOfFiniteTypeBaseChange [Algebra.FiniteType R (R ⊗[k] A)] :
    LocallyCompactSpace (A →ₐ[k] R) :=
  have := locallyCompactSpace_of_finiteType (k := R) (A := R ⊗[k] A) (R := R)
  (baseChangeHomeomorph k R A R).symm.isClosedEmbedding.locallyCompactSpace

/-- The convolution type `WithConv (A →ₐ[k] R)` of points with values in a locally compact T1 ring
`R` is a locally compact space when the base change of the algebra to `R` is of finite type, in
particular when the algebra is. -/
instance instLocallyCompactSpaceWithConvOfFiniteTypeBaseChange
    [Algebra.FiniteType R (R ⊗[k] A)] : LocallyCompactSpace (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isClosedEmbedding.locallyCompactSpace

end LocallyCompact

/-- Points with values in a `σ`-compact T1 ring `R` form a `σ`-compact space when the base change of
the algebra to `R` is of finite type, in particular when the algebra is: finitely many generators
embed them as a closed subset of a finite power of `R`. -/
instance instSigmaCompactSpaceOfFiniteTypeBaseChange [SigmaCompactSpace R]
    [Algebra.FiniteType R (R ⊗[k] A)] : SigmaCompactSpace (A →ₐ[k] R) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := R ⊗[k] A)
  exact ((isClosedEmbedding_eval_generators (a := ((↑) : s → R ⊗[k] A)) (by simpa using hs)).comp
    (baseChangeHomeomorph k R A R).symm.isClosedEmbedding).sigmaCompactSpace

/-- The convolution type `WithConv (A →ₐ[k] R)` of points with values in a `σ`-compact T1 ring `R`
is a `σ`-compact space when the base change of the algebra to `R` is of finite type, in particular
when the algebra is. -/
instance instSigmaCompactSpaceWithConvOfFiniteTypeBaseChange [SigmaCompactSpace R]
    [Algebra.FiniteType R (R ⊗[k] A)] : SigmaCompactSpace (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isClosedEmbedding.sigmaCompactSpace

end CommRing

section Centralizer

open _root_.Coalgebra WithConv

variable {k H L : Type*} [CommSemiring k] [TopologicalSpace k] [T2Space k]
  [Semiring H] [Bialgebra k H] [CommSemiring L] [Algebra k L] [Module.Projective k L]

/-- **Centralizers are closed.** Let `u` be a point of `Spec H` with values in a `k`-algebra `L`
that is projective as a module, for instance any algebra over a field. The `k`-points commuting with
`u` form a closed set. -/
theorem isClosed_setOf_commute_mapValue (u : WithConv (H →ₐ[k] L)) :
    IsClosed {g : WithConv (H →ₐ[k] k) | Commute (AlgHom.mapValue (Algebra.ofId k L) g) u} := by
  -- A linear functional `φ` maps `∑ j, g (x j) y j` to the value of `g` at a fixed element of `H`.
  have hsum {ι : Type _} (s : Finset ι) (x : ι → H) (y : ι → L) (φ : Module.Dual k L) :
      Continuous fun g : WithConv (H →ₐ[k] k) ↦
        φ (∑ j ∈ s, algebraMap k L (g (x j)) * y j) := by
    refine (continuous_eval_ofConv (∑ j ∈ s, φ (y j) • x j)).congr fun g ↦ ?_
    simp only [map_sum, map_smul, smul_eq_mul, ← Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  -- By the Sweedler formula the values of `g u` and `u g` are sums of this form.
  have hleft (h : H) (φ : Module.Dual k L) : Continuous fun g : WithConv (H →ₐ[k] k) ↦
      φ ((AlgHom.mapValue (Algebra.ofId k L) g * u) h) := by
    refine (hsum (ℛ k h).index (ℛ k h).left (fun j ↦ u ((ℛ k h).right j)) φ).congr fun g ↦ ?_
    rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
    simp only [AlgHom.mapValue_apply, AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply]
  have hright (h : H) (φ : Module.Dual k L) : Continuous fun g : WithConv (H →ₐ[k] k) ↦
      φ ((u * AlgHom.mapValue (Algebra.ofId k L) g) h) := by
    refine (hsum (ℛ k h).index (ℛ k h).right (fun j ↦ u ((ℛ k h).left j)) φ).congr fun g ↦ ?_
    rw [AlgHom.convMul_apply_eq_sum _ _ (ℛ k h)]
    simp_rw [mul_comm (algebraMap k L _)]
    simp only [AlgHom.mapValue_apply, AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply]
  -- Linear functionals separate the points of `L`, because `L` is projective.
  have hset : {g : WithConv (H →ₐ[k] k) | Commute (AlgHom.mapValue (Algebra.ofId k L) g) u} =
      ⋂ (h : H) (φ : Module.Dual k L), {g | φ ((AlgHom.mapValue (Algebra.ofId k L) g * u) h) =
        φ ((u * AlgHom.mapValue (Algebra.ofId k L) g) h)} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hg h φ ↦ congrArg (fun p : WithConv (H →ₐ[k] L) ↦ φ (p h)) hg.eq,
      fun hg ↦ WithConv.ext <| AlgHom.ext fun h ↦
        Module.eval_apply_injective k <| LinearMap.ext fun φ ↦ by
          simpa only [Module.Dual.eval_apply] using hg h φ⟩
  rw [hset]
  exact isClosed_iInter fun h ↦ isClosed_iInter fun φ ↦ isClosed_eq (hleft h φ) (hright h φ)

end Centralizer

/-- The `k`-points of an affine group scheme over `k` form an R₀ space, for every topology on `k`.
Neither the addition nor the multiplication of `k` has to be continuous. -/
instance instR0SpaceWithConv {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
    [TopologicalSpace k] : R0Space (WithConv (H →ₐ[k] k)) :=
  SeparatelyContinuousMul.r0Space

end TauCeti.PointTopology

open scoped TauCeti.PointTopology in
/-- **Surjective homomorphisms on points are open quotient maps**, for points in a `σ`-compact
locally compact Hausdorff topological ring `R`, for instance a second countable one, of affine
groups whose base changes to `R` are of finite type, in particular if the groups are. This is the
open mapping theorem for `σ`-compact groups. -/
theorem BialgHom.isOpenQuotientMap_mapDomain {k H K R : Type*} [CommRing k] [CommRing H]
    [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K] [CommRing R] [Algebra k R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R]
    [SigmaCompactSpace R] [Algebra.FiniteType R (R ⊗[k] H)] [Algebra.FiniteType R (R ⊗[k] K)]
    (φ : K →ₐc[k] H) (hφ : Function.Surjective (mapDomain (A := R) φ)) :
    IsOpenQuotientMap (mapDomain (A := R) φ) :=
  ⟨hφ, continuous_mapDomain φ, MonoidHom.isOpenMap_of_sigmaCompact _ hφ (continuous_mapDomain φ)⟩

open CategoryTheory in
open scoped TauCeti.PointTopology in
/-- **Centralizers of homomorphisms are closed.** Let `h` be a homomorphism of affine group schemes
from `Spec L` to `Spec H` over `k`, where `L` is projective as a `k`-module, for instance over a
field. The `k`-points of `Spec H` that fix `h` under conjugation form a closed subgroup. -/
theorem CommHopfAlgCat.Hom.isClosed_stabilizer {k : Type*} [CommRing k] [TopologicalSpace k]
    [T2Space k] {H L : CommHopfAlgCat k} [Module.Projective k L] (h : H ⟶ L) :
    IsClosed (MulAction.stabilizer (WithConv (H →ₐ[k] k)) h : Set (WithConv (H →ₐ[k] k))) := by
  -- A point fixes `h` exactly when it commutes with the image of the universal point of `Spec L`.
  convert TauCeti.PointTopology.isClosed_setOf_commute_mapValue
    (BialgHom.mapDomain (A := L) h.hom (WithConv.toConv (AlgHom.id k L))) using 1
  ext g
  rw [SetLike.mem_coe, Set.mem_ofPred_eq, AlgHom.mapValue_apply]
  exact (h.mem_stabilizer_iff_commute_universal g).trans <| by
    rw [TauCeti.HopfAlgebra.extendPoint_apply]

open CategoryTheory in
open scoped TauCeti.PointTopology in
/-- **Transporters of homomorphisms are closed.** The `k`-points of `Spec H` that conjugate a
homomorphism `h` from `Spec L` to `Spec H` into another homomorphism `h'` form a closed set. Here
`k` is Hausdorff and `L` is projective as a `k`-module, as in
`CommHopfAlgCat.Hom.isClosed_stabilizer`. -/
theorem CommHopfAlgCat.Hom.isClosed_setOf_smul_eq {k : Type*} [CommRing k] [TopologicalSpace k]
    [T2Space k] {H L : CommHopfAlgCat k} [Module.Projective k L] (h h' : H ⟶ L) :
    IsClosed {g : WithConv (H →ₐ[k] k) | g • h = h'} := by
  obtain h0 | ⟨g₀, rfl⟩ := Set.eq_empty_or_nonempty {g : WithConv (H →ₐ[k] k) | g • h = h'}
  · exact h0 ▸ isClosed_empty
  -- The set is a left coset of the stabilizer.
  have hset : {g : WithConv (H →ₐ[k] k) | g • h = g₀ • h} =
      (g₀⁻¹ * ·) ⁻¹' (MulAction.stabilizer (WithConv (H →ₐ[k] k)) h : Set _) :=
    Set.ext fun g ↦ by simp [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  exact hset ▸ h.isClosed_stabilizer.preimage (continuous_const_mul g₀⁻¹)
