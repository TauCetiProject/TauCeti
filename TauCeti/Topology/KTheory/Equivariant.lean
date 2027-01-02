/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Equivariant
public import TauCeti.Topology.KTheory.Ring
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Point

/-!
# The equivariant topological `K`-ring and its homotopy invariance

For a monoid `G` with a topology acting on a space `X`, `TauCeti.EquivariantTopologicalKZero 𝕜 G X`
is the Grothendieck group `K_G(X)` of `G`-vector bundles over `X` under Whitney sum: the split
Grothendieck group `TauCeti.SplitK0` of the category `TauCeti.EquivariantFiniteRankAtlas 𝕜 G X`. The
action of `G` on the total space of a `G`-vector bundle is jointly continuous and linear on fibres.
When the action of `G` on `X` is continuous (`ContinuousSMul G X`), which is assumed from here on,
the tensor product makes it a commutative ring. For a compact group `G` and a compact Hausdorff
`G`-space `X` this is Segal's `K_G(X)` when `𝕜 = ℂ`, and `KO_G(X)` when `𝕜 = ℝ`. The ring is defined
with no compactness or separation hypothesis.

An equivariant map `f : X → Y` induces a ring homomorphism `f* : K_G(Y) → K_G(X)`, functorially, and
forgetting the action is a natural ring homomorphism `K_G(X) → K⁰(X)`. Over real or complex scalars,
and for a compact group acting on a compact R₁ space `X`, for instance a compact Hausdorff one, maps
out of `X` that are homotopic through equivariant maps induce the same ring homomorphism, because
they pull a `G`-vector bundle back to isomorphic ones
(`TauCeti.EquivariantFiniteRankAtlas.nonempty_pullback_iso_pullback_of_homotopicWith`). So, for a
compact group `G`, `K_G` is an invariant of the equivariant homotopy type of compact R₁ `G`-spaces,
and a compact R₁ `G`-space that contracts equivariantly to a point has as its equivariant `K`-ring
the representation ring `R(G)`.

An equivariant homotopy is a homotopy through equivariant maps: `ContinuousMap.HomotopicWith` with
the predicate `fun f ↦ ∀ g x, f (g • x) = g • f x`.

## Main definitions

* `TauCeti.EquivariantTopologicalKZero`: the group `K_G(X)`, a ring for a continuous action.
* `TauCeti.EquivariantTopologicalKZero.pullbackRingHom`: the ring homomorphism `f*`.
* `TauCeti.EquivariantTopologicalKZero.forgetRingHom`: the ring homomorphism `K_G(X) →+* K⁰(X)`.
* `TauCeti.EquivariantTopologicalKZero.pullbackRingEquiv`: the ring isomorphism
  `K_G(Y) ≃+* K_G(X)` induced by an equivariant homotopy equivalence of compact R₁ `G`-spaces, for
  a compact group `G`.
* `TauCeti.EquivariantTopologicalKZero.ringEquivContRepRingOfHomotopicWithConst`: the ring
  isomorphism `K_G(X) ≃+* R(G)` for a compact group `G` and an equivariantly contractible compact
  R₁ `G`-space `X`.

## Main results

* `TauCeti.EquivariantTopologicalKZero.pullbackRingHom_id`,
  `TauCeti.EquivariantTopologicalKZero.pullbackRingHom_comp`: functoriality.
* `TauCeti.EquivariantTopologicalKZero.pullbackRingHom_eq_of_homotopicWith`: homotopy invariance,
  for a compact group and maps out of a compact R₁ `G`-space.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

public section

namespace TauCeti

open CategoryTheory EquivariantFiniteRankAtlas

universe u v w x y

/-- The equivariant topological `K`-group `K_G(X)` with scalars `𝕜`: the split Grothendieck group of
finite-rank `𝕜`-vector bundles over `X` with a fibrewise linear action of `G` on the total space
that covers the action on `X` and is jointly continuous in the group element and the vector. When
the action on `X` is continuous (`ContinuousSMul G X`), it is a commutative ring under the tensor
product, by the ring structure of `TauCeti.SplitK0`. When the action on `X` is not continuous, there
are no such bundles (`TauCeti.FiniteRankAtlas.LinearAction.continuousSMul`), and the group is
trivial. -/
abbrev EquivariantTopologicalKZero (𝕜 : Type v) [NontriviallyNormedField 𝕜] (G : Type w) [Monoid G]
    [TopologicalSpace G] (X : Type u) [TopologicalSpace X] [MulAction G X] : Type (max u v w) :=
  SplitK0.{max u v w} (EquivariantFiniteRankAtlas 𝕜 G X)

namespace EquivariantTopologicalKZero

section Field

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] {G : Type w} [Monoid G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {Y : Type x} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {Z : Type y} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- The ring homomorphism `f* : K_G(Y) →+* K_G(X)` induced by an equivariant map `f : X → Y`,
sending the class of a `G`-vector bundle to the class of its pullback. -/
noncomputable def pullbackRingHom (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    EquivariantTopologicalKZero 𝕜 G Y →+* EquivariantTopologicalKZero 𝕜 G X :=
  SplitK0.mapRingHom (pullbackFunctor 𝕜 G f hf)

variable {𝕜} in
/-- The pullback homomorphism sends the class of a bundle to the class of its pullback. -/
@[simp]
theorem pullbackRingHom_of (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (A : EquivariantFiniteRankAtlas 𝕜 G Y) :
    pullbackRingHom 𝕜 f hf (SplitK0.of A) = SplitK0.of (A.pullback f hf) :=
  SplitK0.mapRingHom_of _ A

/-- Pullback along the identity is the identity of `K_G`. -/
@[simp]
theorem pullbackRingHom_id :
    pullbackRingHom 𝕜 (G := G) (ContinuousMap.id X) (fun _ _ ↦ rfl) = RingHom.id _ :=
  SplitK0.ringHom_ext fun A ↦ (pullbackRingHom_of _ _ A).trans <|
    SplitK0.of_congr (pullbackIdIso A)

/-- Pullback along a composite is the composite of the pullbacks, in the opposite order. -/
theorem pullbackRingHom_comp (k : C(Y, Z)) (hk : ∀ (g : G) (y : Y), k (g • y) = g • k y)
    (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    pullbackRingHom 𝕜 (k.comp f) (fun g x ↦ (congrArg k (hf g x)).trans (hk g (f x))) =
      (pullbackRingHom 𝕜 f hf).comp (pullbackRingHom 𝕜 k hk) :=
  (SplitK0.mapRingHom_congr (G := pullbackFunctor 𝕜 G k hk ⋙ pullbackFunctor 𝕜 G f hf) fun A ↦
    ⟨(pullbackCompIso hf hk A).symm⟩).trans (SplitK0.mapRingHom_comp _ _)

variable {𝕜} in
/-- Pulling back twice is pulling back along the composite. -/
@[simp]
theorem pullbackRingHom_pullbackRingHom (k : C(Y, Z))
    (hk : ∀ (g : G) (y : Y), k (g • y) = g • k y) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (a : EquivariantTopologicalKZero 𝕜 G Z) :
    pullbackRingHom 𝕜 f hf (pullbackRingHom 𝕜 k hk a) =
      pullbackRingHom 𝕜 (k.comp f) (fun g x ↦ (congrArg k (hf g x)).trans (hk g (f x))) a := by
  rw [pullbackRingHom_comp 𝕜 k hk f hf, RingHom.comp_apply]

variable (G X) in
/-- The ring homomorphism `K_G(X) →+* K⁰(X)` that forgets the action of `G` on a bundle. -/
noncomputable def forgetRingHom : EquivariantTopologicalKZero 𝕜 G X →+* TopologicalKZero 𝕜 X :=
  SplitK0.mapRingHom (forget 𝕜 G X)

variable {𝕜} in
/-- Forgetting the action sends the class of a `G`-vector bundle to the class of its underlying
bundle. -/
@[simp]
theorem forgetRingHom_of (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    forgetRingHom 𝕜 G X (SplitK0.of A) = SplitK0.of A.toFiniteRankAtlas :=
  SplitK0.mapRingHom_of _ A

/-- Forgetting the action commutes with pullback along an equivariant map. -/
theorem forgetRingHom_comp_pullbackRingHom (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    (forgetRingHom 𝕜 G X).comp (pullbackRingHom 𝕜 f hf) =
      (TopologicalKZero.pullbackRingHom 𝕜 f).comp (forgetRingHom 𝕜 G Y) :=
  SplitK0.ringHom_ext fun A ↦ by simp

variable {𝕜} in
/-- Forgetting the action of a class pulled back along an equivariant map gives the pullback of the
class with its action forgotten. -/
@[simp]
theorem forgetRingHom_pullbackRingHom (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (a : EquivariantTopologicalKZero 𝕜 G Y) :
    forgetRingHom 𝕜 G X (pullbackRingHom 𝕜 f hf a) =
      TopologicalKZero.pullback 𝕜 f (forgetRingHom 𝕜 G Y a) :=
  (DFunLike.congr_fun (forgetRingHom_comp_pullbackRingHom 𝕜 f hf) a).trans
    (TopologicalKZero.pullbackRingHom_apply f _)

end Field

section Homotopy

variable (𝕜 : Type v) [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [CompactSpace X] [R1Space X] [MulAction G X]
  [ContinuousSMul G X]

/-- **Homotopy invariance of `K_G`.** For a compact group `G` and a compact R₁ `G`-space `X`, maps
out of `X` that are homotopic through equivariant maps induce the same ring homomorphism on
`K_G`. -/
theorem pullbackRingHom_eq_of_homotopicWith {Y : Type x} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] {f₀ f₁ : C(X, Y)}
    (h : f₀.HomotopicWith f₁ fun f ↦ ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hf₀ : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (hf₁ : ∀ (g : G) (x : X), f₁ (g • x) = g • f₁ x) :
    pullbackRingHom 𝕜 f₀ hf₀ = pullbackRingHom 𝕜 f₁ hf₁ :=
  SplitK0.mapRingHom_congr fun A ↦ A.nonempty_pullback_iso_pullback_of_homotopicWith h hf₀ hf₁

section Equiv

variable {Y : Type x} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MulAction G Y]
  [ContinuousSMul G Y] (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
  (k : C(Y, X)) (hk : ∀ (g : G) (y : Y), k (g • y) = g • k y)
  (hkf : (k.comp f).HomotopicWith (.id X) fun φ ↦ ∀ (g : G) (x : X), φ (g • x) = g • φ x)
  (hfk : (f.comp k).HomotopicWith (.id Y) fun φ ↦ ∀ (g : G) (y : Y), φ (g • y) = g • φ y)

/-- For a compact group `G`, equivariant maps `f : X → Y` and `k : Y → X` of compact R₁ `G`-spaces
that are mutually inverse up to homotopy through equivariant maps induce mutually inverse ring
isomorphisms between `K_G(Y)` and `K_G(X)`. -/
noncomputable def pullbackRingEquiv :
    EquivariantTopologicalKZero 𝕜 G Y ≃+* EquivariantTopologicalKZero 𝕜 G X :=
  RingEquiv.ofRingHom (pullbackRingHom 𝕜 f hf) (pullbackRingHom 𝕜 k hk)
    (by rw [← pullbackRingHom_comp, pullbackRingHom_eq_of_homotopicWith 𝕜 hkf _ fun _ _ ↦ rfl,
      pullbackRingHom_id])
    (by rw [← pullbackRingHom_comp, pullbackRingHom_eq_of_homotopicWith 𝕜 hfk _ fun _ _ ↦ rfl,
      pullbackRingHom_id])

variable {𝕜}

/-- The isomorphism induced by an equivariant homotopy equivalence is pullback along its forward
map. -/
@[simp]
theorem pullbackRingEquiv_apply (a : EquivariantTopologicalKZero 𝕜 G Y) :
    pullbackRingEquiv 𝕜 f hf k hk hkf hfk a = pullbackRingHom 𝕜 f hf a :=
  (rfl)

/-- The inverse of the isomorphism induced by an equivariant homotopy equivalence is pullback along
its backward map. -/
@[simp]
theorem pullbackRingEquiv_symm_apply (a : EquivariantTopologicalKZero 𝕜 G X) :
    (pullbackRingEquiv 𝕜 f hf k hk hkf hfk).symm a = pullbackRingHom 𝕜 k hk a :=
  (rfl)

end Equiv

section Contractible

variable {x₀ : X} (h : (ContinuousMap.id X).HomotopicWith (.const X x₀)
  fun f ↦ ∀ (g : G) (x : X), f (g • x) = g • f x)

/-- **The equivariant `K`-ring of an equivariantly contractible space is the representation ring.**
If, for a compact group `G`, the compact R₁ `G`-space `X` contracts through equivariant maps to
`x₀`, which is then fixed (`ContinuousMap.HomotopicWith.mem_fixedPoints`), then restriction to `x₀`
is a ring isomorphism from `K_G(X)` onto the continuous representation ring
`TauCeti.contRepRing 𝕜 G`. -/
noncomputable def ringEquivContRepRingOfHomotopicWithConst :
    EquivariantTopologicalKZero 𝕜 G X ≃+* contRepRing 𝕜 G :=
  -- The composite self-map of the point is the identity by definition, hence homotopic to it.
  (pullbackRingEquiv 𝕜 (.const PUnit.{u + 1} x₀)
    (fun g _ ↦ by simp [MulAction.mem_fixedPoints.1 h.mem_fixedPoints g])
    (.const X PUnit.unit) (fun _ _ ↦ rfl) (.refl _ fun _ _ ↦ rfl) h.symm).trans
      (splitK0PointEquiv 𝕜 G)

variable {𝕜}

/-- The isomorphism `K_G(X) ≃+* R(G)` is restriction to the fixed point `x₀` followed by the
isomorphism `K_G(pt) ≃+* R(G)` (`TauCeti.EquivariantFiniteRankAtlas.splitK0PointEquiv`). So it sends
the class of a `G`-vector bundle to the class of the representation of `G` on its fibre over
`x₀`. -/
@[simp]
theorem ringEquivContRepRingOfHomotopicWithConst_apply (a : EquivariantTopologicalKZero 𝕜 G X) :
    ringEquivContRepRingOfHomotopicWithConst 𝕜 h a = splitK0PointEquiv 𝕜 G
      (pullbackRingHom 𝕜 (.const PUnit.{u + 1} x₀)
        (fun g _ ↦ by simp [MulAction.mem_fixedPoints.1 h.mem_fixedPoints g]) a) :=
  (rfl)

/-- The inverse isomorphism `R(G) ≃+* K_G(X)` pulls a representation, as a `G`-vector bundle over a
point, back to `X`. -/
@[simp]
theorem ringEquivContRepRingOfHomotopicWithConst_symm_apply (r : contRepRing 𝕜 G) :
    (ringEquivContRepRingOfHomotopicWithConst 𝕜 h).symm r =
      pullbackRingHom 𝕜 (.const X PUnit.unit) (fun _ _ ↦ rfl)
        ((splitK0PointEquiv.{u} 𝕜 G).symm r) :=
  (rfl)

end Contractible

end Homotopy

end EquivariantTopologicalKZero

end TauCeti
