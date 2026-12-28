/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.FieldTheory.Galois.Lift
public import TauCeti.GroupTheory.CrossedCocycle.SemidirectLift
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Isogeny.PointTopology

/-!
# Isogenies of L-groups

Let `G₂ → G₁` be an isogeny of affine groups that is equivariant for actions of `W`. The main
example is the central isogeny `D_sc → D` from the simply connected cover of the dual group of a
semisimple group. It induces a homomorphism from the L-group `D_sc ⋊ W` of the adjoint group to the
L-group `D ⋊ W` of the group itself. This file compares a homomorphism `σ : Γ → G₁(K) ⋊ W` with its
lifts to `G₂(K) ⋊ W`.

* *Existence.* Over an algebraically closed normed field `K` the homomorphism of L-groups is a local
  homeomorphism. So a continuous homomorphism on a Galois group lifts after a finite extension, if
  the elements of `W` that act trivially on `G₂` form an open subgroup
  (`TauCeti.Langlands.LGroup.exists_intermediateField_lift`).
* *Uniqueness.* If the kernel `Z` of `G₂(K) → G₁(K)` is central in `G₂(K)`, then two lifts of `σ`
  differ by a unique crossed cocycle with values in `Z`, for the action of `Γ` on `Z` through `W`
  (`TauCeti.Langlands.LGroup.existsUnique_crossedCocycle_of_map_eq`). It is a homomorphism
  if this action is trivial. In general the action is not trivial: for the special unitary group in
  three variables of a quadratic extension, `Z` is the group of cube roots of unity, and the
  elements of `W` that do not fix the quadratic extension act on it by inversion.
* *Real parts.* An element of `G₂(k) ⋊ W` and its image in `G₁(k) ⋊ W` have the same real parts
  along compatible tori, so the real parts at Frobenius of all lifts of `σ` are those of `σ`
  (`TauCeti.Langlands.LGroup.hasRealPart_toFiniteForm_map_iff`).

The real part of an element `x` of `G(k) ⋊ W` is defined through a finite form `G ⋊ Q`. It is
computed by the points `(x ^ n).left` of `G`, for the `n` such that `x ^ n` has trivial component in
`Q` (`TauCeti.Langlands.LGroup.hasRealPart_toFiniteForm_iff`), so it does not depend on `Q`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §5 and footnote 6.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup

namespace TauCeti.Langlands.LGroup

universe u v

section Lift

variable {k : Type u} [CommRing k] {H H' : _root_.CommHopfAlgCat.{u} k} {W W' : Type*} [Group W]
  [Group W'] {σ : W →* Aut H} {σ' : W' →* Aut H'} {φ : H' ⟶ H} {f : W →* W'}
  (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)

section Topology

variable {K : Type*} [NormedField K] [IsAlgClosed K] [Algebra k K] [TopologicalSpace W]
  [TopologicalSpace W']

/-- **Isogenies are local homeomorphisms on L-groups.** An equivariant isogeny of affine groups,
along a homomorphism `W → W'` that is a local homeomorphism, for instance the identity or the
inclusion of an open subgroup, induces a local homeomorphism of L-groups with coefficients in an
algebraically closed normed field. -/
theorem isLocalHomeomorph_map (hφ : IsIsogeny φ) (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (map φ f h K) := by
  rw [map_def]
  exact SemidirectProduct.isLocalHomeomorph_map hφ.isLocalHomeomorph_mapDomain hf

/-- **Lifting to an L-group through an isogeny after a finite extension.** Let `τ` be a continuous
homomorphism from `Gal(L/F)` to the L-group of the target of an isogeny that is equivariant along a
homomorphism `W → W'`, with coefficients in an algebraically closed normed field. Suppose that
`W → W'` is a local homeomorphism and that the kernel of the action of `W` on the source is open.
Then there is a finite extension `E` of `F` in `L` such that the restriction of `τ` to `Gal(L/E)`
lifts to a continuous homomorphism to the L-group of the source. -/
theorem exists_intermediateField_lift [IsTopologicalGroup W] (hφ : IsIsogeny φ)
    (hf : IsLocalHomeomorph f) (hσ : IsOpen (σ.ker : Set W)) {F L : Type*} [Field F] [Field L]
    [Algebra F L] (τ : Gal(L/F) →ₜ* LGroup σ' K) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧
      ∃ τ' : E.fixingSubgroup →ₜ* LGroup σ K, ∀ γ : E.fixingSubgroup, map φ f h K (τ' γ) = τ γ :=
  have := isTopologicalGroup hσ K
  (isLocalHomeomorph_map h hφ hf).exists_intermediateField_lift τ

end Topology

/-- **Two lifts to an L-group differ by a crossed cocycle.** Let `G₂ → G₁` be equivariant along an
injective homomorphism `W → W'`, and suppose that the kernel `Z` of `G₂(K) → G₁(K)` is central. Let
`s` and `s'` be continuous homomorphisms to `G₂(K) ⋊ W` with the same image in `G₁(K) ⋊ W'`. Then
`s' γ = c γ * s γ` for a unique crossed cocycle `c` with values in `Z`, where `Γ` acts on `Z`
through its projection to `W`, and `c` is continuous.

Conversely `γ ↦ c γ * s γ` is a homomorphism with the same image as `s` for every such `c`, by
`SemidirectProduct.centralLiftEquiv`. -/
theorem existsUnique_crossedCocycle_of_map_eq {K : Type*} [CommRing K] [Algebra k K]
    [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace W] (hf : Function.Injective f)
    (hφ : (BialgHom.mapDomain (A := K) φ.hom).ker ≤ Subgroup.center _) {Γ : Type*} [Monoid Γ]
    [TopologicalSpace Γ] {s s' : Γ →* LGroup σ K} (hs : Continuous s) (hs' : Continuous s')
    (hss' : ∀ γ, map φ f h K (s' γ) = map φ f h K (s γ)) :
    ∃! c : CrossedCocycle ((kerAction (BialgHom.mapDomain (A := K) φ.hom) f fun w ↦
        MonoidHom.ext (mapDomain_pointsAction φ (h w))).comp (rightHom.comp s)),
      Continuous c ∧ ∀ γ, s' γ = inl (c γ).val * s γ := by
  simp only [map_def] at hss'
  exact SemidirectProduct.existsUnique_crossedCocycle_of_map_eq _ hf hφ hs hs' hss'

end Lift

section RealPart

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q}
  (hρ : ρ.comp η = σ) {X : Type*} [Group X] {π : H →ₐc[k] MonoidAlgebra k X} {ι : k →+* ℂ} {q : ℝ}
  {x : LGroup σ k}

/-- **The real part of an element of an L-group.** Let `x ^ n` have trivial component in the finite
quotient `Q` of `W`, with `n ≠ 0`. Then the image of `x` in the finite form `G ⋊ Q` has real part
`ν` along a torus of `G` exactly when the point `(x ^ n).left` of `G` has real part `n ν`. -/
theorem hasRealPart_toFiniteForm_iff {n : ℕ} (hn : n ≠ 0) (hx : η x.right ^ n = 1)
    {ν : Additive X →+ ℝ} :
    HasRealPart ι q (π.comp (ConstantGroup.action ρ).coordinateInl.hom) (toFiniteForm hρ x) ν ↔
      HasRealPart ι q π (x ^ n).left (n • ν) := by
  have hr : η (x ^ n).right = 1 := by
    rw [← rightHom_eq_right, map_pow, rightHom_eq_right, map_pow, hx]
  rw [← hasRealPart_pow_iff hn, ← map_pow, toFiniteForm_of_map_right_eq_one hρ hr,
    hasRealPart_comp_mapDomain_iff ι q π (BialgHom.mapDomain_injective_of_surjective _
      (ConstantGroup.action ρ).coordinateInl_surjective)]

/-- **Isogenies of L-groups preserve and reflect real parts.** Let `G₂ → G₁` be an equivariant
homomorphism with finite kernel on `k`-points, for instance an isogeny, that restricts to a
homomorphism of tori `D(X₂) → D(X₁)`. Suppose that this is given by an injective homomorphism
`j : X₁ → X₂` whose cokernel has finite exponent. Then an element of `G₂(k) ⋊ W` has real part `ν`
exactly when its image in `G₁(k) ⋊ W'` has real part `ν ∘ j`. The real parts may be computed in any
finite forms of the two L-groups. -/
theorem hasRealPart_toFiniteForm_map_iff {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : W' →* Aut H'} {φ : H' ⟶ H} [Finite (BialgHom.mapDomain (A := k) φ.hom).ker] {f : W →* W'}
    (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom) {Q' : Type u} [Group Q'] [Finite Q']
    {ρ' : Q' →* Aut H'} {η' : W' →* Q'} (hρ' : ρ'.comp η' = σ') {X₁ X₂ : Type*} [Group X₁]
    [CommGroup X₂] {π₁ : H' →ₐc[k] MonoidAlgebra k X₁} {π₂ : H →ₐc[k] MonoidAlgebra k X₂}
    {j : X₁ →* X₂} (hπ : (MonoidAlgebra.mapDomainBialgHom k j).comp π₁ = π₂.comp φ.hom)
    (hj : Function.Injective j) {e : ℕ} (he : e ≠ 0) (hje : ∀ y, y ^ e ∈ j.range)
    {ν : Additive X₂ →+ ℝ} :
    HasRealPart ι q (π₁.comp (ConstantGroup.action ρ').coordinateInl.hom)
        (toFiniteForm hρ' (map φ f h k x)) (ν.comp j.toAdditive) ↔
      HasRealPart ι q (π₂.comp (ConstantGroup.action ρ).coordinateInl.hom)
        (toFiniteForm hρ x) ν := by
  have hn : Nat.card Q * Nat.card Q' ≠ 0 := mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  rw [hasRealPart_toFiniteForm_iff hρ' hn (by rw [pow_mul', pow_card_eq_one', one_pow]),
    hasRealPart_toFiniteForm_iff hρ hn (by rw [pow_mul, pow_card_eq_one', one_pow]), ← map_pow,
    map_left, ← hasRealPart_mapDomain_iff hπ hj he hje, AddMonoidHom.smul_comp]

end RealPart

end TauCeti.Langlands.LGroup
