/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Tensor.Pi.Discrete
public import TauCeti.RepresentationTheory.Tensor.Power
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Tensor powers of a discrete `G`-module as cup-product coefficients

Let `M` be an abelian group on which a monoid `G` acts by additive maps, and let
`TauCeti.DiagonalTensorPower G M h` be its `h`-th tensor power `M^{⊗h} = M ⊗_ℤ ⋯ ⊗_ℤ M` with the
diagonal action `g • (x₀ ⊗ ⋯ ⊗ x_{h-1}) = g • x₀ ⊗ ⋯ ⊗ g • x_{h-1}`. For `M = μₙ`, the `n`-th
roots of unity in a separable closure of a field, this is the Galois module `μₙ^{⊗h}`, the
coefficients of the cohomological symbol on Milnor `K`-theory; for `h ≥ 1` it is the Tate twist
`ℤ/n(h)`.

When `G` is a monoid with a topology acting continuously on the discrete module `M`, `M^{⊗h}`
with the discrete topology is again a discrete `G`-module: the orbit maps `g ↦ g • t` on
`M^{⊗h}` are locally constant, because on a pure tensor `x₀ ⊗ ⋯ ⊗ x_{h-1}` the orbit map factors
through the continuous map `g ↦ (g • x₀, …, g • x_{h-1})` to the discrete space `M^h`, and every
element is a finite sum of pure tensors (`Representation.isLocallyConstant_piTensorProduct_apply`).

The equivariant concatenation maps `TauCeti.DiagonalTensorPower.mulPairing`,
`TauCeti.DiagonalTensorPower.snocPairing` and `TauCeti.DiagonalTensorPower.tmulPairing` are then
coefficient pairings `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`
(`TauCeti.DiagonalTensorPower.mulTopPairing`), `M^{⊗h} × M → M^{⊗(h + 1)}`
(`TauCeti.DiagonalTensorPower.snocTopPairing`) and `M × M → M^{⊗2}`
(`TauCeti.DiagonalTensorPower.tmulTopPairing`), along which cup products of continuous cohomology
classes with coefficients in tensor powers of `M` are taken. Appending two factors one at a time
agrees with appending their tensor product (`TauCeti.DiagonalTensorPower.snocPairing_snocPairing`).
This is the coefficient identity that `TauCeti.TopPairing.cup_assoc` needs to reassociate an
iterated cup product of degree-one classes
(`TauCeti.DiagonalTensorPower.cup_snocTopPairing_snocTopPairing`).

The construction is functorial in compatible pairs. Let `φ : H →ₜ* G` be a continuous homomorphism
and `f : M → N` an additive map from a `G`-module to an `H`-module with `f (φ y • x) = y • f x`.
Then `f^{⊗h}` has the same property, and the pair `(φ, f^{⊗h})` induces maps
`Hⁿ(G, M^{⊗h}) → Hⁿ(H, N^{⊗h})` (`TauCeti.DiagonalTensorPower.resMap`), which are compatible with
composition of pairs, multiplicative for the cup products above, and unchanged when `(φ, f)` is
replaced by its conjugate `(g⁻¹ φ g, f ∘ g)` by an element `g` of `G`.

## Main definitions

* `TauCeti.DiagonalTensorPower.mulTopPairing`, `TauCeti.DiagonalTensorPower.snocTopPairing`,
  `TauCeti.DiagonalTensorPower.tmulTopPairing`: concatenation, appending a factor and the tensor
  product of two factors as coefficient pairings `TauCeti.TopPairing` of discrete `G`-modules.
* `TauCeti.DiagonalTensorPower.oneIso`: the identification `M ≅ M^{⊗1}` of discrete `G`-modules.
* `TauCeti.DiagonalTensorPower.tmulLiftHom`: the morphism of discrete `G`-modules `M^{⊗2} → N`
  attached to an equivariant biadditive map `M × M → N`.
* `TauCeti.DiagonalTensorPower.mapPair`: the coefficient map `f^{⊗h}` of a compatible pair `(φ, f)`.
* `TauCeti.DiagonalTensorPower.resMap`: the map `Hⁿ(G, M^{⊗h}) → Hⁿ(H, N^{⊗h})` it induces.

## Main results

* `TauCeti.DiagonalTensorPower.continuousSMul`: the tensor powers of a discrete `G`-module are
  discrete `G`-modules.
* `TauCeti.DiagonalTensorPower.cup_snocTopPairing_snocTopPairing`: for degree-one classes `y`, `z`,
  `(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)` with `y ⌣ z ∈ H²(G, M^{⊗2})`.
* `TauCeti.DiagonalTensorPower.map_tmulLiftHom_cup_tmulTopPairing`: the cup product along a pairing
  `M × M → N` is the image of the cup product with values in `M^{⊗2}`.
* `TauCeti.DiagonalTensorPower.resMap_eq_id`, `TauCeti.DiagonalTensorPower.resMap_comp`:
  functoriality of `resMap` in the compatible pair.
* `ContinuousMonoidHom.resMap_resMap_diagonalTensorPower_eq_res`: `resMap` followed by the map of
  a partial inverse of the compatible pair, defined on a subgroup of `G`, is restriction to that
  subgroup.
* `TauCeti.DiagonalTensorPower.resMap_eq_of_conj`: conjugate compatible pairs induce the same map.
* `TauCeti.DiagonalTensorPower.resMap_cup_mulTopPairing`,
  `TauCeti.DiagonalTensorPower.resMap_cup_snocTopPairing`,
  `TauCeti.DiagonalTensorPower.resMap_cup_tmulTopPairing`: `resMap` is multiplicative.
* `TauCeti.DiagonalTensorPower.resMap_comp_map_tmulLiftHom`: `resMap` commutes with the coefficient
  maps `M^{⊗2} → N` of biadditive maps.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.2, for discrete `G`-modules and
  their tensor products with the diagonal action.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §4, for cup products along such pairings, and §5, for the maps of compatible pairs.
-/

public section

namespace TauCeti

universe u

namespace DiagonalTensorPower

variable {h : ℕ}

/-! ### Discreteness -/

section Topology

variable {M : Type u} [AddCommGroup M] {G : Type*} [Monoid G] [DistribMulAction G M]

instance : TopologicalSpace (DiagonalTensorPower G M h) := ⊥

instance : DiscreteTopology (DiagonalTensorPower G M h) := ⟨rfl⟩

variable [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- **The tensor powers of a discrete `G`-module are discrete `G`-modules**: the diagonal action on
`M^{⊗h}` is continuous when the action on the discrete module `M` is. -/
instance continuousSMul : ContinuousSMul G (DiagonalTensorPower G M h) := by
  refine ⟨continuous_prod_of_discrete_right.2 fun t ↦ ?_⟩
  -- the action is that of the tensor product of `h` copies of the action on `M`; on a pure tensor
  -- `x₀ ⊗ ⋯ ⊗ x_{h-1}` the orbit map factors through the continuous map
  -- `g ↦ (g • x₀, …, g • x_{h-1})` to the discrete space `M^h`
  have ht := Representation.isLocallyConstant_piTensorProduct_apply
    (fun _ : Fin h ↦ DistribMulAction.toModuleEnd ℤ (S := G) M)
    (fun _ _ ↦ continuous_id.smul continuous_const) ((equiv G M h).symm t)
  simp only [Representation.piTensorProduct_apply] at ht
  simp only [smul_def]
  exact (ht.comp (equiv G M h)).continuous

end Topology

/-! ### Coefficient pairings and the reassociation of cup products -/

section Cup

variable (G : Type u) [Monoid G] {M : Type u} [AddCommGroup M] [DistribMulAction G M]

variable (M) in
/-- Concatenation, `M^{⊗i} × M^{⊗j} → M^{⊗(i + j)}`, as a coefficient pairing of discrete
`G`-modules. -/
noncomputable def mulTopPairing (i j : ℕ) :
    TopPairing (ofDiscreteModule ℤ G (DiagonalTensorPower G M i))
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M j))
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M (i + j))) :=
  ofDiscreteModulePairing (mulPairing G M i j) smul_mulPairing

variable {G} in
@[simp]
theorem mulTopPairing_bil {i j : ℕ} (s : DiagonalTensorPower G M i)
    (t : DiagonalTensorPower G M j) :
    (mulTopPairing G M i j).bil s t = mulPairing G M i j s t :=
  ofDiscreteModulePairing_bil_apply _ _ s t

variable [TopologicalSpace M] [DiscreteTopology M]

variable (M) in
/-- Appending a factor, `M^{⊗h} × M → M^{⊗(h + 1)}`, as a coefficient pairing of discrete
`G`-modules. -/
noncomputable def snocTopPairing (h : ℕ) :
    TopPairing (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)) (ofDiscreteModule ℤ G M)
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M (h + 1))) :=
  ofDiscreteModulePairing (snocPairing G M h) smul_snocPairing

variable (M) in
/-- The tensor product `M × M → M^{⊗2}`, `(x, y) ↦ x ⊗ y`, as a coefficient pairing of discrete
`G`-modules. -/
noncomputable def tmulTopPairing :
    TopPairing (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G M)
      (ofDiscreteModule ℤ G (DiagonalTensorPower G M 2)) :=
  ofDiscreteModulePairing (tmulPairing G M) smul_tmulPairing

variable {G}

@[simp]
theorem snocTopPairing_bil (t : DiagonalTensorPower G M h) (x : M) :
    (snocTopPairing G M h).bil t x = snocPairing G M h t x :=
  ofDiscreteModulePairing_bil_apply _ _ t x

@[simp]
theorem tmulTopPairing_bil (x y : M) : (tmulTopPairing G M).bil x y = tmulPairing G M x y :=
  ofDiscreteModulePairing_bil_apply _ _ x y

theorem snocTopPairing_def :
    snocTopPairing G M h = ofDiscreteModulePairing (snocPairing G M h) smul_snocPairing :=
  (rfl)

theorem tmulTopPairing_def :
    tmulTopPairing G M = ofDiscreteModulePairing (tmulPairing G M) smul_tmulPairing :=
  (rfl)

variable (G M) in
/-- The identification `M ≅ M^{⊗1}` (`TauCeti.DiagonalTensorPower.oneEquiv`) as an isomorphism of
discrete `G`-modules. -/
noncomputable def oneIso :
    ofDiscreteModule ℤ G M ≅ ofDiscreteModule ℤ G (DiagonalTensorPower G M 1) :=
  ofDiscreteModuleIso (oneEquiv G M).toIntLinearEquiv fun g x ↦ by
    rw [AddEquiv.coe_toIntLinearEquiv, oneEquiv_smul]

@[simp]
theorem oneIso_hom_apply (x : M) : (oneIso G M).hom x = oneEquiv G M x := by
  rw [oneIso, ofDiscreteModuleIso_hom]
  exact ofDiscreteModuleMap_hom_apply _ _ x

@[simp]
theorem oneIso_inv_apply (t : DiagonalTensorPower G M 1) :
    (oneIso G M).inv t = (oneEquiv G M).symm t :=
  ofDiscreteModuleIso_inv_hom_apply _ _ t

end Cup

section Lift

variable {G : Type*} [Monoid G] {M : Type u} [AddCommGroup M] [DistribMulAction G M]
  {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]

/-- **The coefficient map of a pairing**: the morphism of discrete `G`-modules `M^{⊗2} → N`,
`x ⊗ y ↦ f x y`, attached to an equivariant biadditive map `f : M × M → N`. -/
noncomputable def tmulLiftHom (f : M →+ M →+ N)
    (hf : ∀ (g : G) (x y : M), f (g • x) (g • y) = g • f x y) :
    ofDiscreteModule ℤ G (DiagonalTensorPower G M 2) ⟶ ofDiscreteModule ℤ G N :=
  ofDiscreteModuleMap (tmulLift f).toIntLinearMap (tmulLift_smul hf)

@[simp]
theorem tmulLiftHom_hom_apply (f : M →+ M →+ N)
    (hf : ∀ (g : G) (x y : M), f (g • x) (g • y) = g • f x y) (t : DiagonalTensorPower G M 2) :
    (tmulLiftHom f hf).hom t = tmulLift f t :=
  ofDiscreteModuleMap_hom_apply _ _ t

end Lift

section CupAssoc

variable {M : Type u} [AddCommGroup M] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]

/-- **Appending two degree-one classes one at a time is cupping with their tensor product**: for
`x ∈ Hᵐ(G, M^{⊗h})` and `y, z ∈ H¹(G, M)`, `(x ⌣ y) ⌣ z = x ⌣ (y ⌣ z)`, where `y ⌣ z` lives in
`H²(G, M^{⊗2})` and the right-hand side is transported from degree `m + (1 + 1)` to `m + 1 + 1`. -/
theorem cup_snocTopPairing_snocTopPairing (m : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)))
    (y z : continuousCohomology 1 (ofDiscreteModule ℤ G M)) :
    (snocTopPairing G M (h + 1)).cup (m + 1) 1 ((snocTopPairing G M h).cup m 1 x y) z =
      (ContinuousCohomology.degreeCast _ (Nat.add_assoc m 1 1).symm).hom
        ((mulTopPairing G M h 2).cup m (1 + 1) x ((tmulTopPairing G M).cup 1 1 y z)) :=
  TopPairing.cup_assoc _ _ _ _ (fun (t : DiagonalTensorPower G M h) (x y : M) ↦ by
    simp only [snocTopPairing_bil, mulTopPairing_bil, tmulTopPairing_bil]
    exact snocPairing_snocPairing t x y) m 1 1 x y z

open CategoryTheory in
/-- **The cup product along a pairing factors through the tensor square**: for an equivariant
biadditive map `f : M × M → N`, the coefficient map `M^{⊗2} → N` of `f` sends the cup product
`x ⌣ y ∈ Hᵐ⁺ⁿ(G, M^{⊗2})` to the cup product of `x` and `y` along `f`. -/
theorem map_tmulLiftHom_cup_tmulTopPairing {N : Type u} [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] (f : M →+ M →+ N)
    (hf : ∀ (g : G) (x y : M), f (g • x) (g • y) = g • f x y) (m n : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G M))
    (y : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    (continuousCohomologyFunctor _ _ (m + n)).map (tmulLiftHom f hf)
        ((tmulTopPairing G M).cup m n x y) =
      (ofDiscreteModulePairing f hf).cup m n x y := by
  have h := (tmulTopPairing G M).cup_coeffMap_left_id (ofDiscreteModulePairing f hf) (𝟙 _)
    (tmulLiftHom f hf)
    -- a chain of equalities rather than `rw`: the carriers of the coefficient objects only agree
    -- with `M` and `DiagonalTensorPower G M 2` up to unfolding `ofDiscreteModule`
    (fun (x y : M) ↦ (congrArg _ (tmulTopPairing_bil x y)).trans <|
      (tmulLiftHom_hom_apply f hf _).trans <|
        (show tmulLift f (tmulPairing G M x y) = f x y by simp).trans
          (ofDiscreteModulePairing_bil_apply f hf x y).symm) m n x y
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.id_apply] at h

end CupAssoc

/-! ### Functoriality in compatible pairs -/

section CompatiblePair

open CategoryTheory

variable {G H J : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  {M N P : Type u} [AddCommGroup M] [DistribMulAction G M]
  [AddCommGroup N] [DistribMulAction H N] [AddCommGroup P] [DistribMulAction J P]
  (φ : H →ₜ* G) (f : M →+ N) (hf : ∀ (y : H) (x : M), f (φ y • x) = y • f x) (h : ℕ)

/-- **The tensor power of a compatible pair**: when `f : M → N` is semi-equivariant along
`φ : H →ₜ* G`, the map `f^{⊗h} : M^{⊗h} → N^{⊗h}` as a morphism of discrete `H`-modules out of the
restriction of `M^{⊗h}` along `φ`. -/
noncomputable def mapPair :
    TopRep.res (φ : H →* G) (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)) ⟶
      ofDiscreteModule ℤ H (DiagonalTensorPower H N h) :=
  ofDiscreteModulePair (φ : H →* G) (map G H h f).toIntLinearMap
    (DiagonalTensorPower.map_smul φ f hf)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
@[simp]
theorem mapPair_hom_apply (t : DiagonalTensorPower G M h) :
    (mapPair φ f hf h).hom t = map G H h f t :=
  ofDiscreteModulePair_hom_apply _ _ _ t

/-- **The map on cohomology of a compatible pair**, `Hⁿ(G, M^{⊗h}) → Hⁿ(H, N^{⊗h})`, induced by a
continuous homomorphism `φ : H →ₜ* G` and the tensor power `f^{⊗h}` of an additive map `f : M → N`
which is semi-equivariant along `φ`. -/
noncomputable def resMap (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ H (DiagonalTensorPower H N h)) :=
  _root_.ContinuousCohomology.resMap φ (mapPair φ f hf h) n

theorem resMap_def (n : ℕ) :
    resMap φ f hf h n = _root_.ContinuousCohomology.resMap φ (mapPair φ f hf h) n :=
  (rfl)

variable {φ f} in
/-- Equal compatible pairs induce the same map. -/
theorem resMap_congr {ψ : H →ₜ* G} {f' : M →+ N} (hφ : φ = ψ) (hff' : f = f') (n : ℕ) :
    resMap φ f hf h n = resMap ψ f' (hφ ▸ hff' ▸ hf) h n := by
  subst hφ hff'
  rfl

/-- A compatible pair consisting of identity maps induces the identity. -/
theorem resMap_eq_id {φ : G →ₜ* G} {f : M →+ M} (hφ : ∀ g, φ g = g) (hf₁ : ∀ x, f x = x)
    (hf : ∀ (y : G) (x : M), f (φ y • x) = y • f x) (h n : ℕ) :
    resMap φ f hf h n = 𝟙 _ := by
  rw [resMap_def, ← _root_.ContinuousCohomology.resMap_id]
  refine ContinuousCohomology.map_congr_of_hom_apply (ContinuousMonoidHom.ext hφ) _ _
    (fun t : DiagonalTensorPower G M h ↦ ?_) n
  refine (mapPair_hom_apply _ _ _ h t).trans ?_
  rw [show f = AddMonoidHom.id M from AddMonoidHom.ext hf₁, DiagonalTensorPower.map_id]
  -- both sides are `t`, on the right through the identity morphism of `M^{⊗h}`
  rfl

/-- **The induced maps compose**: the composite of the maps of `(φ, f)` and `(ψ, g)` is the map of
the composite compatible pair `(φ ∘ ψ, g ∘ f)`. -/
@[reassoc]
theorem resMap_comp (ψ : J →ₜ* H) (g : N →+ P) (hg : ∀ (z : J) (y : N), g (ψ z • y) = z • g y)
    (n : ℕ) :
    resMap (φ.comp ψ) (g.comp f) (φ.comp_map_smul ψ f g hf hg) h n =
      resMap φ f hf h n ≫ resMap ψ g hg h n := by
  rw [resMap_def, resMap_def, resMap_def, ← _root_.ContinuousCohomology.resMap_comp]
  refine ContinuousCohomology.map_congr_of_hom_apply rfl _ _
    (fun t : DiagonalTensorPower G M h ↦ ?_) n
  -- a composite of morphisms of topological representations evaluates as the composite of the
  -- underlying maps; `TopRep.comp_apply` does not match through `TopRep.res`
  change (mapPair (φ.comp ψ) (g.comp f) _ h).hom t =
    (mapPair ψ g hg h).hom ((mapPair φ f hf h).hom t)
  rw [mapPair_hom_apply, mapPair_hom_apply, mapPair_hom_apply,
    DiagonalTensorPower.map_comp (H := H), AddMonoidHom.comp_apply]

/-- **A compatible pair with a partial inverse is restriction to a subgroup.** Let `V` be a subgroup
of `G` whose inclusion factors as `V → H → G` through `φ`, by `ψ : V →ₜ* H`, and let `g : N → M` be
a left inverse of `f` that is semi-equivariant along `ψ`. Then the map of `(ψ, g)` carries the image
of `x ∈ Hⁿ(G, M^{⊗h})` in `Hⁿ(H, N^{⊗h})` to the restriction of `x` to `V`. -/
theorem _root_.ContinuousMonoidHom.resMap_resMap_diagonalTensorPower_eq_res {V : Subgroup G}
    (ψ : V →ₜ* H) (hψ : ∀ v, φ (ψ v) = v) (g : N →+ M)
    (hg : ∀ (v : V) (y : N), g (ψ v • y) = (v : G) • g y) (hgf : ∀ x, g (f x) = x) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G (DiagonalTensorPower G M h))) :
    _root_.ContinuousCohomology.resMap ψ
        (ofDiscreteModulePair (R := ℤ) (H := V) (N := DiagonalTensorPower G M h) _
          (map H G h g).toIntLinearMap
          fun v t ↦ map_smul_of_equivariant (ψ := V.subtype) hg v t) n
        (resMap φ f hf h n x) =
      ContinuousCohomology.res V _ n x := by
  let P := ofDiscreteModulePair (R := ℤ) (H := V) (N := DiagonalTensorPower G M h) (ψ : V →* H)
    (map H G h g).toIntLinearMap fun v t ↦ map_smul_of_equivariant (ψ := V.subtype) hg v t
  -- the composite of the two compatible pairs is the inclusion of `V`, with the identity of the
  -- coefficients
  have hcomp := _root_.ContinuousCohomology.resMap_comp φ ψ (mapPair φ f hf h) P n
  have hP (t : DiagonalTensorPower G M h) : P.hom ((mapPair φ f hf h).hom t) = t := by
    rw [mapPair_hom_apply]
    refine (ofDiscreteModulePair_hom_apply (R := ℤ) _ _ _ _).trans ?_
    refine (DFunLike.congr_fun (DiagonalTensorPower.map_comp (G := G) (H := H) (J := G) g f)
      t).symm.trans ?_
    rw [show g.comp f = .id M from AddMonoidHom.ext hgf, DiagonalTensorPower.map_id,
      AddMonoidHom.id_apply]
  rw [resMap_def, ContinuousCohomology.res_def]
  -- a composite of morphisms of topological representations evaluates as the composite of the
  -- underlying maps, so `hP` applies by definitional unfolding
  exact ConcreteCategory.congr_hom (hcomp.symm.trans <| ContinuousCohomology.map_congr_of_hom_apply
    (ψ := ContinuousMonoidHom.subgroupSubtype V) (ContinuousMonoidHom.ext hψ) _
    (𝟙 (TopRep.res (V.subtype : V →* G) _)) (fun t ↦ hP t) n) x

/-- **Conjugate compatible pairs induce the same map**: replacing `φ` by `y ↦ g⁻¹ * φ y * g` and
`f` by `x ↦ f (g • x)`, for `g ∈ G`, does not change the map `Hⁿ(G, M^{⊗h}) → Hⁿ(H, N^{⊗h})`,
because `G` acts trivially on its own cohomology. -/
theorem resMap_eq_of_conj [LocallyCompactSpace G] (ψ : H →ₜ* G) (f' : M →+ N)
    (hf' : ∀ (y : H) (x : M), f' (ψ y • x) = y • f' x) (g : G)
    (hφ : ∀ y, ψ y = g⁻¹ * φ y * g) (hff' : ∀ x, f' x = f (g • x)) (n : ℕ) :
    resMap ψ f' hf' h n = resMap φ f hf h n := by
  rw [resMap_def, resMap_def]
  refine ContinuousCohomology.resMap_eq_of_conj φ ψ g _ _ hφ
    (fun t : DiagonalTensorPower G M h ↦ ?_) n
  have hcomp : f' = f.comp (DistribSMul.toAddMonoidHom M g) := AddMonoidHom.ext hff'
  rw [ofDiscreteModule_ρ_apply_apply, mapPair_hom_apply, mapPair_hom_apply, smul_eq_map, hcomp,
    DiagonalTensorPower.map_comp (H := G), AddMonoidHom.comp_apply]

/-- **The induced maps are multiplicative** for the cup products
`Hᵐ(G, M^{⊗i}) × Hⁿ(G, M^{⊗j}) → Hᵐ⁺ⁿ(G, M^{⊗(i + j)})` along concatenation. -/
theorem resMap_cup_mulTopPairing {i j : ℕ} (m n : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G (DiagonalTensorPower G M i)))
    (y : continuousCohomology n (ofDiscreteModule ℤ G (DiagonalTensorPower G M j))) :
    resMap φ f hf (i + j) (m + n) ((mulTopPairing G M i j).cup m n x y) =
      (mulTopPairing H N i j).cup m n (resMap φ f hf i m x) (resMap φ f hf j n y) :=
  -- `resMap` and `mulTopPairing` are by definition the map and pairing of the general statement
  TopPairing.cup_map_ofDiscreteModulePairing smul_mulPairing smul_mulPairing φ
    (DiagonalTensorPower.map_smul φ f hf) (DiagonalTensorPower.map_smul φ f hf)
    (DiagonalTensorPower.map_smul φ f hf) (map_mulPairing f) m n x y

/-- The induced maps carry the empty tensor `1 ∈ H⁰(G, M^{⊗0})` to the empty tensor. -/
theorem resMap_degreeZeroClass_tprod_elim0 :
    resMap φ f hf 0 0 (ContinuousCohomology.degreeZeroClass
        (ofDiscreteModule ℤ G (DiagonalTensorPower G M 0)) (tprod Fin.elim0)
        fun g ↦ by rw [ofDiscreteModule_ρ_apply_apply, smul_tprod_elim0]) =
      ContinuousCohomology.degreeZeroClass
        (ofDiscreteModule ℤ H (DiagonalTensorPower H N 0)) (tprod Fin.elim0)
        fun g ↦ by rw [ofDiscreteModule_ρ_apply_apply, smul_tprod_elim0] := by
  rw [resMap_def]
  refine (ContinuousCohomology.map_degreeZeroClass φ (mapPair φ f hf 0) _ _).trans ?_
  congr 1
  exact (mapPair_hom_apply φ f hf 0 _).trans <| (map_tprod f _).trans <|
    congrArg tprod (Subsingleton.elim _ _)

section Discrete

variable [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace N] [DiscreteTopology N]

/-- **The induced maps are multiplicative** for the cup products
`Hᵐ(G, M^{⊗h}) × Hⁿ(G, M) → Hᵐ⁺ⁿ(G, M^{⊗(h + 1)})` along appending a factor. -/
theorem resMap_cup_snocTopPairing (m n : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G (DiagonalTensorPower G M h)))
    (y : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    resMap φ f hf (h + 1) (m + n) ((snocTopPairing G M h).cup m n x y) =
      (snocTopPairing H N h).cup m n (resMap φ f hf h m x)
        (_root_.ContinuousCohomology.resMap φ
          (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) n y) :=
  -- `resMap` and `snocTopPairing` are by definition the map and pairing of the general statement
  TopPairing.cup_map_ofDiscreteModulePairing smul_snocPairing smul_snocPairing φ
    (DiagonalTensorPower.map_smul φ f hf) hf (DiagonalTensorPower.map_smul φ f hf)
    (map_snocPairing f) m n x y

/-- **The induced maps are multiplicative** for the cup products
`Hᵐ(G, M) × Hⁿ(G, M) → Hᵐ⁺ⁿ(G, M^{⊗2})` along `(x, y) ↦ x ⊗ y`. -/
theorem resMap_cup_tmulTopPairing (m n : ℕ) (x : continuousCohomology m (ofDiscreteModule ℤ G M))
    (y : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    resMap φ f hf 2 (m + n) ((tmulTopPairing G M).cup m n x y) =
      (tmulTopPairing H N).cup m n
        (_root_.ContinuousCohomology.resMap φ
          (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) m x)
        (_root_.ContinuousCohomology.resMap φ
          (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) n y) :=
  -- `resMap` and `tmulTopPairing` are by definition the map and pairing of the general statement
  TopPairing.cup_map_ofDiscreteModulePairing smul_tmulPairing smul_tmulPairing φ
    hf hf (DiagonalTensorPower.map_smul φ f hf) (map_tmulPairing f) m n x y

end Discrete

/-- **The induced maps commute with the coefficient maps of biadditive maps**: let `(φ, f)` and
`(φ, f')` be compatible pairs, and let `f'` carry the equivariant biadditive map
`b : M × M → M'` to `b' : N × N → N'` along `f`. Then the maps on cohomology of the two pairs
commute with those of `M^{⊗2} → M'` and `N^{⊗2} → N'`. -/
@[reassoc]
theorem resMap_comp_map_tmulLiftHom {M' N' : Type u} [AddCommGroup M'] [TopologicalSpace M']
    [DiscreteTopology M'] [DistribMulAction G M'] [AddCommGroup N'] [TopologicalSpace N']
    [DiscreteTopology N'] [DistribMulAction H N'] {f' : M' →+ N'}
    (hf' : ∀ (y : H) (x : M'), f' (φ y • x) = y • f' x) {b : M →+ M →+ M'} {b' : N →+ N →+ N'}
    (hb : ∀ (g : G) (x y : M), b (g • x) (g • y) = g • b x y)
    (hb' : ∀ (g : H) (x y : N), b' (g • x) (g • y) = g • b' x y)
    (hbb' : ∀ x y, b' (f x) (f y) = f' (b x y)) (n : ℕ) :
    resMap φ f hf 2 n ≫ (continuousCohomologyFunctor _ _ n).map (tmulLiftHom b' hb') =
      (continuousCohomologyFunctor _ _ n).map (tmulLiftHom b hb) ≫
        _root_.ContinuousCohomology.resMap φ
          (ofDiscreteModulePair (φ : H →* G) f'.toIntLinearMap hf') n := by
  rw [resMap_def]
  refine ContinuousCohomology.map_comp_coeffMap φ _ _ _ _
    (TopRep.hom_ext <| DFunLike.ext _ _ ?_) n
  intro (t : DiagonalTensorPower G M 2)
  -- a chain of equalities rather than `rw`: the carriers of the coefficient objects only agree
  -- with the modules up to unfolding `ofDiscreteModule`
  exact (congrArg _ (tmulLiftHom_hom_apply b hb t)).trans <|
    (ofDiscreteModulePair_hom_apply (φ : H →* G) f'.toIntLinearMap hf' _).trans <|
      (tmulLift_map hbb' t).symm.trans <| (tmulLiftHom_hom_apply b' hb' _).symm.trans <|
        (congrArg (tmulLiftHom b' hb').hom (mapPair_hom_apply φ f hf 2 t)).symm

end CompatiblePair

end DiagonalTensorPower

end TauCeti
