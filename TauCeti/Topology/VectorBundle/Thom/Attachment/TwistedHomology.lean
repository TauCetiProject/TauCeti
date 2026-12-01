/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Attaching finitely many disc bundles, with orientation-twisted coefficients

Let `E j → B j`, for `j` in a finite type, be real vector bundles of ranks `r j` with fibre gauges
`ρ j` (`TauCeti.IsFiberGauge`) and disc-sphere pairs `(D_{ρ j}(E j), S_{ρ j}(E j))`
(`TauCeti.gaugeDiscSpherePair`), and let `ψ j : (D_{ρ j}(E j), S_{ρ j}(E j)) ⟶ (X, A)` be maps of
pairs which together induce an isomorphism `⨁ j, Hₙ(D_{ρ j}(E j), S_{ρ j}(E j); k) ≅ Hₙ(X, A; k)`.
This is what happens when `X` is obtained from a closed subspace `A` by attaching the disc bundles
along their sphere bundles
(`TauCeti.isIso_biproductDesc_singularHomologyMap_of_attach_gaugeDiscBundles`), and across a
critical level of a Morse–Bott function, where the `ψ j` are the characteristic maps of the
negative disc bundles of the critical submanifolds on that level
(`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`, in the namespace
`TauCeti.SmoothEmbedding`).

For every commutative ring `k`, `ℤ` included, and with no orientation of the bundles, this file
identifies

`Hₙ(X, A; k) ≅ ⨁_{r j ≤ n} H_{n - r j}(B j; o(E j) ⊗ k)`

(`TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomology`),
where `o(E j)` is the orientation local system of `E j`
(`TauCeti.VectorBundleOrientationCover.signLocalSystem`). On the summand of a bundle of rank
`r j ≤ n` it is the inverse of `(ψ j)_*` followed by the twisted homology of the disc-sphere pair,
`Hₙ(D_{ρ j}(E j), S_{ρ j}(E j); k) ≅ H_{n - r j}(B j; o(E j) ⊗ k)`
(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`). A
bundle of rank `r j > n` contributes nothing in degree `n`, since the homology of its disc-sphere
pair vanishes below the rank (`TauCeti.isZero_singularHomology_gaugeDiscSpherePair`), as that of
its Thom pair does. For a single bundle of rank
`r` and degree `p + r` this is
`TauCeti.VectorBundleOrientationCover.singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair`.

The identification is natural along bundle isomorphisms: let `φ j b : E' j b ≃ E j b` be
fibrewise isomorphisms with continuous total-space maps carrying fibre gauges `ρ' j` of `E' j` to
the `ρ j`, and let `ψ' j : (D_{ρ' j}(E' j), S_{ρ' j}(E' j)) ⟶ (X', A')` induce an isomorphism on
homology in the same way. If a map of pairs `τ : (X', A') ⟶ (X, A)` satisfies `ψ' j ≫ τ = φ_* ≫ ψ j`
for every `j`, then `τ_*` corresponds to the sum of the changes of coefficients along the
isomorphisms `o(E' j) ≅ o(E j)` induced by the `φ j`
(`singularHomologyIsoBiproductTwistedHomology_hom_naturality`). This is the form of the comparison,
along a diffeomorphism `σ` carrying a Morse–Bott function `f ∘ σ` to `f`, of the twisted
descriptions of the homology across a critical level carrying several critical submanifolds: there
`τ` is the map of sublevel pairs of `σ`, and the `φ j` are the isomorphisms of negative normal
bundles induced by its differential.

## Main definitions

* `TauCeti.VectorBundleOrientationCover.singularHomologyIsoBiproductTwistedHomology`:
  `Hₙ(X, A; k) ≅ ⨁_{r j ≤ n} H_{n - r j}(B j; o(E j) ⊗ k)` for maps of pairs from finitely many
  disc-sphere pairs which together induce an isomorphism on homology.

## Main results

* `TauCeti.isZero_singularHomology_gaugeDiscSpherePair`: the homology of a disc-sphere pair
  vanishes below the rank of the bundle.

In the namespace `TauCeti.VectorBundleOrientationCover`:

* `singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom`:
  on the summand of a bundle of rank `r j ≤ n`, the identification is the twisted homology of the
  disc-sphere pair.
* `singularHomologyIsoBiproductTwistedHomology_hom_naturality`: naturality
  along bundle isomorphisms.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism and bundle maps) and §12 (twisted coefficients).
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module TauCeti.LocalCoefficientSystem

namespace TauCeti

universe w v u

section Vanishing

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ρ : TotalSpace F E → ℝ}

/-- **The homology of a disc-sphere pair vanishes below the rank.** For a real vector bundle `E`
of rank `r` with a fibre gauge `ρ`, `Hₙ(D_ρ(E), S_ρ(E); R) = 0` for `n < r`, with coefficients in
an abelian category with exact filtered colimits: the pair has the homology of the Thom pair
(`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), which vanishes below the rank
(`TauCeti.isZero_singularHomology_thomPair`). -/
theorem isZero_singularHomology_gaugeDiscSpherePair (hρ : IsFiberGauge ρ) {C : Type u}
    [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [HasFilteredColimitsOfSize.{w, w} C]
    [AB5OfSize.{w, w} C] (R : C) {n : ℕ} (hn : n < finrank ℝ F) :
    IsZero ((gaugeDiscSpherePair ρ).singularHomology R n) :=
  haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  (isZero_singularHomology_thomPair R hn).of_iso
    (asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n))

end Vanishing

namespace VectorBundleOrientationCover

variable {α : Type*} [Finite α] {B : α → Type w} [∀ j, TopologicalSpace (B j)]
  {F : α → Type w} [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] {E E' : ∀ j, B j → Type w}
  [∀ j b, AddCommGroup (E j b)] [∀ j b, Module ℝ (E j b)] [∀ j b, TopologicalSpace (E j b)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E j))] [∀ j, FiberBundle (F j) (E j)]
  [∀ j, VectorBundle ℝ (F j) (E j)]
  [∀ j b, AddCommGroup (E' j b)] [∀ j b, Module ℝ (E' j b)] [∀ j b, TopologicalSpace (E' j b)]
  [∀ j, TopologicalSpace (TotalSpace (F j) (E' j))] [∀ j, FiberBundle (F j) (E' j)]
  [∀ j, VectorBundle ℝ (F j) (E' j)]
  {ι : α → Type} [∀ j, Fintype (ι j)] (hι : ∀ j, Fintype.card (ι j) = finrank ℝ (F j))
  (k : Type w) [CommRing k] (ω : ∀ j, Orientation ℝ (F j) (ι j))
  {ρ : ∀ j, TotalSpace (F j) (E j) → ℝ} (hρ : ∀ j, IsFiberGauge (ρ j))
  {P : TopPair.{w}} (ψ : ∀ j, gaugeDiscSpherePair (ρ j) ⟶ P)

include ω hρ in
/-- The twisted homology of the disc-sphere pair of the bundle `E j`, of rank `r j ≤ n`, read in
degree `n = (n - r j) + r j`. -/
private def summandIso (j : α) (n : ℕ) (hj : finrank ℝ (F j) ≤ n) :
    (gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k) n ≅
      twistedHomology (signLocalSystem (F j) (E j) k (hι j)) (n - finrank ℝ (F j)) :=
  eqToIso (congrArg ((gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k))
      (Nat.sub_add_cancel hj).symm) ≪≫
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hι j) k (ω j) (hρ j)
      (n - finrank ℝ (F j))

include ω hρ in
/-- **The homology of finitely many attached disc bundles, with orientation-twisted
coefficients.** Let `E j → B j`, for `j` in a finite type, be real vector bundles of ranks `r j`
with fibre gauges `ρ j`, let `k` be a commutative ring, for instance `ℤ`, and let
`ψ j : (D_{ρ j}(E j), S_{ρ j}(E j)) ⟶ (X, A)` be maps of pairs which together induce an
isomorphism `⨁ j, Hₙ(D_{ρ j}(E j), S_{ρ j}(E j); k) ≅ Hₙ(X, A; k)`, such as the characteristic maps
of disc bundles attached along their sphere bundles to a closed subspace `A`. Then
`Hₙ(X, A; k) ≅ ⨁_{r j ≤ n} H_{n - r j}(B j; o(E j) ⊗ k)`, where `o(E j)` is the orientation local
system of `E j`: the inverse of the isomorphism induced by the `ψ j`, followed on each summand of
rank `r j ≤ n` by `gaugeDiscSpherePairSingularHomologyIsoTwistedHomology` for the orientation
`ω j` of the model fibre. The summands of rank `r j > n` are zero. No orientation of the bundles
is assumed. -/
def singularHomologyIsoBiproductTwistedHomology (n : ℕ)
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)] :
    P.singularHomology (ModuleCat.of k k) n ≅
      ⨁ fun j : {j // finrank ℝ (F j) ≤ n} ↦
        twistedHomology (signLocalSystem (F j) (E j) k (hι j)) (n - finrank ℝ (F j)) :=
  (asIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)).symm ≪≫
    (biproductSubtypeIsoOfIsZero
      (fun j ↦ (gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k) n)
      (fun j ↦ finrank ℝ (F j) ≤ n)
      fun j hj ↦
        isZero_singularHomology_gaugeDiscSpherePair (hρ j) (ModuleCat.of k k) (not_le.1 hj)).symm ≪≫
    biproduct.mapIso fun j ↦ summandIso hι k ω hρ j.val n j.property

/-- **The summands of `singularHomologyIsoBiproductTwistedHomology`.** For a
bundle `E j` of rank `r j ≤ n`, the map `(ψ j)_*` followed by
`Hₙ(X, A; k) ≅ ⨁_{r l ≤ n} H_{n - r l}(B l; o(E l) ⊗ k)` is the twisted homology
`Hₙ(D_{ρ j}(E j), S_{ρ j}(E j); k) ≅ H_{n - r j}(B j; o(E j) ⊗ k)` of the disc-sphere pair, read in
degree `n = (n - r j) + r j`, followed by the inclusion of the summand of `j`. -/
@[reassoc]
theorem singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    (j : α) (hj : finrank ℝ (F j) ≤ n) :
    TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomology hι k ω hρ ψ n).hom =
      eqToHom (congrArg ((gaugeDiscSpherePair (ρ j)).singularHomology (ModuleCat.of k k))
          (Nat.sub_add_cancel hj).symm) ≫
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology (hι j) k (ω j) (hρ j)
          (n - finrank ℝ (F j))).hom ≫
        biproduct.ι (fun l : {l // finrank ℝ (F l) ≤ n} ↦
          twistedHomology (signLocalSystem (F l) (E l) k (hι l)) (n - finrank ℝ (F l)))
          ⟨j, hj⟩ := by
  simp only [singularHomologyIsoBiproductTwistedHomology, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, biproductSubtypeIsoOfIsZero_inv, biproduct.mapIso_hom]
  rw [← biproduct.ι_desc_assoc (fun l ↦ TopPair.singularHomologyMap (ψ l) (ModuleCat.of k k) n) j,
    IsIso.hom_inv_id_assoc, biproduct.ι_toSubtype_subtype_assoc (j := ⟨j, hj⟩), biproduct.ι_map]
  simp [summandIso]

/-- **Naturality of the twisted homology of finitely many attached disc bundles along bundle
isomorphisms.** Let `φ j b : E' j b ≃ E j b` be fibrewise isomorphisms of real vector bundles over
`B j` with continuous total-space maps, carrying fibre gauges `ρ' j` of `E' j` to the fibre gauges
`ρ j` of `E j`. Let `ψ j : (D_{ρ j}(E j), S_{ρ j}(E j)) ⟶ (X, A)` and
`ψ' j : (D_{ρ' j}(E' j), S_{ρ' j}(E' j)) ⟶ (X', A')` be maps of pairs which together induce
isomorphisms on `Hₙ(-; k)`. If a map of pairs `τ : (X', A') ⟶ (X, A)` satisfies
`ψ' j ≫ τ = φ_* ≫ ψ j` for every `j`, then `τ_*` followed by
`Hₙ(X, A; k) ≅ ⨁_{r j ≤ n} H_{n - r j}(B j; o(E j) ⊗ k)` is
`Hₙ(X', A'; k) ≅ ⨁_{r j ≤ n} H_{n - r j}(B j; o(E' j) ⊗ k)` followed by the sum of the changes of
coefficients along the isomorphisms `o(E' j) ≅ o(E j)` induced by the `φ j`, over every commutative
ring `k`. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomology_hom_naturality
    {φ : ∀ j b, E' j b ≃L[ℝ] E j b}
    (hφ : ∀ j, Continuous fun v : TotalSpace (F j) (E' j) ↦
      TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd))
    {ρ' : ∀ j, TotalSpace (F j) (E' j) → ℝ} (hρ' : ∀ j, IsFiberGauge (ρ' j))
    (hρρ' : ∀ j (v : TotalSpace (F j) (E' j)),
      ρ j (TotalSpace.mk' (F j) v.proj (φ j v.proj v.snd)) = ρ' j v)
    {P' : TopPair.{w}} (ψ' : ∀ j, gaugeDiscSpherePair (ρ' j) ⟶ P') (τ : P' ⟶ P)
    (hτ : ∀ j, ψ' j ≫ τ =
      gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j) (hρρ' j) ≫ ψ j)
    (n : ℕ) [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ j) (ModuleCat.of k k) n)]
    [IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)] :
    TopPair.singularHomologyMap τ (ModuleCat.of k k) n ≫
        (singularHomologyIsoBiproductTwistedHomology hι k ω hρ ψ n).hom =
      (singularHomologyIsoBiproductTwistedHomology hι k ω hρ' ψ' n).hom ≫
        biproduct.map fun j : {j // finrank ℝ (F j) ≤ n} ↦ twistedHomologyCoefficientMap
          (signLocalSystemIsoOfFiberwise k (hι j) (hι j) (hφ j)).inv (n - finrank ℝ (F j)) := by
  -- It suffices to compare the two sides on the summand of each `ψ' j`.
  refine (cancel_epi (biproduct.desc fun j ↦
    TopPair.singularHomologyMap (ψ' j) (ModuleCat.of k k) n)).1 (biproduct.hom_ext' _ _ fun j ↦ ?_)
  simp only [biproduct.ι_desc_assoc]
  by_cases hj : finrank ℝ (F j) ≤ n
  · -- On a summand of rank at most `n`, `τ` becomes `φ_*` through `hτ`, and the square is the
    -- naturality of the twisted homology of one disc-sphere pair, read in degree `n`.
    rw [← TopPair.singularHomologyMap_comp_assoc, hτ, TopPair.singularHomologyMap_comp_assoc,
      singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom,
      singularHomologyMap_comp_singularHomologyIsoBiproductTwistedHomology_hom_assoc
        hι k ω hρ' ψ' n j hj,
      biproduct.ι_map, ← gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_assoc,
      eqToHom_naturality_assoc (fun m ↦ TopPair.singularHomologyMap
        (gaugeDiscSpherePairMapOfFiberwise (g := ContinuousMap.id (B j)) (hφ j) (hρρ' j))
        (ModuleCat.of k k) m) (Nat.sub_add_cancel hj).symm]
  · -- Below the rank the source vanishes.
    exact (isZero_singularHomology_gaugeDiscSpherePair (hρ' j) (ModuleCat.of k k)
      (not_le.1 hj)).eq_of_src _ _

end VectorBundleOrientationCover

end TauCeti
