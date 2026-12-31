/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# Additivity and linearity of continuous cohomology

This file proves that the compatible-pair map on continuous cohomology is additive in its
coefficient morphism. Over a commutative coefficient ring it also commutes with scalar
multiplication. Consequently Mathlib's functors of homogeneous cochains
`ContinuousCohomology.homogeneousCochainsFunctor R G` and of continuous cohomology
`continuousCohomologyFunctor R G n` are additive and linear.

The proof follows the construction through Mathlib's coinduced resolution: `resolutionMap`,
`cochainsResMap`, `cocyclesResMap`, and finally the induced map on homology. The cochain- and
cocycle-level statements are public because later constructions, in particular connecting maps
and cup products, need linearity before passing to cohomology.

## Main results

* `TauCeti.ContinuousCohomology.map_add` and `TauCeti.ContinuousCohomology.map_smul` give
  additivity and linearity of the map associated to a compatible pair.
* `TauCeti.ContinuousCohomology.mapAddHom` and
  `TauCeti.ContinuousCohomology.mapLinearMap` bundle that dependence as an additive homomorphism
  and a linear map.
* `TauCeti.ContinuousCohomology.homogeneousCochainsFunctor_additive` and
  `TauCeti.ContinuousCohomology.homogeneousCochainsFunctor_linear`: the cochain functor is additive
  and, over a commutative coefficient ring, linear. Its action on maps of discrete modules is
  `cochainsMap_ofDiscreteModulePair_id`. The cohomology functor, which is the cochain functor
  followed by homology, inherits additivity and, through the linearity of
  homology (`HomologicalComplex.homologyMap_smul`), linearity.
* `TauCeti.ContinuousCohomology.coeffMap_nsmulAddMonoidHom`,
  `TauCeti.ContinuousCohomology.coeffMap_coeffMap_eq_nsmul`: multiplication by `k` on a discrete
  module induces multiplication by `k` on cohomology, and two maps of discrete modules composing to
  multiplication by `k` induce maps on cohomology that do so as well.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_subsingleton`: continuous
  cohomology vanishes on subsingleton coefficients, a consequence of additivity.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton`:
  the same for the discrete module attached to a subsingleton carrier.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso`: continuous cohomology
  vanishes on coefficients isomorphic to ones on which it vanishes.
* `TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv`: the map
  along a topological group isomorphism and an equivariant isomorphism of discrete modules is
  bijective.
* `subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv`: consequently,
  vanishing transfers along such a pair.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology _root_.TopRep _root_.ContRepresentation

universe u v w

variable {R : Type u} {G H : Type v} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep R G} {Y : TopRep R H}

/-- Mathlib's coefficient map on the coinduced resolutions sends the zero morphism to zero. -/
@[simp]
theorem resolutionMap_zero_coeff {Y' : TopRep R H} (i : ℕ) :
    resolutionMap (0 : Y' ⟶ Y) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, ih]
    ext F x
    rfl

/-- Mathlib's coefficient map on the coinduced resolutions is additive. -/
@[simp]
theorem resolutionMap_add {Y' : TopRep R H} (f g : Y' ⟶ Y) (i : ℕ) :
    resolutionMap (f + g) i = resolutionMap f i + resolutionMap g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]
    ext F x
    rfl

/-- The compatible-pair cochain map induced by the zero coefficient morphism is zero. -/
@[simp]
theorem cochainsMap_zero (φ : H →ₜ* G) :
    cochainsResMap φ (0 : TopRep.res φ X ⟶ Y) = 0 := by
  ext i v
  simp only [cochainsResMap_f, resolutionMap_zero_coeff]
  rfl

/-- Compatible-pair cochain maps are additive in the coefficient morphism. -/
@[simp]
theorem cochainsMap_add (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) :
    cochainsResMap φ (f + g) = cochainsResMap φ f + cochainsResMap φ g := by
  ext i v
  simp only [cochainsResMap_f, resolutionMap_add]
  rfl

/-- The map on continuous cocycles induced by the zero coefficient morphism is zero. -/
@[simp]
theorem cocyclesMap_zero (φ : H →ₜ* G) (n : ℕ) :
    cocyclesResMap φ (0 : TopRep.res φ X ⟶ Y) n = 0 := by
  simp only [cocyclesResMap, cochainsMap_zero]
  exact HomologicalComplex.cyclesMap_zero _ _ n

/-- Maps on continuous cocycles are additive in the coefficient morphism. -/
@[simp]
theorem cocyclesMap_add (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) (n : ℕ) :
    cocyclesResMap φ (f + g) n = cocyclesResMap φ f n + cocyclesResMap φ g n := by
  rw [← cancel_mono ((homogeneousCochains Y).iCycles n)]
  rw [HomologicalComplex.cyclesMap_i, Preadditive.add_comp,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i, cochainsMap_add,
    HomologicalComplex.add_f_apply, Preadditive.comp_add]

/-- The map on continuous cohomology induced by the zero coefficient morphism is zero. -/
@[simp]
theorem map_zero (φ : H →ₜ* G) (n : ℕ) :
    resMap φ (0 : TopRep.res φ X ⟶ Y) n = 0 := by
  simp only [_root_.ContinuousCohomology.resMap, cochainsMap_zero]
  exact HomologicalComplex.homologyMap_zero _ _ n

/-- Maps on continuous cohomology are additive in the coefficient morphism. -/
@[simp]
theorem map_add (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) (n : ℕ) :
    resMap φ (f + g) n = resMap φ f n + resMap φ g n := by
  simp only [_root_.ContinuousCohomology.resMap, cochainsMap_add]
  exact HomologicalComplex.homologyMap_add _ _ n

/-- The map on continuous cohomology induced by a fixed group homomorphism, bundled as an
additive homomorphism in the coefficient morphism. -/
noncomputable def mapAddHom (φ : H →ₜ* G) (X : TopRep R G) (Y : TopRep R H) (n : ℕ) :
    (TopRep.res φ X ⟶ Y) →+ (continuousCohomology n X ⟶ continuousCohomology n Y) where
  toFun f := resMap φ f n
  map_zero' := map_zero φ n
  map_add' f g := map_add φ f g n

@[simp]
theorem mapAddHom_apply (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    mapAddHom φ X Y n f = resMap φ f n :=
  (rfl)

section Linear

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {X : TopRep R G} {Y : TopRep R H}

/-- Mathlib's coefficient map on the coinduced resolutions commutes with scalar multiplication. -/
@[simp]
theorem resolutionMap_smul {Y' : TopRep R H} (r : R) (f : Y' ⟶ Y) (i : ℕ) :
    resolutionMap (r • f) i = r • resolutionMap f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, ih]
    ext F x
    rfl

/-- Compatible-pair cochain maps commute with scalar multiplication of the coefficient morphism. -/
@[simp]
theorem cochainsMap_smul (φ : H →ₜ* G) (r : R) (f : TopRep.res φ X ⟶ Y) :
    cochainsResMap φ (r • f) = r • cochainsResMap φ f := by
  ext i v
  simp only [cochainsResMap_f, resolutionMap_smul]
  rfl

/-- Maps on continuous cocycles commute with scalar multiplication of the coefficient morphism. -/
@[simp]
theorem cocyclesMap_smul (φ : H →ₜ* G) (r : R) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    cocyclesResMap φ (r • f) n = r • cocyclesResMap φ f n := by
  rw [← cancel_mono ((homogeneousCochains Y).iCycles n)]
  rw [HomologicalComplex.cyclesMap_i, Linear.smul_comp, HomologicalComplex.cyclesMap_i,
    cochainsMap_smul, HomologicalComplex.smul_f_apply, Linear.comp_smul]

/-- Maps on continuous cohomology commute with scalar multiplication of the coefficient morphism. -/
@[simp]
theorem map_smul (φ : H →ₜ* G) (r : R) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    resMap φ (r • f) n = r • resMap φ f n := by
  rw [← cancel_epi (π X n), π_resMap, cocyclesMap_smul, Linear.smul_comp, Linear.comp_smul,
    π_resMap]

/-- The map on continuous cohomology induced by a fixed group homomorphism, bundled as a linear
map in the coefficient morphism. -/
noncomputable def mapLinearMap (φ : H →ₜ* G) (X : TopRep R G) (Y : TopRep R H) (n : ℕ) :
    (TopRep.res φ X ⟶ Y) →ₗ[R]
      (continuousCohomology n X ⟶ continuousCohomology n Y) where
  __ := mapAddHom φ X Y n
  map_smul' r f := map_smul φ r f n

@[simp]
theorem mapLinearMap_apply (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    mapLinearMap φ X Y n f = resMap φ f n :=
  (rfl)

end Linear

section Additive

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Mathlib's homogeneous cochain functor is additive in the coefficient representation: its
action on morphisms is the compatible-pair cochain map at `φ = id` (`cochainsResMap_id_eq`). As
`continuousCohomologyFunctor R G n` is this functor followed by homology, it is additive too. -/
noncomputable instance homogeneousCochainsFunctor_additive :
    (homogeneousCochainsFunctor R G).Additive where
  map_add {X _Y} {f g} := by
    rw [← cochainsResMap_id_eq, ← cochainsResMap_id_eq, ← cochainsResMap_id_eq]
    exact cochainsMap_add (X := X) (ContinuousMonoidHom.id G) f g

-- The left-hand side is stated through `dsimp% only`: Mathlib's `continuousCohomologyFunctor` is
-- an `abbrev`, which `simp` unfolds to a `homologyMap` before it looks a term up.
/-- Multiplication by `k` on a discrete coefficient module induces multiplication by `k`
on continuous cohomology in every degree. -/
@[simp]
theorem coeffMap_nsmulAddMonoidHom {M : Type v} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] (k n : ℕ) :
    (dsimp% only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
      ((continuousCohomologyFunctor ℤ G n).map (ofDiscreteModuleMap
        (nsmulAddMonoidHom k : M →+ M).toIntLinearMap (fun g m ↦ smul_comm k g m)))) =
      k • 𝟙 (continuousCohomology n (ofDiscreteModule ℤ G M)) := by
  have hmul : ofDiscreteModuleMap (nsmulAddMonoidHom k : M →+ M).toIntLinearMap
      (fun g m ↦ smul_comm k g m) = k • 𝟙 (ofDiscreteModule ℤ G M) := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun (m : M) ↦ ?_)
    -- Read both categorical wrappers through their evaluation lemmas.
    refine (ofDiscreteModuleMap_hom_apply _ _ m).trans ?_
    refine (congrFun (AddMonoidHom.coe_toIntLinearMap (nsmulAddMonoidHom k : M →+ M)) m).trans ?_
    refine (nsmulAddMonoidHom_apply k m).trans ?_
    have hs : (((k : ℤ) • 𝟙 (ofDiscreteModule ℤ G M)).hom m) = k • m :=
      (DFunLike.congr_fun (TopRep.hom_smul (k : ℤ) (𝟙 (ofDiscreteModule ℤ G M))) m).trans
        ((smul_apply (𝟙 (ofDiscreteModule ℤ G M) : ofDiscreteModule ℤ G M ⟶ _).hom (k : ℤ)
          m).trans
          ((congrArg (fun a : M ↦ (k : ℤ) • a) (TopRep.id_apply (ofDiscreteModule ℤ G M) m)).trans
            (Nat.cast_smul_eq_nsmul ℤ k m)))
    exact hs.symm.trans (congrArg (fun f : ofDiscreteModule ℤ G M ⟶ _ ↦ f.hom m)
      (Nat.cast_smul_eq_nsmul ℤ k (𝟙 (ofDiscreteModule ℤ G M))))
  rw [hmul]
  exact (continuousCohomologyFunctor ℤ G n).map_nsmul.trans
    (congrArg (k • ·) ((continuousCohomologyFunctor ℤ G n).map_id _))

variable {G} in
/-- If the composite of two equivariant maps of discrete modules is multiplication by `k`, so is
the composite of the induced maps on continuous cohomology, in every degree. -/
theorem coeffMap_coeffMap_eq_nsmul {M N : Type v} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] {f : M →ₗ[ℤ] N}
    (hf : ∀ (g : G) (x : M), f (g • x) = g • f x) {f' : N →ₗ[ℤ] M}
    (hf' : ∀ (g : G) (x : N), f' (g • x) = g • f' x) {k : ℕ} (hk : ∀ x, f' (f x) = k • x) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ G M)) :
    (continuousCohomologyFunctor ℤ G n).map (ofDiscreteModuleMap f' hf')
      ((continuousCohomologyFunctor ℤ G n).map (ofDiscreteModuleMap f hf) x) = k • x := by
  have hcomp : f' ∘ₗ f = (nsmulAddMonoidHom k).toIntLinearMap := LinearMap.ext hk
  have hsmul : (k • 𝟙 (continuousCohomology n (ofDiscreteModule ℤ G M))).hom x = k • x := by
    rw [TopModuleCat.hom_nsmul, smul_apply]
    exact congrArg (k • ·) (ConcreteCategory.id_apply x)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ofDiscreteModuleMap_comp_ofDiscreteModuleMap]
  simp only [hcomp]
  -- `coeffMap_nsmulAddMonoidHom` states the map on cohomology in unfolded form, as `homologyMap`
  exact (ConcreteCategory.congr_hom (coeffMap_nsmulAddMonoidHom G (M := M) k n) x).trans hsmul

variable {R G} in
/-- Continuous cohomology vanishes on a coefficient representation whose carrier is a
subsingleton: the identity of such a representation is the zero morphism, and the additive functor
`continuousCohomologyFunctor R G n` sends it to the zero endomorphism of the cohomology. -/
theorem subsingleton_continuousCohomology_of_subsingleton (X : TopRep R G) [Subsingleton X]
    (n : ℕ) : Subsingleton (continuousCohomology n X) := by
  have hX : (𝟙 X : X ⟶ X) = 0 :=
    TopRep.hom_ext
      (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _))
  have h : (𝟙 (continuousCohomology n X) : _ ⟶ _) = 0 :=
    ((continuousCohomologyFunctor R G n).map_id X).symm.trans
      ((congrArg (continuousCohomologyFunctor R G n).map hX).trans
        ((continuousCohomologyFunctor R G n).map_zero X X))
  exact ⟨fun x y ↦ (congrArg (fun f : continuousCohomology n X ⟶ _ ↦ f.hom x) h).trans
    (congrArg (fun f : continuousCohomology n X ⟶ _ ↦ f.hom y) h).symm⟩

variable {R G} in
/-- Continuous cohomology vanishes on a discrete module with subsingleton carrier: the carrier of
`ofDiscreteModule R G M` is `M` itself, so the representation is a subsingleton and
`subsingleton_continuousCohomology_of_subsingleton` applies. -/
theorem subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton (M : Type (max v w))
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [SMulCommClass G R M] [ContinuousSMul R M] [Subsingleton M] (n : ℕ) :
    Subsingleton (continuousCohomology n (ofDiscreteModule R G M)) :=
  have : Subsingleton (ofDiscreteModule R G M) := ‹Subsingleton M›
  subsingleton_continuousCohomology_of_subsingleton _ n

variable {R G} in
/-- Continuous cohomology vanishes on a coefficient representation isomorphic to one on which it
vanishes: the coefficient map of the isomorphism is a bijection of the cohomology modules. -/
theorem subsingleton_continuousCohomology_of_iso {X Y : TopRep R G} (e : X ≅ Y) (n : ℕ)
    [Subsingleton (continuousCohomology n Y)] : Subsingleton (continuousCohomology n X) :=
  (Equiv.ofBijective (α := continuousCohomology n X) (β := continuousCohomology n Y) _
    (ConcreteCategory.bijective_of_isIso
      ((continuousCohomologyFunctor R G n).map e.hom))).subsingleton

variable {R G} in
/-- Along `e : H ≃ₜ* G` and an equivariant `f : M ≃ₗ[R] N`, the map along `e⁻¹` and `f⁻¹`
followed by the map along `e` and `f` is the identity of `Hⁿ(H, N)`: the composite coefficient
morphism is the identity of `N`, along `e⁻¹ ∘ e = id`. The hypothesis `hf'` is determined by `hf`;
it is taken as an argument so that the statement is symmetric in the two directions. -/
private theorem map_ofDiscreteModulePair_symm_comp_map_ofDiscreteModulePair
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : H ≃ₜ* G)
    {M N : Type (max v w)} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]
    (f : M ≃ₗ[R] N) (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m)
    (hf' : ∀ (g : G) (n : N), f.symm (e.symm g • n) = g • f.symm n) (n : ℕ) :
    resMap (ContinuousMonoidHom.ofClass e.symm)
        (ofDiscreteModulePair (ContinuousMonoidHom.ofClass e.symm : G →* H)
          f.symm.toLinearMap hf') n ≫
      resMap (ContinuousMonoidHom.ofClass e)
        (ofDiscreteModulePair (ContinuousMonoidHom.ofClass e : H →* G)
          f.toLinearMap hf) n = 𝟙 _ := by
  let φ : H →ₜ* G := ContinuousMonoidHom.ofClass e
  let ψ : G →ₜ* H := ContinuousMonoidHom.ofClass e.symm
  have hψφ : ψ.comp φ = ContinuousMonoidHom.id H := by
    ext h
    exact e.symm_apply_apply h
  have hid : ∀ (h : H) (m : N), (LinearMap.id : N →ₗ[R] N) ((ψ.comp φ : H →* H) h • m) =
      h • (LinearMap.id : N →ₗ[R] N) m := fun h m => by
    rw [hψφ]
    rfl
  -- the composite coefficient morphism is the identity of `N`, along `e⁻¹ ∘ e = id`
  have hcomp : (TopRep.resFunctor (φ : H →* G)).map
      (ofDiscreteModulePair (ψ : G →* H) f.symm.toLinearMap hf') ≫
        ofDiscreteModulePair (φ : H →* G) f.toLinearMap hf =
      ofDiscreteModulePair ((ψ.comp φ : H →ₜ* H) : H →* H) LinearMap.id hid := by
    ext (m : N)
    exact (ofDiscreteModulePair_hom_apply _ _ hf _).trans
      ((congrArg f (ofDiscreteModulePair_hom_apply _ _ hf' m)).trans
        ((f.apply_symm_apply m).trans (ofDiscreteModulePair_hom_apply _ _ hid m).symm))
  rw [← _root_.ContinuousCohomology.resMap_comp, ← _root_.ContinuousCohomology.resMap_id]
  refine map_congr hψφ ((heq_of_eq hcomp).trans ?_) n
  exact ofDiscreteModulePair_heq_of_hom_apply (G := H) (M := N) (N := N)
    (congrArg ContinuousMonoidHom.toMonoidHom hψφ) LinearMap.id hid
    (𝟙 (ofDiscreteModule R H N) : TopRep.res ((ContinuousMonoidHom.id H : H →ₜ* H) : H →* H)
      (ofDiscreteModule R H N) ⟶ ofDiscreteModule R H N) fun _ => rfl

variable {R G} in
/-- **Continuous cohomology is invariant under a topological group isomorphism**: for
`e : H ≃ₜ* G` and an `R`-linear isomorphism `f : M ≃ₗ[R] N` with `f (e h • m) = h • f m`, the map
`Hⁿ(G, M) → Hⁿ(H, N)` along `e` and `f` is bijective. -/
theorem map_ofDiscreteModulePair_bijective_of_continuousMulEquiv
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : H ≃ₜ* G)
    {M N : Type (max v w)} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]
    (f : M ≃ₗ[R] N) (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m) (n : ℕ) :
    Function.Bijective (resMap (ContinuousMonoidHom.ofClass e)
      (ofDiscreteModulePair (ContinuousMonoidHom.ofClass e : H →* G)
        f.toLinearMap hf) n) := by
  have hf' : ∀ (g : G) (n : N), f.symm (e.symm g • n) = g • f.symm n := fun g n =>
    f.injective <| by simpa using (hf (e.symm g) (f.symm n)).symm
  -- the two maps are mutually inverse, by the same computation at `e` and at `e⁻¹`
  have hBA := map_ofDiscreteModulePair_symm_comp_map_ofDiscreteModulePair e f hf hf' n
  have hAB := map_ofDiscreteModulePair_symm_comp_map_ofDiscreteModulePair e.symm f.symm hf' hf n
  have : IsIso (resMap (ContinuousMonoidHom.ofClass e)
      (ofDiscreteModulePair (ContinuousMonoidHom.ofClass e : H →* G)
        f.toLinearMap hf) n) := ⟨_, hAB, hBA⟩
  exact ConcreteCategory.bijective_of_isIso _

variable {R G} in
/-- Continuous cohomology vanishes on a discrete module carried along a topological group
isomorphism from one on which it vanishes: for `e : H ≃ₜ* G` and an `R`-linear isomorphism
`f : M ≃ₗ[R] N` with `f (e h • m) = h • f m`, the map along `e` and `f` is bijective
(`map_ofDiscreteModulePair_bijective_of_continuousMulEquiv`). -/
theorem subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : H ≃ₜ* G)
    {M N : Type (max v w)} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]
    (f : M ≃ₗ[R] N) (hf : ∀ (h : H) (m : M), f (e h • m) = h • f m) (n : ℕ)
    [Subsingleton (continuousCohomology n (ofDiscreteModule R G M))] :
    Subsingleton (continuousCohomology n (ofDiscreteModule R H N)) :=
  (Equiv.ofBijective _ (map_ofDiscreteModulePair_bijective_of_continuousMulEquiv e f hf n)).symm
    |>.subsingleton

end Additive

section Linear

variable (R : Type u) [CommRing R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Over a commutative coefficient ring, Mathlib's homogeneous cochain functor is linear in the
coefficient representation. -/
noncomputable instance homogeneousCochainsFunctor_linear :
    (homogeneousCochainsFunctor R G).Linear R where
  map_smul {X _Y} f r := by
    rw [← cochainsResMap_id_eq, ← cochainsResMap_id_eq]
    exact cochainsMap_smul (X := X) (ContinuousMonoidHom.id G) r f

variable {R G} in
/-- A scalar multiple of the coefficient identity induces the same scalar on cohomology. -/
theorem coeffMap_smul_id (X : TopRep R G) (r : R) (n : ℕ) :
    (continuousCohomologyFunctor R G n).map (r • 𝟙 X) = r • 𝟙 (continuousCohomology n X) :=
  (Functor.map_smul _ _ _).trans (congrArg (r • ·) ((continuousCohomologyFunctor R G n).map_id X))

end Linear

/-! ### The cochain functor -/

/-- The coefficient map is the homology map of the induced map of cochain short complexes. -/
theorem homologyMap_shortComplexFunctor_map {X Y : TopRep.{v} R G} (f : X ⟶ Y) (n : ℕ) :
    ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map
      ((homogeneousCochainsFunctor R G).map f)) = (continuousCohomologyFunctor R G n).map f :=
  rfl

/-- The cochain map of an equivariant map of discrete modules agrees with the cochain functor
applied to the corresponding map of topological representations. -/
theorem cochainsMap_ofDiscreteModulePair_id {M N : Type v} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [AddCommGroup N]
    [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N] {f : M →+ N}
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    cochainsResMap (ContinuousMonoidHom.id G)
        (ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G) f.toIntLinearMap hf) =
      (homogeneousCochainsFunctor ℤ G).map (ofDiscreteModuleMap f.toIntLinearMap hf) := by
  rw [← cochainsResMap_id_eq]
  exact congrArg _ (ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl)

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- After forgetting topologies, the map `Hⁿ(G, X) ⟶ Hⁿ(H, Y)` of a compatible pair is the map
induced on the homology of the forgotten homogeneous-cochain complexes by `cochainsResMap φ f`,
conjugated by the identifications `CategoryTheory.ShortComplex.mapHomologyIso` of that homology
with the underlying modules of continuous cohomology. -/
theorem forget₂_map_map {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep.{v} R G} {Y : TopRep.{v} R H} (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map (resMap φ f n) =
      ((X.homogeneousCochains.sc n).mapHomologyIso
          (forget₂ (TopModuleCat R) (ModuleCat R))).inv ≫
        HomologicalComplex.homologyMap
          (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
            (cochainsResMap φ f)) n ≫
          ((Y.homogeneousCochains.sc n).mapHomologyIso
            (forget₂ (TopModuleCat R) (ModuleCat R))).hom :=
  (Iso.eq_inv_comp _).2 (ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsResMap φ f))
    (forget₂ (TopModuleCat R) (ModuleCat R))).symm

/-- After forgetting topologies, the coefficient map `Hⁿ(G, X) ⟶ Hⁿ(G, Y)` is the map induced on
the homology of the forgotten homogeneous-cochain complexes, conjugated by the identifications
`CategoryTheory.ShortComplex.mapHomologyIso` of that homology with the underlying modules of
continuous cohomology. This is `forget₂_map_map` at `φ = id`. -/
theorem forget₂_map_coeffMap {X Y : TopRep.{v} R G} (f : X ⟶ Y) (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map ((continuousCohomologyFunctor R G n).map f) =
      ((X.homogeneousCochains.sc n).mapHomologyIso
          (forget₂ (TopModuleCat R) (ModuleCat R))).inv ≫
        HomologicalComplex.homologyMap
          (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
            ((homogeneousCochainsFunctor R G).map f)) n ≫
          ((Y.homogeneousCochains.sc n).mapHomologyIso
            (forget₂ (TopModuleCat R) (ModuleCat R))).hom := by
  rw [continuousCohomologyFunctor_map, ← cochainsResMap_id_eq]
  exact forget₂_map_map (ContinuousMonoidHom.id G) f n

end TauCeti.ContinuousCohomology

end
