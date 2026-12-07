/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Sign
public import TauCeti.AlgebraicTopology.Singular.Twisted.EquivariantMap
public import TauCeti.AlgebraicTopology.Singular.Twisted.GroupHomology
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Quotient
public import TauCeti.Topology.VectorBundle.Orientation.LocalSystem

/-!
# The orientation local system as the local system of the sign representation

Let `E → B` be a real vector bundle of rank `card ι`, and `B'` its orientation double cover, the
quotient of a free action of `ℤˣ` whose element `-1` reverses orientations
(`TauCeti.VectorBundleOrientationCover.isQuotientCoveringMap_proj`). For a commutative ring `k`,
the orientation local system `o(E)` (`TauCeti.VectorBundleOrientationCover.signLocalSystem`) is the
sign local system of the deck involution, and so it is the local system on `B` associated to the
sign representation of `ℤˣ` on `k`
(`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso`): the class of `a ⊗ r[o]`, for
an orientation `o` of a fibre `E_b`, is the element of `o(E)_b` whose value at `o` is `r * a`.

Consequently the chains of `B` with coefficients in `o(E)` are the coinvariants of the chains of the
orientation cover tensored with the sign representation,

`(k_sign ⊗ C(B'; k))_{ℤˣ} ≅ C(B; o(E))`

(`TauCeti.VectorBundleOrientationCover.coinvariantsTensorSingularChainsRepIsoTwisted`). This holds
over every commutative ring, `ℤ` included, with no orientation of `E`. It describes the
orientation-twisted homology of the base, which is the target of the Thom isomorphism
`H_{p + r}(E, E₀; k) ≅ H_p(B; o(E))` of a possibly non-orientable bundle of rank `r`, through
equivariant chain complexes over the orientation cover, on which the pulled-back bundle is
oriented. Over a ring in which `2` is invertible the twisted homology of `B` is also the part of
the homology of `B'` on which the deck involution acts by `-1`
(`IsCoveringMap.signHomologyLinearEquiv`); the coinvariant description needs no such hypothesis.

On the class of `1 ⊗ c` this identification is the chain map
`TauCeti.VectorBundleOrientationCover.coverSignChainMap : C(B'; R) ⟶ C(B; o(E))`, defined over
every ring `R`, which reads a simplex `τ` of `B'` as the simplex `p ∘ τ` of `B` with the
coefficient of `o(E)` whose value at the orientation `τ(0)` is the coefficient of `τ`: the
comparison of `C(B'; R)` with chains twisted by the constant system, the trivialization of the
pulled-back orientation system by the tautological orientation
(`TauCeti.VectorBundleOrientationCover.pullbackSignLocalSystemIsoOfLift`) and the push-forward
along the projection `p : B' ⟶ B`.

Both identifications are natural in the bundle. A fibrewise isomorphism `φ b : E'_b ≃ E_b` with
continuous total-space map induces an equivariant map of orientation double covers
(`TauCeti.VectorBundleOrientationCover.map_units_smul`, in
`TauCeti.Topology.VectorBundle.Orientation.Cover.Quotient`). In the namespace
`TauCeti.VectorBundleOrientationCover`, its pullback isomorphism of the local systems of the sign
representation corresponds to the isomorphism `o(E) ≅ o(E')` induced by `φ`
(`associatedLocalSystemSignIso_hom_naturality_of_fiberwise`), and pushing chains of the cover of
`E'` forward to the cover of `E` reads, on sign coinvariants, as the change of coefficients
`o(E') ≅ o(E)` on the twisted chains of the base
(`coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_of_fiberwise`), and so does
`coverSignChainMap` (`coverSignChainMap_naturality_of_fiberwise`). These are the
coefficient identifications through which the twisted Thom isomorphism of a non-orientable bundle
is compared along bundle isomorphisms.

Representations and their associated local systems need the acting group in the universe of the
spaces and the ring, so here `ℤˣ` acts through its copy `ULift ℤˣ` in that universe
(`IsQuotientCoveringMap.ulift`). The base, the fibres and the ring may lie in any universe.

## Main definitions

* `TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso`: the local system associated
  to the sign representation of `ℤˣ` is the orientation local system.
* `TauCeti.VectorBundleOrientationCover.coinvariantsTensorSingularChainsRepIsoTwisted`: the chains
  of the base twisted by the orientation local system are the sign coinvariants of the chains of
  the orientation cover.
* `TauCeti.VectorBundleOrientationCover.coverSignChainMap`: the chain map `C(B'; R) ⟶ C(B; o(E))`
  reading a simplex of the orientation cover as a simplex of `B` with the coefficient given by its
  initial orientation, with `coverSignChainMap_f_simplexChain` its value on a simplex.

## Main results

* `coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one`, in the namespace
  `TauCeti.VectorBundleOrientationCover`: the identification of sign coinvariants of the chains of
  `B'` with orientation-twisted chains of `B` is `coverSignChainMap` on the class of `1 ⊗ c`.
* `associatedLocalSystemSignIso_hom_naturality_of_fiberwise`,
  `coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_of_fiberwise` and
  `coverSignChainMap_naturality_of_fiberwise`, in the namespace
  `TauCeti.VectorBundleOrientationCover`: the identifications are natural in fibrewise
  isomorphisms of bundles.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the orientation double cover and twisted coefficients).
* A. Hatcher, *Algebraic Topology*, Section 3.H (local coefficients and the orientation double
  cover).
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, Sections II.4 and III.1.
-/

public section

noncomputable section

open Bundle CategoryTheory Module Simplicial TauCeti.LocalCoefficientSystem

namespace TauCeti.VectorBundleOrientationCover

universe w

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type} [Fintype ι] [FiniteDimensional ℝ F] (hι : Fintype.card ι = finrank ℝ F)
  (k : Type w) [CommRing k]

/-- **The orientation local system is the local system of the sign representation.** The local
system on `B` associated to the sign representation of `ℤˣ` on `k`, through the orientation double
cover, is the orientation local system `o(E)`: the class of `a ⊗ r[o]`, for an orientation `o` of a
fibre, goes to the element of `o(E)` whose value at `o` is `r * a`
(`associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk`). -/
def associatedLocalSystemSignIso :
    IsQuotientCoveringMap.associatedLocalSystem
        (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
        (isQuotientCoveringMap_proj hι).ulift k (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k) ≅
      signLocalSystem F E k hι :=
  IsQuotientCoveringMap.associatedLocalSystemSignIso
    (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι) k fun p ↦ (neg_one_smul_eq_deck p).symm

/-- The identification of the local system of the sign representation with the orientation local
system sends the class of `a ⊗ r[o]` to the element whose value at the orientation `o` is
`r * a`. -/
-- Not a simp lemma: `simp` unfolds `Rep.coinvariantsTensorMk` on the left-hand side first.
lemma associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk
    {x : FundamentalGroupoid (TopCat.of B)}
    (o : (TopCat.ofHom (projection (F := F) (E := E) (ι := ι))) ⁻¹' {x.as}) (a r : k) :
    (signLocalSystemObjEquiv hι x (((associatedLocalSystemSignIso hι k).hom.app x).hom
        (Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (IsQuotientCoveringMap.fiberRepresentation
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            (isQuotientCoveringMap_proj hι).ulift k x.as)) a
          (Finsupp.single o r))) : _ → k) o =
      r * a := by
  -- `o(E)` is the sign local system of the deck involution by definition.
  rw [← signLocalSystemObjEquiv_eqToIso_signLocalSystem_def_hom_app]
  exact IsQuotientCoveringMap.associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk
    (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι) k
    (σ := (deck (F := F) (E := E) (ι := ι)).toContinuousMap) (fun p ↦
        (neg_one_smul_eq_deck p).symm) o a r

/-- The identification of the local system of the sign representation with the orientation local
system sends the class of `a ⊗ f`, for a formal sum `f` of orientations of the fibre, to `a` times
the function `o ↦ f o - f (-o)` on the orientations of the fibre. -/
-- Not a simp lemma: `simp` unfolds `Rep.coinvariantsTensorMk` on the left-hand side first.
lemma signLocalSystemObjEquiv_associatedLocalSystemSignIso_hom_app_apply
    {x : FundamentalGroupoid (TopCat.of B)} (a : k)
    (f : (TopCat.ofHom (projection (F := F) (E := E) (ι := ι))) ⁻¹' {x.as} →₀ k)
    (o : (TopCat.ofHom (projection (F := F) (E := E) (ι := ι))) ⁻¹' {x.as}) :
    (signLocalSystemObjEquiv hι x (((associatedLocalSystemSignIso hι k).hom.app x).hom
        (Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (IsQuotientCoveringMap.fiberRepresentation
            (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
            (isQuotientCoveringMap_proj hι).ulift k x.as)) a f)) : _ → k) o =
      a * (f o - f (Function.fiberMap deck (funext proj_deck) x.as o)) := by
  -- `o(E)` is the sign local system of the deck involution by definition.
  rw [← signLocalSystemObjEquiv_eqToIso_signLocalSystem_def_hom_app]
  refine (congrArg (fun w ↦ ((isCoveringMap_proj (F := F) (E := E) hι).signLocalSystemObjEquiv _
      proj_comp_deck x w : _ → k) o)
    (IsQuotientCoveringMap.associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk_eq_smul
      (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
      (isQuotientCoveringMap_proj hι) k
      (σ := (deck (F := F) (E := E) (ι := ι)).toContinuousMap) (fun p ↦
          (neg_one_smul_eq_deck p).symm)
      a f)).trans ?_
  rw [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  -- The fibres of `proj` and of the projection as a morphism of spaces are the same sets.
  exact congrArg (a * ·) ((isQuotientCoveringMap_proj (F := F) (E := E) hι).isCoveringMap
    |>.signLocalSystemObjEquiv_permutationLocalSystemToSignApp_apply k _ _ x f o)

/-- The inverse identification of the orientation local system with the local system of the sign
representation sends `f` to the class of `f o ⊗ [o]`, for any orientation `o` of the fibre. -/
-- Not a simp lemma: the orientation `o` occurs only on the right-hand side.
lemma associatedLocalSystemSignIso_inv_app_apply {x : FundamentalGroupoid (TopCat.of B)}
    (o : (TopCat.ofHom (projection (F := F) (E := E) (ι := ι))) ⁻¹' {x.as})
    (f : (signLocalSystem F E k hι).obj x) :
    ((associatedLocalSystemSignIso hι k).inv.app x).hom f =
      Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
        (Rep.of (IsQuotientCoveringMap.fiberRepresentation
          (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
          (isQuotientCoveringMap_proj hι).ulift k x.as))
        ((signLocalSystemObjEquiv hι x f : _ → k) o) (Finsupp.single o 1) := by
  -- `o(E)` is the sign local system of the deck involution by definition.
  rw [← signLocalSystemObjEquiv_eqToIso_signLocalSystem_def_hom_app]
  exact IsQuotientCoveringMap.associatedLocalSystemSignIso_inv_app_apply
    (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι) k
    (σ := (deck (F := F) (E := E) (ι := ι)).toContinuousMap) (fun p ↦
        (neg_one_smul_eq_deck p).symm) o
    ((eqToIso (signLocalSystem_def hι)).hom.app x f)

/-- **Orientation-twisted chains of the base are sign coinvariants of the chains of the orientation
cover.** For a commutative ring `k`, the chains of `B` with coefficients in the orientation local
system `o(E)` are the coinvariants `(k_sign ⊗ C(B'; k))_{ℤˣ}` of the singular chains of the
orientation double cover `B'`, tensored with the sign representation. The class of `a ⊗ τ` goes to
the simplex `p ∘ τ` with the coefficient of `o(E)` whose value at the initial orientation of `τ` is
`a` (`coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk`). -/
def coinvariantsTensorSingularChainsRepIsoTwisted :
    (singularChainsRep k (TopCat.of (VectorBundleOrientationCover F E ι))
        (ULift.{w} ℤˣ)).coinvariantsTensorObj (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k) ≅
      twistedChainComplex (signLocalSystem F E k hι) :=
  IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted
      (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
      (isQuotientCoveringMap_proj hι).ulift k _ ≪≫
    twistedChainComplexCoefficientIso (associatedLocalSystemSignIso hι k)

/-- The identification of the sign coinvariants of the chains of the orientation cover with the
orientation-twisted chains of the base is the comparison of the quotient cover
(`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`) followed by the change of
coefficients along `associatedLocalSystemSignIso`. -/
@[reassoc]
theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom :
    (coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom =
      (IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted
          (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
          (isQuotientCoveringMap_proj hι).ulift k _).hom ≫
        twistedChainComplexCoefficientMap (associatedLocalSystemSignIso hι k).hom := by
  rw [coinvariantsTensorSingularChainsRepIsoTwisted, Iso.trans_hom,
    twistedChainComplexCoefficientIso_hom]

/-- The identification of the sign coinvariants of the chains of the orientation cover with the
orientation-twisted chains of the base sends the class of `a ⊗ τ` to the simplex `p ∘ τ` with the
coefficient of `o(E)` whose value at the initial orientation of `τ` is `a`. -/
theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk (n : ℕ) (a : k)
    (τ : (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))) _⦋n⦌) :
    ((coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom.f n).hom
        (Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (singularChainsRepresentation k
            (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ) n)) a
          (simplexChain τ 1)) =
      (ιTwistedChainComplex (signLocalSystem F E k hι) n
        ((TopCat.toSSet.map (TopCat.ofHom projection)).app _ τ)).hom
          ((signLocalSystemObjEquiv hι _).symm
            ((signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
              (initialSheet τ)).symm a)) := by
  rw [coinvariantsTensorSingularChainsRepIsoTwisted_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp]
  refine (LinearMap.comp_apply _ _ _).trans ?_
  -- The comparison of the quotient cover, then the change of coefficients on the summand of
  -- `p ∘ τ`.
  refine (congrArg
    ((twistedChainComplexCoefficientMap (associatedLocalSystemSignIso hι k).hom).f n).hom
    (IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk
      (E := TopCat.of (VectorBundleOrientationCover F E ι)) (p := TopCat.ofHom projection)
      (isQuotientCoveringMap_proj hι).ulift k n a τ)).trans ?_
  refine (twistedChainComplexCoefficientMap_f_ι_apply _ n _ _).trans ?_
  refine congrArg (ιTwistedChainComplex (signLocalSystem F E k hι) n _).hom
    ((signLocalSystemObjEquiv hι _).injective ?_)
  rw [LinearEquiv.apply_symm_apply]
  refine (signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
    (initialSheet τ)).injective ?_
  rw [LinearEquiv.apply_symm_apply, signFiberEquiv_apply]
  -- The summand of `p ∘ τ` carries the permutation representation of the fibre over its initial
  -- vertex.
  exact (associatedLocalSystemSignIso_hom_app_coinvariantsTensorMk hι k (initialSheet τ) a 1).trans
    (one_mul a)

/-! ### Reading chains of the orientation cover as orientation-twisted chains of the base -/

section CoverSignChainMap

variable (R : Type w) [Ring R]

variable (F E ι) in
/-- **The chain map from the orientation cover to orientation-twisted chains of the base.** It
sends a singular simplex `τ` of the orientation double cover `B'` with coefficient `a` to the
simplex `p ∘ τ` of `B` with the coefficient of `o(E)` whose value at the orientation `τ(0)` is `a`
(`coverSignChainMap_f_simplexChain`): the comparison of `C(B'; R)` with chains twisted by the
constant system, the inverse of the trivialization of `p^*o(E)` by evaluation at the tautological
orientation, and the push-forward along `p`. -/
def coverSignChainMap :
    (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))).chainComplex
        (ModuleCat.of R R) ⟶
      twistedChainComplex (signLocalSystem F E R hι) :=
  (twistedChainComplexConstantIso (TopCat.of (VectorBundleOrientationCover F E ι))
      (ModuleCat.of R R)).inv ≫
    twistedChainComplexCoefficientMap
      (pullbackSignLocalSystemIsoOfLift R hι (projection : C(VectorBundleOrientationCover F E ι, B))
        (ContinuousMap.id _) (fun _ ↦ rfl)).inv ≫
    twistedChainComplexMap (TopCat.ofHom (projection : C(VectorBundleOrientationCover F E ι, B)))
      (signLocalSystem F E R hι)

omit [FiniteDimensional ℝ F] in
/-- `coverSignChainMap` is the comparison with constant-coefficient chains, the inverse of the
trivialization of `p^*o(E)` by the tautological orientation, and the push-forward along `p`. -/
theorem coverSignChainMap_def :
    coverSignChainMap F E ι hι R =
      (twistedChainComplexConstantIso (TopCat.of (VectorBundleOrientationCover F E ι))
          (ModuleCat.of R R)).inv ≫
        twistedChainComplexCoefficientMap
          (pullbackSignLocalSystemIsoOfLift R hι
            (projection : C(VectorBundleOrientationCover F E ι, B)) (ContinuousMap.id _)
            (fun _ ↦ rfl)).inv ≫
        twistedChainComplexMap
          (TopCat.ofHom (projection : C(VectorBundleOrientationCover F E ι, B)))
          (signLocalSystem F E R hι) :=
  (rfl)

omit [FiniteDimensional ℝ F] in
/-- The chain map from the orientation cover sends a simplex `τ` with coefficient `a` to `p ∘ τ`
with the coefficient of `o(E)` whose value at the initial orientation of `τ` is `a`. -/
theorem coverSignChainMap_f_simplexChain (s : ℕ)
    (τ : (TopCat.toSSet.obj (TopCat.of (VectorBundleOrientationCover F E ι))) _⦋s⦌) (a : R) :
    ((coverSignChainMap F E ι hι R).f s).hom (simplexChain τ a) =
      (ιTwistedChainComplex (signLocalSystem F E R hι) s
        ((TopCat.toSSet.map (TopCat.ofHom projection)).app _ τ)).hom
          ((signLocalSystemObjEquiv hι _).symm
            ((signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
              (initialSheet τ)).symm a)) := by
  rw [coverSignChainMap]
  -- `erw`: the degree-`s` term of the composite is only definitionally a composite of `f`s, since
  -- the singular chain complex is the alternating face map complex of `TopCat.toSSet`
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  have h1 := congrArg (fun g ↦ g.hom a) (ι_twistedChainComplexConstantIso_inv_f
    (TopCat.of (VectorBundleOrientationCover F E ι)) (ModuleCat.of R R) s τ)
  -- `erw`: `simplexChain τ a` is definitionally the image of `a` under the coproduct inclusion of
  -- `τ`, which is the form of `h1`
  erw [h1, twistedChainComplexCoefficientMap_f_ι_apply, twistedChainComplexMap_f_ι_apply]
  -- both coefficients take the value `a` at the initial orientation of `τ`
  congr 1
  apply (signLocalSystemObjEquiv hι _).injective
  -- `erw`: the fibre of the pulled-back system over `τ(0)` is definitionally the fibre of `o(E)`
  -- over `p(τ(0))`
  erw [LinearEquiv.apply_symm_apply]
  apply (signFiberEquiv deck_ne_self (fun _ _ h ↦ eq_or_eq_deck hι h)
    (⟨(initialVertex τ).as, rfl⟩ :
      proj ⁻¹' {((FundamentalGroupoid.map projection).obj (initialVertex τ)).as})).injective
  -- `erw`: as above, the fibre over `τ(0)` is only definitionally the fibre over `p(τ(0))`
  erw [LinearEquiv.apply_symm_apply, signFiberEquiv_apply]
  have h2 := congrArg (fun φ ↦ ModuleCat.Hom.hom φ a)
    ((pullbackSignLocalSystemIsoOfLift R hι (projection : C(VectorBundleOrientationCover F E ι, B))
      (ContinuousMap.id _) (fun _ ↦ rfl)).inv_hom_id_app (initialVertex τ))
  exact (pullbackSignLocalSystemIsoOfLift_hom_app_apply hι
    (projection : C(VectorBundleOrientationCover F E ι, B)) (ContinuousMap.id _) (fun _ ↦ rfl)
    (initialVertex τ).as _).symm.trans h2

end CoverSignChainMap

/-- The identification of the sign coinvariants of the chains of the orientation cover with the
orientation-twisted chains of the base sends the class of `1 ⊗ c` to the image of `c` under
`coverSignChainMap`. -/
theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one (s : ℕ)
    (c : ((singularChains k).obj (TopCat.of (VectorBundleOrientationCover F E ι))).X s) :
    ((coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom.f s).hom
        (Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (singularChainsRepresentation k
            (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ) s)) (1 : k) c) =
      ((coverSignChainMap F E ι hι k).f s).hom c := by
  refine LinearMap.congr_fun (singularChains_linearMap_ext (L :=
    ((coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom.f s).hom ∘ₗ
      Rep.coinvariantsTensorMk (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)
          (Rep.of (singularChainsRepresentation k
            (TopCat.of (VectorBundleOrientationCover F E ι)) (ULift.{w} ℤˣ) s)) (1 : k))
    (L' := ((coverSignChainMap F E ι hι k).f s).hom) fun τ ↦ ?_) c
  exact (coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk hι k s 1 τ).trans
    (coverSignChainMap_f_simplexChain hι k s τ 1).symm

/-! ### Isomorphic bundles -/

section Fiberwise

variable {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {E' : B → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {φ : ∀ b, E' b ≃L[ℝ] E b} (hι' : Fintype.card ι = finrank ℝ F')
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

/-- **The orientation local system as the local system of the sign representation, naturally in
the bundle.** Let `φ b : E'_b ≃ E_b` be a fibrewise isomorphism with continuous total-space map.
The map of orientation double covers induced by `φ` gives the pullback isomorphism of the local
systems associated to the sign representation
(`IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso`). Followed by the identification of
the local system on the side of `E` with `o(E)` and by the isomorphism `o(E) ≅ o(E')` induced by
`φ` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`), it is the
identification on the side of `E'`. -/
@[reassoc]
theorem associatedLocalSystemSignIso_hom_naturality_of_fiberwise :
    ((isQuotientCoveringMap_proj (F := F') (E := E') hι').ulift.associatedLocalSystemBaseChangeIso
        (E := TopCat.of (VectorBundleOrientationCover F' E' ι)) (p := TopCat.ofHom projection) k
        (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
        (isQuotientCoveringMap_proj hι).ulift
        (TopCat.ofHom (map (g := ContinuousMap.id B) hι' hφ)) (φ := MonoidHom.id _)
        (fun u p ↦ map_units_smul hι' hφ u.down p) (𝟙 _)
        (by ext p; exact (proj_map (g := ContinuousMap.id B) hι' hφ p).symm)
        (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k)).hom ≫
      (LocalCoefficientSystem.pullback (ContinuousMap.id (TopCat.of B))).map
        (associatedLocalSystemSignIso hι k).hom ≫
      (LocalCoefficientSystem.pullbackIdIso.{w, w, w} (TopCat.of B)).hom.app _ ≫
      (signLocalSystemIsoOfFiberwise k hι hι' hφ).hom =
    (associatedLocalSystemSignIso hι' k).hom := by
  rw [signLocalSystemIsoOfFiberwise_def]
  exact IsQuotientCoveringMap.associatedLocalSystemSignIso_hom_naturality_over
    (E := TopCat.of (VectorBundleOrientationCover F' E' ι)) (p := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι') k (fun p ↦ (neg_one_smul_eq_deck p).symm)
    (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
    (isQuotientCoveringMap_proj hι) (fun p ↦ (neg_one_smul_eq_deck p).symm)
    (TopCat.ofHom (map (g := ContinuousMap.id B) hι' hφ)) (map_units_smul hι' hφ)
    (by ext p; exact proj_map (g := ContinuousMap.id B) hι' hφ p)

/-- **Orientation-twisted chains as sign coinvariants, naturally in the bundle.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism with continuous total-space map. Pushing the chains
of the orientation double cover of `E'` forward to that of `E` along the map induced by `φ`, on
the sign coinvariants, is the isomorphism `o(E') ≅ o(E)` of coefficient systems induced by `φ` on
the orientation-twisted chains of the base, through the identifications
`(k_sign ⊗ C(Õ(E'); k))_{ℤˣ} ≅ C(B; o(E'))` and `(k_sign ⊗ C(Õ(E); k))_{ℤˣ} ≅ C(B; o(E))`
(`TauCeti.VectorBundleOrientationCover.coinvariantsTensorSingularChainsRepIsoTwisted`), where
`Õ(E')` and `Õ(E)` are the orientation double covers of `E'` and of `E`. -/
@[reassoc]
theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_of_fiberwise :
    (MonoidHom.id (ULift.{w} ℤˣ)).coinvariantsTensorChainMap
        (𝟙 (Rep.ofDistribMulAction k (ULift.{w} ℤˣ) k))
        (singularChainsRepResMap k (TopCat.ofHom (map (g := ContinuousMap.id B) hι' hφ))
          (fun u p ↦ map_units_smul hι' hφ u.down p)) ≫
      (coinvariantsTensorSingularChainsRepIsoTwisted hι k).hom =
    (coinvariantsTensorSingularChainsRepIsoTwisted hι' k).hom ≫
      twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι' hφ).inv := by
  rw [coinvariantsTensorSingularChainsRepIsoTwisted_hom,
    coinvariantsTensorSingularChainsRepIsoTwisted_hom_assoc,
    IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over_assoc
      (E := TopCat.of (VectorBundleOrientationCover F' E' ι)) (p := TopCat.ofHom projection)
      (F := TopCat.of (VectorBundleOrientationCover F E ι)) (q := TopCat.ofHom projection)
      (isQuotientCoveringMap_proj hι').ulift (isQuotientCoveringMap_proj hι).ulift k
      (TopCat.ofHom (map (g := ContinuousMap.id B) hι' hφ))
      (fun u p ↦ map_units_smul hι' hφ u.down p) (𝟙 _)
      (by ext p; exact (proj_map (g := ContinuousMap.id B) hι' hφ p).symm),
    IsQuotientCoveringMap.associatedTwistedChainMap_def, Category.assoc,
    twistedChainComplexMap_naturality]
  -- The pushforward along `𝟙 B` is a change of coefficients; merge the changes of coefficients
  -- on each side into one.
  simp only [twistedChainComplexMap_id, ← twistedChainComplexCoefficientMap_comp]
  -- What remains is the naturality of the coefficient identification.
  have h := associatedLocalSystemSignIso_hom_naturality_of_fiberwise hι k hι' hφ
  rw [IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom] at h
  exact congrArg (fun η ↦ _ ≫ twistedChainComplexCoefficientMap η)
    ((Iso.eq_comp_inv _).2 (by rw [Category.assoc, Category.assoc]; exact h))

/-- **The chain map from the orientation cover to orientation-twisted chains, naturally in the
bundle.** Let `φ b : E'_b ≃ E_b` be a fibrewise isomorphism with continuous total-space map.
Pushing the chains of the orientation double cover of `E'` forward to that of `E` along the map
induced by `φ` and reading them as chains of the base twisted by `o(E)` (`coverSignChainMap`) is
reading them as chains twisted by `o(E')` and changing coefficients along the isomorphism
`o(E') ≅ o(E)` induced by `φ`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). -/
@[reassoc]
theorem coverSignChainMap_naturality_of_fiberwise :
    SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (map (g := ContinuousMap.id B) hι' hφ)))
        (ModuleCat.of k k) ≫ coverSignChainMap F E ι hι k =
      coverSignChainMap F' E' ι hι' k ≫
        twistedChainComplexCoefficientMap (signLocalSystemIsoOfFiberwise k hι hι' hφ).inv := by
  ext s : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- Both sides are read on the class of `1 ⊗ c` in the sign coinvariants, where the statement is
  -- `coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_of_fiberwise`.
  have h := congr((($(coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_of_fiberwise
    hι k hι' hφ)).f s).hom (Rep.coinvariantsTensorMk _ _ (1 : k) c))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  -- `erw`: the coinvariants are formed from the degree-`s` term of the equivariant chains, which
  -- is the representation on singular `s`-chains of the lemmas only up to unfolding `Rep.of`
  erw [MonoidHom.coinvariantsTensorChainMap_f_mk,
    coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one,
    coinvariantsTensorSingularChainsRepIsoTwisted_hom_f_mk_one,
    singularChainsRepResMap_f_hom_apply] at h
  exact h

end Fiberwise

end TauCeti.VectorBundleOrientationCover
