/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Degree zero of continuous cohomology, and compatible pairs

Mathlib computes one degree of continuous cohomology: `ContinuousCohomology.zeroIso` identifies
`H⁰_cont(G, X)` with the invariants `X^G`. That identification is only usable once it is known to
transport the *maps*, and this file supplies exactly that. For a continuous homomorphism
`φ : H →ₜ* G` and a morphism `f : TopRep.res φ X ⟶ Y` of topological `H`-representations, the
square

```
H⁰_cont(G, X) --map φ f 0--> H⁰_cont(H, Y)
     |                             |
  zeroIso X                     zeroIso Y
     v                             v
    X^G  ----invariantsResMap---->  Y^H
```

commutes (`TauCeti.ContinuousCohomology.map_comp_zeroIso_hom`), and the three named instances of
`ContinuousCohomology.map` — coefficient maps, restriction and inflation — inherit it.

Two consequences are recorded alongside the square. First, `H⁰_cont(G, -)` and the invariants
functor are naturally isomorphic (`TauCeti.ContinuousCohomology.zeroIsoNatIso`). Second, inflation
is an isomorphism in degree zero (`TauCeti.ContinuousCohomology.isIso_infl_zero`): `(X^N)^{G/N}`
and `X^G` are canonically isomorphic by explicit mutually inverse maps that preserve the underlying
vector. Restriction is injective in degree zero (`TauCeti.ContinuousCohomology.res_zero_injective`),
and so a monomorphism (`TauCeti.ContinuousCohomology.mono_res_zero`), because `X^G ⊆ X^S`.

The route to the square is the explicit evaluation formula
`TauCeti.ContinuousCohomology.coe_zeroIso_hom_π`: a `0`-cocycle of the homogeneous complex is an
invariant element of `C(G, X)`, and `zeroIso` reads off its value at `1`. Compatible-pair
functoriality precomposes with `φ`, and `φ 1 = 1`, which is the whole content.

## Main definitions

* `TauCeti.ContinuousCohomology.degreeZeroClass`: the degree-zero class of an invariant vector.
* `TauCeti.ContinuousCohomology.degreeZeroCocycle`: the constant `0`-cocycle of an invariant
  vector, a representative of its degree-zero class (`π_degreeZeroCocycle`).
* `TauCeti.ContinuousCohomology.zeroIsoNatIso`: `H⁰_cont(G, -) ≅ (-)^G` as functors.
* `TauCeti.ContinuousCohomology.orbitCochain`: the homogeneous `0`-cochain `g ↦ g • v` of a vector
  with continuous orbit map, with its differential `d_orbitCochain_apply`; every homogeneous
  `0`-cochain is one (`eq_orbitCochain`).

## Main results

* `TauCeti.ContinuousCohomology.map_comp_zeroIso_hom`: compatible-pair functoriality commutes with
  `zeroIso`.
* `TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom`,
  `TauCeti.ContinuousCohomology.res_comp_zeroIso_hom`,
  `TauCeti.ContinuousCohomology.infl_comp_zeroIso_hom`: the same for the three named instances.
* `TauCeti.ContinuousCohomology.degreeZeroClass_inj`: a degree-zero class determines its
  invariant vector.
* `TauCeti.ContinuousCohomology.degreeZeroClass_eq_π`: the degree-zero class of an invariant
  vector is the class of any `0`-cocycle with that value at `1`.
* `TopRep.cochainClass_eq_degreeZeroClass`: the class of a homogeneous `0`-cocycle is the
  degree-zero class of its value at `1`.
* `TauCeti.ContinuousCohomology.map_degreeZeroClass`: compatible-pair functoriality on classes of
  invariant vectors.
* `TauCeti.ContinuousCohomology.isIso_infl_zero`, `TauCeti.ContinuousCohomology.res_zero_injective`,
  `TauCeti.ContinuousCohomology.mono_res_zero`: the degree-zero edge of inflation-restriction.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousCohomology

open _root_.ContinuousCohomology TopRep

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Evaluation

/-- The comparison of the categorical cocycles with the concrete kernel is the inclusion of the
cocycles into the cochains. -/
private theorem cocycles₀Iso_hom_comp_kerι (X : TopRep R G) :
    (cocycles₀Iso X).hom ≫ TopModuleCat.kerι _ = (homogeneousCochains X).iCycles 0 := by
  rw [cocycles₀Iso, Limits.KernelFork.mapIsoOfIsLimit_hom]
  exact (Limits.KernelFork.mapOfIsLimit_ι _ (TopModuleCat.isLimitKer _) _).trans
    (Category.comp_id _)

/-- `cocycles₀Iso` read on elements: it does nothing to the underlying cochain. -/
private theorem coe_cocycles₀Iso_hom (X : TopRep R G) (σ : cocycles X 0) :
    ((cocycles₀Iso X).hom σ : (homogeneousCochains X).X 0) =
      (homogeneousCochains X).iCycles 0 σ :=
  congr($(cocycles₀Iso_hom_comp_kerι X) σ)

-- `(d₀kerIso X :)` synthesizes its instances before its type meets that of `ofIso`'s
-- argument; otherwise the unifier solves them against the `TopModuleCat.of` projections by
-- unfolding the kernel and the differential (2.5 s).
/-- In degree zero the cocycles already are the cohomology, so `zeroIso` may be read off on
cocycles. -/
private theorem π_comp_zeroIso_hom (X : TopRep R G) :
    π X 0 ≫ (zeroIso X).hom = (cocycles₀Iso X).hom ≫ (TopModuleCat.ofIso (d₀kerIso X :)).hom := by
  simp [zeroIso]

/-- **The evaluation formula for `zeroIso`.** A homogeneous `0`-cochain of `X` is a `G`-invariant
element of `C(G, X)`; `zeroIso` sends the class of a `0`-cocycle to its value at `1`. Every
compatible-pair square below, including its coefficient, restriction, and inflation
specializations, follows from this formula together with `φ 1 = 1`. -/
theorem coe_zeroIso_hom_π (X : TopRep R G) (σ : cocycles X 0) :
    (((zeroIso X).hom (π X 0 σ)) : X.V) = ((homogeneousCochains X).iCycles 0 σ).val 1 := by
  have h := congr($(π_comp_zeroIso_hom X) σ)
  simp only [ConcreteCategory.comp_apply] at h
  rw [h, ← coe_cocycles₀Iso_hom]
  rfl

end Evaluation

section CompatiblePair

/-- **Degree zero is compatible with compatible pairs.** For a continuous homomorphism
`φ : H →ₜ* G` and a morphism `f : TopRep.res φ X ⟶ Y`, the map `ContinuousCohomology.map φ f 0`
becomes, under `ContinuousCohomology.zeroIso`, the map `X^G ⟶ Y^H` induced by `f`. -/
@[reassoc]
theorem map_comp_zeroIso_hom (φ : H →ₜ* G) {X : TopRep R G} {Y : TopRep R H}
    (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    _root_.ContinuousCohomology.map φ f 0 ≫ (zeroIso Y).hom =
      (zeroIso X).hom ≫ TopRep.invariantsResMap (φ : H →* G) f := by
  rw [← cancel_epi (π X 0), _root_.ContinuousCohomology.π_map_assoc]
  ext σ
  simp only [ConcreteCategory.comp_apply]
  have hcyc : (homogeneousCochains Y).iCycles 0 (cocyclesMap φ f 0 σ)
      = (cochainsMap φ f).f 0 ((homogeneousCochains X).iCycles 0 σ) :=
    congr($(HomologicalComplex.cyclesMap_i (cochainsMap φ f) 0) σ)
  rw [coe_zeroIso_hom_π Y, hcyc]
  simp only [TopRep.invariantsResMap, TopModuleCat.hom_ofHom,
    ContIntertwiningMap.mapInvariantsOfRes_apply]
  rw [coe_zeroIso_hom_π X, cochainsMap_f, resolutionMap_succ]
  set v := ((homogeneousCochains X).iCycles 0 σ : (homogeneousCochains X).X 0)
  -- `coind₁ResMap_apply` exposes that the cochain pullback precomposes with `φ`.
  simp only [TopRep.invariantsResMap, TopModuleCat.hom_ofHom, TopRep.hom_ofHom,
    resolutionMap_zero]
  rw [ContIntertwiningMap.mapInvariantsOfRes_apply,
    ContRepresentation.coind₁ResMap_apply, map_one φ]

/-- Coefficient maps in degree zero are the maps induced on invariants. -/
@[reassoc]
theorem coeffMap_comp_zeroIso_hom {X Y : TopRep R G} (f : X ⟶ Y) :
    coeffMap f 0 ≫ (zeroIso Y).hom =
      (zeroIso X).hom ≫ (TopRep.invariantsFunctor R G).map f := by
  rw [coeffMap_def]
  exact map_comp_zeroIso_hom (ContinuousMonoidHom.id G) f

variable (R G) in
/-- **Degree-zero continuous cohomology is the invariants functor.** The functorial form of
`ContinuousCohomology.zeroIso`; its naturality is `coeffMap_comp_zeroIso_hom`. -/
noncomputable def zeroIsoNatIso :
    continuousCohomologyFunctor R G 0 ≅ TopRep.invariantsFunctor R G :=
  NatIso.ofComponents (fun X ↦ zeroIso X) fun f ↦ coeffMap_comp_zeroIso_hom f

/-- The components of `zeroIsoNatIso` are Mathlib's `ContinuousCohomology.zeroIso`. -/
@[simp]
theorem zeroIsoNatIso_hom_app (X : TopRep R G) :
    (zeroIsoNatIso R G).hom.app X = (zeroIso X).hom :=
  (rfl)

/-- The inverse components of `zeroIsoNatIso` are the inverses of Mathlib's
`ContinuousCohomology.zeroIso`. -/
@[simp]
theorem zeroIsoNatIso_inv_app (X : TopRep R G) :
    (zeroIsoNatIso R G).inv.app X = (zeroIso X).inv :=
  (rfl)

/-- Restriction in degree zero is the inclusion `X^G ⊆ X^S` of invariants. -/
@[reassoc]
theorem res_comp_zeroIso_hom (S : Subgroup G) (X : TopRep R G) :
    TauCeti.ContinuousCohomology.res S X 0 ≫
        (zeroIso (TopRep.res (S.subtype : S →* G) X)).hom =
      (zeroIso X).hom ≫
        TopRep.invariantsResMap (S.subtype : S →* G)
          (𝟙 (TopRep.res (S.subtype : S →* G) X)) := by
  rw [res_def]
  exact map_comp_zeroIso_hom (ContinuousMonoidHom.subgroupSubtype S)
    (𝟙 (TopRep.res (S.subtype : S →* G) X))

/-- Inflation in degree zero is the inclusion `(X^N)^{G/N} ⊆ X^G` of invariants. -/
@[reassoc]
theorem infl_comp_zeroIso_hom (N : Subgroup G) [N.Normal] (X : TopRep R G) :
    TauCeti.ContinuousCohomology.infl N X 0 ≫ (zeroIso X).hom =
      -- Ascribed: otherwise an open `max v ?w` universe sends `=` into a slow coercion search.
      -- (This follows the ascription idiom of #8346, for the universe issue fixed in #8353.)
      ((zeroIso (TopRep.quotientToInvariants X N)).hom ≫
        TopRep.invariantsResMap (QuotientGroup.mk' N : G →* G ⧸ N)
          (TopRep.quotientToInvariantsι X N) :) := by
  rw [infl_def, map_comp_zeroIso_hom]
  congr 1
  ext v
  -- After extensionality, normalize the invariant-map composite to its underlying linear
  -- map application. The public eqToHom evaluation lemma then removes the restriction
  -- transport; it does not match through the outer coerced composite.
  change (TopRep.quotientToInvariantsι X N).hom
      ((eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
        (Subgroup.coe_quotientMkContinuousMonoidHom N))).hom v.val) =
    (TopRep.quotientToInvariantsι X N).hom v.val
  rw [TopRep.eqToHom_hom_apply (congrArg (fun ψ =>
    TopRep.res ψ (TopRep.quotientToInvariants X N))
      (Subgroup.coe_quotientMkContinuousMonoidHom N))]
  simp only [cast_eq]

end CompatiblePair

section Class

variable {X : TopRep R G} {Y : TopRep R H}

/-- The inverse form of `map_comp_zeroIso_hom`, which is what acts on classes. -/
@[reassoc]
theorem zeroIso_inv_comp_map (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    (zeroIso X).inv ≫ _root_.ContinuousCohomology.map φ f 0 =
      TopRep.invariantsResMap (φ : H →* G) f ≫ (zeroIso Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact map_comp_zeroIso_hom φ f

/-- **The degree-zero class of an invariant vector.** Degree zero is the invariants, so an
invariant element of `X` has a continuous cohomology class; this is `zeroIso` read backwards on
elements. -/
noncomputable def degreeZeroClass (X : TopRep R G) (u : X.V) (hu : ∀ g : G, X.ρ g u = u) :
    continuousCohomology 0 X :=
  (zeroIso X).inv ⟨u, (ContRepresentation.mem_invariants u).2 hu⟩

-- `simp` reduces the carrier of the `abbrev` `TopModuleCat.of R X.ρ.invariants`, the target of
-- `zeroIso X`, in the implicit type arguments of the applied morphism before it looks a term up,
-- so this `simp` lemma states its left-hand side through `dsimp% only`, as in #8315.
/-- `zeroIso` recovers the invariant vector a degree-zero class was built from. -/
@[simp]
theorem coe_zeroIso_hom_degreeZeroClass (u : X.V) (hu : ∀ g : G, X.ρ g u = u) :
    (dsimp% only (((zeroIso X).hom (degreeZeroClass X u hu)) : X.V)) = u := by
  simp [degreeZeroClass]

/-- **A degree-zero class determines its invariant vector.** -/
@[simp]
theorem degreeZeroClass_inj {u v : X.V} (hu : ∀ g : G, X.ρ g u = u) (hv : ∀ g : G, X.ρ g v = v) :
    degreeZeroClass X u hu = degreeZeroClass X v hv ↔ u = v := by
  rw [degreeZeroClass, degreeZeroClass,
    (ConcreteCategory.bijective_of_isIso (zeroIso X).inv).1.eq_iff, Subtype.mk.injEq]

/-- **The degree-zero class of an invariant vector is the class of any `0`-cocycle whose value at
`1` is that vector.** A homogeneous `0`-cocycle is determined by its value at `1`, so this
identifies `degreeZeroClass` with the class map `π X 0` on cocycles. -/
theorem degreeZeroClass_eq_π (σ : cocycles X 0) (u : X.V) (hu : ∀ g : G, X.ρ g u = u)
    (h : ((homogeneousCochains X).iCycles 0 σ).val 1 = u) :
    degreeZeroClass X u hu = π X 0 σ := by
  have hσ : (zeroIso X).hom (π X 0 σ) = ⟨u, (ContRepresentation.mem_invariants u).2 hu⟩ :=
    Subtype.ext ((coe_zeroIso_hom_π X σ).trans h)
  rw [degreeZeroClass, ← hσ, Iso.hom_inv_id_apply]

/-- **The constant `0`-cocycle of an invariant vector.** The homogeneous `0`-cochain
`g ↦ u` is the image of `u` under the first differential `TopRep.d X 0` of the resolution; it is
invariant because `u` is, and a cocycle because the resolution is a complex. Its class is
`degreeZeroClass X u hu` (`π_degreeZeroCocycle`). -/
noncomputable def degreeZeroCocycle (X : TopRep R G) (u : X.V) (hu : ∀ g : G, X.ρ g u = u) :
    cocycles X 0 :=
  (cocycles₀Iso X).inv
    ((d₀kerIso X).symm ⟨u, (ContRepresentation.mem_invariants u).2 hu⟩)

/-- The constant `0`-cocycle of `u` is, as a homogeneous cochain, the constant map `g ↦ u`. -/
theorem coe_iCycles_degreeZeroCocycle (u : X.V) (hu : ∀ g : G, X.ρ g u = u) :
    ((homogeneousCochains X).iCycles 0 (degreeZeroCocycle X u hu)).val = (TopRep.d X 0).hom u := by
  rw [← coe_cocycles₀Iso_hom, degreeZeroCocycle, Iso.inv_hom_id_apply]
  rfl

/-- **The class of the constant `0`-cocycle of an invariant vector is its degree-zero class.** -/
@[simp]
theorem π_degreeZeroCocycle (u : X.V) (hu : ∀ g : G, X.ρ g u = u) :
    π X 0 (degreeZeroCocycle X u hu) = degreeZeroClass X u hu :=
  (degreeZeroClass_eq_π _ u hu (by rw [coe_iCycles_degreeZeroCocycle]; rfl)).symm

/-- Every degree-zero class is the class of an invariant vector. -/
theorem exists_degreeZeroClass_eq (x : continuousCohomology 0 X) :
    ∃ (u : X.V) (hu : ∀ g : G, X.ρ g u = u), degreeZeroClass X u hu = x :=
  ⟨((zeroIso X).hom x : X.V), (ContRepresentation.mem_invariants _).1 ((zeroIso X).hom x).property,
    congr($((zeroIso X).hom_inv_id) x)⟩

/-- **Compatible-pair functoriality on the class of an invariant vector.** -/
@[simp]
theorem map_degreeZeroClass (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) (u : X.V)
    (hu : ∀ g : G, X.ρ g u = u) :
    _root_.ContinuousCohomology.map φ f 0 (degreeZeroClass X u hu) =
      degreeZeroClass Y (f.hom u) fun h ↦ by
        rw [← f.hom.isIntertwining h u, ContRepresentation.restrict_apply_apply, hu] :=
  congr($(zeroIso_inv_comp_map φ f) ⟨u, (ContRepresentation.mem_invariants u).2 hu⟩)

end Class

section OrbitCochain

/-- **The homogeneous `0`-cochain of a vector with continuous orbit map**: `g ↦ g • v`. Every
homogeneous `0`-cochain is of this form, for `v` its value at `1`
(`TauCeti.ContinuousCohomology.eq_orbitCochain`). It is a cocycle exactly when
`v` is invariant, when it is the constant cocycle `degreeZeroCocycle X v`
(`TauCeti.ContinuousCohomology.orbitCochain_eq_iCycles_degreeZeroCocycle`), and its differential is
`(g₀, g₁) ↦ g₁ • v - g₀ • v` (`TauCeti.ContinuousCohomology.d_orbitCochain_apply`). -/
def orbitCochain (X : TopRep R G) (v : X.V) (hv : Continuous fun g => X.ρ g v) :
    (homogeneousCochains X).X 0 :=
  ⟨⟨fun g => X.ρ g v, hv⟩, fun g => by
    ext h
    simp only [ContRepresentation.coind₁_apply_apply, ContinuousMap.coe_mk]
    rw [ContRepresentation.apply_apply, mul_inv_cancel_left]⟩

/-- The homogeneous `0`-cochain of `v` takes the value `g • v` at `g`. -/
@[simp]
theorem orbitCochain_apply (X : TopRep R G) (v : X.V) (hv : Continuous fun g => X.ρ g v) (g : G) :
    (orbitCochain X v hv).val g = X.ρ g v := (rfl)

/-- Every homogeneous `0`-cochain is the homogeneous `0`-cochain of its value at `1`. -/
theorem eq_orbitCochain {X : TopRep R G} (a : (homogeneousCochains X).X 0)
    (hv : Continuous fun g => X.ρ g (a.val 1)) : a = orbitCochain X (a.val 1) hv :=
  Subtype.ext (ContinuousMap.ext (homogeneousCochains.zero_apply_eq_ρ_apply_one a))

/-- The differential of the homogeneous `0`-cochain of `v` is `(g₀, g₁) ↦ g₁ • v - g₀ • v`. -/
theorem d_orbitCochain_apply (X : TopRep R G) (v : X.V) (hv : Continuous fun g => X.ρ g v)
    (g₀ g₁ : G) :
    (((homogeneousCochains X).d 0 1).hom (orbitCochain X v hv)).val g₀ g₁ =
      X.ρ g₁ v - X.ρ g₀ v := by
  rw [homogeneousCochains.d_zero_apply, orbitCochain_apply, orbitCochain_apply]

/-- A coefficient map sends the homogeneous `0`-cochain of `v` to that of its image. -/
theorem cochainsMap_orbitCochain {X Y : TopRep R G} (f : X ⟶ Y) {v : X.V}
    (hv : Continuous fun g => X.ρ g v) {w : Y.V} (hw : Continuous fun g => Y.ρ g w)
    (hfv : f.hom v = w) :
    (cochainsMap (ContinuousMonoidHom.id G) f).f 0 (orbitCochain X v hv) = orbitCochain Y w hw := by
  subst hfv
  refine Subtype.ext (ContinuousMap.ext fun g => ?_)
  -- in degree `0` the cochain map of `f` is postcomposition with `f`, so this is
  -- `f (g • v) = g • f v`
  refine (congrArg (fun F : C(G, Y.V) => F g)
    (coe_cochainsMap_f_apply (ContinuousMonoidHom.id G) f 0 (orbitCochain X v hv))).trans ?_
  refine (resolutionMap_succ_apply (ContinuousMonoidHom.id G) f 0 _ g).trans ?_
  refine (congrArg (fun φ : _ ⟶ Y => φ.hom _)
    (resolutionMap_zero (ContinuousMonoidHom.id G) f)).trans ?_
  exact f.hom.isIntertwining g v

/-- The homogeneous `0`-cochain of an invariant vector is its constant `0`-cocycle. -/
theorem orbitCochain_eq_iCycles_degreeZeroCocycle (X : TopRep R G) (v : X.V)
    (hv : Continuous fun g => X.ρ g v) (hinv : ∀ g : G, X.ρ g v = v) :
    orbitCochain X v hv = (homogeneousCochains X).iCycles 0 (degreeZeroCocycle X v hinv) :=
  Subtype.ext ((ContinuousMap.ext hinv).trans (coe_iCycles_degreeZeroCocycle v hinv).symm)

end OrbitCochain

section Edge

/-- **Restriction is injective in degree zero.** This is the degree-zero left edge of the
inflation-restriction sequence: `X^G ⊆ X^S`. -/
theorem res_zero_injective (S : Subgroup G) (X : TopRep R G) :
    Function.Injective (TauCeti.ContinuousCohomology.res S X 0).hom := by
  have hinjective : Function.Injective (TopRep.invariantsResMap (S.subtype : S →* G)
      (𝟙 (TopRep.res (S.subtype : S →* G) X))) := by
    intro a b hab
    ext
    exact congrArg
      (fun w : (TopRep.res (S.subtype : S →* G) X).ρ.invariants ↦ (w : X.V)) hab
  -- read restriction through the identifications of `H⁰` with the invariants
  refine Function.Injective.of_comp (f := (zeroIso (TopRep.res (S.subtype : S →* G) X)).hom) ?_
  rw [← ConcreteCategory.coe_comp, res_comp_zeroIso_hom, ConcreteCategory.coe_comp]
  exact hinjective.comp (ConcreteCategory.bijective_of_isIso (zeroIso X).hom).1

/-- **Restriction is a monomorphism in degree zero**: the categorical form of
`TauCeti.ContinuousCohomology.res_zero_injective`. -/
theorem mono_res_zero (S : Subgroup G) (X : TopRep R G) :
    Mono (TauCeti.ContinuousCohomology.res S X 0) :=
  ConcreteCategory.mono_of_injective _ (res_zero_injective S X)

variable (N : Subgroup G) [N.Normal] (X : TopRep R G)

/-- **Inflation is an isomorphism in degree zero**: `H⁰(G ⧸ N, X^N)`, `(X^N)^{G/N}`, and
`X^G` are canonically isomorphic, with the coefficient comparison preserving the underlying
vector. This is the degree-zero edge of the inflation-restriction sequence. -/
theorem isIso_infl_zero : IsIso (TauCeti.ContinuousCohomology.infl N X 0) := by
  have := TopRep.isIso_invariantsResMap_quotientToInvariantsι X N
  exact IsIso.of_isIso_fac_right (infl_comp_zeroIso_hom N X)

end Edge

end ContinuousCohomology

end TauCeti

namespace TopRep

variable {R G : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- **The class of a homogeneous `0`-cocycle is the degree-zero class of its value at `1`.** -/
theorem cochainClass_eq_degreeZeroClass (X : TopRep R G)
    (a : (homogeneousCochains X).X 0) (ha : ((homogeneousCochains X).d 0 (0 + 1)).hom a = 0)
    (u : X.V) (hu : ∀ g : G, X.ρ g u = u) (h : a.val 1 = u) :
    X.cochainClass 0 a ha = TauCeti.ContinuousCohomology.degreeZeroClass X u hu :=
  (cochainClass_def X 0 a ha).trans (TauCeti.ContinuousCohomology.degreeZeroClass_eq_π
    ((homogeneousCochains X).cyclesMkOfEq a (0 + 1) (CochainComplex.next ℕ 0) ha) u hu
    (by rw [HomologicalComplex.iCycles_cyclesMkOfEq]; exact h)).symm

end TopRep
