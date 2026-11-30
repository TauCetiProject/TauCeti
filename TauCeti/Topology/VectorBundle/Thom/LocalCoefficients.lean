/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Cap
public import TauCeti.Topology.VectorBundle.Thom.Sign.FiberwiseEquiv
import all TauCeti.Topology.Category.TopPair
import all TauCeti.Topology.VectorBundle.EulerClass
import all TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
import all TauCeti.Topology.VectorBundle.Thom.Sign.FiberwiseEquiv
import all TauCeti.Topology.VectorBundle.Thom.Sign.LocalSystem

/-!
# The homology Thom map with coefficients in the orientation system

Let `E → B` be a real vector bundle of rank `r` with Thom pair `(E, E₀)` and projection `π`, let
`R` be a commutative ring, and let `o(E)` be the orientation local system of `E`
(`TauCeti.VectorBundleOrientationCover.signLocalSystem`), pulled back to the total space as
`π^*o(E)` (`TauCeti.thomPairSignLocalSystem`). No orientation of `E` is chosen. For a local
system `L` on `B` and a relative class `u ∈ Hⁿ(E, E₀; π^*o(E), R)` this file defines the
**homology Thom map with orientation-twisted coefficients**

`Hₘ(E, E₀; π^*L) ⟶ Hₚ(B; o(E) ⊗ L)`,  `x ↦ π_*(x ⌢ u)`,  `n + p = m`

(`TauCeti.twistedHomologyThomMap`), `R`-linear in `u`. A chain twisted by `π^*L` is read as a
chain twisted by `π^*o(E) ⊗ π^*(o(E) ⊗ L)` through the inverse of the canonical pairing
`o(E) ⊗ o(E) ≅ R` (`TauCeti.VectorBundleOrientationCover.signLocalSystemTensorIso`), which
evaluates both factors at either orientation of a fibre and multiplies, so it needs no orientation
of the bundle. The relative cap product with `u` consumes the first factor and leaves homology
twisted by `π^*(o(E) ⊗ L)`, which the projection pushes forward to `Hₚ(B; o(E) ⊗ L)`. This is
`TopPair.twistedPushforwardCap` for the Thom pair, its projection, `o(E)` and the pairing tensored
with `L`. For the constant system with fibre an `R`-module `A`, the source is the singular
homology `Hₘ(E, E₀; A)` (`TopPair.twistedHomologyConstantIso`).

When `u` is a Thom class of `E` with coefficients in its orientation system, taking the value `1`
on the fibre class over every point, the Thom isomorphism with local coefficients asserts that this
map is bijective for `n = r`, giving `Hₚ₊ᵣ(E, E₀; π^*L) ≅ Hₚ(B; o(E) ⊗ L)` over every commutative
ring, `ℤ` included (Spanier, Chapter 5, Section 7). For the negative normal bundle `ν⁻` of a
Morse–Bott critical submanifold `C`, whose Thom pair carries the relative homology across the
critical level, this is the map to `H_{j-λ}(C; o(ν⁻) ⊗ A)` for constant coefficients `A`. Over a
ring in which `2` is invertible the same groups are identified through the orientation double
cover instead (`TauCeti.VectorBundleOrientationCover.thomPairSingularHomologyEquivTwistedHomology`).

The homology Thom map is natural in isomorphisms of bundles. Let `φ b : E'_b ≃ E_b` be a fibrewise
isomorphism over `B` with continuous total-space map, with map of Thom pairs
`Φ : (E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`) and isomorphism `ψ : o(E) ≅ o(E')`
of orientation local systems
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). Since `Φ` lies over the
identity of `B`, the systems `Φ^*π^*L` and `π'^*L` agree (`TauCeti.thomPairPullbackIsoOfFiberwise`),
and `Φ^*π^*o(E) ≅ π'^*o(E')` (`TauCeti.thomPairSignLocalSystemIsoOfFiberwise`), through which the
pull-back of a class `u` of `E` is a class `u'` of `E'`. Then `ψ_*(π_*(Φ_*x ⌢ u)) = π'_*(x ⌢ u')`
(`TauCeti.twistedHomologyThomMap_thomPairMapOfFiberwise`): the cap product commutes with `Φ` by
the projection formula (`TopPair.twistedPushforwardCap_naturality`), and `ψ ⊗ ψ` carries the
pairing of `o(E)` to that of `o(E')`
(`signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom`, in the namespace
`TauCeti.VectorBundleOrientationCover`), so it commutes with the change of coefficients along `ψ`
(`TopPair.twistedPushforwardCap_coefficient_naturality`). For the Thom classes with coefficients in
the orientation systems (`TauCeti.twistedThomClass`), which correspond under `Φ`
(`TauCeti.twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass`), this says that the Thom
maps of `E` and `E'` correspond
(`TauCeti.twistedHomologyThomMap_twistedThomClass_thomPairMapOfFiberwise`). No orientation of `E`
or `E'` is involved, and `R` is any commutative ring. For instance, the negative normal bundles of a
Morse–Bott critical submanifold for two choices of data, such as two fibre metrics, or `f ∘ σ` and
`f` for a diffeomorphism `σ`, are identified by such a fibrewise isomorphism.

## Main definitions

* `TauCeti.twistedHomologyThomMap`: the homology Thom map `x ↦ π_*(x ⌢ u)` with coefficients in a
  local system `L` on the base twisted by the orientation system, `R`-linear in `u`.
* `TauCeti.thomPairPullbackIsoOfFiberwise`: the isomorphism `Φ^*π^*L ≅ π'^*L` for the map of Thom
  pairs `Φ` of a fibrewise isomorphism.

## Main results

* `TauCeti.twistedHomologyThomMap_thomPairMapOfFiberwise`: the homology Thom map is natural in
  fibrewise isomorphisms of bundles.
* `TauCeti.twistedHomologyThomMap_twistedThomClass_thomPairMapOfFiberwise`: the same for the Thom
  classes with coefficients in the orientation systems.

## References

* E. H. Spanier, *Algebraic Topology*, Chapter 5, Section 7 (the Thom isomorphism with local
  coefficients).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
* A. Hatcher, *Algebraic Topology*, Section 3.H (local coefficients and the orientation double
  cover).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module
open TauCeti.LocalCoefficientSystem (constantFunctor constantTensorIso)
open TauCeti.VectorBundleOrientationCover (signLocalSystem signLocalSystemIsoOfFiberwise
  signLocalSystemTensorIso signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom)

universe w

namespace TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type} [Fintype ι] {R : Type w} [CommRing R]
  (hι : Fintype.card ι = finrank ℝ F)

variable (F E R) in
/-- **The homology Thom map with coefficients twisted by the orientation system.** For a real vector
bundle `E → B` with Thom pair `(E, E₀)`, projection `π` and orientation local system `o(E)`, a local
system `L` on `B`, and a class `u ∈ Hⁿ(E, E₀; π^*o(E), R)`, the morphism
`Hₘ(E, E₀; π^*L) ⟶ Hₚ(B; o(E) ⊗ L)`, `x ↦ π_*(x ⌢ u)` (`n + p = m`), `R`-linear in `u`. A chain
twisted by `π^*L` is read as a chain twisted by `π^*o(E) ⊗ π^*(o(E) ⊗ L)` through the inverse of
the canonical pairing `o(E) ⊗ o(E) ≅ R`, so no orientation of `E` is needed. For the constant system
with fibre an `R`-module `A`, the source is the singular homology `Hₘ(E, E₀; A)`
(`TopPair.twistedHomologyConstantIso`, `TauCeti.LocalCoefficientSystem.pullbackConstantIso`). -/
def twistedHomologyThomMap (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) (n p m : ℕ)
    (h : n + p = m) :
    (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R (ModuleCat.of R R) n
      →ₗ[R] ((thomPair F E).twistedHomology
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) m ⟶
        (signLocalSystem F E R hι ⊗ L).twistedHomology p) :=
  (thomPair F E).twistedPushforwardCap (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩)
      (signLocalSystem F E R hι)
      ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso hι).inv) ▷ L) ≫
        (α_ _ _ _).hom) n p m h ∘ₗ
    ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
      (eqToHom (thomPairSignLocalSystem_def hι).symm) n).hom

/-- `TauCeti.twistedHomologyThomMap` is the twisted push-forward cap product of the Thom pair, its
projection and the orientation system. -/
lemma twistedHomologyThomMap_apply (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B))
    {n p m : ℕ} (h : n + p = m)
    (u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R) n) :
    twistedHomologyThomMap F E R hι L n p m h u =
      (thomPair F E).twistedPushforwardCap
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso hι).inv) ▷ L) ≫
          (α_ _ _ _).hom) n p m h
        ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          (eqToHom (thomPairSignLocalSystem_def hι).symm) n u) :=
  (rfl)

section Fiberwise

variable {E' : B → Type w} [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

omit [FiniteDimensional ℝ F] in
variable (R) in
/-- The map of Thom pairs `Φ` of a fibrewise isomorphism lies over the identity of `B`, so for a
local system `L` on `B` the pull-backs `Φ^*π^*L` and `π'^*L` to the total space of `E'` are
isomorphic (`TauCeti.LocalCoefficientSystem.pullbackCompIso`). -/
def thomPairPullbackIsoOfFiberwise (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) :
    (LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).obj
        ((LocalCoefficientSystem.pullback
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) ≅
      (LocalCoefficientSystem.pullback
        (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom).obj L :=
  ((LocalCoefficientSystem.pullbackCompIso
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
      (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).app L).symm ≪≫
    eqToIso (congrArg (fun f ↦ (LocalCoefficientSystem.pullback f).obj L)
      (ContinuousMap.ext fun v ↦ congrArg TotalSpace.proj
        (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v) :
        (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom.comp
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom =
        (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom))

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [VectorBundle ℝ F E] [VectorBundle ℝ F E'] in
/-- `TauCeti.thomPairPullbackIsoOfFiberwise` is the identification `Φ^*π^*L ≅ (π ∘ Φ)^*L` followed
by the transport along `π ∘ Φ = π'`. -/
theorem thomPairPullbackIsoOfFiberwise_hom (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B)) :
    (thomPairPullbackIsoOfFiberwise R hφ L).hom =
      (LocalCoefficientSystem.pullbackCompIso
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).inv.app L ≫
        eqToHom (congrArg (fun f ↦ (LocalCoefficientSystem.pullback f).obj L)
          (ContinuousMap.ext fun v ↦ congrArg TotalSpace.proj
            (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v) :
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom.comp
              (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom =
            (TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩).hom)) :=
  (rfl)

variable (L : LocalCoefficientSystem.{w, w, w} R (TopCat.of B))

/-- The copairing `L ⟶ o(E) ⊗ (o(E) ⊗ L)` through which `TauCeti.twistedHomologyThomMap` reads its
input, followed by the tensor square of the isomorphism `o(E) ≅ o(E')` of a fibrewise isomorphism
(tensored with `L`), is the copairing of `E'`. -/
private theorem copairing_comp_signLocalSystemIsoOfFiberwise :
    ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso hι).inv) ▷ L) ≫ (α_ _ _ _).hom) ≫
        ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ⊗ₘ
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L)) =
      𝟙 L ≫ ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso (E := E') hι).inv) ▷ L) ≫ (α_ _ _ _).hom) := by
  rw [Category.id_comp,
    ← signLocalSystemTensorIso_inv_signLocalSystemIsoOfFiberwise_hom_tensorHom (S := R) hι hι hφ]
  simp only [Category.assoc, ← tensorHom_id]
  rw [← associator_naturality, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]

/-- On the total space of `E'`, capping along the copairing of `E` and then changing coefficients
along `o(E) ≅ o(E')` is capping along the copairing of `E'`, with the class read through
`o(E) ≅ o(E')`. -/
private theorem twistedPushforwardCap_comp_signLocalSystemIsoOfFiberwise {n p m : ℕ}
    (h : n + p = m)
    (v : (thomPair F E').twistedCohomology ((LocalCoefficientSystem.pullback
      (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
          (signLocalSystem F E R hι)) R (ModuleCat.of R R) n) :
    TopPair.twistedPushforwardCap.{w, w}
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
          TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso hι).inv) ▷ L) ≫ (α_ _ _ _).hom) n p m h v ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L) p =
      TopPair.twistedPushforwardCap.{w, w}
        (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
          TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E' R hι)
        ((constantTensorIso L).inv ≫
          (((constantFunctor (TopCat.of B)).map
              (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
            (signLocalSystemTensorIso (E := E') hι).inv) ▷ L) ≫ (α_ _ _ _).hom) n p m h
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          ((LocalCoefficientSystem.pullback
            (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
              TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
            (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) n v) := by
  have := TopPair.twistedPushforwardCap_coefficient_naturality.{w, w} (P := thomPair F E')
    (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
      TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩)
    (copairing_comp_signLocalSystemIsoOfFiberwise hι hφ L) h
    ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
            TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) n v)
  rwa [← ConcreteCategory.comp_apply, ← TopPair.twistedCohomologyCoefficientMap_comp,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    TopPair.twistedCohomologyCoefficientMap_id, ConcreteCategory.id_apply,
    CategoryTheory.Functor.map_id, TopPair.twistedHomologyCoefficientMap_id,
    Category.id_comp] at this

/-- The two ways of reading the pull-back `Φ^*u` of a class `u ∈ Hⁿ(E, E₀; π^*o(E), R)` as a class
with coefficients in `(π ∘ Φ)^*o(E')` agree: through `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`
and `π' = π ∘ Φ`, or through `Φ^*π^*o(E) ≅ (π ∘ Φ)^*o(E)` and `o(E) ≅ o(E')`. -/
private theorem twistedCohomologyCoefficientMap_thomPairSignLocalSystemIsoOfFiberwise_inv
    (hp : TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩ =
      TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) {n : ℕ}
    (u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R) n) :
    (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (eqToHom (congrArg (fun q : (thomPair F E').fst ⟶ TopCat.of B ↦
          (LocalCoefficientSystem.pullback q.hom).obj (signLocalSystem F E' R hι)) hp.symm)) n
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          (eqToHom (thomPairSignLocalSystem_def (E := E') hι).symm) n
          ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
            (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n
            (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
              (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
              (thomPairSignLocalSystem F E R hι) n u))) =
      (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
            TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv) n
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          ((LocalCoefficientSystem.pullbackCompIso
            (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).hom.app
            (signLocalSystem F E R hι)) n
          (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            ((LocalCoefficientSystem.pullback
              (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj
              (signLocalSystem F E R hι)) n
            ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
              (eqToHom (thomPairSignLocalSystem_def hι).symm) n u))) := by
  -- The two composite coefficient changes agree, fibre by fibre: every transport in them is an
  -- identity once `thomPairMapOfFiberwise`, `thomPairSignLocalSystem` and
  -- `thomPairSignLocalSystemIsoOfFiberwise` are unfolded (`import all`), and both apply the
  -- component of `o(E) ≅ o(E')` at the base point. The composites are formed in the coefficient
  -- systems on `(thomPair F E').fst`, so that `twistedCohomologyCoefficientMap_comp` applies.
  have hΘ : (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
      (CategoryStruct.comp (obj := LocalCoefficientSystem.{w, w, w} R (thomPair F E').fst)
        (eqToHom (congrArg (fun q : (thomPair F E').fst ⟶ TopCat.of B ↦
          (LocalCoefficientSystem.pullback q.hom).obj (signLocalSystem F E' R hι)) hp.symm))
        (CategoryStruct.comp (obj := LocalCoefficientSystem.{w, w, w} R (thomPair F E').fst)
          (eqToHom (thomPairSignLocalSystem_def (E := E') hι).symm)
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv)) n =
    (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
      ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
            TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).map
          (signLocalSystemIsoOfFiberwise R hι hι hφ).inv ≫
        (LocalCoefficientSystem.pullbackCompIso
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom
          (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).hom.app
          (signLocalSystem F E R hι) ≫
        (LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)).hom).map
          (eqToHom (thomPairSignLocalSystem_def (E := E) hι).symm)) n :=
    congrArg (fun η ↦ (thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R) η n)
      (NatTrans.ext (funext fun _ ↦ rfl))
  have hnat := ConcreteCategory.congr_hom (TopPair.twistedCohomologyMap_naturality R
    (ModuleCat.of R R) (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
    (thomPairSignLocalSystem F E R hι) (eqToHom (thomPairSignLocalSystem_def hι).symm) n) u
  have hcl := ConcreteCategory.congr_hom hΘ (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
    (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (thomPairSignLocalSystem F E R hι) n u)
  simp only [TopPair.twistedCohomologyCoefficientMap_comp, ConcreteCategory.comp_apply] at hnat hcl
  -- `erw`: the inner composite passes through `thomPairSignLocalSystem F E' R hι`, a coefficient
  -- system on `TopCat.of (TotalSpace F E')`, which is `(thomPair F E').fst` only after unfolding
  -- `thomPair`, so `simp` does not split it.
  erw [TopPair.twistedCohomologyCoefficientMap_comp (thomPair F E') R (ModuleCat.of R R)
    (eqToHom (thomPairSignLocalSystem_def (E := E') hι).symm)
    (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv] at hcl
  erw [hnat]
  exact hcl

/-- **Naturality of the homology Thom map with orientation-twisted coefficients.** Let
`φ b : E'_b ≃ E_b` be a fibrewise isomorphism of real vector bundles over `B` with model fibre `F`,
whose total-space map is continuous, with map of Thom pairs `Φ : (E', E'₀) ⟶ (E, E₀)` and
isomorphism `ψ : o(E) ≅ o(E')` of orientation local systems. For a local system `L` on `B` and a
class `u ∈ Hⁿ(E, E₀; π^*o(E), R)`, let `u' ∈ Hⁿ(E', E'₀; π'^*o(E'), R)` be its pull-back along `Φ`,
read through `TauCeti.thomPairSignLocalSystemIsoOfFiberwise`. Then for `x ∈ Hₘ(E', E'₀; Φ^*π^*L)`,
`ψ_*(π_*(Φ_*x ⌢ u)) = π'_*(x ⌢ u')` in `Hₚ(B; o(E') ⊗ L)`, the coefficients of `x` being read in
`π'^*L` through `TauCeti.thomPairPullbackIsoOfFiberwise` on the right. -/
@[reassoc]
theorem twistedHomologyThomMap_thomPairMapOfFiberwise {n p m : ℕ} (h : n + p = m)
    (u : (thomPair F E).twistedCohomology (thomPairSignLocalSystem F E R hι) R
      (ModuleCat.of R R) n) :
    (thomPair F E').twistedHomologyCoefficientMap (thomPairPullbackIsoOfFiberwise R hφ L).hom m ≫
      twistedHomologyThomMap F E' R hι L n p m h
        ((thomPair F E').twistedCohomologyCoefficientMap R (ModuleCat.of R R)
          (thomPairSignLocalSystemIsoOfFiberwise R hι hφ).inv n
          (TopPair.twistedCohomologyMap R (ModuleCat.of R R)
            (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
            (thomPairSignLocalSystem F E R hι) n u)) =
      TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) m ≫
        twistedHomologyThomMap F E R hι L n p m h u ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L) p := by
  -- The projection of `E'` is that of `E` after `Φ`.
  have hp : TopCat.ofHom ⟨π F E', FiberBundle.continuous_proj F E'⟩ =
      TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) ≫
        TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩ :=
    TopCat.ext fun v ↦ (congrArg TotalSpace.proj
      (thomPairMapOfFiberwise_fst_apply (g := ContinuousMap.id B) hφ v)).symm
  rw [twistedHomologyThomMap_apply, twistedHomologyThomMap_apply]
  -- Push the cap product of `E` forward along `Φ` and change coefficients along `ψ`. `erw`: the
  -- goal mentions `thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ`, whose argument `φ` has
  -- the expected type `∀ b, E' b ≃L[ℝ] E (ContinuousMap.id B b)` only after unfolding the
  -- coercion of `ContinuousMap.id`, so `rw` cannot abstract its patterns.
  erw [TopPair.twistedPushforwardCap_congr.{w, w} hp,
    ← reassoc_of% TopPair.twistedPushforwardCap_naturality.{w, w}
      (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩) (signLocalSystem F E R hι)
      ((constantTensorIso L).inv ≫
        (((constantFunctor (TopCat.of B)).map
            (ULift.moduleEquiv (R := R) (M := R)).toModuleIso.inv ≫
          (signLocalSystemTensorIso hι).inv) ▷ L) ≫ (α_ _ _ _).hom)
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) h
      ((thomPair F E).twistedCohomologyCoefficientMap R (ModuleCat.of R R)
        (eqToHom (thomPairSignLocalSystem_def hι).symm) n u),
    twistedPushforwardCap_comp_signLocalSystemIsoOfFiberwise hι hφ L h,
    ← TopPair.twistedHomologyCoefficientMap_comp_assoc]
  -- The coefficient changes of the sources agree up to identity transports
  -- (`thomPairPullbackIsoOfFiberwise_hom`), which `congr` closes by unfolding them; it remains to
  -- compare the classes.
  congr 2
  exact twistedCohomologyCoefficientMap_thomPairSignLocalSystemIsoOfFiberwise_inv hι hφ hp u

/-- **Naturality of the homology Thom map of the Thom class with orientation-twisted coefficients.**
For a fibrewise isomorphism `φ b : E'_b ≃ E_b` with continuous total-space map, map of Thom pairs
`Φ` and isomorphism `ψ : o(E) ≅ o(E')`, and an orientation `ω` of the model fibre `F` of
dimension `r`, the homology Thom maps `x ↦ π_*(x ⌢ U)` of the twisted Thom classes
(`TauCeti.twistedThomClass`) of `E` and `E'` satisfy `ψ_*(π_*(Φ_*x ⌢ U)) = π'_*(x ⌢ U')` in
`Hₚ(B; o(E') ⊗ L)` for `x ∈ Hᵣ₊ₚ(E', E'₀; Φ^*π^*L)`, read in `π'^*L` on the right. -/
@[reassoc]
theorem twistedHomologyThomMap_twistedThomClass_thomPairMapOfFiberwise (ω : Orientation ℝ F ι)
    {p m : ℕ} (h : finrank ℝ F + p = m) :
    (thomPair F E').twistedHomologyCoefficientMap (thomPairPullbackIsoOfFiberwise R hφ L).hom m ≫
      twistedHomologyThomMap F E' R hι L (finrank ℝ F) p m h (twistedThomClass F E' R hι ω) =
      TopPair.twistedHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ)
          ((LocalCoefficientSystem.pullback
            (TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩).hom).obj L) m ≫
        twistedHomologyThomMap F E R hι L (finrank ℝ F) p m h (twistedThomClass F E R hι ω) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((signLocalSystemIsoOfFiberwise R hι hι hφ).hom ▷ L) p := by
  rw [← twistedCohomologyMap_thomPairMapOfFiberwise_twistedThomClass R hι hφ ω]
  exact twistedHomologyThomMap_thomPairMapOfFiberwise hι hφ L h _

end Fiberwise

end TauCeti
