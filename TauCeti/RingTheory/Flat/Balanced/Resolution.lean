/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Abelian.LeftDerived.FlatResolution
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.RingTheory.Flat.Balanced.Homology
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# Flat resolutions compute `Tor` over a ring

Let `A` be an algebra over a commutative ring `R`, `N` a left `A`-module, and `K → N` a resolution
of `N` by flat left `A`-modules. For every right `A`-module `M`,

`Tor_n^A(M, N) ≅ H_n(M ⊗_A K)`

(`TauCeti.balancedTorIsoOfFlatResolution`), as `R`-modules, naturally in `M` and in the resolution.
The isomorphism is the one induced by any comparison map from a projective resolution to `K`.

This is an instance of
`CategoryTheory.Functor.leftDerivedObjIsoOfFlatResolution` for the balanced tensor product. Its
hypotheses are that `- ⊗_A F` is exact for a flat left module `F`
(`TauCeti.BalancedTensorProduct.preservesHomology_functor_flip_obj`) and that `P ⊗_A -` is exact
for a projective right module `P`, which is flat
(`TauCeti.BalancedTensorProduct.preservesHomology_functor_obj`).

## Main definitions

* `TauCeti.balancedTorIsoOfFlatResolution`: the isomorphism `Tor_n^A(M, N) ≅ H_n(M ⊗_A K)`.

## Main results

* `TauCeti.balancedTorIsoOfFlatResolution_hom`: the isomorphism on a projective resolution of `N`.
* `TauCeti.balancedTorIsoOfFlatResolution_hom_naturality_left`,
  `TauCeti.balancedTorIsoOfFlatResolution_hom_naturality_right`: naturality.
* `TauCeti.homologyπ_balancedTorIsoOfFlatResolution_inv_fromBalancedTorZero`: in degree zero the
  isomorphism is compatible with `Tor_0^A(M, N) ≅ M ⊗_A N`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), §3.2.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex

universe v u t

namespace TauCeti

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]

variable {N N' : ModuleCat.{v} A} {K K' : ChainComplex (ModuleCat.{v} A) ℕ}
  (π : K ⟶ (ChainComplex.single₀ _).obj N) [QuasiIso π] (hK : ∀ n, Module.BalancedFlat A (K.X n))

private theorem preservesHomology_flip_of_projective (Y : ModuleCat.{v} A)
    (_ : Projective Y) : ((BalancedTensorProduct.functor R A).flip.obj Y).PreservesHomology :=
  have : Module.Projective A Y := (IsProjective.iff_projective Y).mpr ‹_›
  inferInstance

private theorem preservesHomology_of_projective (X : ModuleCat.{v} Aᵐᵒᵖ) (_ : Projective X) :
    ((BalancedTensorProduct.functor R A).obj X).PreservesHomology :=
  have : Module.Projective Aᵐᵒᵖ X := (IsProjective.iff_projective X).mpr ‹_›
  inferInstance

omit [Small.{v} A] in
include hK in
private theorem preservesHomology_flip_of_flat (n : ℕ) :
    ((BalancedTensorProduct.functor R A).flip.obj (K.X n)).PreservesHomology :=
  have := hK n
  inferInstance

/-- **Flat resolutions compute `Tor`.** If `π : K ⟶ N[0]` is a resolution of the left `A`-module
`N` by flat left `A`-modules, then `Tor_n^A(M, N) ≅ H_n(M ⊗_A K)` for every right `A`-module `M`.
The isomorphism is induced by any comparison map from a projective resolution of `N` to `K`:
`TauCeti.balancedTorIsoOfFlatResolution_hom`. -/
def balancedTorIsoOfFlatResolution (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ) :
    ((BalancedTor R A n).obj M).obj N ≅
      ((((BalancedTensorProduct.functor R A).obj M).mapHomologicalComplex (.down ℕ)).obj
        K).homology n :=
  (BalancedTensorProduct.functor R A).leftDerivedObjIsoOfFlatResolution
    (preservesHomology_flip_of_projective R) (preservesHomology_of_projective R) π
    (preservesHomology_flip_of_flat R hK) M n

/-- The isomorphism `balancedTorIsoOfFlatResolution` computed on any projective resolution `P` of
`N`, through any comparison map `φ` from `P` to the flat resolution. -/
theorem balancedTorIsoOfFlatResolution_hom (P : ProjectiveResolution N) (φ : P.complex ⟶ K)
    (hφ : φ ≫ π = P.π) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ) :
    (balancedTorIsoOfFlatResolution R π hK M n).hom =
      (P.isoLeftDerivedObj ((BalancedTensorProduct.functor R A).obj M) n).hom ≫
        homologyMap (((BalancedTensorProduct.functor R A).obj M).mapHomologicalComplex _ |>.map φ)
          n :=
  (BalancedTensorProduct.functor R A).leftDerivedObjIsoOfFlatResolution_hom _ _ π _ P φ hφ M n

/-- The computation of `Tor` by a flat resolution is natural in the right module. -/
@[reassoc]
theorem balancedTorIsoOfFlatResolution_hom_naturality_left {M M' : ModuleCat.{v} Aᵐᵒᵖ}
    (f : M ⟶ M') (n : ℕ) :
    ((BalancedTor R A n).map f).app N ≫ (balancedTorIsoOfFlatResolution R π hK M' n).hom =
      (balancedTorIsoOfFlatResolution R π hK M n).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex
          ((BalancedTensorProduct.functor R A).map f) (.down ℕ)).app K) n :=
  (BalancedTensorProduct.functor R A).leftDerivedObjIsoOfFlatResolution_hom_naturality_left
    _ _ π _ f n

/-- The computation of `Tor` by a flat resolution is natural in morphisms of augmented flat
resolutions of left modules. The map on the resolutions need not be a quasi-isomorphism. -/
@[reassoc]
theorem balancedTorIsoOfFlatResolution_hom_naturality_right
    (π' : K' ⟶ (ChainComplex.single₀ _).obj N') [QuasiIso π']
    (hK' : ∀ n, Module.BalancedFlat A (K'.X n)) (g : N ⟶ N') (φ : K ⟶ K')
    (hφ : φ ≫ π' = π ≫ (ChainComplex.single₀ _).map g) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ) :
    ((BalancedTor R A n).obj M).map g ≫ (balancedTorIsoOfFlatResolution R π' hK' M n).hom =
      (balancedTorIsoOfFlatResolution R π hK M n).hom ≫
        homologyMap (((BalancedTensorProduct.functor R A).obj M).mapHomologicalComplex _ |>.map φ)
          n :=
  (BalancedTensorProduct.functor R A).leftDerivedObjIsoOfFlatResolution_hom_naturality_right
    _ _ π _ π' _ g φ hφ M n

/-- **Degree-zero normalization of the computation by a flat resolution.** The class of a
degree-zero cycle of `M ⊗_A K` is sent by `Tor_0^A(M, N) ≅ M ⊗_A N` to its image under
`M ⊗_A K₀ ⟶ M ⊗_A N`. -/
@[reassoc]
theorem homologyπ_balancedTorIsoOfFlatResolution_inv_fromBalancedTorZero
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    ((((BalancedTensorProduct.functor R A).obj M).mapHomologicalComplex (.down ℕ)).obj
        K).homologyπ 0 ≫ (balancedTorIsoOfFlatResolution R π hK M 0).inv ≫
          ((fromBalancedTorZero R A).app M).app N =
      ((((BalancedTensorProduct.functor R A).obj M).mapHomologicalComplex (.down ℕ)).obj
        K).iCycles 0 ≫ ((BalancedTensorProduct.functor R A).obj M).map (π.f 0) := by
  rw [fromBalancedTorZero_app]
  exact (BalancedTensorProduct.functor R
    A).homologyπ_leftDerivedObjIsoOfFlatResolution_inv_fromLeftDerivedZero_app _ _ π _ M

end TauCeti
