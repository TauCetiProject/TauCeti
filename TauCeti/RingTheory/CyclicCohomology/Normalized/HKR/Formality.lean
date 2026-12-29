/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.OfCochainComplex
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Mixed
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.MixedComplex.Cyclic.QuasiIso
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Polynomial

/-!
# Formality of the Hochschild mixed complex in characteristic zero

Let `A` be a commutative `R`-algebra, where `R` is a `ℚ`-algebra. The scaled HKR projections
`μ_n = π_n / n!` are the components of a morphism of mixed complexes

`μ : (C(A/R), b, B) ⟶ (Ω^•_{A/R}, 0, d)`, `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ (1 / n!) a₀ da₁ ∧ ⋯ ∧ daₙ`,

from the normalized Hochschild mixed complex to the de Rham complex with `b = 0` and `B = d`. This
file constructs `μ` and shows that it is a quasi-isomorphism exactly when the
Hochschild–Kostant–Rosenberg map `ε_n : Ωⁿ_{A/R} → HH_n(A/R)` is bijective for every `n`. When it
is, the Hochschild mixed complex of `A` is formal, that is, quasi-isomorphic to a mixed complex with
`b = 0`, and the cyclic homology of `A` is

`HC_n(A/R) ≅ Ωⁿ / dΩⁿ⁻¹ ⊕ H^{n - 2}_dR(A/R) ⊕ H^{n - 4}_dR(A/R) ⊕ ⋯`.

Under this decomposition Connes' map `S : HC_n(A/R) ⟶ HC_{n - 2}(A/R)` vanishes on `Ωⁿ / dΩⁿ⁻¹`, is
the inclusion of `H^{n - 2}_dR` into `Ωⁿ⁻² / dΩⁿ⁻³`, and is the identity on the other summands. The
polynomial algebra `R[X]` satisfies the hypothesis.

## Main definitions

* `TauCeti.normalizedHochschildChains.deRhamComplex`: the de Rham complex, in the universe of the
  normalized Hochschild chains.
* `TauCeti.normalizedHochschildChains.deRhamMixedComplex`: the mixed complex `(Ω^•_{A/R}, 0, d)`.
* `TauCeti.normalizedHochschildChains.hkrMixedMap`: the morphism `μ` of mixed complexes.
* `TauCeti.normalizedHochschildChains.cyclicHomologyDeRhamIso`: the decomposition of `HC_n(A/R)`
  when every `ε_n` is bijective.

## Main results

* `TauCeti.normalizedHochschildChains.quasiIso_hkrMixedMap_iff`: `μ` is a quasi-isomorphism exactly
  when every `ε_n` is bijective.
* `cyclicHomologyDeRhamIso_inv_cyclicHomologyS_homologyMap_cyclicMap`, in the namespace
  `TauCeti.normalizedHochschildChains`: the map `S` under the decomposition of `HC_n(A/R)`.
* `TauCeti.normalizedHochschildChains.mixedComplexMap_hkrMixedMap`: `μ` is natural in `A`.
* `TauCeti.normalizedHochschildChains.quasiIso_hkrMixedMap_polynomial`: `μ` is a quasi-isomorphism
  for `R[X]`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, §2, in particular Proposition 2.2.
-/

public section

open CategoryTheory Function Polynomial
open ComplexShape (embeddingDownNatDownInt embeddingUpNat)
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

/-- The de Rham complex of `A` over `R`, with its terms lifted to the universe of the normalized
Hochschild chains. -/
def deRhamComplex : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  ((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex _).obj (DeRham.complex R A)

/-- **The de Rham mixed complex** `(Ω^•_{A/R}, 0, d)`. -/
abbrev deRhamMixedComplex : MixedComplex (ModuleCat.{max u v} R) :=
  (MixedComplex.ofCochainComplex _).obj
    ((deRhamComplex R A).extend embeddingUpNat)

/-- The degree-`n` term of `deRhamComplex R A` is the lifted module of differential `n`-forms. -/
def deRhamComplexXIso (n : ℕ) :
    (deRhamComplex R A).X n ≅ ModuleCat.of R (ULift.{u} (⋀[A]^n (Ω[A⁄R]))) :=
  Iso.refl _

/-- The differential of `deRhamComplex R A` is the de Rham differential on lifted modules. -/
@[reassoc]
lemma deRhamComplex_d (n : ℕ) :
    (deRhamComplex R A).d n (n + 1) =
      (deRhamComplexXIso R A n).hom ≫
        ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ DeRham.d R A n ∘ₗ
          ULift.moduleEquiv.toLinearMap) ≫ (deRhamComplexXIso R A (n + 1)).inv :=
  -- the terms of `deRhamComplex R A` are the lifted modules of forms by definition
  congrArg (ModuleCat.uliftFunctor.{u, v} R).map (DeRham.complex_d R A n)

section Map

variable {R A} {A' : Type v} [CommRing A'] [Algebra R A']

/-- The morphism of lifted de Rham complexes induced by an algebra homomorphism. -/
def deRhamComplexMap (f : A →ₐ[R] A') : deRhamComplex R A ⟶ deRhamComplex R A' :=
  ((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex _).map (DeRham.complexMap f)

/-- `deRhamComplexMap f` is the pullback of differential forms. -/
@[simp]
lemma deRhamComplexXIso_hom_deRhamComplexMap_f_apply_down (f : A →ₐ[R] A') (n : ℕ)
    (ω : (deRhamComplex R A).X n) :
    ((deRhamComplexXIso R A' n).hom ((deRhamComplexMap f).f n ω)).down =
      DeRham.pullback f n ((deRhamComplexXIso R A n).hom ω).down :=
  -- the terms of `deRhamComplex R A` are the lifted modules of forms by definition
  DeRham.complexMap_f_apply f n (ULift.down ω)

/-- The identity homomorphism induces the identity of the lifted de Rham complex. -/
@[simp]
lemma deRhamComplexMap_id : deRhamComplexMap (AlgHom.id R A) = 𝟙 (deRhamComplex R A) := by
  rw [deRhamComplexMap, DeRham.complexMap_id]
  exact CategoryTheory.Functor.map_id _ _

/-- The induced morphisms of lifted de Rham complexes compose. -/
@[simp]
lemma deRhamComplexMap_comp {A'' : Type v} [CommRing A''] [Algebra R A''] (g : A' →ₐ[R] A'')
    (f : A →ₐ[R] A') :
    deRhamComplexMap (g.comp f) = deRhamComplexMap f ≫ deRhamComplexMap g := by
  rw [deRhamComplexMap, DeRham.complexMap_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

end Map

variable [Algebra ℚ R]

/-- The scaled HKR projection `μ_n = π_n / n!`, as a morphism from the degree-`n` term of the
normalized Hochschild complex to that of the de Rham complex. -/
private def hkrMixedComponent (n : ℕ) : (chainComplex R A).X n ⟶ (deRhamComplex R A).X n :=
  (chainComplexXIso R A n).hom ≫
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ hkrScaledProjection R A n) ≫
      (deRhamComplexXIso R A n).inv

private lemma hkrMixedComponent_apply (n : ℕ) (x : (chainComplex R A).X n) :
    ((deRhamComplexXIso R A n).hom (hkrMixedComponent R A n x)).down =
      hkrScaledProjection R A n ((chainComplexXIso R A n).hom x) := by
  simp [hkrMixedComponent]

private lemma d_hkrMixedComponent (n : ℕ) :
    (chainComplex R A).d (n + 1) n ≫ hkrMixedComponent R A n = 0 := by
  have h : ModuleCat.ofHom (b R A n) ≫
      ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ hkrScaledProjection R A n) = 0 := by
    rw [← ModuleCat.ofHom_comp, LinearMap.comp_assoc, hkrScaledProjection_comp_b,
      LinearMap.comp_zero, ModuleCat.ofHom_zero]
  rw [hkrMixedComponent, chainComplex_d_assoc, reassoc_of% h, Limits.zero_comp, Limits.comp_zero]

private lemma hkrMixedComponent_d (n : ℕ) :
    hkrMixedComponent R A n ≫ (deRhamComplex R A).d n (n + 1) =
      BFamily R A n (n + 1) ≫ hkrMixedComponent R A (n + 1) := by
  have h : ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ hkrScaledProjection R A n) ≫
        ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ DeRham.d R A n ∘ₗ
          ULift.moduleEquiv.toLinearMap) =
      ModuleCat.ofHom (B R A n) ≫
        ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
          hkrScaledProjection R A (n + 1)) :=
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      congrArg ULift.up (hkrScaledProjection_B R A n x).symm
  simp [hkrMixedComponent, deRhamComplex_d, BFamily_succ, reassoc_of% h]

/-- **The scaled HKR projection as a morphism of mixed complexes**
`μ : (C(A/R), b, B) ⟶ (Ω^•_{A/R}, 0, d)`. -/
def hkrMixedMap : mixedComplex R A ⟶ deRhamMixedComplex R A :=
  MixedComplex.extendNatToOfCochainComplex (BFamily_of_ne R A) (BFamily_BFamily R A)
    (d_comp_BFamily_add_BFamily_comp_d R A) (BFamily_comp_d_zero R A) (hkrMixedComponent R A)
    (d_hkrMixedComponent R A) (hkrMixedComponent_d R A)

/-- In degree `n ≥ 0` the morphism `μ` of mixed complexes is the scaled HKR projection
`μ_n = π_n / n!`. -/
lemma hkrMixedMap_hom_f_apply_down {n : ℕ} {i : ℤ} (h : embeddingDownNatDownInt.f n = i)
    (h' : embeddingUpNat.f n = i) (x : (mixedComplex R A).complex.X i) :
    ((deRhamComplexXIso R A n).hom (((deRhamComplex R A).extendXIso embeddingUpNat h').hom
        ((hkrMixedMap R A).hom.f i x))).down =
      hkrScaledProjection R A n ((chainComplexXIso R A n).hom
        (((chainComplex R A).extendXIso embeddingDownNatDownInt h).hom x)) := by
  rw [← hkrMixedComponent_apply]
  -- the terms of `mixedComplex R A` are those of the extension by zero by definition
  -- (`mixedComplex_complex`)
  exact congrArg (fun y ↦ ((deRhamComplexXIso R A n).hom y).down) <| ConcreteCategory.congr_hom
    ((Iso.eq_comp_inv _).1 <| (MixedComplex.extendNatToOfCochainComplex_hom_f
      (h := h) (h' := h') ..).trans (Category.assoc _ _ _).symm) x

private lemma descHomology_hkrMixedComponent_apply (n : ℕ) (x : (chainComplex R A).homology n) :
    ((deRhamComplexXIso R A n).hom ((chainComplex R A).descHomology (hkrMixedComponent R A n)
      (n + 1) (ChainComplex.prev ℕ n) (d_hkrMixedComponent R A n) x)).down =
      hkrHomologyScaledProjection R A n x := by
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n x
  rw [hkrHomologyScaledProjection_homologyπ, ← hkrMixedComponent_apply]
  exact congrArg (fun w ↦ ((deRhamComplexXIso R A n).hom w).down) <|
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_descHomology ..) z

/-- **Formality criterion**: the morphism of mixed complexes
`μ : (C(A/R), b, B) ⟶ (Ω^•_{A/R}, 0, d)` is a quasi-isomorphism exactly when the
Hochschild–Kostant–Rosenberg map `ε_n : Ωⁿ_{A/R} → HH_n(A/R)` is bijective for every `n`. -/
theorem quasiIso_hkrMixedMap_iff :
    MixedComplex.quasiIso _ (hkrMixedMap R A) ↔ ∀ n, Bijective (hkrAntisymmetrization R A n) := by
  refine (MixedComplex.quasiIso_extendNatToOfCochainComplex_iff ..).trans
    (forall_congr' fun n ↦ ?_)
  rw [← hkrHomologyScaledProjection_bijective_iff,
    ← isIso_comp_right_iff _ (deRhamComplexXIso R A n).hom, ConcreteCategory.isIso_iff_bijective,
    ← Bijective.of_comp_iff' ULift.down_bijective]
  exact iff_of_eq <| congrArg _ <| funext <| descHomology_hkrMixedComponent_apply R A n

private lemma chainMap_f_hkrMixedComponent {A' : Type v} [CommRing A'] [Algebra R A']
    (f : A →ₐ[R] A') (n : ℕ) :
    (chainMap f).f n ≫ hkrMixedComponent R A' n =
      hkrMixedComponent R A n ≫ (deRhamComplexMap f).f n := by
  rw [← cancel_mono (deRhamComplexXIso R A' n).hom]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ULift.down_injective ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hkrMixedComponent_apply, deRhamComplexXIso_hom_deRhamComplexMap_f_apply_down,
    hkrMixedComponent_apply, ← hkrScaledProjection_map]
  exact congrArg _ (ConcreteCategory.congr_hom (chainMap_f f n) x)

/-- The morphism `μ` of mixed complexes is natural in the algebra. -/
@[reassoc]
theorem mixedComplexMap_hkrMixedMap {A' : Type v} [CommRing A'] [Algebra R A'] (f : A →ₐ[R] A') :
    mixedComplexMap f ≫ hkrMixedMap R A' =
      hkrMixedMap R A ≫ (MixedComplex.ofCochainComplex _).map
        (HomologicalComplex.extendMap (deRhamComplexMap f) embeddingUpNat) := by
  have h : mixedComplexMap f = MixedComplex.extendNatMap (φ := chainMap f)
      (comm := chainMap_f_BFamily f) .. := by
    ext1
    exact (mixedComplexMap_hom f).trans (MixedComplex.extendNatMap_hom ..).symm
  rw [h]
  exact MixedComplex.extendNatMap_extendNatToOfCochainComplex
    (h := chainMap_f_hkrMixedComponent R A f) ..

/-- **Cyclic homology in characteristic zero**: if the Hochschild–Kostant–Rosenberg map `ε_n` is
bijective for every `n`, then
`HC_n(A/R) ≅ Ωⁿ / dΩⁿ⁻¹ ⊕ H^{n - 2}_dR(A/R) ⊕ H^{n - 4}_dR(A/R) ⊕ ⋯`. The de Rham complex is
extended by zero to negative degrees, so the summands of negative degree vanish. -/
def cyclicHomologyDeRhamIso (h : ∀ n, Bijective (hkrAntisymmetrization R A n)) (n : ℤ) :
    (mixedComplex R A).cyclic.homology n ≅
      ((deRhamComplex R A).extend embeddingUpNat).opcycles n ⊞
        ∐ fun i : ℕ ↦ ((deRhamComplex R A).extend embeddingUpNat).homology (n - 2 * (i + 1)) :=
  have := MixedComplex.quasiIso_cyclicMap ((quasiIso_hkrMixedMap_iff R A).2 h)
  asIso (HomologicalComplex.homologyMap (MixedComplex.cyclicMap (hkrMixedMap R A)) n) ≪≫
    (MixedComplex.OfCochainComplex.cyclicHomologyIso _ n).symm

/-- `cyclicHomologyDeRhamIso` is induced by the morphism `μ` of mixed complexes. -/
@[reassoc (attr := simp)]
lemma cyclicHomologyDeRhamIso_hom_cyclicHomologyIso_hom
    (h : ∀ n, Bijective (hkrAntisymmetrization R A n)) (n : ℤ) :
    (cyclicHomologyDeRhamIso R A h n).hom ≫
        (MixedComplex.OfCochainComplex.cyclicHomologyIso
          ((deRhamComplex R A).extend embeddingUpNat) n).hom =
      HomologicalComplex.homologyMap (MixedComplex.cyclicMap (hkrMixedMap R A)) n := by
  simp [cyclicHomologyDeRhamIso]

/-- **The map `S` in characteristic zero**: when every `ε_n` is bijective, Connes' map
`S : HC_n(A/R) ⟶ HC_{n - 2}(A/R)` is, under the decompositions of both sides, the projection
`Ωⁿ / dΩⁿ⁻¹ ⊕ H^{n - 2}_dR ⊕ H^{n - 4}_dR ⊕ ⋯ → H^{n - 2}_dR ⊕ H^{n - 4}_dR ⊕ ⋯` followed by the
inclusion of `H^{n - 2}_dR` into `Ωⁿ⁻² / dΩⁿ⁻³` and the identity on the other summands. The
formula is stated in `HC_{n - 2}(Ω^•, 0, d)`, to which `HC_{n - 2}(A/R)` is mapped by `μ`. -/
theorem cyclicHomologyDeRhamIso_inv_cyclicHomologyS_homologyMap_cyclicMap
    (h : ∀ n, Bijective (hkrAntisymmetrization R A n)) (n : ℤ) :
    (cyclicHomologyDeRhamIso R A h n).inv ≫ (mixedComplex R A).cyclicHomologyS n ≫
        HomologicalComplex.homologyMap (MixedComplex.cyclicMap (hkrMixedMap R A)) (n - 2) =
      Limits.biprod.snd ≫ Limits.Sigma.desc fun
        | 0 => HomologicalComplex.homologyι _ _ ≫
            MixedComplex.OfCochainComplex.opcyclesToCyclicHomology
              ((deRhamComplex R A).extend embeddingUpNat) (n - 2) _ (by simp)
        | i + 1 => MixedComplex.OfCochainComplex.homologyToCyclicHomology
            ((deRhamComplex R A).extend embeddingUpNat) (n - 2) i _ (by omega) := by
  rw [MixedComplex.cyclicHomologyS_naturality, ← cyclicHomologyDeRhamIso_hom_cyclicHomologyIso_hom
    R A h, Category.assoc, Iso.inv_hom_id_assoc]
  exact MixedComplex.OfCochainComplex.cyclicHomologyIso_hom_cyclicHomologyS _ n

/-- **Formality for the polynomial algebra**: over a `ℚ`-algebra `R`, the morphism
`μ : (C(R[X]/R), b, B) ⟶ (Ω^•_{R[X]/R}, 0, d)` is a quasi-isomorphism. -/
theorem quasiIso_hkrMixedMap_polynomial : MixedComplex.quasiIso _ (hkrMixedMap R R[X]) :=
  (quasiIso_hkrMixedMap_iff R R[X]).2 (hkrAntisymmetrization_polynomial_bijective R)

end TauCeti.normalizedHochschildChains
