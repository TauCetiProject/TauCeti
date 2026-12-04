/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi
import TauCeti.Logic.Function.Basic

/-!
# Period invariants and admissibility of products

For representations `ρ i` of a monoid `G` on `F`-vector spaces `V i` and a commutative `F`-algebra
`B` with an `F`-linear `G`-action, `TensorProduct.piRightHom F B B V` intertwines the diagonal
period action on `Representation.pi ρ` with the componentwise diagonal actions, as a specialization
of `Representation.periodAction_baseChange` to the coordinate projections. For an arbitrary index
type `ι`, membership in `D_B(∏ i, V i)` is checked componentwise (using
`TensorProduct.piRightHom_injective`), and injectivity, surjectivity, and bijectivity of
`periodComparison` descend from `Representation.pi ρ` to each factor `ρ i` by retraction descent
(`Representation.periodComparison_injective_of_retract` and
`Representation.periodComparison_surjective_of_retract`).

When `ι` is finite, `TensorProduct.piRightHom` restricts to
`D_B(∏ i, V i) ≃ₗ[E] ∏ i, D_B(V i)` for any commutative semiring `E` of `G`-invariant scalars of
`B`, identifying `periodComparison` on the product with the product of the factor comparison maps.

## Main definitions

* `Representation.periodInvariantsPi`: `D_B(∏ i, V i) ≃ₗ[E] ∏ i, D_B(V i)` for finite `ι`.
* `Representation.periodComparisonPiDomainEquiv`:
  `B ⊗[E] D_B(∏ i, V i) ≃ₗ[B] ∏ i, B ⊗[E] D_B(V i)` for finite `ι`
  (with `Representation.periodComparisonPiDomainEquiv_tmul`).

## Main results

* `Representation.piRightHom_periodAction`, `Representation.mem_periodInvariants_pi_iff`:
  equivariance and componentwise characterization of period invariants for arbitrary `ι`.
* `Representation.periodComparison_apply_injective_of_pi`,
  `Representation.periodComparison_apply_surjective_of_pi`,
  `Representation.periodComparison_apply_bijective_of_pi`: descent of comparison injectivity,
  surjectivity, and bijectivity from an arbitrary product to each factor.
* `Representation.piRightHom_periodComparison_pi_apply`,
  `Representation.piRightHom_periodComparison_pi`,
  `Representation.piRight_comp_periodComparison_pi`: comparison compatibility for finite `ι`.
* `Representation.periodComparison_pi_injective_iff`,
  `Representation.periodComparison_pi_surjective_iff`,
  `Representation.periodComparison_pi_bijective_iff`: finite-product criteria for
  `periodComparison`.
* `Representation.finrank_periodInvariants_pi`: additivity of `Module.finrank E (D_B(-))`
  for finite free `D_B(V i)` over a commutative semiring `E` with `StrongRankCondition E`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsAdmissible.of_retraction`,
`New.Period.IsAdmissible.of_jointly_injective`), in the `Representation.periodInvariants` and
`Representation.periodComparison` framework.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

universe uB uV

variable {F G ι : Type*} (B : Type uB) {V : ι → Type uV} [Field F] [CommRing B] [Algebra F B]
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [Monoid G] [MulSemiringAction G B]
  [SMulCommClass G F B]

/-- `TensorProduct.piRightHom` intertwines the diagonal period action on a product representation
with the componentwise diagonal actions. -/
@[simp]
theorem piRightHom_periodAction (ρ : ∀ i, Representation F G (V i)) (g : G)
    (x : B ⊗[F] (∀ i, V i)) (i : ι) :
    TensorProduct.piRightHom F B B V ((Representation.pi ρ).periodAction B g x) i =
      (ρ i).periodAction B g (TensorProduct.piRightHom F B B V x i) := by
  let p : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  have hp (w : B ⊗[F] (∀ j, V j)) :
      TensorProduct.piRightHom F B B V w i = p.toLinearMap.baseChange B w := by
    induction w using TensorProduct.inductionOn with
    | tmul b v => rfl
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  rw [hp, hp, periodAction_baseChange p]

section Invariants

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass G E B]
  (ρ : ∀ i, Representation F G (V i))

/-- An element of `B ⊗[F] (∀ i, V i)` lies in `D_B(∏ i, V i)` iff each component under
`TensorProduct.piRightHom` lies in `D_B(V i)`. -/
theorem mem_periodInvariants_pi_iff {x : B ⊗[F] (∀ i, V i)} :
    x ∈ (Representation.pi ρ).periodInvariants B E ↔
      ∀ i, TensorProduct.piRightHom F B B V x i ∈ (ρ i).periodInvariants B E := by
  have hinj : Function.Injective (TensorProduct.piRightHom F B B V) :=
    TensorProduct.piRightHom_injective B
  simp only [mem_periodInvariants_iff]
  refine ⟨fun hx i g ↦ ?_, fun hx g ↦ hinj ?_⟩
  · simpa using congrArg (fun y ↦ TensorProduct.piRightHom F B B V y i) (hx g)
  · ext i; simpa using hx i g

/-- Injectivity of `periodComparison` descends from an arbitrary product `Representation.pi ρ`
to each factor `ρ i`. -/
theorem periodComparison_apply_injective_of_pi
    (hinj : Function.Injective ((Representation.pi ρ).periodComparison B E)) (i : ι) :
    Function.Injective ((ρ i).periodComparison B E) := by
  classical
  let r : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  let s : (ρ i).IntertwiningMap (Representation.pi ρ) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.single F V i) fun g v ↦ by
      ext j
      by_cases hij : j = i
      · subst hij; simp [pi_apply]
      · simp [pi_apply, Pi.single_eq_of_ne hij]
  have hrs : r.comp s = IntertwiningMap.id (ρ i) := by
    ext v
    exact Pi.single_eq_same i v
  exact periodComparison_injective_of_retract B E r s hrs hinj

/-- Surjectivity of `periodComparison` descends from an arbitrary product `Representation.pi ρ`
to each factor `ρ i`. -/
theorem periodComparison_apply_surjective_of_pi
    (hsurj : Function.Surjective ((Representation.pi ρ).periodComparison B E)) (i : ι) :
    Function.Surjective ((ρ i).periodComparison B E) := by
  classical
  let r : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  let s : (ρ i).IntertwiningMap (Representation.pi ρ) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.single F V i) fun g v ↦ by
      ext j
      by_cases hij : j = i
      · subst hij; simp [pi_apply]
      · simp [pi_apply, Pi.single_eq_of_ne hij]
  have hrs : r.comp s = IntertwiningMap.id (ρ i) := by
    ext v
    exact Pi.single_eq_same i v
  exact periodComparison_surjective_of_retract B E r s hrs hsurj

/-- Bijectivity (`B`-admissibility) of `periodComparison` descends from an arbitrary product
`Representation.pi ρ` to each factor `ρ i`. -/
theorem periodComparison_apply_bijective_of_pi
    (hbij : Function.Bijective ((Representation.pi ρ).periodComparison B E)) (i : ι) :
    Function.Bijective ((ρ i).periodComparison B E) :=
  ⟨periodComparison_apply_injective_of_pi B E ρ hbij.1 i,
    periodComparison_apply_surjective_of_pi B E ρ hbij.2 i⟩

section Finite

variable [Finite ι]

/-- For finite `ι`, the period invariants of `Representation.pi ρ` are `E`-linearly equivalent to
the product of the period invariants of the factors `ρ i`. -/
noncomputable def periodInvariantsPi :
    (Representation.pi ρ).periodInvariants B E ≃ₗ[E] ∀ i, (ρ i).periodInvariants B E :=
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι
  (LinearEquiv.ofSubmodules
    ((TensorProduct.piRight F B B V).restrictScalars E)
    ((Representation.pi ρ).periodInvariants B E)
    (Submodule.pi Set.univ fun i ↦ (ρ i).periodInvariants B E)
    (by
      ext y
      rw [Submodule.mem_map_equiv, mem_periodInvariants_pi_iff]
      simp [← TensorProduct.piRight_apply])).trans
    (Submodule.piEquiv fun i ↦ (ρ i).periodInvariants B E)

@[simp]
theorem periodInvariantsPi_apply (x : (Representation.pi ρ).periodInvariants B E) (i : ι) :
    (periodInvariantsPi B E ρ x i : B ⊗[F] V i) = TensorProduct.piRightHom F B B V x i := by
  let _ := Fintype.ofFinite ι; classical
  simp [periodInvariantsPi]

@[simp]
theorem periodInvariantsPi_symm_apply (y : ∀ i, (ρ i).periodInvariants B E) (i : ι) :
    TensorProduct.piRightHom F B B V ((periodInvariantsPi B E ρ).symm y) i = y i := by
  rw [← periodInvariantsPi_apply, LinearEquiv.apply_symm_apply]

/-- For finite `ι`, the domain `B ⊗[E] D_B(∏ i, V i)` of the product comparison map is `B`-linearly
equivalent to the product `∏ i, B ⊗[E] D_B(V i)` of the factor domains. -/
noncomputable def periodComparisonPiDomainEquiv :
    B ⊗[E] (Representation.pi ρ).periodInvariants B E ≃ₗ[B]
      ∀ i, B ⊗[E] (ρ i).periodInvariants B E :=
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι
  (AlgebraTensorModule.congr (LinearEquiv.refl B B) (periodInvariantsPi B E ρ)).trans
    (TensorProduct.piRight E B B (fun i ↦ (ρ i).periodInvariants B E))

@[simp]
theorem periodComparisonPiDomainEquiv_tmul (b : B)
    (x : (Representation.pi ρ).periodInvariants B E) (i : ι) :
    periodComparisonPiDomainEquiv B E ρ (b ⊗ₜ[E] x) i = b ⊗ₜ[E] periodInvariantsPi B E ρ x i := by
  let _ := Fintype.ofFinite ι; classical
  simp [periodComparisonPiDomainEquiv]

/-- Pointwise compatibility of `periodComparison` on a finite product with
`TensorProduct.piRightHom` and `periodComparisonPiDomainEquiv`. -/
@[simp]
theorem piRightHom_periodComparison_pi_apply
    (a : B ⊗[E] (Representation.pi ρ).periodInvariants B E) (i : ι) :
    TensorProduct.piRightHom F B B V ((Representation.pi ρ).periodComparison B E a) i =
      (ρ i).periodComparison B E (periodComparisonPiDomainEquiv B E ρ a i) := by
  let p : (Representation.pi ρ).IntertwiningMap (ρ i) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (LinearMap.proj i) fun g x ↦ pi_apply ρ g x i
  have hp (w : B ⊗[F] (∀ j, V j)) :
      TensorProduct.piRightHom F B B V w i = p.toLinearMap.baseChange B w := by
    induction w using TensorProduct.inductionOn with
    | tmul b v => rfl
    | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]
  have hdom : (periodInvariants.map B E p).baseChange B a =
      periodComparisonPiDomainEquiv B E ρ a i := by
    induction a using TensorProduct.inductionOn with
    | tmul b x =>
      simp only [LinearMap.baseChange_tmul, periodComparisonPiDomainEquiv_tmul]
      congr 1
      ext
      simp [periodInvariants.coe_map, hp]
    | add x y hx hy => simp [hx, hy]
  rw [hp, baseChange_periodComparison_apply B E p a, hdom]

/-- The comparison map for `Representation.pi ρ` commutes with `TensorProduct.piRightHom` and
`Representation.periodComparisonPiDomainEquiv`. -/
theorem piRightHom_periodComparison_pi :
    (TensorProduct.piRightHom F B B V).comp ((Representation.pi ρ).periodComparison B E) =
      (LinearMap.piMap fun i ↦ (ρ i).periodComparison B E).comp
        (periodComparisonPiDomainEquiv B E ρ).toLinearMap :=
  LinearMap.ext fun a ↦ funext fun i ↦ piRightHom_periodComparison_pi_apply B E ρ a i

/-- Function-level form of `piRightHom_periodComparison_pi`, expressing the product comparison map
in terms of `TensorProduct.piRight` and `Pi.map`. -/
theorem piRight_comp_periodComparison_pi [Fintype ι] [DecidableEq ι] :
    (TensorProduct.piRight F B B V) ∘ ((Representation.pi ρ).periodComparison B E) =
      (Pi.map fun i ↦ (ρ i).periodComparison B E) ∘ (periodComparisonPiDomainEquiv B E ρ) := by
  funext a i
  simpa only [Function.comp_apply, TensorProduct.piRight_apply, Pi.map_apply] using
    piRightHom_periodComparison_pi_apply B E ρ a i

/-- The comparison map for a finite product is injective iff each factor's comparison map is. -/
theorem periodComparison_pi_injective_iff :
    Function.Injective ((Representation.pi ρ).periodComparison B E) ↔
      ∀ i, Function.Injective ((ρ i).periodComparison B E) := by
  refine ⟨periodComparison_apply_injective_of_pi B E ρ, fun h ↦ ?_⟩
  let _ := Fintype.ofFinite ι; classical
  rw [← (TensorProduct.piRight F B B V).injective.of_comp_iff,
    piRight_comp_periodComparison_pi B E ρ,
    Function.Injective.of_comp_iff' _ (periodComparisonPiDomainEquiv B E ρ).bijective,
    Pi.map_injective]
  exact h

/-- The comparison map for a finite product is surjective iff each factor's comparison map is. -/
theorem periodComparison_pi_surjective_iff :
    Function.Surjective ((Representation.pi ρ).periodComparison B E) ↔
      ∀ i, Function.Surjective ((ρ i).periodComparison B E) := by
  refine ⟨periodComparison_apply_surjective_of_pi B E ρ, fun h ↦ ?_⟩
  let _ := Fintype.ofFinite ι; classical
  rw [← Function.Surjective.of_comp_iff' (TensorProduct.piRight F B B V).bijective,
    piRight_comp_periodComparison_pi B E ρ,
    Function.Surjective.of_comp_iff _ (periodComparisonPiDomainEquiv B E ρ).surjective]
  exact Pi.map_surjective.mpr h

/-- A finite product of representations is `B`-admissible (bijective comparison map) iff each
factor is. -/
theorem periodComparison_pi_bijective_iff :
    Function.Bijective ((Representation.pi ρ).periodComparison B E) ↔
      ∀ i, Function.Bijective ((ρ i).periodComparison B E) := by
  simp only [Function.Bijective, periodComparison_pi_injective_iff,
    periodComparison_pi_surjective_iff, forall_and]

end Finite

end Invariants

/-- Over a commutative semiring `E` of invariant scalars satisfying `StrongRankCondition E`, if
each `D_B(V i)` is finite and free over `E`, then
`Module.finrank E (D_B(∏ i, V i)) = ∑ i, Module.finrank E (D_B(V i))`. -/
theorem finrank_periodInvariants_pi [Fintype ι] {E : Type*} [CommSemiring E]
    [StrongRankCondition E] [Algebra E B] [SMulCommClass G E B]
    (ρ : ∀ i, Representation F G (V i)) [∀ i, Module.Free E ((ρ i).periodInvariants B E)]
    [∀ i, Module.Finite E ((ρ i).periodInvariants B E)] :
    Module.finrank E ((Representation.pi ρ).periodInvariants B E) =
      ∑ i, Module.finrank E ((ρ i).periodInvariants B E) := by
  rw [(periodInvariantsPi B E ρ).finrank_eq, Module.finrank_pi_fintype]

end Representation
