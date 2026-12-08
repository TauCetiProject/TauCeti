/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.EndomorphismComparison

/-!
# Scalar-tower cancellation and spanning criteria for period admissibility

For a scalar tower `R → F → B` (such as `ℤ_p → ℚ_p → B_max`) and an `R`-representation `ρ` of a
monoid `G` on `T`, `AlgebraTensorModule.cancelBaseChange R F B B T` identifies
`B ⊗[F] (F ⊗[R] T)` with `B ⊗[R] T` compatibly with Fontaine's diagonal `G`-action. This yields
an `E`-linear equivalence `periodInvariantsCancelBaseChange` between the period invariants of
`ρ.baseChange F` and `ρ`, and identifies injectivity, surjectivity, bijectivity of
`periodComparison`, and the `B`-spanning condition `Submodule.span B (periodInvariants B E) = ⊤`
between a lattice `T` and its rationalization `F ⊗[R] T`.

Combined with `EndomorphismComparison` and Fontaine's dimension criterion
(`periodComparison_bijective_iff`), this gives the `B`-spanning and `finrank` criteria for
`B₀`-admissibility of `V` (and of a lattice `T` with `(ρT.baseChange F).Equiv ρV`) under two-way
`G`-equivariant maps or a range-factoring endomorphism (`B_cris ↪ B_max` and Frobenius).

## Provenance

Original formalization with no external formal source; formalizes scalar-tower cancellation for
period invariants and the spanning and dimension criteria for admissibility (abstracting Caruso,
Theorem 4.3.6).

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* X. Caruso, *An introduction to p-adic period rings* (2019), Theorem 4.3.6.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

section CancelBaseChange

variable {R G T : Type*} (F B : Type*) [CommSemiring R] [CommSemiring F] [Algebra R F]
  [CommSemiring B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G F B]
  [AddCommMonoid T] [Module R T]

/-- `AlgebraTensorModule.cancelBaseChange R F B B T` intertwines the diagonal `G`-actions on
`B ⊗[F] (F ⊗[R] T)` and `B ⊗[R] T`. -/
theorem cancelBaseChange_periodAction (ρ : Representation R G T) (g : G)
    (x : B ⊗[F] (F ⊗[R] T)) :
    AlgebraTensorModule.cancelBaseChange R F B B T ((ρ.baseChange F).periodAction B g x) =
      ρ.periodAction B g (AlgebraTensorModule.cancelBaseChange R F B B T x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    induction y using TensorProduct.inductionOn with
    | tmul f t => simp [AlgebraTensorModule.cancelBaseChange_tmul, smul_comm g f b]
    | add y₁ y₂ hy₁ hy₂ => simp only [tmul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

/-- `(AlgebraTensorModule.cancelBaseChange R F B B T).symm` intertwines the diagonal `G`-actions
on `B ⊗[R] T` and `B ⊗[F] (F ⊗[R] T)`. -/
theorem cancelBaseChange_symm_periodAction (ρ : Representation R G T) (g : G) (x : B ⊗[R] T) :
    (AlgebraTensorModule.cancelBaseChange R F B B T).symm (ρ.periodAction B g x) =
      (ρ.baseChange F).periodAction B g
        ((AlgebraTensorModule.cancelBaseChange R F B B T).symm x) := by
  apply (AlgebraTensorModule.cancelBaseChange R F B B T).injective
  rw [LinearEquiv.apply_symm_apply, cancelBaseChange_periodAction, LinearEquiv.apply_symm_apply]

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass R E B] [SMulCommClass F E B]
  [SMulCommClass G E B]

/-- Scalar-tower cancellation induces an `E`-linear equivalence between the period invariants of
`ρ.baseChange F` and those of `ρ`. -/
def periodInvariantsCancelBaseChange (ρ : Representation R G T) :
    (ρ.baseChange F).periodInvariants B E ≃ₗ[E] ρ.periodInvariants B E where
  toFun x := ⟨AlgebraTensorModule.cancelBaseChange R F B B T x.val,
    ρ.mem_periodInvariants_iff.mpr fun g ↦ by
      rw [← cancelBaseChange_periodAction, (ρ.baseChange F).mem_periodInvariants_iff.mp x.prop g]⟩
  invFun y := ⟨(AlgebraTensorModule.cancelBaseChange R F B B T).symm y.val,
    (ρ.baseChange F).mem_periodInvariants_iff.mpr fun g ↦ by
      rw [← cancelBaseChange_symm_periodAction, ρ.mem_periodInvariants_iff.mp y.prop g]⟩
  left_inv x := Subtype.ext ((AlgebraTensorModule.cancelBaseChange R F B B T).symm_apply_apply _)
  right_inv y := Subtype.ext ((AlgebraTensorModule.cancelBaseChange R F B B T).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' e x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← algebraMap_smul B e, map_smul]

/-- Underlying value of `periodInvariantsCancelBaseChange`. -/
@[simp]
theorem coe_periodInvariantsCancelBaseChange (ρ : Representation R G T)
    (x : (ρ.baseChange F).periodInvariants B E) :
    (periodInvariantsCancelBaseChange F B E ρ x : B ⊗[R] T) =
      AlgebraTensorModule.cancelBaseChange R F B B T x.val := by rfl

/-- Underlying value of `(periodInvariantsCancelBaseChange F B E ρ).symm`. -/
@[simp]
theorem coe_periodInvariantsCancelBaseChange_symm (ρ : Representation R G T)
    (y : ρ.periodInvariants B E) :
    ((periodInvariantsCancelBaseChange F B E ρ).symm y : B ⊗[F] (F ⊗[R] T)) =
      (AlgebraTensorModule.cancelBaseChange R F B B T).symm y.val := by rfl

/-- Scalar-tower cancellation intertwines the comparison maps of `ρ.baseChange F` and `ρ`. -/
theorem periodComparison_cancelBaseChange_apply (ρ : Representation R G T)
    (z : B ⊗[E] (ρ.baseChange F).periodInvariants B E) :
    AlgebraTensorModule.cancelBaseChange R F B B T ((ρ.baseChange F).periodComparison B E z) =
      ρ.periodComparison B E (AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (periodInvariantsCancelBaseChange F B E ρ) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp
  | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]

/-- Injectivity of `periodComparison` is invariant under scalar-tower cancellation `R → F → B`. -/
theorem periodComparison_injective_baseChange_iff (ρ : Representation R G T) :
    Function.Injective ((ρ.baseChange F).periodComparison B E) ↔
      Function.Injective (ρ.periodComparison B E) := by
  have hcomp : ⇑(AlgebraTensorModule.cancelBaseChange R F B B T) ∘
        ⇑((ρ.baseChange F).periodComparison B E) =
      ⇑(ρ.periodComparison B E) ∘ ⇑(AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (periodInvariantsCancelBaseChange F B E ρ)) :=
    funext (periodComparison_cancelBaseChange_apply F B E ρ)
  rw [← (AlgebraTensorModule.cancelBaseChange R F B B T).injective.of_comp_iff, hcomp,
    Function.Injective.of_comp_iff' _ (AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (periodInvariantsCancelBaseChange F B E ρ)).bijective]

/-- Surjectivity of `periodComparison` is invariant under scalar-tower cancellation `R → F → B`. -/
theorem periodComparison_surjective_baseChange_iff (ρ : Representation R G T) :
    Function.Surjective ((ρ.baseChange F).periodComparison B E) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  have hcomp : ⇑(AlgebraTensorModule.cancelBaseChange R F B B T) ∘
        ⇑((ρ.baseChange F).periodComparison B E) =
      ⇑(ρ.periodComparison B E) ∘ ⇑(AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (periodInvariantsCancelBaseChange F B E ρ)) :=
    funext (periodComparison_cancelBaseChange_apply F B E ρ)
  rw [← Function.Surjective.of_comp_iff'
      (AlgebraTensorModule.cancelBaseChange R F B B T).bijective, hcomp,
    (AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (periodInvariantsCancelBaseChange F B E ρ)).surjective.of_comp_iff]

/-- Bijectivity of `periodComparison` is invariant under scalar-tower cancellation `R → F → B`. -/
theorem periodComparison_bijective_baseChange_iff (ρ : Representation R G T) :
    Function.Bijective ((ρ.baseChange F).periodComparison B E) ↔
      Function.Bijective (ρ.periodComparison B E) :=
  (periodComparison_injective_baseChange_iff F B E ρ).and
    (periodComparison_surjective_baseChange_iff F B E ρ)

/-- The `B`-spanning condition for period invariants is invariant under `R → F → B`. -/
theorem span_periodInvariants_baseChange_eq_top_iff (ρ : Representation R G T) :
    Submodule.span B ((ρ.baseChange F).periodInvariants B E : Set (B ⊗[F] (F ⊗[R] T))) = ⊤ ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ := by
  rw [← periodComparison_surjective_iff_span_eq_top, ← periodComparison_surjective_iff_span_eq_top,
    periodComparison_surjective_baseChange_iff]

end CancelBaseChange

section SpanCriterion

variable {F G B₀ B V : Type*} [Field F] [CommRing B₀] [Algebra F B₀] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] {E₀ : Type*} (E : Type*) [Field E₀] [Algebra E₀ B₀]
  [SMulCommClass F E₀ B₀] [CommSemiring E] [Algebra E B] [SMulCommClass F E B]

section TwoWay

variable [Monoid G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]
  (ι : B₀ →ₐ[F] B) (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
  (ψ : B →ₐ[F] B₀) (hψ : ∀ (g : G) (b : B), g • ψ b = ψ (g • b))
include hι h₀ hψ

/-- For regular `B₀` linked to `B` by two-way `G`-equivariant maps, `ρ.periodComparison B₀ E₀` is
bijective iff `ρ.periodInvariants B E` spans `B ⊗[F] V` over `B`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_algHom (ρ : Representation F G V) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[F] V)) = ⊤ :=
  (periodComparison_bijective_iff_surjective_of_algHom ρ ι hι E h₀ ψ hψ).trans
    (ρ.periodComparison_surjective_iff_span_eq_top B E)

/-- Lattice spanning criterion under two-way `G`-equivariant maps: if `(ρT.baseChange F).Equiv ρV`,
then `ρV.periodComparison B₀ E₀` is bijective iff `ρT.periodInvariants B E` spans `B ⊗[R] T`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_equiv_baseChange_of_algHom
    {R T : Type*} [CommSemiring R] [Algebra R F] [Algebra R B] [IsScalarTower R F B]
    [SMulCommClass G R B] [SMulCommClass R E B] [AddCommMonoid T] [Module R T]
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    Function.Bijective (ρV.periodComparison B₀ E₀) ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ := by
  rw [← periodComparison_bijective_iff_of_equiv B₀ E₀ e,
    periodComparison_bijective_iff_span_eq_top_of_algHom E ι hι h₀ ψ hψ,
    span_periodInvariants_baseChange_eq_top_iff F B E ρT]

end TwoWay

section RangeSubset

variable [Monoid G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]
  (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
  (hrange : Set.range φ ⊆ Set.range ι) (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
include hι_inj hι hφ hrange h₀

/-- For regular `B₀` with injective `G`-equivariant `ι : B₀ →ₐ[F] B` and `G`-equivariant
`φ : B →ₐ[F] B` satisfying `Set.range φ ⊆ Set.range ι` (such as `B_cris ↪ B_max` and Frobenius),
`ρ.periodComparison B₀ E₀` is bijective iff `ρ.periodInvariants B E` spans `B ⊗[F] V` over `B`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_range_subset (ρ : Representation F G V) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[F] V)) = ⊤ :=
  (periodComparison_bijective_iff_surjective_of_range_subset ι hι_inj hι φ hφ hrange ρ E₀ E
      h₀).trans (ρ.periodComparison_surjective_iff_span_eq_top B E)

/-- Lattice spanning criterion under a range-factoring endomorphism `φ : B →ₐ[F] B`: if
`(ρT.baseChange F).Equiv ρV`, then `ρV.periodComparison B₀ E₀` is bijective iff
`ρT.periodInvariants B E` spans `B ⊗[R] T` over `B`. -/
theorem periodComparison_bijective_iff_span_eq_top_of_equiv_baseChange_of_range_subset
    {R T : Type*} [CommSemiring R] [Algebra R F] [Algebra R B] [IsScalarTower R F B]
    [SMulCommClass G R B] [SMulCommClass R E B] [AddCommMonoid T] [Module R T]
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    Function.Bijective (ρV.periodComparison B₀ E₀) ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ := by
  rw [← periodComparison_bijective_iff_of_equiv B₀ E₀ e,
    periodComparison_bijective_iff_span_eq_top_of_range_subset E ι hι_inj hι φ hφ hrange h₀,
    span_periodInvariants_baseChange_eq_top_iff F B E ρT]

end RangeSubset

section Finrank

variable [Group G] [MulSemiringAction G B₀] [SMulCommClass G F B₀] [SMulCommClass G E₀ B₀]
  [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B] [FiniteDimensional F V]
  (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
  (hrange : Set.range φ ⊆ Set.range ι) (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀)
include hι_inj hι hφ hrange h₀

/-- Finite-dimensional spanning criterion under a range-factoring endomorphism `φ : B →ₐ[F] B`:
`dim_{E₀} D_{B₀}(V) = dim_F V` iff `ρ.periodInvariants B E` spans `B ⊗[F] V` over `B`. -/
theorem finrank_periodInvariants_eq_iff_span_eq_top_of_range_subset (ρ : Representation F G V) :
    finrank E₀ (ρ.periodInvariants B₀ E₀) = finrank F V ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[F] V)) = ⊤ :=
  (ρ.periodComparison_bijective_iff h₀).symm.trans
    (periodComparison_bijective_iff_span_eq_top_of_range_subset E ι hι_inj hι φ hφ hrange h₀ ρ)

/-- Finite-dimensional lattice spanning criterion under a range-factoring endomorphism
`φ : B →ₐ[F] B`: if `(ρT.baseChange F).Equiv ρV`, then `dim_{E₀} D_{B₀}(V) = dim_F V` iff
`ρT.periodInvariants B E` spans `B ⊗[R] T` over `B`. -/
theorem finrank_periodInvariants_eq_iff_span_eq_top_of_equiv_baseChange_of_range_subset
    {R T : Type*} [CommSemiring R] [Algebra R F] [Algebra R B] [IsScalarTower R F B]
    [SMulCommClass G R B] [SMulCommClass R E B] [AddCommMonoid T] [Module R T]
    {ρT : Representation R G T} {ρV : Representation F G V} (e : (ρT.baseChange F).Equiv ρV) :
    finrank E₀ (ρV.periodInvariants B₀ E₀) = finrank F V ↔
      Submodule.span B (ρT.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (ρV.periodComparison_bijective_iff h₀).symm.trans
    (periodComparison_bijective_iff_span_eq_top_of_equiv_baseChange_of_range_subset E ι hι_inj hι
      φ hφ hrange h₀ e)

end Finrank

end SpanCriterion

end Representation
