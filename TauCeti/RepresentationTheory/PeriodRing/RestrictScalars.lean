/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RepresentationTheory.PeriodRing.Dual
import TauCeti.RepresentationTheory.PeriodRing.Filter.Bilinear
import TauCeti.RepresentationTheory.PeriodRing.Subrepresentation

/-!
# Admissibility of representations with coefficients in an extension field

Fontaine's comparison map is defined for representations of `G` on vector spaces over the base
field `F` of the period ring `B`. In arithmetic one meets representations with coefficients in an
extension `K` of `F`, such as a finite extension or an algebraic closure of `ℚ_p`, and calls them
`B`-admissible if the underlying `F`-linear representation (`Representation.restrictScalars`) is.
The operations of linear algebra are then taken over `K`, and not over `F`. This file proves that
they preserve admissibility.

* The tensor product `V ⊗[K] W` is an equivariant quotient of `V ⊗[F] W`.
* If `V` is admissible and of finite dimension over `K`, some subrepresentation `W` of finite
  dimension over `F` spans it over `K`. The `K`-linear dual of `V` then embeds equivariantly into
  `Hom_F(W, K) = W* ⊗[F] K`, by restriction to `W`.

Subrepresentations, quotients and direct sums do not involve the field of coefficients.

## Main results

* `Representation.periodComparison_surjective_restrictScalars_tprod`: the comparison map of
  `V ⊗[K] W` is surjective if those of `V` and `W` are.
* `Representation.periodComparison_bijective_restrictScalars_dual`: over a regular period ring, the
  `K`-linear dual of an admissible representation is admissible.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), Exp. III.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Ch. 5.
-/

public section

open scoped TensorProduct

namespace Representation

/-- **Tensor products over the coefficient ring preserve admissibility.** If the comparison maps of
two `K`-linear representations, read over the base `F` of the period ring, are surjective, then so
is the comparison map of their tensor product over `K`. -/
theorem periodComparison_surjective_restrictScalars_tprod {F G : Type*} (B E : Type*)
    {K V W : Type*} [CommSemiring F] [Monoid G] [CommSemiring B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] [CommSemiring K] [Algebra F K]
    [AddCommMonoid V] [Module F V] [Module K V] [IsScalarTower F K V]
    [AddCommMonoid W] [Module F W] [Module K W] [IsScalarTower F K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (hρ : Function.Surjective ((ρ.restrictScalars F).periodComparison B E))
    (hσ : Function.Surjective ((σ.restrictScalars F).periodComparison B E)) :
    Function.Surjective (((ρ.tprod σ).restrictScalars F).periodComparison B E) := by
  -- The `B`-bilinear extension `β` of `(v, w) ↦ v ⊗ w` carries pairs of invariants to invariants.
  let Φ : V →ₗ[F] W →ₗ[F] V ⊗[K] W := (TensorProduct.mk K V W).restrictScalars₁₂ F F
  let β := (LinearMap.baseChangeHom F B W (V ⊗[K] W) ∘ₗ Φ).liftBaseChange B
  rw [periodComparison_surjective_iff_span_eq_top] at hρ hσ
  have hβ (x : B ⊗[F] V) (y : B ⊗[F] W) :
      β x y ∈ LinearMap.range (((ρ.tprod σ).restrictScalars F).periodComparison B E) := by
    have hxy := Submodule.apply_mem_map₂ β (hρ ▸ Submodule.mem_top (x := x))
      (hσ ▸ Submodule.mem_top (x := y))
    rw [Submodule.map₂_span_span] at hxy
    rw [range_periodComparison]
    refine Submodule.span_mono ?_ hxy
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine (mem_periodInvariants_iff _).2 fun g ↦
      (periodAction_liftBaseChange Φ (ρ₁ := ρ.restrictScalars F) (ρ₂ := σ.restrictScalars F)
        (fun _ _ _ ↦ by simp [Φ]) g x y).symm.trans ?_
    beta_reduce
    rw [(mem_periodInvariants_iff _).1 hx g, (mem_periodInvariants_iff _).1 hy g]
  refine LinearMap.surjective_of_one_tmul_mem_range _ fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul v w => simpa [β, Φ] using hβ (1 ⊗ₜ v) (1 ⊗ₜ w)
  | add x y hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy

/-- **Duals over the coefficient field preserve admissibility.** Let `B` be a regular period ring
over `F` and let `ρ` be a finite-dimensional representation over an extension field `K` of `F`. If
`ρ` is `B`-admissible, read over `F`, then so is its `K`-linear dual. The extension `K` of `F` may
have infinite degree. -/
theorem periodComparison_bijective_restrictScalars_dual {F G B E K V : Type*} [Field F] [Group G]
    [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [Field E]
    [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V] [FiniteDimensional K V]
    (h : TauCeti.IsRegularPeriodRing F E G B) {ρ : Representation K G V}
    (hρ : Function.Bijective ((ρ.restrictScalars F).periodComparison B E)) :
    Function.Bijective ((ρ.dual.restrictScalars F).periodComparison B E) := by
  have := h.isDomain
  -- A subrepresentation `W` over `F`, of finite dimension over `F` and spanning `V` over `K`.
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := V)
  obtain ⟨W, _, hsW⟩ := exists_finiteDimensional_subrepresentation_of_finset s fun v _ ↦
    isGFinite_of_periodComparison_surjective hρ.2 v
  have hW : Function.Bijective (W.toRepresentation.periodComparison B E) :=
    periodComparison_bijective_of_injective h hρ W.subtype W.subtype_injective
  have htensor : Function.Surjective
      ((W.toRepresentation.dual.tprod (trivial F G K)).periodComparison B E) := by
    rw [← periodComparisonFilter_surjective_top_iff]
    exact periodComparisonFilter_surjective_tprod B E ⊤
      ((periodComparisonFilter_surjective_top_iff _).2 (periodComparison_bijective_dual _ h hW).2)
      ((periodComparisonFilter_surjective_top_iff _).2 (periodComparison_surjective_trivial B E))
  -- The representation on `Hom_F(W, K) = W* ⊗[F] K` is admissible.
  have hhom : Function.Bijective
      ((W.toRepresentation.linHom (trivial F G K)).periodComparison B E) :=
    ⟨periodComparison_injective _ h, periodComparison_surjective_of_surjective B E
      (dualTensorHom F W.toSubmodule K)
      (fun g x ↦ LinearMap.congr_fun (dualTensorHom_comm W.toRepresentation (trivial F G K) g) x)
      (dualTensorHomEquiv F W.toSubmodule K).surjective htensor⟩
  -- The dual of `V` embeds into it by restriction.
  let T : Module.Dual K V →ₗ[F] W.toSubmodule →ₗ[F] K :=
    { toFun f := f.restrictScalars F ∘ₗ W.toSubmodule.subtype
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hT (f : Module.Dual K V) (w : W.toSubmodule) : T f w = f w := rfl
  refine periodComparison_bijective_of_injective h hhom
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ T fun g f ↦ ?_) fun f f' hff' ↦ ?_
  · ext w
    simp [hT, Module.Dual.transpose_apply]
  · exact LinearMap.ext_on hs fun v hv ↦ LinearMap.congr_fun hff' ⟨v, hsW v hv⟩

end Representation
