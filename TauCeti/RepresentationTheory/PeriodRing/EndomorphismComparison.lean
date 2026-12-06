/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Period comparison and invariant bijectivity via a range-factoring endomorphism

Given an injective `G`-equivariant `F`-algebra map `ι : B₀ →ₐ[F] B` and a `G`-equivariant
`φ : B →ₐ[F] B` with `Set.range φ ⊆ Set.range ι` (such as `B_cris ↪ B_max` and Frobenius):
* Surjectivity of `periodComparison` transfers both ways with no finiteness, continuity, or
  injectivity of `φ`; for regular `B₀`, bijectivity for `B₀` equals surjectivity for `B`.
* When `E₀` is a field, `ι` is `E₀`-linear, `φ` is injective and `σ`-semilinear over
  `σ : E₀ ≃+* E₀`, and `ρ.periodInvariants B₀ E₀` is finite-dimensional over `E₀`, `ι ⊗ id`
  maps `ρ.periodInvariants B₀ E₀` bijectively onto `ρ.periodInvariants B E₀`.

## Provenance
Original formalization with no external formal source; written directly in Tau Ceti's
`Representation.periodInvariants` and `Representation.periodComparison` framework.

## References
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

open Module TensorProduct
open scoped TensorProduct
namespace Representation

variable {F G B₀ B V : Type*} [Field F] [Monoid G]
  [CommRing B₀] [Algebra F B₀] [MulSemiringAction G B₀] [SMulCommClass G F B₀]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

section RangeSubset
variable (ρ : Representation F G V) (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
  (hrange : Set.range φ ⊆ Set.range ι)
include hι_inj hι hφ hrange

/-- Surjectivity of `periodComparison` is equivalent for `B₀` and `B` whenever an injective
`G`-equivariant `ι : B₀ →ₐ[F] B` has `Set.range φ ⊆ Set.range ι` for a `G`-equivariant
`φ : B →ₐ[F] B` (no finiteness, continuity, or injectivity of `φ` assumed). -/
theorem periodComparison_surjective_iff_of_range_subset (E₀ E : Type*) [CommSemiring E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] :
    Function.Surjective (ρ.periodComparison B₀ E₀) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  let ψ : B →ₐ[F] B₀ := ((AlgEquiv.ofInjective ι hι_inj).symm : ι.range →ₐ[F] B₀).comp
    (φ.codRestrict ι.range fun b ↦ hrange ⟨b, rfl⟩)
  have hιψ (b : B) : ι (ψ b) = φ b :=
    (AlgEquiv.ofInjective_apply (f := ι) hι_inj _).symm.trans <| congrArg Subtype.val <|
      (AlgEquiv.ofInjective ι hι_inj).apply_symm_apply
        (φ.codRestrict ι.range (fun b ↦ hrange ⟨b, rfl⟩) b)
  have hψ (g : G) (b : B) : g • ψ b = ψ (g • b) := hι_inj (by rw [← hι, hιψ, hιψ, hφ])
  exact ⟨periodComparison_surjective_of_algHom ρ ι hι E₀ E,
    periodComparison_surjective_of_algHom ρ ψ hψ E E₀⟩

/-- For regular `B₀`, bijectivity of `ρ.periodComparison B₀ E₀` is equivalent to surjectivity of
`ρ.periodComparison B E` under a range-factoring endomorphism `φ`. -/
theorem periodComparison_bijective_iff_surjective_of_range_subset (E₀ E : Type*) [Field E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔ Function.Surjective (ρ.periodComparison B E) :=
  ⟨fun h ↦ (periodComparison_surjective_iff_of_range_subset ρ ι hι_inj hι φ hφ hrange E₀ E).mp
      h.surjective,
    fun h ↦ ⟨ρ.periodComparison_injective h₀,
      (periodComparison_surjective_iff_of_range_subset ρ ι hι_inj hι φ hφ hrange E₀ E).mpr h⟩⟩

/-- For regular `B₀` and `B`, admissibility is equivalent under a range-factoring `φ`. -/
theorem periodComparison_bijective_iff_of_range_subset (E₀ E : Type*) [Field E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀) (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔ Function.Bijective (ρ.periodComparison B E) :=
  (periodComparison_bijective_iff_surjective_of_range_subset ρ ι hι_inj hι φ hφ hrange
      E₀ E h₀).trans ⟨fun hs ↦ ⟨ρ.periodComparison_injective h, hs⟩, fun hb ↦ hb.surjective⟩

end RangeSubset

section InvariantsBijective
variable (E₀ : Type*) [Field E₀]
  [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
  [Algebra E₀ B] [SMulCommClass F E₀ B] [SMulCommClass G E₀ B]
  (ρ : Representation F G V) [Module.Finite E₀ (ρ.periodInvariants B₀ E₀)]
  (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (hιE : ∀ e : E₀, ι (algebraMap E₀ B₀ e) = algebraMap E₀ B e) (σ : E₀ ≃+* E₀)
include hι_inj hιE

/-- If `ι : B₀ →ₐ[F] B` is injective, `G`-equivariant, and `E₀`-linear, `ψ : B →ₐ[F] B₀` is
injective, `G`-equivariant, and `σ`-semilinear over `σ : E₀ ≃+* E₀`, and `ρ.periodInvariants B₀ E₀`
is finite-dimensional over `E₀`, then `ι ⊗ id` maps `ρ.periodInvariants B₀ E₀` bijectively onto
`ρ.periodInvariants B E₀`. -/
theorem rTensor_periodInvariants_bijective_of_algHom_semilinear (ψ : B →ₐ[F] B₀)
    (hψ_inj : Function.Injective ψ) (hψ : ∀ (g : G) (b : B), g • ψ b = ψ (g • b))
    (hψσ : ∀ e : E₀, ψ (algebraMap E₀ B e) = algebraMap E₀ B₀ (σ e)) :
    Function.Bijective (fun x : ρ.periodInvariants B₀ E₀ ↦
      (⟨ι.toLinearMap.rTensor V x.val,
        rTensor_mem_periodInvariants ρ ι hι E₀ E₀ x.prop⟩ : ρ.periodInvariants B E₀)) := by
  let f : ρ.periodInvariants B₀ E₀ →ₗ[E₀] ρ.periodInvariants B E₀ :=
    { toFun := fun x ↦ ⟨ι.toLinearMap.rTensor V x.val,
        rTensor_mem_periodInvariants ρ ι hι E₀ E₀ x.prop⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun e x ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
        rw [← algebraMap_smul B₀ e, ← algebraMap_smul B e,
          AlgHom.rTensor_toLinearMap_apply_smul, hιE] }
  let g : ρ.periodInvariants B E₀ →+ ρ.periodInvariants B₀ E₀ :=
    { toFun := fun x ↦ ⟨ψ.toLinearMap.rTensor V x.val,
        rTensor_mem_periodInvariants ρ ψ hψ E₀ E₀ x.prop⟩
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hg_smul (e : E₀) (x : ρ.periodInvariants B E₀) : g (σ.symm e • x) = e • g x :=
    Subtype.ext <| by
      simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Submodule.coe_smul_of_tower]
      rw [← algebraMap_smul B (σ.symm e), ← algebraMap_smul B₀ e,
        AlgHom.rTensor_toLinearMap_apply_smul, hψσ, σ.apply_symm_apply]
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext <|
    Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj (congrArg Subtype.val h)
  have hg_inj : Function.Injective g := fun _ _ h ↦ Subtype.ext <|
    Module.Flat.rTensor_preserves_injective_linearMap ψ.toLinearMap hψ_inj (congrArg Subtype.val h)
  have hbij : ∀ {M : Type _} {N : Type _} [AddCommGroup M] [Module E₀ M] [Module.Finite E₀ M]
      [AddCommGroup N] [Module E₀ N] (f' : M →ₗ[E₀] N) (g' : N →+ M),
      Function.Injective f' → Function.Injective g' →
      (∀ (e : E₀) (x : N), g' (σ.symm e • x) = e • g' x) → Function.Bijective f' := by
    intro M N _ _ _ _ _ f' g' hf' hg' hg_s
    have hrank := lift_rank_le_of_injective_injectiveₛ σ.symm g' σ.symm.injective hg' hg_s
    have hlt₀ : Cardinal.lift (Module.rank E₀ M) < Cardinal.aleph0 :=
      Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 E₀ M)
    let b := Module.Basis.ofVectorSpace E₀ N
    have : Finite (Module.Basis.ofVectorSpaceIndex E₀ N) :=
      b.finite_index_of_rank_lt_aleph0 (Cardinal.lift_lt_aleph0.mp (hrank.trans_lt hlt₀))
    have : Module.Finite E₀ N := Module.Finite.of_basis b
    have hle₂ : Module.finrank E₀ N ≤ Module.finrank E₀ M := by
      simpa only [Module.finrank, Cardinal.toNat_lift] using Cardinal.toNat_le_toNat hrank hlt₀
    have hfin_eq : Module.finrank E₀ (LinearMap.range f') = Module.finrank E₀ N :=
      (LinearMap.finrank_range_of_inj hf').trans
        (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf') hle₂)
    exact ⟨hf', LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hfin_eq)⟩
  exact hbij (M := ρ.periodInvariants B₀ E₀) (N := ρ.periodInvariants B E₀)
    f g hf_inj hg_inj hg_smul

/-- Range-factoring form of `rTensor_periodInvariants_bijective_of_algHom_semilinear`: an
injective `G`-equivariant `σ`-semilinear endomorphism `φ : B →ₐ[F] B` with
`Set.range φ ⊆ Set.range ι` induces bijectivity of `ι ⊗ id` on `periodInvariants`. -/
theorem rTensor_periodInvariants_bijective_of_range_subset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) :
    Function.Bijective (fun x : ρ.periodInvariants B₀ E₀ ↦
      (⟨ι.toLinearMap.rTensor V x.val,
        rTensor_mem_periodInvariants ρ ι hι E₀ E₀ x.prop⟩ : ρ.periodInvariants B E₀)) := by
  let ψ : B →ₐ[F] B₀ := ((AlgEquiv.ofInjective ι hι_inj).symm : ι.range →ₐ[F] B₀).comp
    (φ.codRestrict ι.range fun b ↦ hrange ⟨b, rfl⟩)
  have hιψ (b : B) : ι (ψ b) = φ b :=
    (AlgEquiv.ofInjective_apply (f := ι) hι_inj _).symm.trans <| congrArg Subtype.val <|
      (AlgEquiv.ofInjective ι hι_inj).apply_symm_apply
        (φ.codRestrict ι.range (fun b ↦ hrange ⟨b, rfl⟩) b)
  exact rTensor_periodInvariants_bijective_of_algHom_semilinear E₀ ρ ι hι_inj hι hιE σ ψ
    (fun _ _ h ↦ hφ_inj (by rw [← hιψ, ← hιψ, h]))
    (fun g b ↦ hι_inj (by rw [← hι, hιψ, hιψ, hφ]))
    (fun e ↦ hι_inj (by rw [hιψ, hφσ, hιE]))

end InvariantsBijective

end Representation
