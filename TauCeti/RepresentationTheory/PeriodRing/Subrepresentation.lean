/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Flat.Basic

/-!
# Left exactness of period invariants and admissibility of subrepresentations

For a regular period ring `B` with field of invariants `E` (`TauCeti.IsRegularPeriodRing`),
Fontaine's functor `D_B(V) = (B ⊗[F] V)^G` (`Representation.periodInvariants`) is left exact on
`0 → V₁ → V₂ → V₃`. Combined with `dim_E D_B(V) ≤ dim_F V` and
`Representation.periodComparison_bijective_iff`, this yields closure of `B`-admissibility under
subrepresentations and exactness of `D_B` on short exact sequences of admissible representations.

## Main definitions and results

* `Representation.periodAction_baseChange`: base change commutes with `Representation.periodAction`.
* `Representation.periodInvariants.map`, `Representation.periodInvariants.coe_map`: functoriality
  of `D_B` along an equivariant `F`-linear map.
* `Representation.periodInvariants.map_injective`, `Representation.periodInvariants.exact`:
  `D_B` preserves injectivity and is left exact on `0 → V₁ → V₂ → V₃`.
* `Representation.finrank_range_periodInvariants_map_add`: rank-nullity identity for `D_B`.
* `Representation.periodComparison_bijective_of_injective`: subrepresentations of
  finite-dimensional `B`-admissible representations are `B`-admissible.
* `Representation.periodInvariants_map_surjective_of_bijective`: `D_B` is exact on short exact
  sequences `0 → V₁ → V₂ → V₃ → 0` with `V₂` finite-dimensional and `B`-admissible.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Section 5.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, Chapter 2.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsAdmissible.of_jointly_injective`).
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B : Type*) (E : Type*) {V₁ V₂ V₃ : Type*} [Field F] [CommRing B]
  [Algebra F B] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [AddCommGroup V₃] [Module F V₃]

section Monoid

variable [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
  {f : V₁ →ₗ[F] V₂} {g : V₂ →ₗ[F] V₃}

/-- Base change of an equivariant `F`-linear map commutes with the diagonal period action. -/
theorem periodAction_baseChange (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v)) (γ : G) (x : B ⊗[F] V₁) :
    ρ₂.periodAction B γ (f.baseChange B x) = f.baseChange B (ρ₁.periodAction B γ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [hf]
  | add x y hx hy => simp [hx, hy]

variable [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- An equivariant `F`-linear map `f : V₁ →ₗ[F] V₂` induces an `E`-linear map on period invariants
`D_B(V₁) →ₗ[E] D_B(V₂)` by restricting `f.baseChange B`. -/
def periodInvariants.map (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v)) :
    ρ₁.periodInvariants B E →ₗ[E] ρ₂.periodInvariants B E where
  toFun x := ⟨f.baseChange B x, (mem_periodInvariants_iff ρ₂).mpr fun γ ↦ by
    rw [periodAction_baseChange B hf, (mem_periodInvariants_iff ρ₁).mp x.prop γ]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' e _ := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← algebraMap_smul B e, map_smul])

variable {B E} in
@[simp]
theorem periodInvariants.coe_map (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v))
    (x : ρ₁.periodInvariants B E) :
    (periodInvariants.map B E hf x : B ⊗[F] V₂) = f.baseChange B x := by rfl

/-- `D_B` preserves injectivity of equivariant linear maps. -/
theorem periodInvariants.map_injective (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v))
    (hinj : Function.Injective f) :
    Function.Injective (periodInvariants.map B E hf) := fun _ _ hxy ↦
  Subtype.ext <| Module.Flat.lTensor_preserves_injective_linearMap f hinj (congrArg Subtype.val hxy)

/-- `D_B` is left exact: if `f : V₁ → V₂` is injective and `range f = ker g`, then
`range (D_B f) = ker (D_B g)`. -/
theorem periodInvariants.exact (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v))
    (hg : ∀ γ v, g (ρ₂ γ v) = ρ₃ γ (g v)) (hf_inj : Function.Injective f)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (periodInvariants.map B E hf) =
      LinearMap.ker (periodInvariants.map B E hg) := by
  have hbase_inj : Function.Injective (f.baseChange B) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
  have hbase_exact : Function.Exact (f.baseChange B) (g.baseChange B) :=
    Module.Flat.lTensor_exact B (LinearMap.exact_iff.mpr hfg.symm)
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff, periodInvariants.coe_map,
    ZeroMemClass.coe_zero]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ hbase_exact.apply_apply_eq_zero y, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (hbase_exact x).mp hx
  refine ⟨⟨y, (mem_periodInvariants_iff ρ₁).mpr fun γ ↦ hbase_inj ?_⟩, hy⟩
  rw [← periodAction_baseChange B hf, hy, (mem_periodInvariants_iff ρ₂).mp x.prop γ]

end Monoid

section Group

variable {B E} [Group G] [MulSemiringAction G B] [SMulCommClass G F B]
  [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂} {ρ₃ : Representation F G V₃}
  {f : V₁ →ₗ[F] V₂} {g : V₂ →ₗ[F] V₃}

/-- Rank-nullity identity for `D_B` along an exact sequence `0 → V₁ → V₂ → V₃` with `V₂`
finite-dimensional over a regular period ring. -/
theorem finrank_range_periodInvariants_map_add [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B) (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v))
    (hg : ∀ γ v, g (ρ₂ γ v) = ρ₃ γ (g v)) (hf_inj : Function.Injective f)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    finrank E (LinearMap.range (periodInvariants.map B E hg)) +
      finrank E (ρ₁.periodInvariants B E) = finrank E (ρ₂.periodInvariants B E) := by
  have := ρ₂.finiteDimensional_periodInvariants h
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := E) (V := ρ₂.periodInvariants B E)
    (V₂ := ρ₃.periodInvariants B E) (periodInvariants.map B E hg)
  rwa [← periodInvariants.exact B E hf hg hf_inj hfg,
    LinearMap.finrank_range_of_inj (periodInvariants.map_injective B E hf hf_inj)] at h1

/-- Every representation embedding equivariantly into a finite-dimensional `B`-admissible
representation is `B`-admissible. -/
theorem periodComparison_bijective_of_injective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B) (h₂ : Function.Bijective (ρ₂.periodComparison B E))
    (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v)) (hf_inj : Function.Injective f) :
    Function.Bijective (ρ₁.periodComparison B E) := by
  have := FiniteDimensional.of_injective f hf_inj
  let W : Submodule F V₂ := LinearMap.range f
  let ρ₃ : Representation F G (V₂ ⧸ W) :=
    { toFun γ := Submodule.mapQ W W (ρ₂ γ) (by rintro _ ⟨v, rfl⟩; exact ⟨ρ₁ γ v, hf γ v⟩)
      map_one' := by ext v; simp
      map_mul' γ₁ γ₂ := by ext v; simp [map_mul] }
  have hq : ∀ γ v, W.mkQ (ρ₂ γ v) = ρ₃ γ (W.mkQ v) := fun _ _ ↦ rfl
  have := ρ₃.finiteDimensional_periodInvariants h
  have := finrank_range_periodInvariants_map_add h hf hq hf_inj (Submodule.ker_mkQ W).symm
  have := Submodule.finrank_le (LinearMap.range (periodInvariants.map B E hq))
  have := ρ₁.finrank_periodInvariants_le h; have := ρ₃.finrank_periodInvariants_le h
  have := (ρ₂.periodComparison_bijective_iff h).mp h₂
  have hdim := LinearMap.finrank_range_add_finrank_ker W.mkQ
  rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective W), finrank_top, Submodule.ker_mkQ,
    LinearMap.finrank_range_of_inj hf_inj] at hdim
  exact (ρ₁.periodComparison_bijective_iff h).mpr (by omega)

/-- In a short exact sequence `0 → V₁ → V₂ → V₃ → 0` with `V₂` finite-dimensional and
`B`-admissible, the induced map `D_B(V₂) → D_B(V₃)` is surjective. -/
theorem periodInvariants_map_surjective_of_bijective [FiniteDimensional F V₂]
    (h : TauCeti.IsRegularPeriodRing F E G B) (h₂ : Function.Bijective (ρ₂.periodComparison B E))
    (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v)) (hg : ∀ γ v, g (ρ₂ γ v) = ρ₃ γ (g v))
    (hf_inj : Function.Injective f) (hfg : LinearMap.range f = LinearMap.ker g)
    (hg_surj : Function.Surjective g) :
    Function.Surjective (periodInvariants.map B E hg) := by
  have := FiniteDimensional.of_injective f hf_inj; have := FiniteDimensional.of_surjective g hg_surj
  have := ρ₃.finiteDimensional_periodInvariants h
  have := finrank_range_periodInvariants_map_add h hf hg hf_inj hfg
  have := Submodule.finrank_le (LinearMap.range (periodInvariants.map B E hg))
  have := ρ₁.finrank_periodInvariants_le h; have := ρ₃.finrank_periodInvariants_le h
  have := (ρ₂.periodComparison_bijective_iff h).mp h₂
  have hdim := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, ← hfg,
    LinearMap.finrank_range_of_inj hf_inj] at hdim
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (K := E)
    (V := ρ₃.periodInvariants B E) (by omega))

end Group

end Representation
