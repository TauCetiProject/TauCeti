/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Character
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import TauCeti.Topology.Algebra.PontryaginDual.Exact
import TauCeti.Topology.Algebra.PontryaginDual.Padic

/-!
# Rank of products of p-adic integers

The continuous mod-`p` characters recover the number of coordinates even for infinite products.
Burnside's basis theorem gives a rank bound for continuous surjective group homomorphisms.
For continuous injective group homomorphisms we extend circle characters, since a mod-`p`
character need not extend from a subgroup.
-/

public section

open Multiplicative TauCeti Cardinal

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {κ : Type v}

namespace ContinuousMonoidHom

variable (f : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (κ → ℤ_[p]))

private noncomputable def productLinearMap : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (κ → ℤ_[p]) :=
  let g := ContinuousAddMonoidHom.toMultiplicative.symm f
  (g.toAddMonoidHom.toPadicIntLinearMap p g.continuous).toLinearMap

private theorem coe_productLinearMap :
    ⇑(productLinearMap f) = Multiplicative.toAdd ∘ f ∘ Multiplicative.ofAdd := by
  funext x
  simp only [productLinearMap, ContinuousLinearMap.coe_coe,
    AddMonoidHom.coe_toPadicIntLinearMap, ContinuousAddMonoidHom.coe_toAddMonoidHom,
    Function.comp_apply]
  exact ContinuousAddMonoidHom.toMultiplicative_symm_apply_apply f x

private theorem productLinearMap_injective_iff :
    Function.Injective (productLinearMap f) ↔ Function.Injective f := by
  rw [coe_productLinearMap, Equiv.comp_injective, Equiv.injective_comp]

/-- For a continuous injective group homomorphism between products of p-adic integers,
the source has at most as many coordinates as the target, for arbitrary index types. -/
theorem lift_cardinalMk_le_of_injective_padicIntPi (hf : Function.Injective f) :
    Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{u} (Cardinal.mk κ) := by
  cases finite_or_infinite κ with
  | inl h =>
    -- The full dual is already infinite in rank one. Use linear independence over ℤ_[p].
    classical
    have hl := (productLinearMap_injective_iff f).mpr hf
    let := Fintype.ofFinite κ
    have hi := (Pi.linearIndependent_single_one ι ℤ_[p]).map' _ (LinearMap.ker_eq_bot.mpr hl)
    simpa [rank_fun', Cardinal.mk_fintype] using hi.cardinal_lift_le_rank
  | inr h =>
    cases finite_or_infinite ι with
    | inl hι =>
      exact (lift_lt_aleph0.mpr (mk_lt_aleph0 ι)).le.trans
        (aleph0_le_lift.mpr (aleph0_le_mk κ))
    | inr hι =>
      -- Every character of the domain extends along the closed embedding.
      have he := (f.continuous.isClosedEmbedding hf).isInducing
      have hs := he.pontryaginDualMap_surjective (f := f)
      simpa using lift_mk_le_lift_mk_of_surjective hs

/-- A continuous surjective group homomorphism between products of p-adic integers can only
decrease the number of coordinates. -/
theorem lift_cardinalMk_le_of_surjective_padicIntPi {q : ℕ} [Fact q.Prime]
    (f : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (κ → ℤ_[q]))
    (hf : Function.Surjective f) :
    Cardinal.lift.{u} (Cardinal.mk κ) ≤ Cardinal.lift.{v} (Cardinal.mk ι) := by
  simpa using lift_topologicalGeneratorRank_le_of_surjective f.toMonoidHom f.continuous hf

/-- A continuous surjective group homomorphism between finite powers of the additive group of p-adic
integers of equal rank is injective. -/
theorem injective_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f)
    (h : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ)) :
    Function.Injective f := by
  obtain ⟨σ⟩ := Cardinal.lift_mk_eq'.mp h
  have : Finite κ := Finite.of_equiv ι σ
  let e := LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] σ.symm
  have hs : Function.Surjective (productLinearMap f) := by
    rwa [coe_productLinearMap, Equiv.comp_surjective, Equiv.surjective_comp]
  exact (productLinearMap_injective_iff f).mp
    (OrzechProperty.injective_of_surjective_of_injective e.toLinearMap _ e.injective hs)

end ContinuousMonoidHom
