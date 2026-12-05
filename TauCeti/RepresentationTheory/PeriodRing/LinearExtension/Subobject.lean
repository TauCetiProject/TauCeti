/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing

/-!
# Descent of annihilating polynomials and eventual triviality of linear extensions

Building on `TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic`, we prove descent of
annihilating polynomials for `ρ.periodLinearExt B E hbij T` along jointly injective families of
intertwining maps, and prove a filter-eventual triviality criterion when `B ⊗[F] V` is finitely
generated over `B`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII; O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsKilledBy.of_jointly_injective`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`).
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G B E V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- **Descent of annihilating polynomials along a jointly injective family of intertwining maps.**
If `f : ∀ i : κ, ρ.IntertwiningMap (τ i)` is jointly injective over `F`, each base-changed map
intertwines `T` with `T_τ i` on `D_B` and `c` with `c_τ i` along `φ`, and `Q.map φ` annihilates
`(τ i).periodLinearExt B E (hbij_τ i) (T_τ i)` for every `i`, then `Q` annihilates
`ρ.periodLinearExt B E hbij T`. -/
theorem eval₂_periodLinearExt_eq_zero_of_jointly_injective {κ R R' : Type*} {S : κ → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module F (S i)] [Semiring R] [Semiring R']
    {ρ : Representation F G V} {τ : ∀ i, Representation F G (S i)}
    (hbij : Function.Bijective (ρ.periodComparison B E))
    (hbij_τ : ∀ i, Function.Bijective ((τ i).periodComparison B E))
    (f : ∀ i, ρ.IntertwiningMap (τ i))
    (hinj : ∀ v : V, (∀ i, f i v = 0) → v = 0)
    {T : Module.End E (ρ.periodInvariants B E)}
    {T_τ : ∀ i, Module.End E ((τ i).periodInvariants B E)}
    (hT : ∀ i (x : ρ.periodInvariants B E),
      (f i).toLinearMap.baseChange B (T x) = T_τ i (periodInvariants.map B E (f i) x))
    {φ : R →+* R'} {c : R →+* Module.End B (B ⊗[F] V)}
    {c_τ : ∀ i, R' →+* Module.End B (B ⊗[F] S i)}
    (hc : ∀ i (r : R), (f i).toLinearMap.baseChange B ∘ₗ c r =
      c_τ i (φ r) ∘ₗ (f i).toLinearMap.baseChange B)
    {Q : Polynomial R}
    (hQ : ∀ i, Polynomial.eval₂ (c_τ i) ((τ i).periodLinearExt B E (hbij_τ i) (T_τ i))
      (Q.map φ) = 0) :
    Polynomial.eval₂ c (ρ.periodLinearExt B E hbij T) Q = 0 := by
  refine LinearMap.ext fun y ↦ (_root_.TensorProduct.comm F B V).injective ?_
  set w := Polynomial.eval₂ c (ρ.periodLinearExt B E hbij T) Q y
  rw [LinearMap.zero_apply, map_zero]
  refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun ψ ↦ ?_
  rw [map_zero]
  refine hinj _ fun i ↦ ?_
  have hcomm := ρ.comp_eval₂_periodLinearExt hbij (hbij_τ i)
    (periodInvariants.baseChange_mem (f i))
    (fun z ↦ (hT i z).trans <|
      congrArg (fun u ↦ (T_τ i u : B ⊗[F] S i)) (Subtype.ext (periodInvariants.coe_map (f i) z)))
    (hc i) Q
  have hi : (f i).toLinearMap.rTensor B (_root_.TensorProduct.comm F B V w) = 0 := by
    have hswap : (f i).toLinearMap.rTensor B ∘ₗ (_root_.TensorProduct.comm F B V).toLinearMap =
        (_root_.TensorProduct.comm F B (S i)).toLinearMap ∘ₗ
          ((f i).toLinearMap.baseChange B).restrictScalars F := by
      ext b v
      simp [LinearMap.baseChange_tmul]
    simpa [w, hQ i] using (LinearMap.congr_fun hswap w).trans
      (congrArg (_root_.TensorProduct.comm F B (S i)) (LinearMap.congr_fun hcomm y))
  simpa only [← LinearMap.rTensor_def, hi, map_zero, LinearMap.comp_id,
    IntertwiningMap.coe_toLinearMap] using
    (LinearMap.tensorComponent_map ψ (f i).toLinearMap LinearMap.id
      (_root_.TensorProduct.comm F B V w)).symm

/-- **Eventual triviality of linear extensions on finitely generated base-changed representations.**
If `B ⊗[F] V` is finitely generated over `B`, `ρ.periodComparison B E` is bijective, and every
element of `D_B(V)` is eventually fixed by `A i : B ⊗[F] V → B ⊗[F] V` along a filter `ℱ`, then
eventually every `T : End E (D_B(V))` agreeing with `A i` on `D_B(V)` has `B`-linear extension
`1`. -/
theorem eventually_periodLinearExt_eq_one [Module.Finite B (B ⊗[F] V)] {ι : Type*} {ℱ : Filter ι}
    {ρ : Representation F G V} (hbij : Function.Bijective (ρ.periodComparison B E))
    (A : ι → B ⊗[F] V → B ⊗[F] V)
    (hfix : ∀ x : ρ.periodInvariants B E, ∀ᶠ i in ℱ, A i x = x) :
    ∀ᶠ i in ℱ, ∀ T : Module.End E (ρ.periodInvariants B E),
      (∀ x : ρ.periodInvariants B E, (T x : B ⊗[F] V) = A i x) →
        ρ.periodLinearExt B E hbij T = 1 := by
  have hspan : Submodule.span B
      (Set.range (Subtype.val : ρ.periodInvariants B E → B ⊗[F] V)) = ⊤ := by
    simpa using span_rTensor_periodInvariants_eq_top E ρ (AlgHom.id F B) hbij.surjective
  have hfg :
      (Submodule.span B (Set.range (Subtype.val : ρ.periodInvariants B E → B ⊗[F] V))).FG := by
    rw [hspan]
    exact Module.Finite.fg_top
  obtain ⟨s, hs_sub, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  rw [hspan] at hs
  have hfix_s : ∀ᶠ i in ℱ, ∀ y ∈ s, A i y = y := s.eventually_all.mpr fun y hy ↦ by
    obtain ⟨x, rfl⟩ := hs_sub hy
    exact hfix x
  filter_upwards [hfix_s] with i hi T hT
  refine LinearMap.ext_on hs.symm fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hs_sub hy
  rw [one_apply_eq_self, ρ.periodLinearExt_apply_coe, hT x, hi _ hy]

end Representation
