/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual

/-!
# Whittaker functionals of `GLₙ` over a nonarchimedean local field

Let `F` be a nonarchimedean local field and `ρ` a representation of `GLₙ₊₁(F)`. This file proves two
facts about the Whittaker functionals and Whittaker functions of `ρ`.

* They depend on the additive character only through a diagonal translation. Every nontrivial
  continuous additive character of `F` is `x ↦ ψ (c x)` for a fixed one `ψ` and some `c ≠ 0`. So the
  dimension of the space of Whittaker functionals, and whether `ρ` is generic, are the same for all
  of them.
* If `ρ` is smooth, a Whittaker function `W` vanishes at `diag(t₀, …, tₙ)` as soon as one of the
  ratios `tᵢ / tᵢ₊₁` is large. The reason is that `W` is invariant on the right under
  `1 + x Eᵢ,ᵢ₊₁` for small `x`, and moving this matrix to the left multiplies `W` by
  `ψ (x tᵢ / tᵢ₊₁)`. For topological rings this is
  `Representation.exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero`. The bound is used for the
  convergence of integrals of Whittaker functions over the diagonal torus.

## Main results

* `Representation.exists_whittakerFunctionals_equiv_of_continuous`,
  `Representation.rank_whittakerFunctionals_eq_of_continuous`,
  `Representation.isWhittakerGeneric_iff_of_continuous`: independence of the additive character.
* `Representation.exists_valuation_div_le_of_whittakerMap_diagonal_ne_zero`: the bound for the
  ratios `tᵢ / tᵢ₊₁` over a field with a valuative topology.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 4 and 6.
-/

public section

open Matrix Module TauCeti ValuativeRel

namespace Representation

/-! ### Independence of the additive character -/

section Independence

variable {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (ρ : Representation ℂ (GL (Fin (n + 1)) F) V) {ψ ψ' : AddChar F Circle}

/-- **The Whittaker functionals for two nontrivial continuous additive characters of a
nonarchimedean local field correspond under a diagonal translation** `ℓ ↦ ℓ ∘ ρ(t)`, with
`t = diag(cⁿ, …, c, 1)` for the scalar `c` with `ψ' x = ψ (c x)`. -/
theorem exists_whittakerFunctionals_equiv_of_continuous (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hψ' : Continuous ψ') (h1' : ψ' ≠ 1) :
    ∃ c : Fˣ, ψ' = ψ.mulShift (c : F) ∧
      ∃ e : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ) ≃ₗ[ℂ]
        ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ'),
      ∀ ℓ v, (e ℓ : Dual ℂ V) v =
        (ℓ : Dual ℂ V)
          (ρ (GeneralLinearGroup.diagonal fun i : Fin (n + 1) ↦ c ^ (n - i : ℕ)) v) := by
  obtain ⟨c, rfl⟩ := AddChar.exists_eq_mulShift_of_continuous hψ h1 hψ'
  lift c to Fˣ using isUnit_iff_ne_zero.2 fun hc ↦ h1' (by rw [hc, AddChar.mulShift_zero])
  have h : Circle.toUnits.compAddChar (ψ.mulShift (c : F)) =
      (Circle.toUnits.compAddChar ψ).mulShift (c : F) := by
    ext
    simp [AddChar.mulShift_apply]
  refine ⟨c, rfl, ?_⟩
  rw [h]
  exact ⟨whittakerFunctionalsMulShiftEquiv ρ _ c fun _ ↦ .all _ _,
    coe_whittakerFunctionalsMulShiftEquiv_apply c _⟩

/-- The dimension of the space of Whittaker functionals is the same for all nontrivial continuous
additive characters of a nonarchimedean local field. -/
theorem rank_whittakerFunctionals_eq_of_continuous (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hψ' : Continuous ψ') (h1' : ψ' ≠ 1) :
    Module.rank ℂ (ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)) =
      Module.rank ℂ (ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ')) :=
  let ⟨_, _, e, _⟩ := exists_whittakerFunctionals_equiv_of_continuous ρ hψ h1 hψ' h1'
  e.rank_eq

/-- Genericity is the same condition for all nontrivial continuous additive characters of a
nonarchimedean local field. -/
theorem isWhittakerGeneric_iff_of_continuous (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hψ' : Continuous ψ') (h1' : ψ' ≠ 1) :
    ρ.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ) ↔
      ρ.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ') := by
  obtain ⟨_, _, e, _⟩ := exists_whittakerFunctionals_equiv_of_continuous ρ hψ h1 hψ' h1'
  simp only [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact e.toEquiv.nontrivial_congr

end Independence

/-! ### The support of a Whittaker function on the diagonal torus -/

section Support

variable {k V : Type*} [CommRing k] [NoZeroDivisors k] [AddCommGroup V] [Module k V] {n : ℕ}

/-- **Bound for the support of a Whittaker function on the torus.** Let `F` be a field with a
valuative topology, for instance a nonarchimedean local field, and `ψ` a nontrivial additive
character. For a vector `v` of a smooth representation there is a constant `γ` such that, for every
Whittaker functional, the Whittaker function of `v` can be nonzero at `diag(t₀, …, tₙ)` only if
every ratio `tᵢ / tᵢ₊₁` has valuation at most `γ`. -/
theorem exists_valuation_div_le_of_whittakerMap_diagonal_ne_zero {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F]
    (ρ : Representation k (GL (Fin (n + 1)) F) V) [IsSmooth ρ] {ψ : AddChar F kˣ} (hψ : ψ ≠ 1)
    (v : V) :
    ∃ γ : ValueGroupWithZero F, ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Fˣ),
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t) ≠ 0 →
        ∀ i : Fin n, valuation F (t i.castSucc / t i.succ) ≤ γ := by
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero ρ ψ v
  obtain ⟨δ, hδ⟩ := IsValuativeTopology.mem_nhds_zero_iff _ |>.1 hU
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.1 hψ
  refine ⟨valuation F y / δ, fun ℓ t ht i ↦ ?_⟩
  -- otherwise `y tᵢ₊₁ / tᵢ` lies in `U`, and `ψ y = 1`
  by_contra! hlt
  refine hy ?_
  have hx : y * t i.succ / t i.castSucc ∈ U := hδ ?_
  · convert h ℓ t ht i _ hx using 2
    simp [field]
  · have h₀ (j) : 0 < valuation F (t j) :=
      pos_iff_ne_zero.2 ((valuation F).ne_zero_iff.2 (t j).ne_zero)
    rw [map_div₀, div_lt_div_iff₀ (pos_iff_ne_zero.2 δ.ne_zero) (h₀ _)] at hlt
    rwa [Set.mem_ofPred_eq, map_div₀, map_mul, div_lt_iff₀ (h₀ _),
      mul_comm (δ : ValueGroupWithZero F)]

end Support

end Representation
