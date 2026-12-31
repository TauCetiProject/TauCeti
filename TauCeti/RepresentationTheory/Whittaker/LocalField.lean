/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.GeneralLinear
import TauCeti.RepresentationTheory.Whittaker.Spherical
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Whittaker functionals of `GLₙ` over a nonarchimedean local field

Let `F` be a nonarchimedean local field and `ρ` a representation of `GLₙ₊₁(F)`. This file proves
three facts about the Whittaker functionals and Whittaker functions of `ρ`.

* They depend on the additive character only through a diagonal translation. Every nontrivial
  continuous additive character of `F` is `x ↦ ψ (c x)` for a fixed one `ψ` and some `c ≠ 0`. So the
  dimension of the space of Whittaker functionals, and whether `ρ` is generic, are the same for all
  of them.
* If `ρ` is smooth and `ψ` is nontrivial, a Whittaker function `W` vanishes at `diag(t₀, …, tₙ)` as
  soon as one of the ratios `tᵢ / tᵢ₊₁` is large. The reason is that `W` is invariant on the right
  under `1 + x Eᵢ,ᵢ₊₁` for small `x`, and moving this matrix to the left multiplies `W` by
  `ψ (x tᵢ / tᵢ₊₁)`. For topological rings this is
  `Representation.exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero`. In terms of the normalized
  valuation, `c + ord tᵢ₊₁ ≤ ord tᵢ` on the support of `W`, for a constant `c`. The bound is used
  for the convergence of integrals of Whittaker functions over the diagonal torus.
* Let `ρ` be irreducible and generic with a nonzero vector fixed by `GLₙ₊₁(𝒪)`, over an uncountable
  algebraically closed field of characteristic zero. The functions in its Whittaker model that are
  invariant under right translation by `GLₙ₊₁(𝒪)` form a line. If `ψ` is trivial on `𝒪` and not on
  `ϖ⁻¹ 𝒪`, this line contains exactly one function `W°` with `W°(1) = 1`. Its value at `ϖ^λ` is zero
  unless `λ` is weakly decreasing, by
  `Representation.apply_diagonal_zpow_eq_zero_of_forall_apply_mul_eq`.

## Main results

* `Representation.exists_whittakerFunctionals_equiv_of_continuous`,
  `Representation.rank_whittakerFunctionals_eq_of_continuous`,
  `Representation.isWhittakerGeneric_iff_of_continuous`: independence of the additive character.
* `Representation.exists_valuation_div_le_of_whittakerMap_diagonal_ne_zero`: the bound for the
  ratios `tᵢ / tᵢ₊₁` over a field with a valuative topology.
* `Representation.exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_mul_ne_zero`:
  over a nonarchimedean local field, for `ρ` smooth and `ψ` nontrivial, the orders of the `tᵢ`
  decrease up to a constant on the support of `t ↦ W_v(t g)`, uniformly for `g` in a compact set.
* `Representation.finrank_whittakerModel_inf_weightSpace_integralGL_eq_one`,
  `Representation.existsUnique_mem_whittakerModel_integralGL_apply_one_eq_one`: the line of
  spherical Whittaker functions of an unramified generic representation, and the normalized one.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lectures 4 and 6.
-/

public section

open HeckeRing.GLn Matrix Module TauCeti TauCeti.UpperUnitriangularGroup ValuativeRel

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

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Let `ψ` be a nontrivial additive character. For a vector `v` of a smooth representation there is
an integer `c` such that, for every Whittaker functional, `c + ord tᵢ₊₁ ≤ ord tᵢ` on the support of
the Whittaker function `W_v` on the torus. -/
theorem exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_ne_zero
    (ρ : Representation k (GL (Fin (n + 1)) F) V) [IsSmooth ρ] {ψ : AddChar F kˣ} (hψ : ψ ≠ 1)
    (v : V) :
    ∃ c : ℤ, ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Fˣ),
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t) ≠ 0 → ∀ i : Fin n,
        c + (normalizedValuation F (t i.succ)).toAdd ≤
          (normalizedValuation F (t i.castSucc)).toAdd := by
  obtain ⟨γ, hγ⟩ := exists_valuation_div_le_of_whittakerMap_diagonal_ne_zero ρ hψ v
  obtain ⟨y, rfl⟩ := valuation_surjective γ
  obtain ⟨c, hc⟩ :=
    (isCompact_singleton (x := y)).exists_subset_setOf_valuation_le_uniformizer_zpow
  refine ⟨c, fun ℓ t ht i ↦ ?_⟩
  have := (hγ ℓ t ht i).trans (hc (Set.mem_singleton y))
  rw [← Units.val_div_eq_div_val, valuation_le_uniformizer_zpow_iff, map_div, toAdd_div] at this
  lia

/-- Let `ψ` be a nontrivial additive character and `Ω` a compact subset of the group. For a vector
`v` of a smooth representation there is an integer `c` such that, for every Whittaker functional and
every `g ∈ Ω`, `c + ord tᵢ₊₁ ≤ ord tᵢ` on the support of `t ↦ W_v(t g)`. -/
theorem exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_mul_ne_zero
    (ρ : Representation k (GL (Fin (n + 1)) F) V) [IsSmooth ρ] {ψ : AddChar F kˣ} (hψ : ψ ≠ 1)
    {Ω : Set (GL (Fin (n + 1)) F)} (hΩ : IsCompact Ω) (v : V) :
    ∃ c : ℤ, ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Fˣ), ∀ g ∈ Ω,
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t * g) ≠ 0 → ∀ i : Fin n,
        c + (normalizedValuation F (t i.succ)).toAdd ≤
          (normalizedValuation F (t i.castSucc)).toAdd := by
  choose c hc using exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_ne_zero ρ hψ
  obtain ⟨c₀, hc₀⟩ :=
    (((ρ.isLocallyConstant_orbit v).comp c).finite_image_of_isCompact hΩ).bddBelow
  refine ⟨c₀, fun ℓ t g hg hW i ↦ ?_⟩
  rw [whittakerMap_apply_mul_right] at hW
  exact (add_le_add_left (hc₀ ⟨g, hg, rfl⟩) _).trans (hc _ ℓ t hW i)

end Support

/-! ### The normalized spherical Whittaker function -/

section Spherical

variable {F k V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field k] [IsAlgClosed k] [CharZero k] [Uncountable k]
  [AddCommGroup V] [Module k V] {n : ℕ} {ρ : Representation k (GL (Fin (n + 1)) F) V}
  [ρ.IsIrreducible] {ψ : AddChar F kˣ} {ℓ : ρ.whittakerFunctionals ψ}

/-- **The line of spherical Whittaker functions.** Let `F` be a nonarchimedean local field and `k`
an uncountable algebraically closed field of characteristic zero, such as `ℂ`. If an irreducible
representation of `GLₙ₊₁(F)` has a nonzero vector fixed by `GLₙ₊₁(𝒪[F])`, then the functions in its
Whittaker model for a nonzero functional that are invariant under right translation by
`GLₙ₊₁(𝒪[F])` form a line. -/
theorem finrank_whittakerModel_inf_weightSpace_integralGL_eq_one (hℓ : ℓ ≠ 0)
    (h0 : weightSpace (ρ.comp (integralGL 𝒪[F] F (Fin (n + 1))).subtype) 1 ≠ ⊥) :
    finrank k ↥((whittakerModel ℓ).toSubmodule ⊓
        weightSpace (((ofLinearCharacter (adjacentChar ψ 1)).coind
          (upperUnitriangularGroup (Fin (n + 1)) F).subtype).comp
            (integralGL 𝒪[F] F (Fin (n + 1))).subtype) 1) = 1 := by
  rw [finrank_whittakerModel_inf_weightSpace hℓ]
  rw [weightSpace_one] at h0 ⊢
  exact ρ.finrank_spherical_eq_one_of_uncountable h0

/-- **The normalized spherical Whittaker function over a local field.** Let `F` be a nonarchimedean
local field with uniformizer `ϖ`, and `k` an uncountable algebraically closed field of
characteristic zero, such as `ℂ`. Let `ψ` be an additive character of `F` that is trivial on `𝒪[F]`
and not on `ϖ⁻¹ 𝒪[F]`, and `ℓ` a nonzero Whittaker functional for `ψ` of an irreducible
representation of `GLₙ₊₁(F)` with a nonzero vector fixed by `GLₙ₊₁(𝒪[F])`. The Whittaker model
contains exactly one function `W°` that is invariant under right translation by `GLₙ₊₁(𝒪[F])` and
has `W°(1) = 1`. -/
theorem existsUnique_mem_whittakerModel_integralGL_apply_one_eq_one (hℓ : ℓ ≠ 0)
    (h0 : weightSpace (ρ.comp (integralGL 𝒪[F] F (Fin (n + 1))).subtype) 1 ≠ ⊥)
    {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (hψ : ∀ x : 𝒪[F], ψ x = 1)
    (hψ' : ∃ x : 𝒪[F], ψ ((ϖ : F)⁻¹ * x) ≠ 1) :
    ∃! W, W ∈ whittakerModel ℓ ∧
      (∀ κ ∈ integralGL 𝒪[F] F (Fin (n + 1)), ∀ g, W.val (g * κ) = W.val g) ∧ W.val 1 = 1 := by
  have hϖ0 : (ϖ : F) ≠ 0 := by simpa using hϖ.ne_zero
  rw [weightSpace_one] at h0
  -- the algebra map `𝒪[F] → F` is by definition the inclusion, which gives `rfl`, `hψ` and `hψ'`
  refine existsUnique_mem_whittakerModel_apply_one_eq_one (π := Units.mk0 (ϖ : F) hϖ0) ?_ hϖ rfl hψ
    hψ' hℓ
  rw [weightSpace_one]
  exact ρ.finrank_spherical_eq_one_of_uncountable h0

end Spherical

end Representation
