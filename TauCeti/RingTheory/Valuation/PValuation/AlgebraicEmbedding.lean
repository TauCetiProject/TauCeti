/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.FieldTheory.Extension
import TauCeti.GroupTheory.FiniteAbelian.HomExtension
import TauCeti.RingTheory.Henselization.ValuedField
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.PValuation.Comap
import TauCeti.RingTheory.Valuation.PValuation.Henselization
import TauCeti.RingTheory.Valuation.PValuation.ImmediateHenselization
import TauCeti.RingTheory.Valuation.PValuation.Radical

/-!
# Embeddings and isomorphisms of algebraic extensions of the same p-rank

Let `(K, V)` be a p-valued field and `(L, W)` a henselian algebraic extension of the same p-rank.
Whether `(L, W)` embeds over `K` into another henselian extension `(L', W')` depends only on the
elements of `K` that are powers in `L`: it does if and only if every element of `K` that is an
`n`-th power in `L` is an `n`-th power in `L'`, for all `n`. Consequently two henselian algebraic
extensions of `K` of the p-rank of `K`, for instance two p-adic closures of `K`, are isomorphic as
valued fields over `K` if and only if the same elements of `K` are `n`-th powers in both, for
all `n`.

Suppose first that `K` is henselian. If `L / K` is finite, the group `T` of radicals of `L / K`
contains `Kˣ` with finite index, so the condition on powers says exactly that `Kˣ → L'ˣ` extends
to a homomorphism `T → L'ˣ` (`MonoidHom.exists_domRestrict_eq_iff`), and this homomorphism extends
to a `K`-algebra homomorphism `L → L'`
(`TauCeti.IsPValuation.existsUnique_algHom_radicalSubgroup`). An algebraic extension embeds as soon
as its finite subextensions do.

In general both `L` and `L'` contain the henselization `Kʰ` of `K`. As `Kʰ` has the value group of
`K` (`TauCeti.IsPValuation.exists_valuation_henselization_eq`), every element of `Kʰ` is an
element of `K` times an `n`-th power in `Kʰ`, so the condition on powers passes from `K` to `Kʰ`.
The resulting embedding respects the valuations, since the valuation of a henselian field has only
one prolongation to an algebraic extension.

## Main results

* `TauCeti.IsPValuation.nonempty_algHom_iff`: for `K` henselian and `L / K` algebraic of the same
  p-rank, `L` embeds over `K` into a field `F` if and only if the elements of `K` that are `n`-th
  powers in `L` are `n`-th powers in `F`, for all `n`.
* `TauCeti.IsPValuation.exists_algHom_comap_eq_iff`: the **Algebraic Embedding Theorem**.
* `TauCeti.IsPValuation.exists_algEquiv_comap_eq_iff`: the **Isomorphism Theorem**.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Theorem 3.10 (pp.53–54) and Corollary 3.11 (p.57).
-/

public section

namespace TauCeti.IsPValuation

open ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] {p d : ℕ}
  {V : ValuationSubring K} {W : ValuationSubring L}

section HenselianBase

variable [HenselianLocalRing V] {F : Type*} [Field F] [Algebra K F]

/-- The sufficiency of the condition of `TauCeti.IsPValuation.nonempty_algHom_iff` for a finite
extension. -/
private theorem nonempty_algHom_of_finiteDimensional [FiniteDimensional K L]
    (hV : IsPValuation p d V) (hW : IsPValuation p d W) (hVW : W.comap (algebraMap K L) = V)
    (h : ∀ (n : ℕ) (a : K), (∃ x : L, x ^ n = algebraMap K L a) →
      ∃ x : F, x ^ n = algebraMap K F a) : Nonempty (L →ₐ[K] F) := by
  let H := (Units.map (algebraMap K L : K →* L)).range.subgroupOf (radicalSubgroup K L)
  have : Finite (radicalSubgroup K L ⧸ H) := Nat.finite_of_card_ne_zero <| by
    rw [hV.natCard_radicalQuotient_eq_finrank hW hVW]
    exact Module.finrank_pos.ne'
  have hinj : Function.Injective (Units.map (algebraMap K L : K →* L)) :=
    Units.map_injective (algebraMap K L).injective
  let φ : H →* Fˣ := (Units.map (algebraMap K F : K →* F)).comp
    ((MonoidHom.ofInjective hinj).symm.toMonoidHom.comp
      (Subgroup.subgroupOfEquivOfLe range_unitsMap_le_radicalSubgroup).toMonoidHom)
  have hφ (a : Kˣ) (x : H) (hx : Units.map (algebraMap K L : K →* L) a = x.val.val) :
      φ x = Units.map (algebraMap K F : K →* F) a := by
    have h : (MonoidHom.ofInjective hinj).symm
        (Subgroup.subgroupOfEquivOfLe range_unitsMap_le_radicalSubgroup x) = a := by
      rw [MulEquiv.symm_apply_eq, Subtype.ext_iff, Subgroup.subgroupOfEquivOfLe_apply_coe,
        MonoidHom.ofInjective_apply, hx]
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h]
  obtain ⟨ψ, hψ⟩ := (MonoidHom.exists_domRestrict_eq_iff φ).mpr fun n g hg ↦ by
    have ⟨a, ha⟩ := hg
    rw [hφ a _ ha]
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨1, ?_⟩
      have : a = 1 := hinj (by simpa using ha)
      simp [this]
    · obtain ⟨x, hx⟩ := h n a ⟨g.val, by simpa using (congrArg Units.val ha).symm⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hn, eq_comm, map_eq_zero] at hx
        exact a.ne_zero hx
      exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩
  obtain ⟨σ, -⟩ := (hV.existsUnique_algHom_radicalSubgroup hW hVW ((Units.coeHom F).comp ψ)
    fun a ↦ by
      have hm : (⟨Units.map (algebraMap K L) a, range_unitsMap_le_radicalSubgroup ⟨a, rfl⟩⟩ :
        radicalSubgroup K L) ∈ H := ⟨a, rfl⟩
      rw [MonoidHom.comp_apply, Units.coeHom_apply, ← MonoidHom.domRestrict_apply ψ H ⟨_, hm⟩, hψ,
        hφ a _ rfl, Units.coe_map, MonoidHom.coe_ofClass]).exists
  exact ⟨σ⟩

/-- **Embeddings over a henselian field.** Let `L / K` be an algebraic extension of p-valued fields
of the same p-rank, with `K` henselian, and `F` a field extension of `K`. Then `L` embeds into `F`
over `K` if and only if every element of `K` that is an `n`-th power in `L` is an `n`-th power in
`F`, for all `n`. -/
theorem nonempty_algHom_iff (hV : IsPValuation p d V) (hW : IsPValuation p d W)
    (hVW : W.comap (algebraMap K L) = V) :
    Nonempty (L →ₐ[K] F) ↔ ∀ (n : ℕ) (a : K), (∃ x : L, x ^ n = algebraMap K L a) →
      ∃ x : F, x ^ n = algebraMap K F a := by
  refine ⟨fun ⟨σ⟩ n a ⟨x, hx⟩ ↦ ⟨σ x, by rw [← map_pow, hx, σ.commutes]⟩, fun h ↦ ?_⟩
  refine IntermediateField.Lifts.nonempty_algHom_of_exist_lifts_finset fun S ↦ ?_
  let M := IntermediateField.adjoin K (S : Set L)
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  obtain ⟨σ⟩ := hV.nonempty_algHom_of_finiteDimensional
    (hV.isPValuation_comap_of_comap_eq hW hVW (M := M)) (W.comap_comap_algebraMap.trans hVW)
    fun n a ⟨x, hx⟩ ↦ h n a ⟨x, by simpa using congrArg (algebraMap M L) hx⟩
  exact ⟨⟨M, σ⟩, IntermediateField.subset_adjoin K _⟩

end HenselianBase

variable [HenselianLocalRing W] {L' : Type*} [Field L'] [Algebra K L'] {W' : ValuationSubring L'}
  [HenselianLocalRing W']

/-- **Algebraic Embedding Theorem** (Prestel–Roquette, Theorem 3.10). Let `(L, W) / (K, V)` be an
algebraic extension of p-valued fields of the same p-rank with `W` henselian, and `(L', W')` a
henselian valued extension of `(K, V)`. Then `(L, W)` embeds into `(L', W')` over `K` as a valued
field if and only if every element of `K` that is an `n`-th power in `L` is an `n`-th power in `L'`,
for all `n`. -/
theorem exists_algHom_comap_eq_iff (hV : IsPValuation p d V) (hW : IsPValuation p d W)
    (hWV : W.comap (algebraMap K L) = V) (hW'V : W'.comap (algebraMap K L') = V) :
    (∃ σ : L →ₐ[K] L', W'.comap (σ : L →+* L') = W) ↔
      ∀ (n : ℕ) (a : K), (∃ x : L, x ^ n = algebraMap K L a) →
        ∃ x : L', x ^ n = algebraMap K L' a := by
  refine ⟨fun ⟨σ, _⟩ n a ⟨x, hx⟩ ↦ ⟨σ x, by rw [← map_pow, hx, σ.commutes]⟩, fun h ↦ ?_⟩
  -- Both `L` and `L'` are extensions of the henselization of `K`.
  let : Algebra V.HenselizationField L := (henselizationLift (algebraMap K L) hWV).toAlgebra
  let : Algebra V.HenselizationField L' := (henselizationLift (algebraMap K L') hW'V).toAlgebra
  have : IsScalarTower K V.HenselizationField L :=
    IsScalarTower.of_algebraMap_eq' (henselizationLift_comp_algebraMap _ _).symm
  have : IsScalarTower K V.HenselizationField L' :=
    IsScalarTower.of_algebraMap_eq' (henselizationLift_comp_algebraMap _ _).symm
  have : Algebra.IsAlgebraic V.HenselizationField L := Algebra.IsAlgebraic.tower_top (K := K) _
  have hWH : W.comap (algebraMap V.HenselizationField L) = V.henselization :=
    comap_henselizationLift (algebraMap K L) hWV
  have hW'H : W'.comap (algebraMap V.HenselizationField L') = V.henselization :=
    comap_henselizationLift (algebraMap K L') hW'V
  obtain ⟨σ⟩ := (hV.henselization.nonempty_algHom_iff hW hWH
    (F := L')).mpr fun n a ⟨x, hx⟩ ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨1, ?_⟩
        rw [pow_zero, eq_comm, map_eq_one_iff _ (algebraMap V.HenselizationField L).injective] at hx
        simp [hx]
      -- `a` differs from an element `c` of `K` by an `n`-th power.
      obtain ⟨c, hc⟩ := hV.exists_valuation_henselization_eq a
      obtain ⟨c', u, hu, rfl⟩ := hV.exists_eq_algebraMap_mul_pow_of_comap_eq hV.henselization
        V.comap_henselization hn hc
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      obtain ⟨y, hy⟩ := h n c' ⟨x / algebraMap _ L u, by
        rw [div_pow, hx, map_mul, map_pow, mul_div_cancel_right₀ _ (by simpa [hn] using hu0),
          ← IsScalarTower.algebraMap_apply]⟩
      exact ⟨y * algebraMap _ L' u, by
        rw [mul_pow, hy, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]⟩
  -- Valuations have only one prolongation to `L` from the henselization of `K`.
  refine ⟨σ.restrictScalars K, (existsUnique_comap_eq_of_henselianRing (L := L)
    V.henselization).unique ?_ hWH⟩
  rw [ValuationSubring.comap_comap, ← hW'H]
  exact congrArg _ (RingHom.ext fun x ↦ by simp)

/-- **Isomorphism Theorem** (Prestel–Roquette, Corollary 3.11). Let `(L, W)` and `(L', W')` be
henselian algebraic extensions of a p-valued field `(K, V)`, both of the p-rank of `V`; for instance
two p-adic closures of `(K, V)`. Then they are isomorphic as valued fields over `K` if and only if
the same elements of `K` are `n`-th powers in `L` and in `L'`, for all `n`. -/
theorem exists_algEquiv_comap_eq_iff (hV : IsPValuation p d V) (hW : IsPValuation p d W)
    (hWV : W.comap (algebraMap K L) = V) [Algebra.IsAlgebraic K L']
    (hW' : IsPValuation p d W') (hW'V : W'.comap (algebraMap K L') = V) :
    (∃ σ : L ≃ₐ[K] L', W'.comap (σ : L →+* L') = W) ↔
      ∀ (n : ℕ) (a : K), (∃ x : L, x ^ n = algebraMap K L a) ↔
        ∃ x : L', x ^ n = algebraMap K L' a := by
  refine ⟨fun ⟨σ, _⟩ n a ↦ ⟨fun ⟨x, hx⟩ ↦ ⟨σ x, by rw [← map_pow, hx, σ.commutes]⟩,
    fun ⟨x, hx⟩ ↦ ⟨σ.symm x, by rw [← map_pow, hx, σ.symm.commutes]⟩⟩, fun h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := (hV.exists_algHom_comap_eq_iff hW hWV hW'V).mpr fun n a ↦ (h n a).mp
  obtain ⟨τ, -⟩ := (hV.exists_algHom_comap_eq_iff hW' hW'V hWV).mpr fun n a ↦ (h n a).mpr
  refine ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective₂ σ τ).1, ?_⟩
  rw [← hσ]
  exact congrArg _ (RingHom.ext fun x ↦ by simp)

end TauCeti.IsPValuation
