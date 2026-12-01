/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Permutation
public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

import TauCeti.Data.Finset.Inversions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation

/-!
# Injectivity of a strictly dominant `U_t` operator at pro-`p` Iwahori level

Let `K` be a valued field with valuation subring `𝒪` and uniformiser `ϖ ∈ Kˣ` (meaning
`𝒪.valuation ϖ < 1` and every `x ∈ K` with `𝒪.valuation x < 1` satisfies
`𝒪.valuation x ≤ 𝒪.valuation ϖ`), and let `I₁ ⊆ GL_N(K)` be the image of the pro-`p` Iwahori
subgroup `TauCeti.iwahoriOne (Fin N) 𝒪`. For a smooth `R`-linear representation `ρ` of `GL_m(K)`
with `I₁` compact of invertible pro-order over `R`:

* The pro-`p` Iwahori quadratic relation
  (`Representation.card_residueField_nsmul_apply_permutationGL_swap_smoothAverage`) with `c = 0`
  shows that for `y ∈ V^{I₁}`, vanishing of `e_{I₁} (ρ (permutationGL τ⁻¹) y)` persists when
  multiplying `τ` on the right by an adjacent transposition `i ⋖ j` removing an inversion
  (`τ j < τ i`).
* Inducting on the inversion count `(Finset.univ.inversions τ).card` via
  `Finset.card_inversions_comp_swap_lt` descends to `τ = 1`, where `y = e_{I₁} y = 0`.
* On `GL_N(K)`, for each `a : Fin N` the monomial element
  `n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` (with `s_a i = ϖ⁻¹` for `a ≤ i` and `1`
  otherwise) normalises `I₁`, so `U_{s_a}` is injective on `V^{I₁}`. Multiplying over `a : Fin N`
  yields a strictly dominant diagonal element `t` whose `U_t` is injective on `V^{I₁}`.

## Main results

* `TauCeti.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne`: for a uniformiser `ϖ` and `a : Fin N`,
  the monomial matrix `permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` conjugates `I₁` into `I₁`.
* `Representation.smoothAverage_apply_permutationGL_swap_eq_zero`: vanishing of
  `e_{I₁} (ρ (permutationGL τ⁻¹) y)` for `y ∈ V^{I₁}` persists across an adjacent transposition
  removing an inversion of `τ`.
* `Representation.eq_zero_of_smoothAverage_apply_permutationGL_eq_zero`: if `y ∈ V^{I₁}` satisfies
  `e_{I₁} (ρ (permutationGL τ⁻¹) y) = 0` for some permutation `τ`, then `y = 0`.
* `Representation.iwahoriUOperatorHom_inv_uniformiser_injective`: for each `a : Fin N`, the
  pro-`p` Iwahori `U`-operator for `s_a i = if a ≤ i then ϖ⁻¹ else 1` is injective on `V^{I₁}`.
* `Representation.exists_strictMono_iwahoriUOperatorHom_injective`: there exists a strictly
  dominant `t : Fin N → Kˣ` (with `i ↦ 𝒪.valuation (t i)` strictly increasing) such that
  `ρ.iwahoriUOperatorHom hI ⟨diagGL t, _⟩` is injective on `V^{I₁}`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc. **25**
  (2010), 113–145.
* Adapted from `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.exists_iwahoriHeckeHom_injective`.
-/

public section

open Matrix

namespace TauCeti

/-- For a uniformiser `ϖ : Kˣ` of a valuation subring `A` and any `a : Fin N`, the monomial matrix
`n = permutationGL (Equiv.addRight a)⁻¹ * diagGL (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` conjugates
the pro-`p` Iwahori subgroup `I₁` into itself. -/
theorem conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne {K : Type*} [Field K]
    (A : ValuationSubring K) {N : ℕ} [NeZero N] {ϖ : Kˣ} (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
    (a : Fin N) {k : GL (Fin N) K}
    (hk : k ∈ (iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))) :
    (permutationGL (Equiv.addRight a)⁻¹ *
        diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ * k *
      (permutationGL (Equiv.addRight a)⁻¹ *
        diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) ∈
      (iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  let s : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  let n : GL (Fin N) K := permutationGL π⁻¹ * diagGL s
  have hpos : 0 < A.valuation (ϖ : K) := pos_iff_ne_zero.mpr (by simp)
  have hsub (x : Fin N) : (x - a).val = if a ≤ x then x.val - a.val else N + x.val - a.val := by
    rw [Fin.val_sub]
    by_cases h : a ≤ x
    · have : N - a.val + x.val = N + (x.val - a.val) := by have : a.val ≤ x.val := h; omega
      rw [ite_eq_left h, this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have : x.val < a.val := not_le.mp h; rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨hk1, hklow, hkdiag⟩ := (mem_map_iwahoriOne_iff (A := A)).mp hk
  have hentry (i j : Fin N) :
      ((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
        ((s i)⁻¹ : Kˣ) * (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) * (s j : Kˣ) := by
    have h1 : n⁻¹ * k * n = diagGL s⁻¹ * (permutationGL π * k * (permutationGL π)⁻¹) *
        (diagGL s⁻¹)⁻¹ := by simp [n, map_inv, mul_assoc]
    rw [h1, diagGL_mul_mul_inv_apply, permutationGL_mul_mul_inv, Equiv.coe_reindexGL,
      Matrix.submatrix_apply]; simp [π, sub_eq_add_neg]
  have hsame (i j : Fin N) (hs : s i = s j) :
      ((s i)⁻¹ : Kˣ) * (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) * (s j : Kˣ) =
        (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) := by
    rw [hs, mul_comm _ (k _ _), mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ by rw [hentry, hsame i i rfl]; exact hkdiag _⟩
  · rw [hentry]
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j
    · rw [hsame i j (by simp [s, hi, hj])]; exact hk1 _ _
    · dsimp only [s]; rw [ite_eq_left hi, ite_eq_right hj, inv_inv, Units.val_one, mul_one, map_mul]
      exact (mul_le_of_le_one_right hpos.le (hk1 _ _)).trans hϖ.le
    · dsimp only [s]; rw [ite_eq_right hi, ite_eq_left hj, inv_one, Units.val_one, one_mul, map_mul,
        Units.val_inv_eq_inv_val, map_inv₀, mul_inv_le_iff₀ hpos, one_mul]
      refine hϖ_max _ (hklow ?_)
      rw [Fin.lt_def, hsub j, hsub i, ite_eq_left hj, ite_eq_right hi]; omega
    · rw [hsame i j (by simp [s, hi, hj])]; exact hk1 _ _
  · rw [hentry]
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j
    · rw [hsame i j (by simp [s, hi, hj])]
      exact hklow (by rw [Fin.lt_def, hsub j, hsub i, ite_eq_left hj, ite_eq_left hi]; omega)
    · dsimp only [s]; rw [ite_eq_left hi, ite_eq_right hj, inv_inv, Units.val_one, mul_one, map_mul]
      exact (mul_le_of_le_one_right hpos.le (hk1 _ _)).trans_lt hϖ
    · exact absurd ((not_le.mp hi).trans_le hj) hji.not_gt
    · rw [hsame i j (by simp [s, hi, hj])]
      exact hklow (by rw [Fin.lt_def, hsub j, hsub i, ite_eq_right hj, ite_eq_right hi]; omega)

end TauCeti

namespace Representation

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]

/-- If `y` is fixed by the pro-`p` Iwahori subgroup `I₁` and `e_{I₁} (ρ (permutationGL τ⁻¹) y) = 0`,
then the same vanishing holds after multiplying `τ` on the right by an adjacent transposition
`i ⋖ j` that removes an inversion (`τ j < τ i`). -/
theorem smoothAverage_apply_permutationGL_swap_eq_zero {m : Type*} [Fintype m] [LinearOrder m]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {y : V} (hy : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {τ : Equiv.Perm m} {i j : m} (hij : i ⋖ j) (hτ : τ j < τ i)
    (hP : Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL τ⁻¹) y) = 0) :
    Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL (τ * Equiv.swap i j)⁻¹) y) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ₀ : Representation R I₁ V := ρ.comp I₁.subtype
  let φ : V →ₗ[R] V := σ₀.smoothAverage hI
  let z : V := ρ (TauCeti.permutationGL τ⁻¹) y
  have hφ : ∀ g ∈ I₁, ∀ v : V, φ (ρ g v) = φ v := fun g hg v ↦
    σ₀.smoothAverage_apply_apply hI ⟨g, hg⟩ v
  have hx_fix (r : 𝒪) : ρ (TauCeti.transvectionUnit hij.ne' (r : K)) z = z := by
    have hconj : TauCeti.transvectionUnit hij.ne' (r : K) * TauCeti.permutationGL τ⁻¹ =
        TauCeti.permutationGL τ⁻¹ * TauCeti.transvectionUnit (τ.injective.ne hij.ne') (r : K) := by
      have h := TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL
        (A := K) τ⁻¹ hij.ne' (r : K)
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm] at h
      exact inv_mul_eq_iff_eq_mul.mp (by simpa only [mul_assoc, Equiv.Perm.inv_def] using h)
    have hmem : TauCeti.transvectionUnit (τ.injective.ne hij.ne') (r : K) ∈ I₁ :=
      (TauCeti.transvectionUnit_mem_map_iwahoriOne_iff (A := 𝒪) _ _).mpr
        (.inl ⟨hτ, 𝒪.valuation_le_one r⟩)
    have hy' : ρ (TauCeti.transvectionUnit (τ.injective.ne hij.ne') (r : K)) y = y := hy ⟨_, hmem⟩
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp, hy']
  have hc_zero (u : Kˣ) (hu : Valued.v (u : K) = 1) :
      φ (ρ (TauCeti.diagGL (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)) z) = 0 := by
    let t : m → Kˣ := Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u
    let d := TauCeti.diagGL t
    have hu' : 𝒪.valuation (u : K) = 1 :=
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).eq_one_iff_eq_one.mp hu
    have hd_norm : d ∈ Subgroup.normalizer (I₁ : Set (GL m K)) := by
      rw [TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff]
      have hval (p : m) : 𝒪.valuation (t p : K) = 1 := by
        by_cases hpi : p = i
        · subst hpi; simp [t, hij.ne, Units.val_inv_eq_inv_val, hu']
        · by_cases hpj : p = j
          · subst hpj; simp [t, hpi, hu']
          · simp [t, hpi, hpj]
      intro p q; rw [hval p, hval q]
    have hmean : φ (ρ d (φ z)) = φ (ρ d z) := by
      refine σ₀.map_smoothAverage_of_forall_apply_eq hI (φ ∘ₗ ρ d) fun k ↦ ?_
      have hdk : d * k.val * d⁻¹ ∈ I₁ := (Subgroup.mem_normalizer_iff.mp hd_norm k.val).mp k.prop
      have hmul : d * k.val = (d * k.val * d⁻¹) * d := by group
      simp only [σ₀, LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← mul_apply_eq_comp (ρ d), ← map_mul, hmul, map_mul, mul_apply_eq_comp, hφ _ hdk]
    rw [← hmean, hP, map_zero, map_zero]
  have hq := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage ρ hI hij φ 0 hφ
    hx_fix hc_zero
  simp only [z, φ, hP, map_zero, smul_zero, add_zero] at hq
  simpa [_root_.mul_inv_rev, map_mul, mul_apply_eq_comp] using hq.symm

/-- If `y ∈ V^{I₁}` satisfies `e_{I₁} (ρ (permutationGL τ⁻¹) y) = 0` for some permutation `τ`,
then `y = 0`. -/
theorem eq_zero_of_smoothAverage_apply_permutationGL_eq_zero {m : Type*} [Fintype m] [LinearOrder m]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {y : V} (hy : y ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (τ : Equiv.Perm m)
    (hP : Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL τ⁻¹) y) = 0) :
    y = 0 := by
  let I₁ := (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K))
  let σ₀ : Representation R I₁ V := ρ.comp I₁.subtype
  suffices h : ∀ k : ℕ, ∀ π : Equiv.Perm m, (Finset.univ.inversions π).card = k →
      σ₀.smoothAverage hI (ρ (TauCeti.permutationGL π⁻¹) y) = 0 → y = 0 from h _ τ rfl hP
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro π hcard hπ
    by_cases hmono : Monotone π
    · have hπ1 : π = 1 := DFunLike.ext _ _ fun i ↦ DFunLike.congr_fun (Subsingleton.elim
        (OrderIso.ofRelIsoLT ⟨π, (hmono.strictMono_of_injective π.injective).lt_iff_lt⟩)
        (OrderIso.refl m)) i
      rw [← σ₀.smoothAverage_apply_of_mem_invariants hI hy]
      simpa [hπ1] using hπ
    · have hex : ∃ i j : m, i ⋖ j ∧ π j < π i := by
        let : LocallyFiniteOrder m := Fintype.toLocallyFiniteOrder
        by_contra hall; push Not at hall; apply hmono; intro a b hab
        suffices ∀ n : ℕ, ∀ x z : m, x ≤ z → (Finset.Icc x z).card = n → π x ≤ π z from
          this _ a b hab rfl
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ihn =>
          intro x z hxz hcn
          rcases hxz.eq_or_lt with rfl | hlt
          · exact le_rfl
          · by_cases hcov : x ⋖ z
            · exact hall x z hcov
            · obtain ⟨w, hxw, hwz⟩ : ∃ w, x < w ∧ w < z := by
                by_contra hnone; push Not at hnone
                exact hcov ⟨hlt, fun w hxw hwz ↦ (hnone w hxw).not_gt hwz⟩
              have h1 : (Finset.Icc x w).card < n := hcn ▸ Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.Icc_subset_Icc_right hwz.le, fun h ↦
                  hwz.not_ge ((Finset.mem_Icc.mp (h ▸ Finset.right_mem_Icc.mpr hxz)).right)⟩)
              have h2 : (Finset.Icc w z).card < n := hcn ▸ Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.Icc_subset_Icc_left hxw.le, fun h ↦
                  hxw.not_ge ((Finset.mem_Icc.mp (h ▸ Finset.left_mem_Icc.mpr hxz)).left)⟩)
              exact (ihn _ h1 x w hxw.le rfl).trans (ihn _ h2 w z hwz.le rfl)
      obtain ⟨i, j, hij, hlt⟩ := hex
      have hcard_lt : (Finset.univ.inversions (π * Equiv.swap i j)).card < k :=
        hcard ▸ Finset.card_inversions_comp_swap_lt
          (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij.lt, hlt⟩)
      exact ih _ hcard_lt (π * Equiv.swap i j) rfl
        (smoothAverage_apply_permutationGL_swap_eq_zero ρ hI hy hij hlt hπ)

/-- For a uniformiser `ϖ : Kˣ` of `(Valued.v (R := K)).valuationSubring` and any `a : Fin N`, the
pro-`p` Iwahori `U`-operator for `s_a i = if a ≤ i then ϖ⁻¹ else 1` is injective on `V^{I₁}`. -/
theorem iwahoriUOperatorHom_inv_uniformiser_injective {N : ℕ}
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (a : Fin N) :
    Function.Injective (ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1),
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j hij ↦ by
          by_cases hi : a ≤ i
          · simp [hi, hi.trans hij]
          · by_cases hj : a ≤ j
            · have hpos : 0 < (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) :=
                pos_iff_ne_zero.mpr (by simp)
              simpa [hi, hj, Units.val_inv_eq_inv_val] using (one_le_inv₀ hpos).mpr hϖ.le
            · simp [hi, hj]⟩) := by
  classical
  have : NeZero N := ⟨Nat.ne_zero_of_lt a.isLt⟩
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne (Fin N) 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let s : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  let n : GL (Fin N) K := TauCeti.permutationGL π⁻¹ * TauCeti.diagGL s
  rw [injective_iff_map_eq_zero]; intro x hx
  let y : V := ρ n x
  have hy : y ∈ invariants (ρ.comp I₁.subtype) := fun k ↦ by
    have hk' := congrArg (ρ n) (x.prop ⟨n⁻¹ * k.val * n,
      TauCeti.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne 𝒪 hϖ hϖ_max a k.prop⟩)
    have hkn : n * (n⁻¹ * k.val * n) = k.val * n := by group
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hk' ⊢
    rwa [← mul_apply_eq_comp, ← map_mul, hkn, map_mul, mul_apply_eq_comp] at hk'
  have hstart : Representation.smoothAverage (σ := ρ.comp I₁.subtype) hI
      (ρ (TauCeti.permutationGL (π⁻¹)⁻¹) y) = 0 := by
    have hmul : TauCeti.permutationGL (π⁻¹)⁻¹ * n = TauCeti.diagGL s := by simp [n, ← mul_assoc]
    dsimp only [y]
    rw [← mul_apply_eq_comp (ρ (TauCeti.permutationGL (π⁻¹)⁻¹)), ← map_mul, hmul,
      ← Representation.uOperator_apply]
    simpa [coe_iwahoriUOperatorHom_apply] using congrArg Subtype.val hx
  have hy0 := eq_zero_of_smoothAverage_apply_permutationGL_eq_zero ρ hI hy π⁻¹ hstart
  exact Subtype.ext ((map_eq_zero_iff (ρ n) (ρ.apply_bijective n).injective).mp hy0)

/-- **Injectivity of a strictly dominant `U_t` operator at pro-`p` Iwahori level.**
Given a uniformiser `ϖ : Kˣ` of `𝒪 = (Valued.v (R := K)).valuationSubring` (`𝒪.valuation ϖ < 1`
and `𝒪.valuation x < 1 → 𝒪.valuation x ≤ 𝒪.valuation ϖ`), there exists a strictly dominant
diagonal element `t : Fin N → Kˣ` (with `i ↦ 𝒪.valuation (t i)` strictly increasing) such that
`ρ.iwahoriUOperatorHom hI ⟨diagGL t, _⟩` is injective on `V^{I₁}`. -/
theorem exists_strictMono_iwahoriUOperatorHom_injective {N : ℕ}
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    ∃ (t : Fin N → Kˣ) (ht : StrictMono fun i ↦
        (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      Function.Injective (ρ.iwahoriUOperatorHom hI
        ⟨TauCeti.diagGL t,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht.monotone⟩) := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hinv_gt : 1 < 𝒪.valuation ((ϖ⁻¹ : Kˣ) : K) := by
    simpa [Units.val_inv_eq_inv_val] using (one_lt_inv₀ (pos_iff_ne_zero.mpr (by simp))).mpr hϖ
  let s (a : Fin N) : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let ds (a : Fin N) : 𝒪.valuation.dominantDiagSubmonoid (Fin N) :=
    ⟨TauCeti.diagGL (s a), (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j hij ↦ by
      by_cases hi : a ≤ i
      · simp [s, hi, hi.trans hij]
      · by_cases hj : a ≤ j
        · simpa [s, hi, hj] using hinv_gt.le
        · simp [s, hi, hj]⟩
  let t : Fin N → Kˣ := ((List.finRange N).map s).prod
  have ht_eq : t = ∏ a : Fin N, s a := by
    dsimp only [t]; rw [← List.prod_toFinset _ (List.nodup_finRange N), List.toFinset_finRange]
  have ht_strict : StrictMono fun i ↦ 𝒪.valuation (t i : K) := fun i j hij ↦ by
    have hval (p : Fin N) :
        𝒪.valuation (t p : K) = (𝒪.valuation ((ϖ⁻¹ : Kˣ) : K)) ^ (p.val + 1) := by
      have hfil : Finset.univ.filter (fun a : Fin N ↦ a ≤ p) = Finset.Iic p := by ext a; simp
      have hp : t p = (ϖ⁻¹ : Kˣ) ^ (p.val + 1) := by
        rw [ht_eq, Finset.prod_apply]; simp [s, Finset.prod_ite, hfil, Fin.card_Iic]
      simp [hp]
    dsimp only; rw [hval i, hval j]; exact pow_lt_pow_right₀ hinv_gt (Nat.add_lt_add_right hij 1)
  refine ⟨t, ht_strict, ?_⟩
  have hprod : (⟨TauCeti.diagGL t,
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩ :
      𝒪.valuation.dominantDiagSubmonoid (Fin N)) = ((List.finRange N).map ds).prod := by
    ext : 1; simp [ds, t, SubmonoidClass.coe_list_prod, map_list_prod, Function.comp_def]
  rw [hprod, map_list_prod]
  have hmem : ∀ f ∈ ((List.finRange N).map ds).map (ρ.iwahoriUOperatorHom hI),
      Function.Injective f := by
    simp only [List.mem_map]; rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
    exact iwahoriUOperatorHom_inv_uniformiser_injective ρ hI hϖ hϖ_max a
  generalize ((List.finRange N).map ds).map (ρ.iwahoriUOperatorHom hI) = l at hmem ⊢
  induction l with
  | nil => exact Function.injective_id
  | cons f l ih =>
    rw [List.prod_cons]
    exact (hmem f List.mem_cons_self).comp (ih fun g hg ↦ hmem g (List.mem_cons_of_mem f hg))

end Representation
