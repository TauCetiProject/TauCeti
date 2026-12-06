/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorInjective

import TauCeti.Data.Finset.Inversions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.RepresentationTheory.Iwahori.Basic
import TauCeti.RepresentationTheory.Smooth.Iwahori.SwapAverage
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Bijectivity of a strictly dominant `U_t` operator at pro-`p` Iwahori level

Let `K` be a valued field with valuation subring `𝒪 = (Valued.v (R := K)).valuationSubring` and
let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`, assumed
compact with invertible pro-order over a commutative ring `R` (`TauCeti.HasUnitProOrder R I₁`).
Let `k = IsLocalRing.ResidueField 𝒪` be the residue field (finite of cardinality `q` whenever `m`
has at least two elements).

For an adjacent pair `a ⋖ b` in a finite linear order `m` and simple reflection
`s = permutationGL (Equiv.swap a b)`, define `T_s(v) := e_{I₁} (ρ s v)` on `V^{I₁}`. The rank-two
`GL₂(K)` Bruhat identity yields the pro-`p` Iwahori quadratic relation on `V^{I₁}`:
`q • T_s (T_s v) = v + ∑_{u ∈ kˣ} ρ(diag(-u⁻¹, u)) (T_s v)`.
Using `s · diag(-u⁻¹, u) · s = diag(u, -u⁻¹)` and the involution `u ↦ -u⁻¹` on `kˣ`, the
operator `S_s(v) := q • T_s v - ∑_{u ∈ kˣ} ρ(diag(-u⁻¹, u)) v` is an explicit two-sided inverse to
`T_s` on `V^{I₁}` over any commutative ring `R` (without requiring `q` to be invertible in `R`).

Combined with length additivity `T_s (T_{(π · s)⁻¹} v) = T_{π⁻¹} v` whenever `π b < π a`, every
permutation operator `T_{π⁻¹}` is bijective on `V^{I₁}`. On `GL_N(K)` with a uniformizer
`ϖ ∈ Kˣ`, factoring `diagGL s_a = permutationGL (Equiv.addRight a) * n_a` where `n_a` normalises
`I₁` shows that `U_{s_a}` is bijective on `V^{I₁}`, and taking the product over `a : Fin N`
produces a strictly dominant `t : Fin N → Kˣ` whose `U_t` operator is bijective on `V^{I₁}`.

## Main results

* `Representation.smoothAverage_apply_of_mem_normalizer`: `ρ g` commutes with `smoothAverage` over
  `C` when `g` normalises `C`.
* `Representation.smoothAverage_permutationGL_swap_mul_transvectionUnit`: evaluation of
  `e_{I₁} (ρ (s · x_{ab}(w)) (ρ s v))` for `v ∈ V^{I₁}` and `w ∈ 𝒪`.
* `Representation.apply_diagGL_swapDiag_eq_of_sub_lt_one`: `ρ(diag(-u⁻¹, u))` on `V^{I₁}` depends
  only on the residue class of `u ∈ 𝒪ˣ`.
* `Representation.smoothAverage_permutationGL_swap_mul_conj_transvectionUnit`: residue-class
  evaluation of `e_{I₁} (ρ (s · g · x_{ab}(f r)) (ρ s v))` for `g ∈ I₁`.
* `Representation.card_residueField_nsmul_smoothAverage_permutationGL_swap_sq`: the pro-`p`
  Iwahori quadratic relation `q • T_s (T_s v) = v + ∑_{u ∈ kˣ} ρ(diag(-u⁻¹, u)) (T_s v)`.
* `Representation.smoothAverage_permutationGL_swap_apply_diagGL_swapDiag`: intertwining of `T_s`
  with `ρ(diag(-u⁻¹, u))`.
* `Representation.exists_valuation_eq_one_residue_eq`: lifting a unit of the residue field `kˣ` to
  a valuation-`1` unit in `Kˣ`.
* `Representation.smoothAverage_permutationGL_swap_apply_diagGL_lift`: intertwining of `T_s` with
  the lifted residue-unit diagonal operator `d r` sends `r` to `-r⁻¹`.
* `Representation.invariants_smoothAverage_permutationGL_swap_bijective`: `T_s` is bijective on
  `V^{I₁}` for every adjacent pair `a ⋖ b`.
* `Representation.invariants_smoothAverage_permutationGL_swap_comp`:
  `T_s (T_{(π · s)⁻¹} v) = T_{π⁻¹} v` for `a ⋖ b` with `π b < π a`.
* `Representation.invariants_smoothAverage_permutationGL_inv_bijective`: `T_{π⁻¹}` is bijective on
  `V^{I₁}` for every `π : Equiv.Perm m`.
* `Representation.addRight_neg_mul_addRight_eq_diagGL`: product of the complementary shift-diagonal
  normalisers `n_{-a} * n_a = diagGL (fun _ ↦ ϖ⁻¹)` for `a ≠ 0`.
* `Representation.apply_addRight_inv_mul_diagGL_inv_mem_invariants`: `ρ n_a⁻¹` preserves `V^{I₁}`.
* `Representation.iwahoriUOperatorHom_inv_uniformizer_bijective`: `U_{s_a}` is bijective on
  `V^{I₁}` for each `a : Fin N`.
* `Representation.exists_strictMono_iwahoriUOperatorHom_bijective`: there exists a strictly
  dominant `t : Fin N → Kˣ` whose `U_t` operator is bijective on `V^{I₁}`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), 5–48.
* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), Propositions 2.4–2.5.
* Adapted from `src/Lib/LocalGL/Iwahori/` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

section SwapBijective

variable {R K Γ₀ m V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]

/-- If `g` normalises a compact open subgroup `C`, then `ρ g` commutes with `smoothAverage` over
`C`. -/
theorem smoothAverage_apply_of_mem_normalizer {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G]
    (ρ : Representation R G V) [IsSmooth ρ] {C : Subgroup G} [CompactSpace C]
    (hC : TauCeti.HasUnitProOrder R C) {g : G} (hg : g ∈ Subgroup.normalizer (C : Set G)) (v : V) :
    Representation.smoothAverage (σ := ρ.comp C.subtype) hC (ρ g v) =
      ρ g (Representation.smoothAverage (σ := ρ.comp C.subtype) hC v) := by
  let σ : Representation R C V := ρ.comp C.subtype
  have havg : σ.smoothAverage hC (ρ g (σ.smoothAverage hC v)) = σ.smoothAverage hC (ρ g v) := by
    refine σ.map_smoothAverage_of_forall_apply_eq hC (σ.smoothAverage hC ∘ₗ ρ g) fun c ↦ ?_
    have hc' : g * c.val * g⁻¹ ∈ C := (Subgroup.mem_normalizer_iff.mp hg c.val).mp c.prop
    have hact : ρ g (σ c v) = ρ (g * c.val * g⁻¹) (ρ g v) := by
      calc ρ g (σ c v) = ρ (g * c.val) v := by simp [σ, map_mul]
        _ = ρ (g * c.val * g⁻¹ * g) v := by simp
        _ = ρ (g * c.val * g⁻¹) (ρ g v) := by rw [map_mul, mul_apply_eq_comp]
    rw [LinearMap.comp_apply, hact]
    exact σ.smoothAverage_apply_apply hC ⟨_, hc'⟩ (ρ g v)
  have hinv : ρ g (σ.smoothAverage hC v) ∈ invariants σ := fun c ↦ by
    have hc' : g⁻¹ * c.val * g ∈ C := by
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp (inv_mem hg) c.val).mp c.prop
    have hfix : ρ (g⁻¹ * c.val * g) (σ.smoothAverage hC v) = σ.smoothAverage hC v :=
      σ.smoothAverage_apply_mem_invariants hC v ⟨_, hc'⟩
    calc σ c (ρ g (σ.smoothAverage hC v))
        = ρ (c.val * g) (σ.smoothAverage hC v) := by simp [σ, map_mul]
      _ = ρ (g * (g⁻¹ * c.val * g)) (σ.smoothAverage hC v) := by simp
      _ = ρ g (σ.smoothAverage hC v) := by rw [map_mul, mul_apply_eq_comp, hfix]
  exact havg.symm.trans (σ.smoothAverage_apply_of_mem_invariants hC hinv)

/-- Applying `e_{I₁} ∘ ρ(s · x_{ab}(w))` to a vector `ρ s v` (`v ∈ V^{I₁}`): if `v w < 1` it
returns `v`, while if `v w = 1` it returns `ρ(diag(-w⁻¹, w)) (e_{I₁} (ρ s v))`. -/
theorem smoothAverage_permutationGL_swap_mul_transvectionUnit (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a < b) {v : V}
    (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {w : K} (hw : Valued.v w ≤ 1) :
    Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL (Equiv.swap a b) * TauCeti.transvectionUnit hab.ne w)
          (ρ (TauCeti.permutationGL (Equiv.swap a b)) v)) =
      if hlt : Valued.v w < 1 then v
      else
        let u : Kˣ := Units.mk0 w (fun h0 ↦ hlt (by simp [h0]))
        ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))
          (Representation.smoothAverage (σ := ρ.comp
            ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
              (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
              (ρ (TauCeti.permutationGL (Equiv.swap a b)) v)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  by_cases hlt : Valued.v w < 1
  · rw [dite_eq_left hlt]
    have hτ2 : τ * τ = 1 := by simp [τ, ← map_mul, Equiv.swap_mul_self]
    have hτv : ρ τ (ρ τ v) = v := by
      rw [← mul_apply_eq_comp, ← map_mul, hτ2, map_one, one_apply_eq_self]
    have hact : ρ (τ * TauCeti.transvectionUnit hab.ne w) (ρ τ v) =
        ρ (TauCeti.transvectionUnit hab.ne' w) v := by
      rw [TauCeti.permutationGL_swap_mul_transvectionUnit_eq_transvectionUnit_mul_permutationGL_swap
        hab.ne w, map_mul, mul_apply_eq_comp, hτv]
    have hfix : ρ (TauCeti.transvectionUnit hab.ne' w) v = v :=
      hv ⟨_, TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab.ne'
        (.inl (heq.lt_one_iff_lt_one.mp hlt))⟩
    rw [hact, hfix, σ.smoothAverage_apply_of_mem_invariants hI hv]
  · rw [dite_eq_right hlt]
    let u : Kˣ := Units.mk0 w (fun h0 ↦ hlt (by simp [h0]))
    have hu' : 𝒪.valuation (u : K) = 1 :=
      heq.eq_one_iff_eq_one.mp (by simpa [u] using le_antisymm hw (not_lt.mp hlt))
    have hu_inv : 𝒪.valuation ((u⁻¹ : Kˣ) : K) ≤ 1 := by simp [hu']
    have hfac : τ * TauCeti.transvectionUnit hab.ne w =
        TauCeti.transvectionUnit hab.ne ((u⁻¹ : Kˣ) : K) *
          TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) *
          TauCeti.transvectionUnit hab.ne' ((u⁻¹ : Kˣ) : K) := by
      simpa only [τ, u, Units.val_mk0] using
        TauCeti.permutationGL_swap_mul_transvectionUnit hab.ne u
    have htl_fix : ρ (TauCeti.transvectionUnit hab.ne' ((u⁻¹ : Kˣ) : K)) (ρ τ v) = ρ τ v := by
      have hswap : Equiv.swap a b b < Equiv.swap a b a := by simp [hab]
      simpa [τ, Equiv.swap_inv] using
        transvectionUnit_apply_permutationGL_inv_eq ρ hv hab.ne' (.inr ⟨hu_inv, hswap⟩)
    have hd_norm : TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) ∈
        Subgroup.normalizer (I₁ : Set (GL m K)) := by
      rw [TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff]
      have hval := 𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b hu'
      intro p q; rw [hval p, hval q]
    have hdrop := σ.smoothAverage_apply_apply hI ⟨_, TauCeti.transvectionUnit_mem_map_iwahoriOne
      (A := 𝒪) hab.ne (.inr ⟨hu_inv, hab⟩)⟩
      (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) (ρ τ v))
    simp only [σ, MonoidHom.comp_apply, Subgroup.coe_subtype] at hdrop
    rw [hfac, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, htl_fix, hdrop,
      smoothAverage_apply_of_mem_normalizer ρ hI hd_norm]

/-- The operator `ρ (diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))` on `V^{I₁}` depends only
on the residue class of `u ∈ 𝒪ˣ`. -/
theorem apply_diagGL_swapDiag_eq_of_sub_lt_one (ρ : Representation R (GL m K) V)
    {a b : m} (hab : a ≠ b) {v : V}
    (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {u u' : Kˣ} (hu : Valued.v (u : K) = 1) (hu' : Valued.v (u' : K) = 1)
    (hsub : Valued.v ((u : K) - (u' : K)) < 1) :
    ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) v =
      ρ (TauCeti.diagGL (Pi.mulSingle a (-u'⁻¹) * Pi.mulSingle b u')) v := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  let d (x : Kˣ) : GL m K := TauCeti.diagGL (Pi.mulSingle a (-x⁻¹) * Pi.mulSingle b x)
  have hmem : (d u')⁻¹ * d u ∈ I₁ := by
    have hd_eq : (d u')⁻¹ * d u = TauCeti.diagGL
        ((Pi.mulSingle a (-u'⁻¹) * Pi.mulSingle b u')⁻¹ *
          (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) := by simp [d]
    rw [hd_eq, TauCeti.diagGL_mem_map_iwahoriOne_iff]
    intro i; rw [← heq.lt_one_iff_lt_one]
    by_cases hia : i = a
    · subst hia
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne hab, mul_one, inv_neg, inv_inv, neg_mul_neg,
        Units.val_mul, Units.val_inv_eq_inv_val]
      have hne : (u : K) ≠ 0 := u.ne_zero
      have hsub_eq : (u' : K) * (u : K)⁻¹ - 1 = -((u : K) - (u' : K)) * (u : K)⁻¹ := by
        field_simp; ring
      rw [hsub_eq, map_mul, Valuation.map_neg, map_inv₀, hu, inv_one, mul_one]; exact hsub
    · by_cases hib : i = b
      · subst hib
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same,
          Pi.mulSingle_eq_of_ne hab.symm, one_mul, Units.val_mul, Units.val_inv_eq_inv_val]
        have hne : (u' : K) ≠ 0 := u'.ne_zero
        have hsub_eq : (u' : K)⁻¹ * (u : K) - 1 = (u' : K)⁻¹ * ((u : K) - (u' : K)) := by field_simp
        rw [hsub_eq, map_mul, map_inv₀, hu', inv_one, one_mul]; exact hsub
      · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hia,
          Pi.mulSingle_eq_of_ne hib, mul_one, inv_one, Units.val_one, sub_self, map_zero,
          zero_lt_one]
  have hfix : ρ ((d u')⁻¹ * d u) v = v := hv ⟨_, hmem⟩
  calc ρ (d u) v = ρ (d u' * ((d u')⁻¹ * d u)) v := by simp
    _ = ρ (d u') (ρ ((d u')⁻¹ * d u) v) := by simp [map_mul]
    _ = ρ (d u') v := by rw [hfix]

/-- Residue-class evaluation of `e_{I₁} (ρ (s · g · x_{ab}(f r)) (ρ s v))` for `g ∈ I₁` and a
residue representative `z ∈ 𝒪` with `s · g · x_{ab}(z) · s ∈ I₁`. -/
theorem smoothAverage_permutationGL_swap_mul_conj_transvectionUnit
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b)
    (uLift : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ → Kˣ)
    (huLift_val : ∀ r, Valued.v (uLift r : K) = 1)
    (huLift_res : ∀ r, IsLocalRing.residue (Valued.v (R := K)).valuationSubring
      ⟨uLift r, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val r).le⟩ = (r : _))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {g : GL m K} {z : (Valued.v (R := K)).valuationSubring}
    (hz : MulAut.conj (TauCeti.permutationGL (Equiv.swap a b))
        (g * TauCeti.transvectionUnit hab.ne (z : K)) ∈
      (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
    (r : IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)
    {fr : (Valued.v (R := K)).valuationSubring}
    (hfr : IsLocalRing.residue (Valued.v (R := K)).valuationSubring fr = r) :
    let 𝒪 := (Valued.v (R := K)).valuationSubring
    letI : DecidableEq (IsLocalRing.ResidueField 𝒪) := Classical.decEq _
    let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
    let σ : Representation R I₁ V := ρ.comp I₁.subtype
    let τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
    σ.smoothAverage hI (ρ (τ * g * TauCeti.transvectionUnit hab.ne (fr : K)) (ρ τ v)) =
      if h0 : r = IsLocalRing.residue 𝒪 z then v
      else
        let u : (IsLocalRing.ResidueField 𝒪)ˣ :=
          Units.mk0 (r - IsLocalRing.residue 𝒪 z) (sub_ne_zero.mpr h0)
        ρ (TauCeti.diagGL (Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-(uLift u)⁻¹) *
            Pi.mulSingle (M := fun _ : m ↦ Kˣ) b (uLift u)))
          (σ.smoothAverage hI (ρ τ v)) := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  have h_prod : τ * g * TauCeti.transvectionUnit hab.ne (fr : K) =
      MulAut.conj τ (g * TauCeti.transvectionUnit hab.ne (z : K)) *
        (τ * TauCeti.transvectionUnit hab.ne ((fr - z : 𝒪) : K)) := by
    simp only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left]
    rw [← TauCeti.transvectionUnit_add, AddSubgroupClass.coe_sub, add_sub_cancel]
  have hdrop : σ.smoothAverage hI (ρ (MulAut.conj τ (g *
      TauCeti.transvectionUnit hab.ne (z : K)))
      (ρ (τ * TauCeti.transvectionUnit hab.ne ((fr - z : 𝒪) : K)) (ρ τ v))) =
      σ.smoothAverage hI (ρ (τ * TauCeti.transvectionUnit hab.ne ((fr - z : 𝒪) : K)) (ρ τ v)) :=
    σ.smoothAverage_apply_apply hI ⟨_, hz⟩ _
  dsimp only
  rw [h_prod, map_mul, mul_apply_eq_comp, hdrop,
    smoothAverage_permutationGL_swap_mul_transvectionUnit ρ hI hab.lt hv
      ((Valuation.mem_valuationSubring_iff _ _).mp (fr - z).prop)]
  have hiff : Valued.v (((fr - z : 𝒪) : K)) < 1 ↔ r = IsLocalRing.residue 𝒪 z := by
    rw [AddSubgroupClass.coe_sub,
      ← Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K)), hfr]
  by_cases h0 : r = IsLocalRing.residue 𝒪 z
  · rw [dite_eq_left (hiff.mpr h0), dite_eq_left h0]
  · rw [dite_eq_right (mt hiff.mp h0), dite_eq_right h0]
    have hw_val : Valued.v (((fr - z : 𝒪) : K)) = 1 :=
      le_antisymm ((Valuation.mem_valuationSubring_iff _ _).mp (fr - z).prop)
        (not_lt.mp (mt hiff.mp h0))
    let u : (IsLocalRing.ResidueField 𝒪)ˣ :=
      Units.mk0 (r - IsLocalRing.residue 𝒪 z) (sub_ne_zero.mpr h0)
    have hres : IsLocalRing.residue 𝒪 (fr - z) =
        IsLocalRing.residue 𝒪
          ⟨uLift u, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val u).le⟩ := by
      rw [map_sub, hfr, huLift_res]; rfl
    exact apply_diagGL_swapDiag_eq_of_sub_lt_one ρ hab.ne
      (σ.smoothAverage_apply_mem_invariants hI _) hw_val (huLift_val u)
      ((Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mp hres)

/-- **Pro-`p` Iwahori quadratic relation on `V^{I₁}`.** For adjacent `a ⋖ b`, simple reflection
`s = permutationGL (Equiv.swap a b)`, and any residue-class lift `uLift : kˣ → Kˣ` with
`residue (uLift r) = r`, the operator `T_s v = e_{I₁} (ρ s v)` on `V^{I₁}` satisfies
`q • T_s (T_s v) = v + ∑ r : kˣ, ρ(diag(-uLift(r)⁻¹, uLift(r))) (T_s v)`. -/
theorem card_residueField_nsmul_smoothAverage_permutationGL_swap_sq
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b)
    (uLift : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ → Kˣ)
    (huLift_val : ∀ r, Valued.v (uLift r : K) = 1)
    (huLift_res : ∀ r, IsLocalRing.residue (Valued.v (R := K)).valuationSubring
      ⟨uLift r, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val r).le⟩ = (r : _))
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    let 𝒪 := (Valued.v (R := K)).valuationSubring
    letI : DecidableEq (IsLocalRing.ResidueField 𝒪) := Classical.decEq _
    letI : Fintype (IsLocalRing.ResidueField 𝒪) :=
      @Fintype.ofFinite _ (TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne hab.lt)
    let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
    let σ : Representation R I₁ V := ρ.comp I₁.subtype
    let τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
    Nat.card (IsLocalRing.ResidueField 𝒪) • σ.smoothAverage hI (ρ τ (σ.smoothAverage hI (ρ τ v))) =
      v + ∑ r : (IsLocalRing.ResidueField 𝒪)ˣ,
        ρ (TauCeti.diagGL (Pi.mulSingle (M := fun _ : m ↦ Kˣ) a (-(uLift r)⁻¹) *
            Pi.mulSingle (M := fun _ : m ↦ Kˣ) b (uLift r)))
          (σ.smoothAverage hI (ρ τ v)) := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring; let k := IsLocalRing.ResidueField 𝒪
  let : Fintype k :=
    @Fintype.ofFinite _ (TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne hab.lt)
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  choose f hf using (IsLocalRing.residue_surjective (R := 𝒪))
  let y : V := ∑ r : k, ρ (TauCeti.transvectionUnit hab.ne (f r : K)) (ρ τ v)
  have h_mean : σ.smoothAverage hI y = Nat.card k • σ.smoothAverage hI (ρ τ v) := by
    rw [map_sum, Finset.sum_congr rfl fun r _ ↦ ?_, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
    exact σ.smoothAverage_apply_apply hI ⟨_, TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪)
      hab.ne (.inr ⟨𝒪.valuation_le_one (f r), hab.lt⟩)⟩ (ρ τ v)
  let rhs : V := v + ∑ r : kˣ,
    ρ (TauCeti.diagGL (Pi.mulSingle a (-(uLift r)⁻¹) * Pi.mulSingle b (uLift r)))
      (σ.smoothAverage hI (ρ τ v))
  have h_const (g : I₁) : (σ.smoothAverage hI ∘ₗ ρ τ) (σ g y) = rhs := by
    obtain ⟨z, hz⟩ :=
      TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab g.prop
    have hsum_eq : (σ.smoothAverage hI ∘ₗ ρ τ) (σ g y) =
        ∑ r : k, if h0 : r = IsLocalRing.residue 𝒪 z then v else
          let u : kˣ := Units.mk0 (r - IsLocalRing.residue 𝒪 z) (sub_ne_zero.mpr h0)
          ρ (TauCeti.diagGL (Pi.mulSingle a (-(uLift u)⁻¹) * Pi.mulSingle b (uLift u)))
            (σ.smoothAverage hI (ρ τ v)) := by
      simp only [y, σ, LinearMap.comp_apply, map_sum, MonoidHom.comp_apply, Subgroup.coe_subtype]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simpa only [map_mul, mul_apply_eq_comp] using
          smoothAverage_permutationGL_swap_mul_conj_transvectionUnit ρ hI hab uLift huLift_val
            huLift_res hv hz r (hf r)
    rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (IsLocalRing.residue 𝒪 z)),
      dite_eq_left rfl]
    congr 1
    exact Finset.sum_bij (fun r hr ↦ Units.mk0 (r - IsLocalRing.residue 𝒪 z)
      (sub_ne_zero.mpr (Finset.mem_erase.mp hr).1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg Units.val h))
      (fun u _ ↦ ⟨(u : k) + IsLocalRing.residue 𝒪 z, Finset.mem_erase.mpr
        ⟨fun h ↦ u.ne_zero (by simpa using congrArg (· - IsLocalRing.residue 𝒪 z) h),
          Finset.mem_univ _⟩, Units.ext (by simp)⟩)
      (fun r hr ↦ by rw [dite_eq_right (Finset.mem_erase.mp hr).1])
  have havg := σ.map_smoothAverage_of_forall_apply_eq hI (σ.smoothAverage hI ∘ₗ ρ τ) fun g ↦ by
    rw [h_const g, ← h_const 1]; simp
  have h1 : (σ.smoothAverage hI ∘ₗ ρ τ) y = rhs := by
    simpa only [map_one, one_apply_eq_self] using h_const 1
  simpa only [h_mean, h1, LinearMap.comp_apply, map_nsmul] using havg

/-- Intertwining of `T_s` with the unit diagonal operator `ρ (diag(-u⁻¹, u))` on `V^{I₁}`:
`T_s (ρ (diag(-u⁻¹, u)) v) = ρ (diag(u, -u⁻¹)) (T_s v)`. -/
theorem smoothAverage_permutationGL_swap_apply_diagGL_swapDiag (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ≠ b) {u : Kˣ} (hu : Valued.v (u : K) = 1) (v : V) :
    Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL (Equiv.swap a b))
          (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) v)) =
      ρ (TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)))
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
            (ρ (TauCeti.permutationGL (Equiv.swap a b)) v)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hu' : 𝒪.valuation (u : K) = 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).eq_one_iff_eq_one.mp hu
  have hconj : TauCeti.permutationGL (Equiv.swap a b) *
      TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) =
      TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)) *
        TauCeti.permutationGL (Equiv.swap a b) := by
    have h := TauCeti.permutationGL_mul_diagGL (Equiv.swap a b)
      (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)
    rw [h]
    congr 2; ext i
    by_cases hia : i = a
    · subst hia; simp [Pi.mulSingle_eq_of_ne hab, Pi.mulSingle_eq_of_ne hab.symm]
    · by_cases hib : i = b
      · subst hib; simp [Pi.mulSingle_eq_of_ne hab, Pi.mulSingle_eq_of_ne hab.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Pi.mulSingle_eq_of_ne hia,
          Pi.mulSingle_eq_of_ne hib]
  have hd'_norm : TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)) ∈
      Subgroup.normalizer (I₁ : Set (GL m K)) := by
    rw [TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff]
    have hval (p : m) :
        𝒪.valuation ((Pi.mulSingle (M := fun _ : m ↦ Kˣ) a u *
          Pi.mulSingle (M := fun _ : m ↦ Kˣ) b (-u⁻¹)) p : K) = 1 := by
      by_cases hpa : p = a
      · subst hpa; simp [hab, hu']
      · by_cases hpb : p = b
        · subst hpb; simp [hab.symm, hu']
        · simp [hpa, hpb]
    intro p q; rw [hval p, hval q]
  have hact : ρ (TauCeti.permutationGL (Equiv.swap a b))
      (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) v) =
      ρ (TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)))
        (ρ (TauCeti.permutationGL (Equiv.swap a b)) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
  rw [hact, smoothAverage_apply_of_mem_normalizer ρ hI hd'_norm]

/-- Every unit `r` of the residue field of `𝒪 = (Valued.v (R := K)).valuationSubring` lifts to a
unit `u : Kˣ` with `Valued.v u = 1`. -/
theorem exists_valuation_eq_one_residue_eq
    (r : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ) :
    ∃ (u : Kˣ) (hu : Valued.v (u : K) = 1),
      IsLocalRing.residue (Valued.v (R := K)).valuationSubring
        ⟨u, (Valuation.mem_valuationSubring_iff _ _).mpr hu.le⟩ = (r : _) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := 𝒪) (r : IsLocalRing.ResidueField 𝒪)
  have hx_val : Valued.v (x : K) = 1 := by
    refine le_antisymm ((Valuation.mem_valuationSubring_iff _ _).mp x.prop) (not_lt.mp fun h ↦ ?_)
    have h0 : IsLocalRing.residue 𝒪 x = 0 := by
      have h' : Valued.v ((x : K) - (0 : 𝒪)) < 1 := by simpa using h
      simpa using (Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mpr h'
    exact r.ne_zero (hx.symm.trans h0)
  exact ⟨Units.mk0 (x : K) (fun h0 ↦ by simp [h0] at hx_val), hx_val, by simpa using hx⟩

/-- Intertwining of `T_s` with the lifted residue-unit diagonal operator `d r` sends `r` to
`-r⁻¹`. -/
theorem smoothAverage_permutationGL_swap_apply_diagGL_lift (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ≠ b)
    (uLift : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ → Kˣ)
    (huLift_val : ∀ r, Valued.v (uLift r : K) = 1)
    (huLift_res : ∀ r, IsLocalRing.residue (Valued.v (R := K)).valuationSubring
      ⟨uLift r, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val r).le⟩ = (r : _))
    (r : (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)ˣ) (v : V) :
    Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL (Equiv.swap a b))
          (ρ (TauCeti.diagGL (Pi.mulSingle a (-(uLift r)⁻¹) * Pi.mulSingle b (uLift r))) v)) =
      ρ (TauCeti.diagGL (Pi.mulSingle a (-(uLift (-r⁻¹))⁻¹) * Pi.mulSingle b (uLift (-r⁻¹))))
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
            (ρ (TauCeti.permutationGL (Equiv.swap a b)) v)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let k := IsLocalRing.ResidueField 𝒪
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  rw [smoothAverage_permutationGL_swap_apply_diagGL_swapDiag ρ hI hab (huLift_val r)]
  have hneg_val : Valued.v ((-(uLift r)⁻¹ : Kˣ) : K) = 1 := by simp [huLift_val r]
  have hres : IsLocalRing.residue 𝒪
      ⟨(-(uLift r)⁻¹ : Kˣ), (Valuation.mem_valuationSubring_iff _ _).mpr hneg_val.le⟩ =
      IsLocalRing.residue 𝒪
      ⟨uLift (-r⁻¹), (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val _).le⟩ := by
    rw [huLift_res]
    refine mul_right_cancel₀ r.ne_zero ?_
    have h1 : (⟨(-(uLift r)⁻¹ : Kˣ),
        (Valuation.mem_valuationSubring_iff _ _).mpr hneg_val.le⟩ : 𝒪) *
        ⟨uLift r, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val r).le⟩ = -1 :=
      Subtype.ext (by simp)
    have hmul : IsLocalRing.residue 𝒪
        ⟨(-(uLift r)⁻¹ : Kˣ), (Valuation.mem_valuationSubring_iff _ _).mpr hneg_val.le⟩ *
        (r : k) = -1 := by
      rw [← huLift_res r, ← map_mul, h1, map_neg, map_one]
    rw [hmul]; simp
  simpa using apply_diagGL_swapDiag_eq_of_sub_lt_one ρ hab
    (σ.smoothAverage_apply_mem_invariants hI _) hneg_val (huLift_val (-r⁻¹))
    ((Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mp hres)

/-- **Bijectivity of `T_s` on `V^{I₁}`.** For adjacent `a ⋖ b`, the operator
`T_s(v) = e_{I₁} (ρ (permutationGL (swap a b)) v)` is bijective on `V^{I₁}` with explicit
two-sided inverse `S_s(v) = q • T_s v - ∑ u : kˣ, ρ(diag(-u⁻¹, u)) v`. -/
theorem invariants_smoothAverage_permutationGL_swap_bijective (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) :
    Function.Bijective (fun x : invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ↦
      (⟨Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
          (ρ (TauCeti.permutationGL (Equiv.swap a b)) x.val),
        Representation.smoothAverage_apply_mem_invariants (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI _⟩ :
        invariants (ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype))) := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring; let k := IsLocalRing.ResidueField 𝒪
  let : Fintype k :=
    @Fintype.ofFinite _ (TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne hab.lt)
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  choose uLift huLift_val huLift_res using
    (exists_valuation_eq_one_residue_eq (K := K) (Γ₀ := Γ₀))
  let d (r : kˣ) : GL m K :=
    TauCeti.diagGL (Pi.mulSingle a (-(uLift r)⁻¹) * Pi.mulSingle b (uLift r))
  have hd_inv (r : kˣ) (x : invariants σ) : ρ (d r) x.val ∈ invariants σ := fun c ↦ by
    have hd_norm : d r ∈ Subgroup.normalizer (I₁ : Set (GL m K)) := by
      rw [TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff]
      have hval := 𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b
        ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).eq_one_iff_eq_one.mp
          (huLift_val r))
      intro p q; rw [hval p, hval q]
    have hfix : ρ ((d r)⁻¹ * c.val * d r) x.val = x.val :=
      x.prop ⟨_, (Subgroup.mem_normalizer_iff.mp (inv_mem hd_norm) c.val).mp c.prop⟩
    calc σ c (ρ (d r) x.val) = ρ (d r * ((d r)⁻¹ * c.val * d r)) x.val := by
          simp [σ, map_mul, mul_assoc]
      _ = ρ (d r) x.val := by rw [map_mul, mul_apply_eq_comp, hfix]
  let T : invariants σ → invariants σ :=
    fun x ↦ ⟨σ.smoothAverage hI (ρ τ x.val), σ.smoothAverage_apply_mem_invariants hI _⟩
  let S : invariants σ → invariants σ := fun x ↦
    ⟨Nat.card k • (T x).val - ∑ r : kˣ, ρ (d r) x.val,
      Submodule.sub_mem _ (nsmul_mem (T x).prop (Nat.card k))
        (Submodule.sum_mem _ fun r _ ↦ hd_inv r x)⟩
  have hST : Function.LeftInverse S T := fun x ↦ Subtype.ext <| sub_eq_iff_eq_add.mpr <|
    card_residueField_nsmul_smoothAverage_permutationGL_swap_sq ρ hI hab uLift huLift_val
      huLift_res x.prop
  have hTS : Function.RightInverse S T := fun x ↦ Subtype.ext <| by
    have hsum : ∑ r : kˣ, σ.smoothAverage hI (ρ τ (ρ (d r) x.val)) =
        ∑ r : kˣ, ρ (d r) (T x).val :=
      (Finset.sum_congr rfl fun r _ ↦ smoothAverage_permutationGL_swap_apply_diagGL_lift ρ hI
        hab.ne uLift huLift_val huLift_res r x.val).trans <|
        Fintype.sum_equiv (Equiv.inv kˣ |>.trans (Equiv.neg kˣ)) _ _ (fun _ ↦ rfl)
    calc (T (S x)).val
        = Nat.card k • (T (T x)).val - ∑ r : kˣ, ρ (d r) (T x).val := by
          simp only [T, S, map_sub, map_nsmul, map_sum, hsum]
      _ = x.val := by
          rw [card_residueField_nsmul_smoothAverage_permutationGL_swap_sq ρ hI hab uLift
            huLift_val huLift_res x.prop, add_sub_cancel_right]
  exact ⟨hST.injective, hTS.surjective⟩

/-- Length additivity on `V^{I₁}`: for adjacent `a ⋖ b` with `π b < π a`,
`T_{swap a b} (T_{(π * swap a b)⁻¹} v) = T_{π⁻¹} v`. -/
theorem invariants_smoothAverage_permutationGL_swap_comp (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {π : Equiv.Perm m} {a b : m} (hab : a ⋖ b) (hπ : π b < π a)
    {v : V} (hv : v ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    let 𝒪 := (Valued.v (R := K)).valuationSubring
    letI : DecidableEq (IsLocalRing.ResidueField 𝒪) := Classical.decEq _
    let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
    let σ : Representation R I₁ V := ρ.comp I₁.subtype
    σ.smoothAverage hI (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (σ.smoothAverage hI (ρ (TauCeti.permutationGL (π * Equiv.swap a b)⁻¹) v))) =
      σ.smoothAverage hI (ρ (TauCeti.permutationGL π⁻¹) v) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  have hφ : ∀ g ∈ I₁, ∀ z : V, σ.smoothAverage hI (ρ g z) = σ.smoothAverage hI z :=
    fun g hg z ↦ σ.smoothAverage_apply_apply hI ⟨g, hg⟩ z
  have hz (r : 𝒪) : ρ (TauCeti.transvectionUnit hab.ne (r : K))
      (ρ (TauCeti.permutationGL (π * Equiv.swap a b)⁻¹) v) =
      ρ (TauCeti.permutationGL (π * Equiv.swap a b)⁻¹) v := by
    have hlt : (π * Equiv.swap a b) a < (π * Equiv.swap a b) b := by
      simp [Equiv.Perm.mul_apply, hπ]
    exact transvectionUnit_apply_permutationGL_inv_eq ρ (A := 𝒪) (σ := π * Equiv.swap a b)
      (r := (r : K)) hv hab.ne (Or.inr ⟨𝒪.valuation_le_one r, hlt⟩)
  have hprod : (TauCeti.permutationGL (Equiv.swap a b) *
      TauCeti.permutationGL (π * Equiv.swap a b)⁻¹ : GL m K) = TauCeti.permutationGL π⁻¹ := by
    rw [← map_mul]; simp [_root_.mul_inv_rev]
  have hact : ρ (TauCeti.permutationGL (Equiv.swap a b))
      (ρ (TauCeti.permutationGL (π * Equiv.swap a b)⁻¹) v) =
      ρ (TauCeti.permutationGL π⁻¹) v := by
    rw [← mul_apply_eq_comp, ← map_mul, hprod]
  dsimp only
  rw [map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit ρ hI hab
    (σ.smoothAverage hI) hφ hz, hact]

/-- **Bijectivity of `T_{π⁻¹}` on `V^{I₁}`.** For every permutation `π : Equiv.Perm m`, the
operator `v ↦ e_{I₁} (ρ (permutationGL π⁻¹) v)` is bijective on `V^{I₁}`. -/
theorem invariants_smoothAverage_permutationGL_inv_bijective (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (π : Equiv.Perm m) :
    Function.Bijective (fun x : invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) ↦
      (⟨Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
          (ρ (TauCeti.permutationGL π⁻¹) x.val),
        Representation.smoothAverage_apply_mem_invariants (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI _⟩ :
        invariants (ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype))) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let T (τ : Equiv.Perm m) : invariants σ → invariants σ :=
    fun x ↦ ⟨σ.smoothAverage hI (ρ (TauCeti.permutationGL τ⁻¹) x.val),
      σ.smoothAverage_apply_mem_invariants hI _⟩
  suffices h : ∀ k : ℕ, ∀ τ : Equiv.Perm m, (Finset.univ.inversions τ).card = k →
      Function.Bijective (T τ) from h _ π rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hcard
    by_cases hmono : Monotone τ
    · have hT1 : T τ = id := funext fun x ↦ Subtype.ext <| by
        simp [T, τ.eq_one_of_monotone hmono, σ.smoothAverage_apply_of_mem_invariants hI x.prop]
      rw [hT1]; exact Function.bijective_id
    · obtain ⟨a, b, hab, hlt⟩ := exists_covBy_inversion_of_not_monotone hmono
      have hcard_lt : (Finset.univ.inversions (τ * Equiv.swap a b)).card < k :=
        hcard ▸ Finset.card_inversions_comp_swap_lt
          (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab.lt, hlt⟩)
      have hcomp : T τ = T (Equiv.swap a b) ∘ T (τ * Equiv.swap a b) := funext fun x ↦
        Subtype.ext <| by
          simpa [T, Equiv.swap_inv] using
            (invariants_smoothAverage_permutationGL_swap_comp ρ hI hab hlt x.prop).symm
      rw [hcomp]
      have hTs : Function.Bijective (T (Equiv.swap a b)) := by
        simpa [T, Equiv.swap_inv] using
          invariants_smoothAverage_permutationGL_swap_bijective ρ hI hab
      exact hTs.comp (ih _ hcard_lt (τ * Equiv.swap a b) rfl)

end SwapBijective

section UOperatorBijective

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]

/-- The product of the two complementary shift-diagonal normalisers
`n_{-a} = permutationGL (Equiv.addRight (-a))⁻¹ * diagGL s_{-a}` and
`n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` is the central scalar matrix
`diagGL (fun _ ↦ ϖ⁻¹)` for `a ≠ 0`. -/
theorem addRight_neg_mul_addRight_eq_diagGL {N : ℕ} [NeZero N] (ϖ : Kˣ) {a : Fin N} (ha : a ≠ 0) :
    (TauCeti.permutationGL (Equiv.addRight (-a))⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1)) *
      (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) =
      TauCeti.diagGL (fun _ : Fin N ↦ ϖ⁻¹) := by
  let s : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let s' : Fin N → Kˣ := fun i ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  have hcomm : TauCeti.diagGL s' * TauCeti.permutationGL π⁻¹ =
      TauCeti.permutationGL π⁻¹ * TauCeti.diagGL (s' ∘ (π⁻¹ : Equiv.Perm (Fin N))) :=
    TauCeti.diagGL_mul_permutationGL π⁻¹ s'
  calc (TauCeti.permutationGL (Equiv.addRight (-a))⁻¹ * TauCeti.diagGL s') *
        (TauCeti.permutationGL π⁻¹ * TauCeti.diagGL s)
      = (TauCeti.permutationGL (Equiv.addRight (-a))⁻¹ * TauCeti.permutationGL π⁻¹) *
          (TauCeti.diagGL (s' ∘ (π⁻¹ : Equiv.Perm (Fin N))) * TauCeti.diagGL s) := by
          rw [mul_assoc, ← mul_assoc (TauCeti.diagGL s'), hcomm]; group
    _ = TauCeti.diagGL (fun _ : Fin N ↦ ϖ⁻¹) := by
        have hp : (Equiv.addRight (-a))⁻¹ * π⁻¹ = 1 := by ext i; simp [π, add_assoc]
        rw [← map_mul, hp, map_one, one_mul, ← map_mul]
        congr 1; ext i
        have hneg : (-a : Fin N).val = N - a.val := by rw [Fin.val_neg]; simp [ha]
        have hπi : π.symm i = i - a := by simp [π, sub_eq_add_neg]
        by_cases hi : a ≤ i
        · have hnot : ¬ (-a : Fin N) ≤ i - a := by
            rw [Fin.le_def, Fin.coe_sub_iff_le.mpr hi, hneg]; omega
          simp [s', s, hπi, hi, hnot]
        · have hle : (-a : Fin N) ≤ i - a := by
            have : i.val < a.val := not_le.mp hi
            have h1 : (i - a).val = N - a.val + i.val := by
              rw [Fin.sub_def]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
            rw [Fin.le_def, h1, hneg]; omega
          simp [s', s, hπi, hi, hle]

/-- The inverse of the shift-diagonal normaliser
`n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` preserves `V^{I₁}`. -/
theorem apply_addRight_inv_mul_diagGL_inv_mem_invariants {N : ℕ} [NeZero N]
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
    (a : Fin N) {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ x ∈
      invariants (ρ.comp
        ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne (Fin N) 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  have hscalar (y : V) (hy : y ∈ invariants σ) :
      ρ (TauCeti.diagGL (fun _ : Fin N ↦ ϖ)) y ∈ invariants σ := fun c ↦ by
    have hcomm : c.val * TauCeti.diagGL (fun _ : Fin N ↦ ϖ) =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) * c.val := by
      ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    have hfix : ρ c.val y = y := hy c
    calc σ c (ρ (TauCeti.diagGL (fun _ : Fin N ↦ ϖ)) y)
        = ρ (c.val * TauCeti.diagGL (fun _ : Fin N ↦ ϖ)) y := by simp [σ, map_mul]
      _ = ρ (TauCeti.diagGL (fun _ : Fin N ↦ ϖ)) (ρ c.val y) := by
          rw [hcomm, map_mul, mul_apply_eq_comp]
      _ = ρ (TauCeti.diagGL (fun _ : Fin N ↦ ϖ)) y := by rw [hfix]
  by_cases ha0 : a = 0
  · have hinv0 : (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) := by
      have hs0 : (fun i : Fin N ↦ if (0 : Fin N) ≤ i then ϖ⁻¹ else 1) = fun _ ↦ ϖ⁻¹ := by
        ext i; simp
      rw [ha0, Equiv.addRight_zero, inv_one, map_one, one_mul, hs0, ← map_inv]; rfl
    rw [hinv0]; exact hscalar x hx
  · let n' : GL (Fin N) K := TauCeti.permutationGL (Equiv.addRight (-a))⁻¹ *
      TauCeti.diagGL (fun i : Fin N ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1)
    have hn'_inv : ρ n' x ∈ invariants σ := by
      have heq : ρ.uOperator I₁ hI n' x = ρ n' x := ρ.uOperator_apply_of_forall_mem I₁ hI
        (fun c hc ↦ 𝒪.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne hϖ hϖ_max (-a) hc) hx
      exact heq ▸ ρ.uOperator_apply_mem_invariants I₁ hI n' x
    have hinv_eq : (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) * n' := by
      apply mul_right_cancel (b := TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))
      rw [inv_mul_cancel, mul_assoc, addRight_neg_mul_addRight_eq_diagGL ϖ ha0, ← map_mul]
      have : (fun _ : Fin N ↦ ϖ) * (fun _ : Fin N ↦ ϖ⁻¹) = 1 := by ext i; simp
      rw [this, map_one]
    rw [hinv_eq, map_mul, mul_apply_eq_comp]
    exact hscalar _ hn'_inv

/-- For a uniformizer `ϖ : Kˣ` of `(Valued.v (R := K)).valuationSubring` and any `a : Fin N`, the
pro-`p` Iwahori `U`-operator for `s_a i = if a ≤ i then ϖ⁻¹ else 1` is bijective on `V^{I₁}`. -/
theorem iwahoriUOperatorHom_inv_uniformizer_bijective {N : ℕ}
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
    Function.Bijective (ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1),
        (Valued.v (R := K)).valuationSubring.valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid
          hϖ.le a⟩) := by
  classical
  have : NeZero N := ⟨Nat.ne_zero_of_lt a.isLt⟩
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne (Fin N) 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let s : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  let n : GL (Fin N) K := TauCeti.permutationGL π⁻¹ * TauCeti.diagGL s
  have hn_inv (x : invariants σ) : ρ n x.val ∈ invariants σ := by
    have heq : ρ.uOperator I₁ hI n x.val = ρ n x.val := ρ.uOperator_apply_of_forall_mem I₁ hI
      (fun c hc ↦ 𝒪.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne hϖ hϖ_max a hc) x.prop
    exact heq ▸ ρ.uOperator_apply_mem_invariants I₁ hI n x.val
  let L : invariants σ → invariants σ := fun x ↦ ⟨ρ n x.val, hn_inv x⟩
  let L' : invariants σ → invariants σ := fun x ↦
    ⟨ρ n⁻¹ x.val, apply_addRight_inv_mul_diagGL_inv_mem_invariants ρ hI hϖ hϖ_max a x.prop⟩
  have hL_bij : Function.Bijective L :=
    ⟨Function.LeftInverse.injective (g := L') (fun x ↦ Subtype.ext (by simp [L, L'])),
     Function.RightInverse.surjective (g := L') (fun x ↦ Subtype.ext (by simp [L, L']))⟩
  have hcomp : ⇑(ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL s,
        𝒪.valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid hϖ.le a⟩) =
      (fun y : invariants σ ↦
        (⟨σ.smoothAverage hI (ρ (TauCeti.permutationGL (π⁻¹)⁻¹) y.val),
          σ.smoothAverage_apply_mem_invariants hI _⟩ : invariants σ)) ∘ L := by
    ext x
    have hmul : TauCeti.permutationGL (π⁻¹)⁻¹ * n = TauCeti.diagGL s := by simp [n, ← mul_assoc]
    have hact : ρ (TauCeti.permutationGL (π⁻¹)⁻¹) (ρ n x.val) = ρ (TauCeti.diagGL s) x.val := by
      rw [← mul_apply_eq_comp, ← map_mul, hmul]
    simp only [Function.comp_apply, L, coe_iwahoriUOperatorHom_apply, uOperator_apply, hact]; rfl
  rw [hcomp]
  exact (invariants_smoothAverage_permutationGL_inv_bijective ρ hI π⁻¹).comp hL_bij

/-- **Bijectivity of a strictly dominant `U_t` operator at pro-`p` Iwahori level.**
Given a uniformizer `ϖ : Kˣ` of `𝒪 = (Valued.v (R := K)).valuationSubring`, there exists a
strictly dominant diagonal element `t : Fin N → Kˣ` (with `i ↦ 𝒪.valuation (t i)` strictly
increasing) such that `ρ.iwahoriUOperatorHom hI ⟨diagGL t, _⟩` is bijective on `V^{I₁}`. -/
theorem exists_strictMono_iwahoriUOperatorHom_bijective {N : ℕ}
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
      Function.Bijective (ρ.iwahoriUOperatorHom hI
        ⟨TauCeti.diagGL t,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht.monotone⟩) := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hinv_gt : 1 < 𝒪.valuation ((ϖ⁻¹ : Kˣ) : K) := by
    simpa [Units.val_inv_eq_inv_val] using (one_lt_inv₀ (pos_iff_ne_zero.mpr (by simp))).mpr hϖ
  let s (a : Fin N) : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let ds (a : Fin N) : 𝒪.valuation.dominantDiagSubmonoid (Fin N) :=
    ⟨TauCeti.diagGL (s a), 𝒪.valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid hϖ.le a⟩
  let t : Fin N → Kˣ := ((List.finRange N).map s).prod
  have ht_eq : t = ∏ a : Fin N, s a := (Fin.prod_univ_def s).symm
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
      Function.Bijective f := by
    simp only [List.mem_map]; rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
    exact iwahoriUOperatorHom_inv_uniformizer_bijective ρ hI hϖ hϖ_max a
  exact List.prod_induction _ (fun _ _ hf hg ↦ hf.comp hg) Function.bijective_id hmem

end UOperatorBijective

end Representation
