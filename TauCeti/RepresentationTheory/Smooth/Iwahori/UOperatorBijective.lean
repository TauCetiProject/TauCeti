/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Data.Finset.Inversions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Iwahori.Basic
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation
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
`s = permutationGL (Equiv.swap a b)`, the operator `T_s(v) := e_{I₁} (ρ s v)` on `V^{I₁}` satisfies
the pro-`p` Iwahori quadratic relation
(`Representation.card_residueField_nsmul_smoothAverage_permutationGL_swap_sq`). Together with the
conjugation identity `s · diag(-u⁻¹, u) · s = diag(u, -u⁻¹)` and the involution `u ↦ -u⁻¹` on `kˣ`,
the quadratic relation gives a two-sided inverse to `T_s` on `V^{I₁}`, proving `T_s` is bijective.

Combined with length additivity `T_s (T_{(π · s)⁻¹} v) = T_{π⁻¹} v` whenever `π b < π a` (from
`Representation.map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit`), every
permutation operator `T_{π⁻¹}` is bijective on `V^{I₁}`. On `GL_N(K)` with a uniformizer
`ϖ ∈ Kˣ`, factoring `diagGL s_a = permutationGL (Equiv.addRight a) * n_a` where `n_a` normalises
`I₁` shows that `U_{s_a}` is bijective on `V^{I₁}`, and taking the product over `a : Fin N`
produces a strictly dominant `t : Fin N → Kˣ` whose `U_t` operator is bijective on `V^{I₁}`.

## Main results

* `Representation.smoothAverage_permutationGL_swap_apply_diagGL_mulSingle_neg_inv_mul_mulSingle`:
  `T_s (ρ (diag(-u⁻¹, u)) v) = ρ (diag(u, -u⁻¹)) (T_s v)` for `v u = 1`.
* `Representation.smoothAverage_permutationGL_swap_apply_diagGL_lift`:
  `T_s (ρ (diag(-uLift(r)⁻¹, uLift(r))) v) = ρ (diag(-uLift(-r⁻¹)⁻¹, uLift(-r⁻¹))) (T_s v)`.
* `Representation.invariantsUOperator_permutationGL_swap_bijective`:
  `invariantsUOperator I₁ hI (permutationGL (swap a b))` is bijective on `V^{I₁}` for every
  adjacent pair `a ⋖ b`.
* `Representation.smoothAverage_permutationGL_swap_smoothAverage_permutationGL_mul_swap_inv`
  : `T_s (T_{(π · s)⁻¹} v) = T_{π⁻¹} v` for `a ⋖ b` with `π b < π a`.
* `Representation.invariantsUOperator_permutationGL_inv_bijective`:
  `invariantsUOperator I₁ hI (permutationGL π⁻¹)` is bijective on `V^{I₁}` for every
  `π : Equiv.Perm m`.
* `Representation.apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants` and
  `Representation.apply_permutationGL_addRight_inv_mul_diagGL_inv_mem_invariants`:
  `ρ (permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a)` and its inverse preserve `V^{I₁}`.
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

/-- Intertwining of `T_s` with `ρ (diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))`:
`T_s (ρ (diag(-u⁻¹, u)) v) = ρ (diag(u, -u⁻¹)) (T_s v)` for `Valued.v u = 1`. -/
theorem smoothAverage_permutationGL_swap_apply_diagGL_mulSingle_neg_inv_mul_mulSingle
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} {u : Kˣ} (hu : Valued.v (u : K) = 1) (v : V) :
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
  have hu' : 𝒪.valuation (u : K) = 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).eq_one_iff_eq_one.mp hu
  have hnorm : TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)) ∈
      Subgroup.normalizer (((TauCeti.iwahoriOne m 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K)) : Subgroup (GL m K)) : Set (GL m K)) :=
    mul_comm (Pi.mulSingle (M := fun _ : m ↦ Kˣ) a u) _ ▸
      TauCeti.diagGL_mulSingle_neg_inv_mul_mulSingle_mem_normalizer_map_iwahoriOne (a := b) (b := a)
        hu'
  have hconj : TauCeti.permutationGL (Equiv.swap a b) *
      TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) =
      TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)) *
        TauCeti.permutationGL (Equiv.swap a b) := by
    by_cases hab : a = b
    · subst hab
      have hs : Equiv.swap a a = (1 : Equiv.Perm m) := Equiv.swap_self a
      rw [hs, map_one, one_mul, mul_one, mul_comm]
    have h := TauCeti.permutationGL_mul_diagGL (Equiv.swap a b)
      (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)
    rw [h]; congr 2; ext i
    by_cases hia : i = a
    · subst hia; simp [Pi.mulSingle_eq_of_ne hab, Pi.mulSingle_eq_of_ne (Ne.symm hab)]
    · by_cases hib : i = b
      · subst hib; simp [Pi.mulSingle_eq_of_ne hab, Pi.mulSingle_eq_of_ne (Ne.symm hab)]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib, Pi.mulSingle_eq_of_ne hia,
          Pi.mulSingle_eq_of_ne hib]
  have hact : ρ (TauCeti.permutationGL (Equiv.swap a b))
      (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) v) =
      ρ (TauCeti.diagGL (Pi.mulSingle a u * Pi.mulSingle b (-u⁻¹)))
        (ρ (TauCeti.permutationGL (Equiv.swap a b)) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
  rw [hact, smoothAverage_apply_of_mem_normalizer ρ hI hnorm]

/-- Intertwining of `T_s` with residue-unit lifts:
`T_s (ρ (diag(-uLift(r)⁻¹, uLift(r))) v) = ρ (diag(-uLift(-r⁻¹)⁻¹, uLift(-r⁻¹))) (T_s v)`. -/
theorem smoothAverage_permutationGL_swap_apply_diagGL_lift (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m}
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
  rw [smoothAverage_permutationGL_swap_apply_diagGL_mulSingle_neg_inv_mul_mulSingle ρ hI
    (huLift_val r)]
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
  simpa using apply_diagGL_mulSingle_neg_inv_mul_mulSingle_eq_of_sub_lt_one ρ
    (σ.smoothAverage_apply_mem_invariants hI _) hneg_val (huLift_val (-r⁻¹))
    ((Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K))).mp hres)

/-- **Bijectivity of `T_s` on `V^{I₁}`.** For adjacent `a ⋖ b`, the operator
`invariantsUOperator I₁ hI (permutationGL (swap a b))` is bijective on `V^{I₁}`, with two-sided
inverse `v ↦ q • T_s v - ∑ u : kˣ, ρ (diag(-u⁻¹, u)) v`. -/
theorem invariantsUOperator_permutationGL_swap_bijective (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) :
    Function.Bijective (ρ.invariantsUOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) hI
      (TauCeti.permutationGL (Equiv.swap a b))) := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring; let k := IsLocalRing.ResidueField 𝒪
  let : Fintype k :=
    @Fintype.ofFinite _ (TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne hab.lt)
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  choose lift𝒪 hlift𝒪 using IsLocalRing.surjective_units_map_of_local_ringHom
    (IsLocalRing.residue 𝒪) IsLocalRing.residue_surjective inferInstance
  let uLift (r : kˣ) : Kˣ := Units.map (algebraMap 𝒪 K).toMonoidHom (lift𝒪 r)
  have huLift_val (r : kˣ) : Valued.v (uLift r : K) = 1 :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).eq_one_iff_eq_one.mpr
      (𝒪.valuation_unit (lift𝒪 r))
  have huLift_res (r : kˣ) : IsLocalRing.residue 𝒪
      ⟨uLift r, (Valuation.mem_valuationSubring_iff _ _).mpr (huLift_val r).le⟩ = (r : k) := by
    simpa [uLift] using congrArg Units.val (hlift𝒪 r)
  let d (r : kˣ) : GL m K :=
    TauCeti.diagGL (Pi.mulSingle a (-(uLift r)⁻¹) * Pi.mulSingle b (uLift r))
  have hd_inv (r : kˣ) (x : invariants σ) : ρ (d r) x.val ∈ invariants σ :=
    ρ.invariants_le_comap_of_forall_conj_mem (fun c hc ↦ by
      have hnorm := TauCeti.diagGL_mulSingle_neg_inv_mul_mulSingle_mem_normalizer_map_iwahoriOne
        (A := 𝒪) (a := a) (b := b) (u := uLift r) (𝒪.valuation_unit (lift𝒪 r))
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp (inv_mem hnorm) c).mp hc) x.prop
  let T : invariants σ →ₗ[R] invariants σ := ρ.invariantsUOperator I₁ hI τ
  have hT_val (x : invariants σ) : (T x).val = σ.smoothAverage hI (ρ τ x.val) := by
    simp only [T, coe_invariantsUOperator_apply, uOperator_apply, σ]
  let S : invariants σ → invariants σ := fun x ↦
    ⟨Nat.card k • (T x).val - ∑ r : kˣ, ρ (d r) x.val,
      Submodule.sub_mem _ (nsmul_mem (T x).prop (Nat.card k))
        (Submodule.sum_mem _ fun r _ ↦ hd_inv r x)⟩
  have hST : Function.LeftInverse S T := fun x ↦ Subtype.ext <| sub_eq_iff_eq_add.mpr <| by
    simpa only [hT_val] using card_residueField_nsmul_smoothAverage_permutationGL_swap_sq ρ hI hab
      uLift huLift_val huLift_res x.prop
  have hTS : Function.RightInverse S T := fun x ↦ Subtype.ext <| by
    have hsum : ∑ r : kˣ, σ.smoothAverage hI (ρ τ (ρ (d r) x.val)) =
        ∑ r : kˣ, ρ (d r) (T x).val :=
      (Finset.sum_congr rfl fun r _ ↦ by
        rw [hT_val]; exact smoothAverage_permutationGL_swap_apply_diagGL_lift ρ hI
          uLift huLift_val huLift_res r x.val).trans <|
        Fintype.sum_equiv (Equiv.inv kˣ |>.trans (Equiv.neg kˣ)) _ _ (fun _ ↦ rfl)
    calc (T (S x)).val
        = Nat.card k • (T (T x)).val - ∑ r : kˣ, ρ (d r) (T x).val := by
          simp only [hT_val, S, map_sub, map_nsmul, map_sum, hsum]
      _ = x.val := by
          simp only [hT_val]
          rw [card_residueField_nsmul_smoothAverage_permutationGL_swap_sq ρ hI hab uLift
            huLift_val huLift_res x.prop, add_sub_cancel_right]
  exact ⟨hST.injective, hTS.surjective⟩

/-- Length additivity on `V^{I₁}`: for adjacent `a ⋖ b` with `π b < π a`,
`T_{swap a b} (T_{(π * swap a b)⁻¹} v) = T_{π⁻¹} v`. -/
theorem smoothAverage_permutationGL_swap_smoothAverage_permutationGL_mul_swap_inv
    (ρ : Representation R (GL m K) V)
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
    Representation.smoothAverage (σ := ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
      (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
          (ρ (TauCeti.permutationGL (π * Equiv.swap a b)⁻¹) v))) =
      Representation.smoothAverage (σ := ρ.comp
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (TauCeti.permutationGL π⁻¹) v) := by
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
  rw [map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit ρ hI hab
    (σ.smoothAverage hI) hφ hz, hact]

/-- **Bijectivity of `T_{π⁻¹}` on `V^{I₁}`.** For every permutation `π : Equiv.Perm m`, the
operator `v ↦ e_{I₁} (ρ (permutationGL π⁻¹) v)` is bijective on `V^{I₁}`. -/
theorem invariantsUOperator_permutationGL_inv_bijective (ρ : Representation R (GL m K) V)
    [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    (π : Equiv.Perm m) :
    Function.Bijective (ρ.invariantsUOperator
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))) hI
      (TauCeti.permutationGL π⁻¹)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  let T (τ : Equiv.Perm m) : invariants σ → invariants σ :=
    ρ.invariantsUOperator I₁ hI (TauCeti.permutationGL τ⁻¹)
  suffices h : ∀ k : ℕ, ∀ τ : Equiv.Perm m, (Finset.univ.inversions τ).card = k →
      Function.Bijective (T τ) from h _ π rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hcard
    by_cases hmono : Monotone τ
    · have hT1 : T τ = id := funext fun x ↦ Subtype.ext <| by
        simp [T, τ.eq_one_of_monotone hmono]
      rw [hT1]; exact Function.bijective_id
    · obtain ⟨a, b, hab, hlt⟩ := exists_covBy_inversion_of_not_monotone hmono
      have hcard_lt : (Finset.univ.inversions (τ * Equiv.swap a b)).card < k :=
        hcard ▸ Finset.card_inversions_comp_swap_lt
          (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab.lt, hlt⟩)
      have hcomp : T τ = T (Equiv.swap a b) ∘ T (τ * Equiv.swap a b) := funext fun x ↦
        Subtype.ext <| by
          simpa [T, coe_invariantsUOperator_apply, uOperator_apply, Equiv.swap_inv] using
            (smoothAverage_permutationGL_swap_smoothAverage_permutationGL_mul_swap_inv
              ρ hI hab hlt x.prop).symm
      rw [hcomp]
      have hTs : Function.Bijective (T (Equiv.swap a b)) := by
        simpa [T, Equiv.swap_inv] using
          invariantsUOperator_permutationGL_swap_bijective ρ hI hab
      exact hTs.comp (ih _ hcard_lt (τ * Equiv.swap a b) rfl)

end SwapBijective

section UOperatorBijective

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]

/-- The shift-diagonal normaliser `n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a`
preserves `V^{I₁}`. -/
theorem apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants {N : ℕ} [NeZero N]
    (ρ : Representation R (GL (Fin N) K) V)
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (a : Fin N) {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ρ (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) x ∈
      invariants (ρ.comp
        ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) :=
  ρ.invariants_le_comap_of_forall_conj_mem
    (fun _ hc ↦ (Valued.v (R := K)).valuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne
      hϖ hϖ_max a hc) hx

/-- The inverse of the shift-diagonal normaliser
`n_a = permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` preserves `V^{I₁}`. -/
theorem apply_permutationGL_addRight_inv_mul_diagGL_inv_mem_invariants {N : ℕ} [NeZero N]
    (ρ : Representation R (GL (Fin N) K) V)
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
  have hscalar_conj : ∀ c ∈ I₁,
      (TauCeti.diagGL (fun _ : Fin N ↦ ϖ))⁻¹ * c * TauCeti.diagGL (fun _ : Fin N ↦ ϖ) ∈ I₁ := by
    have hnorm : TauCeti.diagGL (fun _ : Fin N ↦ ϖ) ∈ Subgroup.normalizer (I₁ : Set _) := by
      rw [TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff]
      intro _ _; rfl
    exact fun c hc ↦ by
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp (inv_mem hnorm) c).mp hc
  by_cases ha0 : a = 0
  · have hinv0 : (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) := by
      have hs0 : (fun i : Fin N ↦ if (0 : Fin N) ≤ i then ϖ⁻¹ else 1) = fun _ ↦ ϖ⁻¹ := by
        ext i; simp
      rw [ha0, Equiv.addRight_zero, inv_one, map_one, one_mul, hs0, ← map_inv]
      simp [Pi.inv_def]
    rw [hinv0]; exact ρ.invariants_le_comap_of_forall_conj_mem hscalar_conj hx
  · let n' : GL (Fin N) K := TauCeti.permutationGL (Equiv.addRight (-a))⁻¹ *
      TauCeti.diagGL (fun i : Fin N ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1)
    have hn'_inv :=
      apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants ρ hϖ hϖ_max (-a) hx
    have hinv_eq : (TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ =
        TauCeti.diagGL (fun _ : Fin N ↦ ϖ) * n' := by
      apply mul_right_cancel (b := TauCeti.permutationGL (Equiv.addRight a)⁻¹ *
        TauCeti.diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))
      rw [inv_mul_cancel, mul_assoc,
        TauCeti.permutationGL_addRight_neg_inv_mul_diagGL_mul_permutationGL_addRight_inv_mul_diagGL
          ϖ ha0,
        ← map_mul]
      have : (fun _ : Fin N ↦ ϖ) * (fun _ : Fin N ↦ ϖ⁻¹) = 1 := by ext i; simp
      rw [this, map_one]
    rw [hinv_eq, map_mul, mul_apply_eq_comp]
    exact ρ.invariants_le_comap_of_forall_conj_mem hscalar_conj hn'_inv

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
  let L : invariants σ → invariants σ := fun x ↦
    ⟨ρ n x.val, apply_permutationGL_addRight_inv_mul_diagGL_mem_invariants ρ hϖ hϖ_max a x.prop⟩
  let L' : invariants σ → invariants σ := fun x ↦
    ⟨ρ n⁻¹ x.val,
      apply_permutationGL_addRight_inv_mul_diagGL_inv_mem_invariants ρ hϖ hϖ_max a x.prop⟩
  have hL_bij : Function.Bijective L :=
    ⟨Function.LeftInverse.injective (g := L') (fun x ↦ Subtype.ext (by simp [L, L'])),
     Function.RightInverse.surjective (g := L') (fun x ↦ Subtype.ext (by simp [L, L']))⟩
  have hcomp : ⇑(ρ.iwahoriUOperatorHom hI
      ⟨TauCeti.diagGL s,
        𝒪.valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid hϖ.le a⟩) =
      ⇑(ρ.invariantsUOperator I₁ hI (TauCeti.permutationGL (π⁻¹)⁻¹)) ∘ L := by
    funext x; apply Subtype.ext
    have hmul : TauCeti.permutationGL (π⁻¹)⁻¹ * n = TauCeti.diagGL s := by simp [n, ← mul_assoc]
    have hact : ρ (TauCeti.permutationGL (π⁻¹)⁻¹) (ρ n x.val) = ρ (TauCeti.diagGL s) x.val := by
      rw [← mul_apply_eq_comp, ← map_mul, hmul]
    simp only [Function.comp_apply, L, coe_iwahoriUOperatorHom_apply, coe_invariantsUOperator_apply,
      uOperator_apply, hact, σ, I₁, 𝒪]
  rw [hcomp]
  exact (invariantsUOperator_permutationGL_inv_bijective ρ hI π⁻¹).comp hL_bij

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
