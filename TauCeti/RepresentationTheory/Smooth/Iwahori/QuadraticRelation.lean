/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
public import TauCeti.RepresentationTheory.Smooth.Averaging

import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# The Iwahori–Hecke quadratic relation at pro-`p` Iwahori level

Let `K` be a valued field with valuation subring `𝒪` and finite residue field `k` of cardinality
`q`, and let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`.
For an adjacent pair `a ⋖ b` in a finite linear order `m`, let `s = permutationGL (Equiv.swap a b)`
be the corresponding simple reflection.

The rank-two factorization in `GL₂(K)` (embedded in `GL_m(K)` at indices `a, b`),
`s · x_{ab}(u) = x_{ab}(u⁻¹) · diag(-u⁻¹, u) · x_{ba}(u⁻¹)` (`u ∈ Kˣ`), separates the `q` residue
classes of `𝒪` into the single class of `0` (which conjugates across `s` into `I₁`) and the `q - 1`
unit classes (which factor into `I₁`, a unit diagonal matrix, and a lower transvection). Over any
commutative ring `R`, when `I₁` is compact and has invertible pro-order over `R`
(`TauCeti.HasUnitProOrder R I₁`), averaging over `I₁` yields the pro-`p` Iwahori quadratic relation
for any smooth `R`-linear representation `ρ` of `GL_m(K)` and any `I₁`-invariant `R`-linear map
`φ : V →ₗ[R] W` into an arbitrary `R`-module `W`:
`q • φ (ρ s (smoothAverage_{I₁} x)) = φ (ρ s x) + (q - 1) • c`,
whenever `x` is fixed by the lower transvections `x_{ba}(r)` (`r ∈ 𝒪`) and `φ (ρ d x) = c` on the
unit diagonal matrices `d = diag(-u⁻¹, u)` (`v u = 1`).

## Main results

* `Representation.card_residueField_nsmul_apply_permutationGL_swap_smoothAverage`: the quadratic
  relation `q • φ (ρ s (smoothAverage_{I₁} x)) = φ (ρ s x) + (q - 1) • c`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), 5–48.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.exists_swap_conj_mem_proIwahori`, `New.quadratic_relation`.
-/

public section

open Matrix

namespace Representation

variable {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [LinearOrder m]

private theorem apply_permutationGL_swap_mul_transvectionUnit {R V W : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρ : Representation R (GL m K) V) {a b : m} (hab : a < b) (φ : V →ₗ[R] W) {x : V} (c : W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ z : V, φ (ρ g z) = φ z)
    (hx : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) x = x)
    (hc : ∀ u : Kˣ, Valued.v (u : K) = 1 →
      φ (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c)
    {w : K} (hw : Valued.v w ≤ 1) :
    φ (ρ (TauCeti.permutationGL (Equiv.swap a b) * TauCeti.transvectionUnit hab.ne w) x) =
      if Valued.v w < 1 then φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) x) else c := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  rcases hw.lt_or_eq with hw_lt | hw_eq
  · rw [ite_eq_left hw_lt]
    rw [TauCeti.permutationGL_swap_mul_transvectionUnit_eq_transvectionUnit_mul_permutationGL_swap
      hab.ne w, map_mul, mul_apply_eq_comp]
    exact hφ _ ((TauCeti.transvectionUnit_mem_map_iwahoriOne_iff (A := 𝒪) hab.ne' w).mpr
      (.inr ⟨hab, heq.lt_one_iff_lt_one.mp hw_lt⟩)) _
  · rw [ite_eq_right hw_eq.not_lt]
    let u : Kˣ := Units.mk0 w (fun h0 ↦ by simp [h0] at hw_eq)
    have hu_val : (u : K) = w := Units.val_mk0 _
    have hu_inv : Valued.v ((u⁻¹ : Kˣ) : K) ≤ 1 := by simp [u, hw_eq]
    set d : GL m K := TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)
    have hfac : TauCeti.permutationGL (Equiv.swap a b) * TauCeti.transvectionUnit hab.ne w =
        TauCeti.transvectionUnit hab.ne ((u⁻¹ : Kˣ) : K) * d *
          TauCeti.transvectionUnit hab.ne.symm ((u⁻¹ : Kˣ) : K) := by
      simpa only [d, hu_val] using TauCeti.permutationGL_swap_mul_transvectionUnit hab.ne u
    have hu_mem : ((u⁻¹ : Kˣ) : K) ∈ 𝒪 :=
      (Valuation.mem_valuationSubring_iff _ _).mpr hu_inv
    rw [hfac]
    simp only [map_mul, mul_apply_eq_comp]
    rw [hx ⟨((u⁻¹ : Kˣ) : K), hu_mem⟩,
      hφ _ ((TauCeti.transvectionUnit_mem_map_iwahoriOne_iff (A := 𝒪) hab.ne (u⁻¹ : Kˣ)).mpr
        (.inl ⟨hab, heq.le_one_iff_le_one.mp hu_inv⟩))]
    exact hc u (hu_val.symm ▸ hw_eq)

/-- The Iwahori–Hecke quadratic relation at pro-`p` Iwahori level: let `ρ` be a smooth `R`-linear
representation of `GL_m(K)` (`IsSmooth ρ`), let `I₁ ⊆ GL_m(K)` be the pro-`p` Iwahori subgroup
assumed compact with invertible pro-order over `R` (`TauCeti.HasUnitProOrder R I₁`), and let `k`
be the residue field of `𝒪` of cardinality `q` (finite by compactness of `I₁`). For adjacent
indices `a ⋖ b`, the simple reflection `s = permutationGL (Equiv.swap a b)`, an `I₁`-invariant
`R`-linear map `φ : V →ₗ[R] W`, and a vector `x : V` fixed by all integral lower transvections
`x_{ba}(r)` (`r ∈ 𝒪`) with `φ (ρ d x) = c` for every unit diagonal matrix `d = diag(-u⁻¹, u)`
(`v u = 1`), `q • φ (ρ s (smoothAverage_{I₁} x)) = φ (ρ s x) + (q - 1) • c`. -/
theorem card_residueField_nsmul_apply_permutationGL_swap_smoothAverage {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommMonoid W] [Module R W]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) (φ : V →ₗ[R] W) {x : V} (c : W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ z : V, φ (ρ g z) = φ z)
    (hx : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) x = x)
    (hc : ∀ u : Kˣ, Valued.v (u : K) = 1 →
      φ (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c) :
    Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) •
        φ (ρ (TauCeti.permutationGL (Equiv.swap a b))
          (Representation.smoothAverage (σ := ρ.comp
            ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
              (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI x)) =
      φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) x) +
        (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1) • c := by
  classical
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let k := IsLocalRing.ResidueField 𝒪
  let I₁ : Subgroup (GL m K) :=
    (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Representation R I₁ V := ρ.comp I₁.subtype
  have : Fintype k :=
    @Fintype.ofFinite _ (TauCeti.finite_residueField_of_compactSpace_map_iwahoriOne hab.lt)
  set τ : GL m K := TauCeti.permutationGL (Equiv.swap a b)
  choose f hf using (IsLocalRing.residue_surjective (R := 𝒪))
  let y : V := ∑ r : k, ρ (TauCeti.transvectionUnit hab.ne (f r : K)) x
  have h_mean : σ.smoothAverage hI y = Nat.card k • σ.smoothAverage hI x := by
    rw [map_sum, Finset.sum_congr rfl fun r _ ↦ ?_, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card]
    let g : I₁ := ⟨TauCeti.transvectionUnit hab.ne (f r : K),
      (TauCeti.transvectionUnit_mem_map_iwahoriOne_iff (A := 𝒪) hab.ne (f r : K)).mpr
        (.inl ⟨hab.lt, 𝒪.valuation_le_one (f r)⟩)⟩
    simpa only [σ, g, MonoidHom.comp_apply, Subgroup.coe_subtype] using
      σ.smoothAverage_apply_apply hI g x
  have h_const (g : I₁) : (φ ∘ₗ ρ τ) (σ g y) = φ (ρ τ x) + (Nat.card k - 1) • c := by
    obtain ⟨z, hz⟩ :=
      TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hab g.prop
    have h_term (r : k) :
        φ (ρ (τ * g.val * TauCeti.transvectionUnit hab.ne (f r : K)) x) =
          if r = IsLocalRing.residue _ z then φ (ρ τ x) else c := by
      have h_prod : τ * g.val * TauCeti.transvectionUnit hab.ne (f r : K) =
          MulAut.conj τ (g.val * TauCeti.transvectionUnit hab.ne (z : K)) *
            (τ * TauCeti.transvectionUnit hab.ne ((f r - z : 𝒪) : K)) := by
        simp only [MulAut.conj_apply, mul_assoc, inv_mul_cancel_left]
        rw [← TauCeti.transvectionUnit_add, AddSubgroupClass.coe_sub, add_sub_cancel]
      rw [h_prod, map_mul, mul_apply_eq_comp, hφ _ hz,
        apply_permutationGL_swap_mul_transvectionUnit ρ hab.lt φ c hφ hx hc
          ((Valuation.mem_valuationSubring_iff _ _).mp (f r - z).prop)]
      refine if_congr ?_ rfl rfl
      rw [AddSubgroupClass.coe_sub,
        ← Valuation.residue_eq_residue_iff_sub_lt_one (Valued.v (R := K)), hf]
    simp only [y, σ, LinearMap.comp_apply, map_sum, MonoidHom.comp_apply,
      Subgroup.coe_subtype, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, h_term]
    simp [Finset.sum_ite, Finset.filter_ne', Finset.card_filter, Nat.card_eq_fintype_card]
  have havg := σ.map_smoothAverage_of_forall_apply_eq hI (φ ∘ₗ ρ τ) fun g ↦ by
    rw [h_const g, ← h_const 1]; simp
  have h1 : (φ ∘ₗ ρ τ) y = φ (ρ τ x) + (Nat.card k - 1) • c := by
    simpa only [map_one, one_apply_eq_self] using h_const 1
  simpa only [h_mean, h1, LinearMap.comp_apply, map_nsmul] using havg

end Representation
