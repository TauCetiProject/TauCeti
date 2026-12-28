/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Top-degree continuous alternating forms

Top-degree continuous alternating maps over a commutative ring, with values in any module, are
determined by their value on a basis (`ContinuousAlternatingMap.apply_eq_det_smul`), which vanishes
only for the zero map (`ContinuousAlternatingMap.map_basis_eq_zero_iff`). Proportionality of
top-degree maps on a basis extends to every tuple, even across an equivalence of finite index types
(`ContinuousAlternatingMap.apply_comp_equiv_eq_smul_of_apply_basis`). Pullback by a continuous
linear endomorphism scales the map by its determinant
(`ContinuousAlternatingMap.compContinuousLinearMap_eq_det_smul`), and pullback along a continuous
linear map `A : E → F` scales the value on a basis `b` of `E` by `det (C⁻¹ ∘ A)` for any linear
equivalence `C : E ≃ F`, with the target evaluated on the transported basis `C ∘ b`
(`ContinuousAlternatingMap.compContinuousLinearMap_apply_basis_map`).

Above the top degree, continuous alternating maps valued in a torsion-free module over an integral
domain with the strong rank condition vanish on a finite-rank domain
(`ContinuousAlternatingMap.eq_zero_of_finrank_lt`), and so do pullbacks along continuous linear
maps whose range has finite rank less than the degree
(`ContinuousAlternatingMap.compContinuousLinearMap_eq_zero_of_finrank_range_lt`).

A top-degree form on `ι → R`, with values in any module, that is the determinant times a fixed
vector vanishes exactly when that vector does
(`ContinuousAlternatingMap.eq_zero_iff_of_apply_eq_det_smul`).

Over a division ring, if a scalar-valued top-degree form `ω` does not vanish on a tuple `u`, then
every module-valued top-degree form `ω'` satisfies `ω' v = (ω v / ω u) • ω' u`
(`ContinuousAlternatingMap.apply_eq_div_smul`).

A top-degree form on a product `V × W` that agrees with a product of top-degree forms on `V` and
`W` on one block basis `((B₁, 0), (0, B₂))` agrees with it on every block family
`((u, 0), (0, w))` (`ContinuousAlternatingMap.apply_sumElim_eq_mul_of_apply_basis` and
`ContinuousAlternatingMap.apply_append_eq_mul_of_apply_basis`).

No compatibility between the topology and the module structure is required for those statements,
except that writing the pullback as a scalar multiple of the map needs continuous scalar
multiplication on the codomain.
-/

public section

namespace ContinuousAlternatingMap

section CommRing

variable {R E F ι : Type*} [CommRing R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

/-- A top-degree continuous alternating map is determined by its value on a basis. -/
theorem apply_eq_det_smul [Fintype ι] [DecidableEq ι] (ω : E [⋀^ι]→L[R] F)
    (b : Module.Basis ι R E) (v : ι → E) :
    ω v = b.det v • ω b := by
  simpa only [coe_toAlternatingMap, AlternatingMap.smulRight_apply] using
    congr($(AlternatingMap.eq_basis_det_smulRight b ω.toAlternatingMap) v)

/-- A top-degree scalar-valued continuous alternating form is determined by its scalar coefficient
in a basis. -/
theorem apply_eq_det_mul [TopologicalSpace R] [Fintype ι] [DecidableEq ι] (ω : E [⋀^ι]→L[R] R)
    (b : Module.Basis ι R E) (v : ι → E) :
    ω v = b.det v * ω b := by
  rw [apply_eq_det_smul ω b v, smul_eq_mul]

/-- Proportionality of top-degree continuous alternating maps on a basis extends to every tuple,
even when their finite index types are identified by an equivalence. -/
theorem apply_comp_equiv_eq_smul_of_apply_basis {ι' : Type*} [Finite ι] (e : ι' ≃ ι)
    (α : E [⋀^ι']→L[R] F) (ω : E [⋀^ι]→L[R] F) (B : Module.Basis ι R E) (c : R)
    (hB : α (B ∘ e) = c • ω B) (v : ι → E) :
    α (v ∘ e) = c • ω v := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype ι' := Fintype.ofEquiv ι e.symm
  rw [α.apply_eq_det_smul (B.reindex e.symm), Module.Basis.coe_reindex, Equiv.symm_symm, hB,
    Module.Basis.det_reindex, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    smul_comm, ← ω.apply_eq_det_smul B]

/-- **An endomorphism scales a top-degree continuous alternating map by its determinant.** Here
`ω` is of top degree in the sense that its index type indexes a basis `b` of `E`; the basis does
not occur in the conclusion. -/
theorem compContinuousLinearMap_eq_det_smul [Finite ι] [ContinuousConstSMul R F]
    (b : Module.Basis ι R E) (ω : E [⋀^ι]→L[R] F) (A : E →L[R] E) :
    ω.compContinuousLinearMap A = A.toLinearMap.det • ω :=
  toAlternatingMap_injective <| AlternatingMap.compLinearMap_eq_det_smul b ω.toAlternatingMap
    A.toLinearMap

/-- Pullback along a continuous linear map `A : E → F` scales the value of a top-degree
continuous alternating map on a basis `b` of `E` by the determinant of `C⁻¹ ∘ A` for any linear
equivalence `C : E ≃ F`, with the target evaluated on the transported basis `C ∘ b` of `F`. -/
theorem compContinuousLinearMap_apply_basis_map [Finite ι] {G : Type*} [AddCommGroup G]
    [Module R G] [TopologicalSpace G] (ω : F [⋀^ι]→L[R] G) (b : Module.Basis ι R E)
    (A : E →L[R] F) (C : E ≃ₗ[R] F) :
    (ω.compContinuousLinearMap A) b =
      ((C.symm : F →ₗ[R] E) ∘ₗ (A : E →ₗ[R] F)).det • ω (b.map C) := by
  have h := congr($(AlternatingMap.compLinearMap_eq_det_smul b
    (ω.toAlternatingMap.compLinearMap (C : E →ₗ[R] F))
    ((C.symm : F →ₗ[R] E) ∘ₗ (A : E →ₗ[R] F))) b)
  simpa [Function.comp_def, Module.Basis.coe_map] using h

/-- Pullback of a top-degree scalar coefficient multiplies by the determinant. -/
theorem compContinuousLinearMap_apply_basis [TopologicalSpace R] [Finite ι] (ω : E [⋀^ι]→L[R] R)
    (b : Module.Basis ι R E) (A : E →L[R] E) :
    (ω.compContinuousLinearMap A) b = A.toLinearMap.det * ω b := by
  simpa [smul_eq_mul, Module.Basis.coe_map, Function.comp_def] using
    compContinuousLinearMap_apply_basis_map ω b A (LinearEquiv.refl R E)

/-- A top-degree continuous alternating map vanishes on a basis exactly when it is zero. -/
@[simp]
theorem map_basis_eq_zero_iff [Finite ι] (ω : E [⋀^ι]→L[R] F) (b : Module.Basis ι R E) :
    ω b = 0 ↔ ω = 0 := by
  rw [← coe_toAlternatingMap, AlternatingMap.map_basis_eq_zero_iff',
    ← toAlternatingMap_zero, toAlternatingMap_injective.eq_iff]

/-- A nonzero top-degree continuous alternating map is nonzero on every basis. -/
theorem map_basis_ne_zero_iff [Finite ι] (ω : E [⋀^ι]→L[R] F) (b : Module.Basis ι R E) :
    ω b ≠ 0 ↔ ω ≠ 0 :=
  not_congr (ω.map_basis_eq_zero_iff b)

/-- A top-degree form on `ι → R` with values in any module, which is the determinant form times
a fixed vector `c`, vanishes exactly when `c` does. -/
theorem eq_zero_iff_of_apply_eq_det_smul [TopologicalSpace R] [Fintype ι] [DecidableEq ι]
    {G : Type*} [AddCommMonoid G] [Module R G] [TopologicalSpace G]
    {ω : (ι → R) [⋀^ι]→L[R] G} {c : G} (h : ∀ v, ω v = (Matrix.of v).det • c) :
    ω = 0 ↔ c = 0 := by
  refine ⟨fun hω ↦ ?_, fun hc ↦ ext fun v ↦ by simp [h, hc]⟩
  have hI : (Matrix.of fun i : ι ↦ (Pi.single i 1 : ι → R)) = 1 :=
    Matrix.ext fun _ _ ↦ Matrix.one_eq_pi_single.symm
  simpa [hω, hI] using (h fun i ↦ Pi.single i 1).symm

end CommRing

section AboveTopDegree

variable {K E F ι : Type*} [Ring K] [IsDomain K] [StrongRankCondition K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

/-- A continuous alternating map in more variables than the dimension of its domain is zero. -/
theorem eq_zero_of_finrank_lt [Module.Finite K E] [Module.IsTorsionFree K F] [Fintype ι]
    (f : E [⋀^ι]→L[K] F) (h : Module.finrank K E < Fintype.card ι) : f = 0 := by
  ext v
  exact f.toAlternatingMap.map_linearDependent v fun hv ↦ hv.fintype_card_le_finrank.not_gt h

/-- The pullback of a continuous alternating map along a continuous linear map whose range has
dimension less than the number of variables is zero. -/
theorem compContinuousLinearMap_eq_zero_of_finrank_range_lt {G : Type*} [AddCommGroup G]
    [Module K G] [TopologicalSpace G] [Module.IsTorsionFree K G] [Fintype ι] (f : F [⋀^ι]→L[K] G)
    (A : E →L[K] F) [Module.Finite K (LinearMap.range (A : E →ₗ[K] F))]
    (h : Module.finrank K (LinearMap.range (A : E →ₗ[K] F)) < Fintype.card ι) :
    f.compContinuousLinearMap A = 0 := by
  ext v
  rw [compContinuousLinearMap_apply, FunLike.coe_zero, Pi.zero_apply]
  refine f.toAlternatingMap.map_linearDependent _ fun hv ↦ ?_
  -- The family `A ∘ v` lies in the range of `A`, whose dimension is too small.
  have hv' : LinearIndependent K fun i ↦
      (⟨A (v i), LinearMap.mem_range_self _ _⟩ : LinearMap.range (A : E →ₗ[K] F)) :=
    LinearIndependent.of_comp (LinearMap.range (A : E →ₗ[K] F)).subtype hv
  exact hv'.fintype_card_le_finrank.not_gt h

end AboveTopDegree

section DivisionRing

variable {K E F ι : Type*} [DivisionRing K] [TopologicalSpace K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

/-- **A top-degree form is determined by any tuple on which a scalar top-degree form does not
vanish.** If `ω` is a scalar-valued top-degree form on `E` with `ω u ≠ 0`, then every
module-valued top-degree form `ω'` on `E` satisfies `ω' v = (ω v / ω u) • ω' u`. -/
theorem apply_eq_div_smul [Fintype ι] (hE : Module.finrank K E = Fintype.card ι)
    (ω : E [⋀^ι]→L[K] K) (ω' : E [⋀^ι]→L[K] F) {u : ι → E} (hω : ω u ≠ 0) (v : ι → E) :
    ω' v = (ω v / ω u) • ω' u := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim v u, div_self hω, one_smul]
  · have : Module.Finite K E := Module.finite_of_finrank_pos (hE.symm ▸ Fintype.card_pos)
    have hli : LinearIndependent K u := by
      by_contra hli
      exact hω (ω.toAlternatingMap.map_linearDependent u hli)
    by_cases hcomm : ∀ a b : K, a * b = b * a
    · let : Field K := { ‹DivisionRing K› with mul_comm := hcomm }
      let b := basisOfLinearIndependentOfCardEqFinrank hli hE.symm
      have hb : ⇑b = u := coe_basisOfLinearIndependentOfCardEqFinrank hli hE.symm
      rw [ω'.apply_eq_det_smul b v, ω.apply_eq_det_mul b v, hb, mul_div_cancel_right₀ _ hω]
    · push Not at hcomm
      obtain ⟨a, b, hab⟩ := hcomm
      by_cases hcard : 1 < Fintype.card ι
      · -- Over a noncommutative division ring, no alternating form of degree `≥ 2` is nonzero.
        obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hcard
        set f := ω.toAlternatingMap
        let u' := Function.update u i (a • u i + b • u j)
        have hswap : f (Function.update (Function.update u j (u i)) i (u j)) = -f u := by
          have hfun : Function.update (Function.update u j (u i)) i (u j) = u ∘ Equiv.swap i j := by
            ext k; grind [Function.update_apply]
          rw [hfun, f.map_swap u hij]
        have hw0 : f (Function.update u' j (a • u i + b • u j)) = 0 :=
          f.map_eq_zero_of_eq _ (by simp [u', hij]) hij
        have h1 : f (Function.update u' j (u i)) = -(b * f u) := by
          have h0 : f (Function.update (Function.update u j (u i)) i (u i)) = 0 :=
            f.map_eq_zero_of_eq _ (by simp [hij.symm]) hij
          simp only [u', Function.update_comm hij, f.map_update_add, f.map_update_smul, smul_eq_mul,
            hswap, h0, mul_zero, zero_add, mul_neg]
        have h2 : f (Function.update u' j (u j)) = a * f u := by
          simp only [u', Function.update_comm hij, Function.update_eq_self, f.map_update_add,
            f.map_update_smul, smul_eq_mul, f.map_update_self u hij, mul_zero, add_zero]
        rw [f.map_update_add, f.map_update_smul, f.map_update_smul, smul_eq_mul, smul_eq_mul,
          h1, h2, mul_neg, ← mul_assoc, ← mul_assoc, neg_add_eq_sub, ← sub_mul] at hw0
        exact absurd ((mul_eq_zero.mp hw0).resolve_left (sub_ne_zero.mpr hab.symm)) hω
      · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        let B := basisOfLinearIndependentOfCardEqFinrank hli hE.symm
        have hB : ⇑B = u := coe_basisOfLinearIndependentOfCardEqFinrank hli hE.symm
        have hv : v = Function.update u i₀ (B.repr (v i₀) i₀ • u i₀) := by
          ext i
          rw [Subsingleton.elim i i₀, Function.update_self, ← hB]
          exact ((Fintype.sum_subsingleton (fun j ↦ B.repr (v i₀) j • B j) i₀).symm.trans
            (B.sum_repr (v i₀))).symm
        rw [hv, ω.map_update_smul, ω'.map_update_smul, Function.update_eq_self, smul_eq_mul,
          mul_div_cancel_right₀ _ hω]

end DivisionRing

section Prod

variable {R V W : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [AddCommGroup W] [Module R W] [TopologicalSpace W]

/-- **Top-degree forms on a product are multiplicative on block families once they are on one
block basis.** Let `Φ`, `Φ₁`, and `Φ₂` be top-degree forms on `V × W`, `V`, and `W`. If
`Φ((B₁, 0), (0, B₂)) = Φ₁(B₁) · Φ₂(B₂)` for bases `B₁` of `V` and `B₂` of `W`, then
`Φ((u, 0), (0, w)) = Φ₁(u) · Φ₂(w)` for all families `u` in `V` and `w` in `W`. -/
theorem apply_sumElim_eq_mul_of_apply_basis {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (Φ : (V × W) [⋀^ι₁ ⊕ ι₂]→L[R] R) (Φ₁ : V [⋀^ι₁]→L[R] R) (Φ₂ : W [⋀^ι₂]→L[R] R)
    (B₁ : Module.Basis ι₁ R V) (B₂ : Module.Basis ι₂ R W)
    (h : Φ (Sum.elim (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))) = Φ₁ B₁ * Φ₂ B₂)
    (u : ι₁ → V) (w : ι₂ → W) :
    Φ (Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j))) = Φ₁ u * Φ₂ w := by
  classical
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let : Fintype ι₂ := Fintype.ofFinite ι₂
  have hB : ⇑(B₁.prod B₂) = Sum.elim (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j)) := by
    ext (i | j) <;> simp
  have huw : Sum.elim (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j)) =
      Sum.elim (LinearMap.inl R V W ∘ u) (LinearMap.inr R V W ∘ w) := by
    ext (i | j) <;> simp
  rw [apply_eq_det_mul Φ (B₁.prod B₂), hB, h, huw, B₁.prod_det_sumElim B₂ u w,
    apply_eq_det_mul Φ₁ B₁ u, apply_eq_det_mul Φ₂ B₂ w]
  ring

/-- `Fin.append` form of `ContinuousAlternatingMap.apply_sumElim_eq_mul_of_apply_basis`: if a
top-degree form `Φ` on `V × W` agrees with `Φ₁ · Φ₂` on the concatenated block basis
`((B₁, 0), (0, B₂))`, then it agrees with `Φ₁ · Φ₂` on every concatenated block family
`((u, 0), (0, w))`. -/
theorem apply_append_eq_mul_of_apply_basis {k l K : ℕ} (hK : K = k + l)
    (Φ : (V × W) [⋀^Fin K]→L[R] R) (Φ₁ : V [⋀^Fin k]→L[R] R) (Φ₂ : W [⋀^Fin l]→L[R] R)
    (B₁ : Module.Basis (Fin k) R V) (B₂ : Module.Basis (Fin l) R W)
    (h : Φ (fun r ↦ Fin.append (fun i ↦ (B₁ i, (0 : W))) (fun j ↦ ((0 : V), B₂ j))
      (Fin.cast hK r)) = Φ₁ B₁ * Φ₂ B₂) (u : Fin k → V) (w : Fin l → W) :
    Φ (fun r ↦ Fin.append (fun i ↦ (u i, (0 : W))) (fun j ↦ ((0 : V), w j)) (Fin.cast hK r)) =
      Φ₁ u * Φ₂ w := by
  let e : Fin k ⊕ Fin l ≃ Fin K := finSumFinEquiv.trans (finCongr hK.symm)
  let Φ' : (V × W) [⋀^Fin k ⊕ Fin l]→L[R] R :=
    { Φ.toAlternatingMap.domDomCongr e.symm with
      cont := Φ.cont.comp (continuous_pi fun r ↦ continuous_apply (e.symm r)) }
  have hΦ' (f₁ : Fin k → V) (f₂ : Fin l → W) :
      Φ' (Sum.elim (fun i ↦ (f₁ i, (0 : W))) (fun j ↦ ((0 : V), f₂ j))) =
        Φ (fun r ↦ Fin.append (fun i ↦ (f₁ i, (0 : W))) (fun j ↦ ((0 : V), f₂ j))
          (Fin.cast hK r)) := by
    rw [← coe_toAlternatingMap]
    dsimp only [Φ']
    rw [AlternatingMap.domDomCongr_apply, coe_toAlternatingMap]
    congr 1
    funext r
    simp only [Function.comp_apply, e, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
    generalize Fin.cast hK r = s
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) s <;>
      simp [Fin.append_left, Fin.append_right]
  rw [← hΦ' u w]
  exact apply_sumElim_eq_mul_of_apply_basis Φ' Φ₁ Φ₂ B₁ B₂ ((hΦ' B₁ B₂).trans h) u w

end Prod

end ContinuousAlternatingMap
