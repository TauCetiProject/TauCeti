/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots

/-!
# The bidegree of an alternating form on a product

An alternating form `φ` on a product `E₁ × E₂` has *bidegree `(p, q)`* if it vanishes on every
family of vectors lying in `E₁ × 0` or `0 × E₂`, unless exactly `p` of them are taken from the
first factor and `q` from the second. The forms of bidegree `(p, q)` are the image of
`Λ^p E₁^* ⊗ Λ^q E₂^*` in `Λ^(p + q) (E₁ × E₂)^*`. This file defines the submodule
`ContinuousAlternatingMap.bidegree` of these forms and proves that every form is uniquely the sum of
its components of bidegree `(p, n - p)`.

Forms of bidegree `(p, q)` scale by `s ^ p * t ^ q` under `(x, y) ↦ (s • x, t • y)`. Over an
infinite field this characterizes them.

## Main definitions

* `ContinuousAlternatingMap.bidegree`: the submodule of forms of bidegree `(p, q)`.
* `ContinuousAlternatingMap.bidegreeComponent`: the component of bidegree `(p, n - p)` of an
  `n`-form.

## Main results

* `ContinuousAlternatingMap.sum_bidegreeComponent`: a form is the sum of its components.
* `ContinuousAlternatingMap.isInternal_bidegree`: the `n`-forms are the direct sum of the forms of
  bidegree `(p, n - p)`.
* `ContinuousAlternatingMap.mem_bidegree_iff_forall_smul`: the characterization by scaling.
* `ContinuousAlternatingMap.compContinuousLinearMap_prodMap_mem_bidegree` and
  `ContinuousAlternatingMap.compContinuousLinearMap_prodComm_mem_bidegree`: pullbacks along products
  of linear maps preserve the bidegree, and exchanging the two factors exchanges `p` and `q`.
* `ContinuousAlternatingMap.pairedWedge_mem_bidegree`: bidegrees add under wedge products.
-/

public section

open Finset

namespace ContinuousAlternatingMap

section Semiring

variable {R E₁ E₂ F ι : Type*} [CommSemiring R]
  [AddCommMonoid E₁] [Module R E₁] [TopologicalSpace E₁]
  [AddCommMonoid E₂] [Module R E₂] [TopologicalSpace E₂]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul R F]
  [Fintype ι] [DecidableEq ι] {p q : ℕ}

variable (R E₁ E₂ F ι) in
/-- The alternating forms of bidegree `(p, q)` on `E₁ × E₂`: those vanishing on every family of
vectors of `E₁ × 0` and `0 × E₂` that does not consist of `p` vectors of the first kind and `q` of
the second. -/
def bidegree (p q : ℕ) : Submodule R ((E₁ × E₂) [⋀^ι]→L[R] F) where
  carrier := {φ | ∀ (s : Finset ι) (v : ι → E₁) (w : ι → E₂), ¬(#s = p ∧ #sᶜ = q) →
    φ (s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) = 0}
  add_mem' hφ hψ s v w h := by simp [hφ s v w h, hψ s v w h]
  zero_mem' := by simp
  smul_mem' c φ hφ s v w h := by simp [hφ s v w h]

theorem mem_bidegree_iff {φ : (E₁ × E₂) [⋀^ι]→L[R] F} :
    φ ∈ bidegree R E₁ E₂ F ι p q ↔ ∀ (s : Finset ι) (v : ι → E₁) (w : ι → E₂),
      ¬(#s = p ∧ #sᶜ = q) → φ (s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) = 0 :=
  Iff.rfl

omit [ContinuousAdd F] [ContinuousConstSMul R F] in
/-- An alternating form on a product is the sum of its values on the families obtained by
replacing each vector by one of its two components. -/
theorem apply_eq_sum_piecewise (φ : (E₁ × E₂) [⋀^ι]→L[R] F) (v : ι → E₁ × E₂) :
    φ v = ∑ s : Finset ι, φ (s.piecewise (fun i ↦ ((v i).1, 0)) fun i ↦ (0, (v i).2)) := by
  rw [← φ.map_add_univ]
  congr 1 with i <;> simp

/-- If the number of arguments is not `p + q`, then only the zero form has bidegree `(p, q)`. -/
theorem bidegree_eq_bot (h : p + q ≠ Fintype.card ι) : bidegree R E₁ E₂ F ι p q = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ ↦ ext fun v ↦ ?_
  rw [apply_eq_sum_piecewise, zero_apply]
  refine sum_eq_zero fun s _ ↦ hφ s _ _ fun hs ↦ h ?_
  rw [← hs.1, ← hs.2, card_add_card_compl]

/-- The pullback of a form of bidegree `(p, q)` along a product of linear maps has bidegree
`(p, q)`. -/
theorem compContinuousLinearMap_prodMap_mem_bidegree {E₁' E₂' : Type*}
    [AddCommMonoid E₁'] [Module R E₁'] [TopologicalSpace E₁']
    [AddCommMonoid E₂'] [Module R E₂'] [TopologicalSpace E₂']
    {φ : (E₁ × E₂) [⋀^ι]→L[R] F} (hφ : φ ∈ bidegree R E₁ E₂ F ι p q)
    (f : E₁' →L[R] E₁) (g : E₂' →L[R] E₂) :
    φ.compContinuousLinearMap (f.prodMap g) ∈ bidegree R E₁' E₂' F ι p q := by
  intro s v w h
  rw [compContinuousLinearMap_apply, ← hφ s (f ∘ v) (g ∘ w) h]
  congr 1 with i <;> by_cases hi : i ∈ s <;> simp [hi]

/-- Exchanging the two factors of the product exchanges the two degrees. -/
theorem compContinuousLinearMap_prodComm_mem_bidegree {φ : (E₁ × E₂) [⋀^ι]→L[R] F}
    (hφ : φ ∈ bidegree R E₁ E₂ F ι p q) :
    φ.compContinuousLinearMap (ContinuousLinearEquiv.prodComm R E₂ E₁ : E₂ × E₁ →L[R] E₁ × E₂) ∈
      bidegree R E₂ E₁ F ι q p := by
  intro s v w h
  rw [compContinuousLinearMap_apply, ← hφ sᶜ w v (by rwa [compl_compl, and_comm])]
  congr 1 with i <;> by_cases hi : i ∈ s <;> simp [hi]

omit [ContinuousAdd F] [ContinuousConstSMul R F] in
/-- Scaling the vectors of `E₁ × 0` by `s` and those of `0 × E₂` by `t` multiplies the value of a
form by `s` to the number of the former times `t` to the number of the latter. -/
private theorem map_piecewise_smul_smul (φ : (E₁ × E₂) [⋀^ι]→L[R] F) (s t : R) (u : Finset ι)
    (v : ι → E₁) (w : ι → E₂) :
    φ (u.piecewise (fun i ↦ (s • v i, 0)) fun i ↦ (0, t • w i)) =
      (s ^ #u * t ^ #uᶜ) • φ (u.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) := by
  have h := φ.map_smul_univ (fun i ↦ if i ∈ u then s else t)
    (u.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i))
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
    ← compl_eq_univ_sdiff] at h
  rw [← h]
  congr 1 with i <;> by_cases hi : i ∈ u <;> simp [hi]

/-- A form of bidegree `(p, q)` is multiplied by `s ^ p * t ^ q` when the first factor is scaled by
`s` and the second by `t`. -/
theorem compContinuousLinearMap_smul_of_mem_bidegree [ContinuousConstSMul R E₁]
    [ContinuousConstSMul R E₂] {φ : (E₁ × E₂) [⋀^ι]→L[R] F}
    (hφ : φ ∈ bidegree R E₁ E₂ F ι p q) (s t : R) :
    φ.compContinuousLinearMap
        ((s • ContinuousLinearMap.id R E₁).prodMap (t • ContinuousLinearMap.id R E₂)) =
      (s ^ p * t ^ q) • φ := by
  ext v
  rw [compContinuousLinearMap_apply, smul_apply, apply_eq_sum_piecewise φ v,
    apply_eq_sum_piecewise φ, smul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  have h := map_piecewise_smul_smul φ s t u (fun i ↦ (v i).1) fun i ↦ (v i).2
  by_cases hu : #u = p ∧ #uᶜ = q
  · simpa [hu.1, hu.2] using h
  · simp [hφ u _ _ hu]

end Semiring

section Component

variable {R E₁ E₂ F ι : Type*} [CommRing R]
  [AddCommGroup E₁] [Module R E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module R E₂] [TopologicalSpace E₂]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousConstSMul R F] [Fintype ι] [DecidableEq ι] {p q : ℕ}

omit [ContinuousAdd F] [ContinuousConstSMul R F] [Fintype ι] in
/-- Exchanging two equal vectors changes the sign of the value of a form on the family of
components attached to a set of indices. -/
private theorem map_piecewise_map_swap (φ : (E₁ × E₂) [⋀^ι]→L[R] F) {v : ι → E₁ × E₂} {i j : ι}
    (hv : v i = v j) (hij : i ≠ j) (s : Finset ι) :
    φ ((s.map (Equiv.swap i j).toEmbedding).piecewise (fun i ↦ ((v i).1, 0))
        fun i ↦ (0, (v i).2)) =
      -φ (s.piecewise (fun i ↦ ((v i).1, 0)) fun i ↦ (0, (v i).2)) := by
  rw [← coe_toAlternatingMap, ← AlternatingMap.map_swap _ _ hij]
  congr 1 with k
  all_goals
    have hk : v (Equiv.swap i j k) = v k := by
      rcases eq_or_ne k i with rfl | hki
      · simp [hv]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hv]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    by_cases hs : Equiv.swap i j k ∈ s <;> simp [mem_map_equiv, hs, hk]

omit [Fintype ι] in
/-- Replacing the vectors indexed by `s` by their first component and the others by their second
component, written as the application of a family of linear maps. -/
private theorem ite_apply_eq_piecewise (s : Finset ι) (v : ι → E₁ × E₂) :
    (fun i ↦ (if i ∈ s then (ContinuousLinearMap.fst R E₁ E₂).prod 0
        else (0 : E₁ × E₂ →L[R] E₁).prod (ContinuousLinearMap.snd R E₁ E₂)) (v i)) =
      s.piecewise (fun i ↦ ((v i).1, 0)) fun i ↦ (0, (v i).2) := by
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

/-- The component of bidegree `(p, n - p)` of an `n`-form on `E₁ × E₂`. Its value on `v` is the sum
of the values of the form on the families obtained by replacing `p` of the vectors by their first
component and the others by their second component. -/
def bidegreeComponent (p : ℕ) :
    ((E₁ × E₂) [⋀^ι]→L[R] F) →ₗ[R] ((E₁ × E₂) [⋀^ι]→L[R] F) where
  toFun φ :=
    { toContinuousMultilinearMap := ∑ s ∈ powersetCard p univ,
        φ.toContinuousMultilinearMap.compContinuousLinearMap fun i ↦
          if i ∈ s then (ContinuousLinearMap.fst R E₁ E₂).prod 0
          else (0 : E₁ × E₂ →L[R] E₁).prod (ContinuousLinearMap.snd R E₁ E₂)
      map_eq_zero_of_eq' v i j hv hij := by
        have hsum : ∑ s ∈ powersetCard p univ,
            φ (s.piecewise (fun k ↦ ((v k).1, 0)) fun k ↦ (0, (v k).2)) = 0 := by
          refine sum_involution (fun s _ ↦ s.map (Equiv.swap i j).toEmbedding)
            (fun s _ ↦ by rw [map_piecewise_map_swap φ hv hij, add_neg_cancel])
            (fun s _ hs heq ↦ hs ?_) (fun s hs ↦ by simpa using hs)
            fun s _ ↦ by ext k; simp [mem_map_equiv]
          -- A set stable under the exchange contains both or neither of the two indices.
          refine φ.map_eq_zero_of_eq _ (i := i) (j := j) ?_ hij
          have hmem : i ∈ s ↔ j ∈ s := by
            conv_lhs => rw [← heq]
            simp [mem_map_equiv]
          by_cases hj : j ∈ s <;> simp [hmem, hj, hv]
        simpa [ite_apply_eq_piecewise] using hsum }
  map_add' φ ψ := by
    ext v
    simp [sum_add_distrib]
  map_smul' c φ := by
    ext v
    simp [smul_sum]

theorem bidegreeComponent_apply (p : ℕ) (φ : (E₁ × E₂) [⋀^ι]→L[R] F) (v : ι → E₁ × E₂) :
    bidegreeComponent p φ v = ∑ s ∈ powersetCard p univ,
      φ (s.piecewise (fun i ↦ ((v i).1, 0)) fun i ↦ (0, (v i).2)) := by
  simp [bidegreeComponent, ← coe_toContinuousMultilinearMap, ite_apply_eq_piecewise]

/-- On vectors of `E₁ × 0` and `0 × E₂`, of which those indexed by `s` are of the first kind, the
component of bidegree `(p, n - p)` agrees with the form if `s` has `p` elements, and vanishes
otherwise. -/
theorem bidegreeComponent_apply_piecewise (p : ℕ) (φ : (E₁ × E₂) [⋀^ι]→L[R] F) (s : Finset ι)
    (v : ι → E₁) (w : ι → E₂) :
    bidegreeComponent p φ (s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) =
      if #s = p then φ (s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) else 0 := by
  have hs : s.piecewise (fun i ↦ (((s.piecewise (fun i ↦ (v i, (0 : E₂))) fun i ↦ (0, w i)) i).1,
      (0 : E₂))) (fun i ↦ ((0 : E₁), ((s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) i).2)) =
      s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i) := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  -- For `u ≠ s`, one of the vectors replaced by its component along `u` becomes zero.
  have hne (u : Finset ι) (hu : u ≠ s) : φ (u.piecewise (fun i ↦
      (((s.piecewise (fun i ↦ (v i, (0 : E₂))) fun i ↦ (0, w i)) i).1, (0 : E₂)))
      fun i ↦ ((0 : E₁), ((s.piecewise (fun i ↦ (v i, 0)) fun i ↦ (0, w i)) i).2)) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ u ↔ i ∈ s) := by simpa [Finset.ext_iff] using hu
    refine φ.map_coord_zero i ?_
    by_cases h : i ∈ u
    · simp [h, show i ∉ s by simpa [h] using hi]
    · simp [h, show i ∈ s by simpa [h] using hi]
  rw [bidegreeComponent_apply]
  split_ifs with hp
  · rw [sum_eq_single_of_mem s (by simp [hp]) fun u _ hu ↦ hne u hu, hs]
  · exact sum_eq_zero fun u hu ↦ hne u fun h ↦ hp (h ▸ (mem_powersetCard.1 hu).2)

/-- The component of bidegree `(p, n - p)` has bidegree `(p, n - p)`. -/
theorem bidegreeComponent_mem_bidegree (h : p + q = Fintype.card ι)
    (φ : (E₁ × E₂) [⋀^ι]→L[R] F) : bidegreeComponent p φ ∈ bidegree R E₁ E₂ F ι p q := by
  intro s v w hs
  rw [bidegreeComponent_apply_piecewise, ite_eq_right fun hp ↦ hs ⟨hp, ?_⟩]
  rw [card_compl]
  omega

/-- A form is the sum of its components of bidegree `(p, n - p)`. -/
theorem sum_bidegreeComponent (φ : (E₁ × E₂) [⋀^ι]→L[R] F) :
    ∑ p ∈ range (Fintype.card ι + 1), bidegreeComponent p φ = φ := by
  ext v
  rw [apply_eq_sum_piecewise φ v, ← powerset_univ, sum_powerset, sum_apply, card_univ]
  simp only [bidegreeComponent_apply]

/-- A form of bidegree `(p, q)` is its own component of that bidegree. -/
theorem bidegreeComponent_of_mem_bidegree {φ : (E₁ × E₂) [⋀^ι]→L[R] F}
    (hφ : φ ∈ bidegree R E₁ E₂ F ι p q) : bidegreeComponent p φ = φ := by
  ext v
  rw [bidegreeComponent_apply, apply_eq_sum_piecewise φ v]
  refine sum_subset (subset_univ _) fun s _ hs ↦ hφ s _ _ fun h ↦ hs ?_
  simp [h.1]

/-- The components of a form of bidegree `(p, q)` of the other bidegrees vanish. -/
theorem bidegreeComponent_of_mem_bidegree_of_ne {φ : (E₁ × E₂) [⋀^ι]→L[R] F}
    (hφ : φ ∈ bidegree R E₁ E₂ F ι p q) {p' : ℕ} (hp : p' ≠ p) : bidegreeComponent p' φ = 0 := by
  ext v
  rw [bidegreeComponent_apply, zero_apply]
  refine sum_eq_zero fun s hs ↦ hφ s _ _ fun h ↦ hp ?_
  rw [← h.1, (mem_powersetCard.1 hs).2]

variable (R E₁ E₂ F ι) in
/-- **The bigrading of the alternating forms on a product.** The `n`-forms on `E₁ × E₂` are the
direct sum of the forms of bidegree `(p, n - p)`, for `0 ≤ p ≤ n`. -/
theorem isInternal_bidegree :
    DirectSum.IsInternal fun p : Fin (Fintype.card ι + 1) ↦
      bidegree R E₁ E₂ F ι p (Fintype.card ι - p) := by
  have : IsTopologicalAddGroup F :=
    { continuous_neg := by simpa using continuous_const_smul (T := F) (-1 : R) }
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun p ↦ ?_) ?_
  · refine Submodule.disjoint_def.2 fun φ hφ hφ' ↦ ?_
    have hle : ⨆ (p' : Fin (Fintype.card ι + 1)) (_ : p' ≠ p),
        bidegree R E₁ E₂ F ι p' (Fintype.card ι - p') ≤ (bidegreeComponent (p : ℕ)).ker :=
      iSup₂_le fun p' hp' ψ hψ ↦
        bidegreeComponent_of_mem_bidegree_of_ne hψ (Fin.val_ne_of_ne hp'.symm)
    rw [← bidegreeComponent_of_mem_bidegree hφ]
    exact hle hφ'
  · refine eq_top_iff.2 fun φ _ ↦ ?_
    rw [← sum_bidegreeComponent φ]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hp' := mem_range.1 hp
    exact Submodule.mem_iSup_of_mem ⟨p, hp'⟩ (bidegreeComponent_mem_bidegree (by omega) φ)

end Component

section Scaling

variable {𝕜 E₁ E₂ F ι : Type*} [Field 𝕜] [Infinite 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁] [ContinuousConstSMul 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [ContinuousConstSMul 𝕜 E₂]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]
  [Fintype ι] [DecidableEq ι] {p q : ℕ}

/-- Over an infinite field, the forms of bidegree `(p, q)` are those multiplied by `s ^ p * t ^ q`
when the first factor is scaled by `s` and the second by `t`. -/
theorem mem_bidegree_iff_forall_smul {φ : (E₁ × E₂) [⋀^ι]→L[𝕜] F} :
    φ ∈ bidegree 𝕜 E₁ E₂ F ι p q ↔ ∀ s t : 𝕜, φ.compContinuousLinearMap
        ((s • ContinuousLinearMap.id 𝕜 E₁).prodMap (t • ContinuousLinearMap.id 𝕜 E₂)) =
      (s ^ p * t ^ q) • φ := by
  refine ⟨compContinuousLinearMap_smul_of_mem_bidegree, fun h u v w hu ↦ ?_⟩
  by_contra h0
  have key (s t : 𝕜) : s ^ #u * t ^ #uᶜ = s ^ p * t ^ q := by
    refine smul_left_injective 𝕜 h0 ?_
    simp only [← map_piecewise_smul_smul]
    rw [← smul_apply, ← h, compContinuousLinearMap_apply]
    congr 1 with i <;> by_cases hi : i ∈ u <;> simp [hi]
  have hpow {a b : ℕ} (hab : ∀ s : 𝕜, s ^ a = s ^ b) : a = b := by
    have := Polynomial.funext (p := Polynomial.X ^ a) (q := Polynomial.X ^ b) (by simpa using hab)
    simpa using congrArg Polynomial.natDegree this
  exact hu ⟨hpow fun s ↦ by simpa using key s 1, hpow fun t ↦ by simpa using key 1 t⟩

end Scaling

section Wedge

variable {E₁ E₂ F₁ F₂ F₃ : Type*}
  [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousAdd F₁]
  [ContinuousConstSMul ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousAdd F₂]
  [ContinuousConstSMul ℝ F₂]
  [AddCommGroup F₃] [Module ℝ F₃] [TopologicalSpace F₃] [IsTopologicalAddGroup F₃]
  [ContinuousConstSMul ℝ F₃] {k l p q p' q' : ℕ}

/-- **Bidegrees add under wedge products.** -/
theorem pairedWedge_mem_bidegree (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    {φ : (E₁ × E₂) [⋀^Fin k]→L[ℝ] F₁} {ψ : (E₁ × E₂) [⋀^Fin l]→L[ℝ] F₂}
    (hφ : φ ∈ bidegree ℝ E₁ E₂ F₁ (Fin k) p q) (hψ : ψ ∈ bidegree ℝ E₁ E₂ F₂ (Fin l) p' q') :
    pairedWedge μ hμ φ ψ ∈ bidegree ℝ E₁ E₂ F₃ (Fin (k + l)) (p + p') (q + q') := by
  intro u v w hu
  rw [pairedWedge_apply]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun σ _ ↦ smul_eq_zero_of_right _ ?_)
  -- The permutation `σ` hands the arguments indexed by `s₁` and `s₂` in `E₁ × 0` to `φ` and `ψ`.
  let s₁ : Finset (Fin k) := {i | σ (Fin.castAdd l i) ∈ u}
  let s₂ : Finset (Fin l) := {j | σ (Fin.natAdd k j) ∈ u}
  have h₁ : (fun i ↦ u.piecewise (fun i ↦ (v i, 0)) (fun i ↦ (0, w i)) (σ (Fin.castAdd l i))) =
      s₁.piecewise (fun i ↦ (v (σ (Fin.castAdd l i)), 0)) fun i ↦ (0, w (σ (Fin.castAdd l i))) := by
    funext i
    by_cases hi : σ (Fin.castAdd l i) ∈ u <;> simp [s₁, hi]
  have h₂ : (fun j ↦ u.piecewise (fun i ↦ (v i, 0)) (fun i ↦ (0, w i)) (σ (Fin.natAdd k j))) =
      s₂.piecewise (fun j ↦ (v (σ (Fin.natAdd k j)), 0)) fun j ↦ (0, w (σ (Fin.natAdd k j))) := by
    funext j
    by_cases hj : σ (Fin.natAdd k j) ∈ u <;> simp [s₂, hj]
  have hcard : #s₁ + #s₂ = #u := by
    rw [card_filter, card_filter, ← Fin.sum_univ_add fun i ↦ if σ i ∈ u then 1 else 0,
      Equiv.sum_comp σ fun i ↦ if i ∈ u then 1 else 0]
    simp
  rw [h₁, h₂]
  by_cases hs₁ : #s₁ = p ∧ #s₁ᶜ = q
  · by_cases hs₂ : #s₂ = p' ∧ #s₂ᶜ = q'
    · have := card_add_card_compl u
      have := card_add_card_compl s₁
      have := card_add_card_compl s₂
      simp only [Fintype.card_fin] at *
      omega
    · rw [hψ s₂ _ _ hs₂, _root_.map_zero]
  · rw [hφ s₁ _ _ hs₁, _root_.map_zero, _root_.zero_apply]

end Wedge

end ContinuousAlternatingMap
