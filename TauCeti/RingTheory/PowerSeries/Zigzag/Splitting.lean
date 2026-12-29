/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Zigzag.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Order.SuccPred.Int
import TauCeti.RingTheory.PowerSeries.XPowRecursion

/-!
# Splittings of weighted zigzags

The map `PowerSeries.zigzagMap d` of a weighted zigzag sends families of power series on the edges
of a path indexed by `ℤ` to families on its nodes, and `d k` is the increment of a weight along the
edge `k`. This file gives two conditions on the weight under which this map of direct products
splits, that is, has a linear inverse on one side.

* If the weight is unimodal with a minimum, and unbounded in both directions, the map has a linear
  left inverse (`PowerSeries.IsZigzagMinimum.exists_comp_zigzagMap_eq_id`): off the minimum, the
  equations of the zigzag have exactly one solution. This applies to strictly convex weights, whose
  increments are strictly increasing (`PowerSeries.exists_isZigzagMinimum_of_strictMono`).
* If the weight is concave, that is, if its increments are nonincreasing, the map has a linear right
  inverse (`PowerSeries.exists_zigzagMap_comp_eq_id_of_antitone`). If the weight has a maximum, the
  equations are solved by finite recursions running away from it. If the weight is strictly
  monotone, they are solved by an `X`-adically convergent series in the direction in which it
  increases.

In particular, for a quadratic weight one of the two applies, according to the sign of the leading
coefficient. A one-sided inverse is more than injectivity or surjectivity, since the modules of all
families of power series are in general neither injective nor projective. It allows one to
factor every linear map out of the families on the edges, or into the families on the nodes, through
the zigzag map.

## Main results

* `PowerSeries.exists_isZigzagMinimum_of_strictMono`: a weight with strictly increasing increments
  is unimodal.
* `PowerSeries.IsZigzagMinimum.exists_comp_zigzagMap_eq_id`: the map of a unimodal zigzag has a
  linear left inverse.
* `PowerSeries.exists_zigzagMap_comp_eq_id_of_maximum`: the map of a zigzag whose weight does not
  decrease up to a node and does not increase after it has a linear right inverse.
* `PowerSeries.zigzagMap_bijective_of_nonneg`, `PowerSeries.zigzagMap_bijective_of_nonpos`: the map
  of a zigzag with a monotone weight is bijective, if the weight increases infinitely often to the
  right, respectively to the left.
* `PowerSeries.exists_zigzagMap_comp_eq_id_of_antitone`: the map of a zigzag with a concave weight
  has a linear right inverse.
-/

public section

open Filter

namespace PowerSeries

variable {R : Type*} [CommRing R] {d : ℤ → ℤ}

/-! ### Unimodal weights -/

/-- **A strictly convex weight is unimodal**: if the increments are strictly increasing, the weight
has a minimum, does not increase before it, does not decrease after it, and is unbounded in both
directions. -/
theorem exists_isZigzagMinimum_of_strictMono (hd : StrictMono d) : ∃ j, IsZigzagMinimum d j := by
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := not_bddAbove_iff.1 hd.not_bddAbove_range_of_isSuccArchimedean 0
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := not_bddBelow_iff.1 hd.not_bddBelow_range_of_isPredArchimedean 0
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k ↦ d k ≤ 0)
    ⟨p, fun k hk ↦ hd.le_iff_le.1 (hk.trans hp.le)⟩ ⟨q, hq.le⟩
  have hpos (k : ℤ) (hk : j < k) : 0 < d k := not_le.1 fun h ↦ (hmax k h).not_gt hk
  refine ⟨j, fun k hk ↦ (hd.monotone hk).trans hj, fun k hk ↦ (hpos k hk).le,
    ((eventually_gt_atTop j).mono hpos).frequently,
    ((eventually_lt_atBot j).mono fun k hk ↦ (hd hk).trans_le hj).frequently⟩

/-- **The map of a unimodal zigzag has a linear left inverse**: a family on the edges is the only
solution of its equations off a node of minimal weight, and it depends linearly on their right hand
sides. -/
theorem IsZigzagMinimum.exists_comp_zigzagMap_eq_id {j : ℤ} (h : IsZigzagMinimum d j) :
    ∃ L : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧, L ∘ₗ zigzagMap d = LinearMap.id := by
  let res : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] {k // k ≠ j} → R⟦X⟧ := LinearMap.funLeft _ _ Subtype.val
  have hbij : Function.Bijective (res ∘ₗ zigzagMap d) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦
      eq_zero_of_forall_ne_zigzagMap_apply_eq_zero h fun k hk ↦ congrFun ha ⟨k, hk⟩, fun b ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_forall_ne_zigzagMap_apply_eq h
      fun k ↦ if hk : k ≠ j then b ⟨k, hk⟩ else 0
    exact ⟨a, funext fun k ↦ (ha k k.property).trans (dite_eq_left k.property)⟩
  let e := LinearEquiv.ofBijective _ hbij
  exact ⟨e.symm.toLinearMap ∘ₗ res, LinearMap.ext fun a ↦ e.symm_apply_apply a⟩

/-! ### Concave weights -/

/-- **The map of a zigzag with a maximum has a linear right inverse**: if the weight does not
decrease up to the node `j` and does not increase after it, the equations of the zigzag are solved
by recursions running away from `j`, starting from the value `0` on the edge `j + 1`. -/
theorem exists_zigzagMap_comp_eq_id_of_maximum {j : ℤ} (hl : ∀ k ≤ j, 0 ≤ d k)
    (hr : ∀ k, j < k → d k ≤ 0) :
    ∃ L : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧, zigzagMap d ∘ₗ L = LinearMap.id := by
  let r : ℕ → (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] R⟦X⟧ := fun n ↦ n.rec 0 fun n f ↦
    LinearMap.proj (j + 1 + n) - (X : R⟦X⟧) ^ (-d (j + 1 + n)).toNat • f
  let l : ℕ → (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] R⟦X⟧ := fun n ↦ n.rec (LinearMap.proj j) fun n f ↦
    LinearMap.proj (j - n - 1) - (X : R⟦X⟧) ^ (d (j - n)).toNat • f
  have hrs (n : ℕ) (b : ℤ → R⟦X⟧) :
      r (n + 1) b = b (j + 1 + n) - X ^ (-d (j + 1 + n)).toNat * r n b := by
    simp only [r, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hls (n : ℕ) (b : ℤ → R⟦X⟧) :
      l (n + 1) b = b (j - n - 1) - X ^ (d (j - n)).toNat * l n b := by
    simp only [l, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  let L : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
    LinearMap.pi fun k ↦ if j < k then r (k - j - 1).toNat else l (j - k).toNat
  have hLr (n : ℕ) (b : ℤ → R⟦X⟧) : L b (j + 1 + n) = r n b := by
    simp only [L, LinearMap.pi_apply, show j < j + 1 + (n : ℤ) by omega, ite_true,
      show (j + 1 + (n : ℤ) - j - 1).toNat = n by omega]
  have hLl (n : ℕ) (b : ℤ → R⟦X⟧) : L b (j - n) = l n b := by
    simp only [L, LinearMap.pi_apply, show ¬j < j - (n : ℤ) by omega, ite_false,
      show (j - (j - (n : ℤ))).toNat = n by omega]
  refine ⟨L, LinearMap.ext fun b ↦ funext fun k ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.id_apply, zigzagMap_apply]
  rcases lt_trichotomy k j with hk | rfl | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = j - n - 1 := ⟨(j - k - 1).toNat, by omega⟩
    have h₁ := hLl (n + 1) b
    rw [show j - ((n + 1 : ℕ) : ℤ) = j - n - 1 by push_cast; ring, hls] at h₁
    rw [sub_add_cancel, hLl, h₁, show (-d (j - n - 1)).toNat = 0 by
      have := hl (j - n - 1) (by omega); omega]
    ring
  · have h₀ := hLl 0 b
    have h₁ := hLr 0 b
    simp only [Nat.cast_zero, sub_zero, add_zero] at h₀ h₁
    rw [h₀, h₁, show (-d k).toNat = 0 by have := hl k le_rfl; omega]
    simp [r, l]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = j + 1 + n := ⟨(k - j - 1).toNat, by omega⟩
    have h₁ := hLr (n + 1) b
    rw [show j + 1 + ((n + 1 : ℕ) : ℤ) = j + 1 + n + 1 by push_cast; ring, hrs] at h₁
    rw [hLr, h₁, show (d (j + 1 + n + 1)).toNat = 0 by
      have := hr (j + 1 + n + 1) (by omega); omega]
    ring

/-- **The map of a zigzag with a nondecreasing weight is bijective** if the weight increases
infinitely often to the right: the equations of the zigzag have exactly one solution, which is an
`X`-adically convergent series running to the right. -/
theorem zigzagMap_bijective_of_nonneg (h0 : ∀ k, 0 ≤ d k) (hpos : ∃ᶠ k in atTop, 0 < d k) :
    Function.Bijective (zigzagMap (R := R) d) := by
  refine ⟨zigzagMap_injective (.of_forall h0) hpos, fun b ↦ ?_⟩
  -- Solve the recursion from every edge `k` on, and take the value at `k`.
  have hrec (k : ℤ) := existsUnique_forall_add_X_pow_mul_eq (R := R) (fun n : ℕ ↦ b (k + n))
    (frequently_toNat_add_ne_zero hpos k)
  choose s hs huniq using hrec
  have hshift (k : ℤ) : s k 1 = s (k + 1) 0 :=
    congrFun (huniq (k + 1) (fun n ↦ s k (n + 1)) fun n ↦ by
      have hn : k + 1 + (n : ℤ) = k + (n + 1 : ℕ) := by push_cast; ring
      rw [hn]
      exact hs k (n + 1)) 0
  refine ⟨fun k ↦ s k 0, funext fun k ↦ ?_⟩
  have h₀ := hs k 0
  rw [Nat.cast_zero, add_zero, zero_add] at h₀
  rw [zigzagMap_apply, ← hshift, show (-d k).toNat = 0 by have := h0 k; omega, pow_zero, one_mul,
    h₀]

/-- Reversing the direction of the path. -/
private theorem zigzagMap_apply_neg (a : ℤ → R⟦X⟧) (k : ℤ) :
    zigzagMap d a (-k) = zigzagMap (fun i ↦ -d (1 - i)) (fun i ↦ a (1 - i)) k := by
  simp only [zigzagMap_apply, neg_neg, show 1 - (k + 1) = -k by ring,
    show -k + 1 = 1 - k by ring]
  exact add_comm _ _

/-- **The map of a zigzag with a nonincreasing weight is bijective** if the weight increases
infinitely often to the left: the equations of the zigzag have exactly one solution, which is an
`X`-adically convergent series running to the left. -/
theorem zigzagMap_bijective_of_nonpos (h0 : ∀ k, d k ≤ 0) (hneg : ∃ᶠ k in atBot, d k < 0) :
    Function.Bijective (zigzagMap (R := R) d) := by
  have hpos : ∃ᶠ k in atTop, 0 < -d (1 - k) := frequently_atTop.2 fun M ↦ by
    obtain ⟨k, hk, hdk⟩ := frequently_atBot.1 hneg (1 - M)
    exact ⟨1 - k, by omega, by rwa [sub_sub_cancel, neg_pos]⟩
  have h := zigzagMap_bijective_of_nonneg (R := R) (d := fun i ↦ -d (1 - i))
    (fun k ↦ neg_nonneg.2 (h0 (1 - k))) hpos
  have heq : ⇑(zigzagMap (R := R) d) = (Equiv.neg ℤ).arrowCongr (Equiv.refl R⟦X⟧) ∘
      zigzagMap (fun i ↦ -d (1 - i)) ∘
        (Equiv.subLeft (1 : ℤ)).arrowCongr (Equiv.refl R⟦X⟧) := by
    funext a k
    have ha : (Equiv.subLeft (1 : ℤ)).arrowCongr (Equiv.refl R⟦X⟧) a = fun i ↦ a (1 - i) :=
      funext fun i ↦ by simp [sub_eq_neg_add]
    simp only [Function.comp_apply, ha, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.neg_symm,
      Equiv.neg_apply]
    rw [← zigzagMap_apply_neg, neg_neg]
  rw [heq]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- **The map of a zigzag with a concave weight has a linear right inverse**: if the increments of
the weight are nonincreasing, the equations of the zigzag have a solution for all right hand sides,
which can be chosen to depend linearly on them. -/
theorem exists_zigzagMap_comp_eq_id_of_antitone (hd : Antitone d) :
    ∃ L : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧, zigzagMap d ∘ₗ L = LinearMap.id := by
  have hsplit (h : Function.Bijective (zigzagMap (R := R) d)) :
      ∃ L : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧, zigzagMap d ∘ₗ L = LinearMap.id :=
    ⟨(LinearEquiv.ofBijective _ h).symm.toLinearMap,
      LinearMap.ext (LinearEquiv.ofBijective _ h).apply_symm_apply⟩
  by_cases hpos : ∀ k, 0 < d k
  · exact hsplit (zigzagMap_bijective_of_nonneg (fun k ↦ (hpos k).le) (.of_forall hpos))
  by_cases hneg : ∀ k, d k < 0
  · exact hsplit (zigzagMap_bijective_of_nonpos (fun k ↦ (hneg k).le) (.of_forall hneg))
  push Not at hpos hneg
  obtain ⟨p, hp⟩ := hpos
  obtain ⟨q, hq⟩ := hneg
  -- The weight has a maximum: at `p` if `d p = 0`, and else at the last node with `0 ≤ d k`.
  rcases hp.eq_or_lt with hp | hp
  · exact exists_zigzagMap_comp_eq_id_of_maximum (j := p) (fun k hk ↦ hp.ge.trans (hd hk))
      fun k hk ↦ (hd hk.le).trans hp.le
  · obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k ↦ 0 ≤ d k)
      ⟨p, fun k hk ↦ not_lt.1 fun h ↦ ((hd h.le).trans_lt hp).not_ge hk⟩ ⟨q, hq⟩
    exact exists_zigzagMap_comp_eq_id_of_maximum (j := j) (fun k hk ↦ hj.trans (hd hk))
      fun k hk ↦ (not_le.1 fun h ↦ (hmax k h).not_gt hk).le

end PowerSeries
