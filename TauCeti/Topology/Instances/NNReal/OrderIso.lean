/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Topology.Order.Monotone.JointContinuity

/-!
# Extending and splicing order isomorphisms of the nonnegative half-line

Continuing an order isomorphism by translation beyond a cutoff keeps its displacement
constant there. By choosing the cutoff separately for each map, we can turn uniform
convergence to the identity on bounded intervals into uniform convergence on the half-line
while eventually preserving the maps on each bounded interval.

The extension follows S. N. Ethier and T. G. Kurtz,
*Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 3,
Proposition 5.3, (5.18), pp. 119–120.

Time changes can also be cut and pasted. The kink `NNReal.kinkOrderIso c σ hσ` is the identity
on `[0, c]` and has slope `σ` after `c`. Following a time change `e₁` up to `u` and then
`e₁ u + e₂ (· - u)` is a time change (`OrderIso.exists_concat`); a time change `r` sending `u` to
`v` induces the time change `t ↦ r (u + t) - v` from the times after `u` to those after `v`
(`OrderIso.exists_shift`); and for `a < u, v < b` some time change sends `u` to `v` while fixing
every time outside `(a, b)` (`NNReal.exists_orderIso_apply_eq_of_lt`). For positive `u` and `v`,
such a time change can move only times within `2 * dist v u` of `u`, keeping them there
(`NNReal.exists_orderIso_apply_eq_of_pos`). These are the moves used to align càdlàg paths at a
prescribed time, as in P. Billingsley, *Convergence of Probability Measures*, second edition,
Wiley, 1999, §16, Lemma 1, p. 167. Two families of time changes converging pointwise to the identity
can also be spliced at a time `s > 0` so that the resulting time changes send `s` to prescribed
positive times tending to `s` (`OrderIso.exists_tendsto_splice`). Uniform convergence of
time changes to the identity gives convergence at each time
(`OrderIso.tendsto_apply_of_tendsto_iSup_edist`).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace OrderIso

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ≥0 ≃o ℝ≥0}

section Concat

variable {u v : ℝ≥0}

/-- The map that follows `e₁` up to `u` and then `v + e₂ (· - u)`. -/
private noncomputable def concatFun (u v : ℝ≥0) (e₁ e₂ : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  if t ≤ u then e₁ t else v + e₂ (t - u)

/-- The concatenation of the inverse time changes undoes the concatenation. -/
private theorem concatFun_concatFun {e₁ e₂ : ℝ≥0 ≃o ℝ≥0} (h : e₁ u = v) (t : ℝ≥0) :
    concatFun v u e₁.symm e₂.symm (concatFun u v e₁ e₂ t) = t := by
  by_cases ht : t ≤ u
  · have hv : e₁ t ≤ v := h ▸ e₁.monotone ht
    simp [concatFun, ht, hv]
  · have h0 : e₂ 0 = 0 := by simpa only [bot_eq_zero'] using e₂.map_bot
    have hpos : 0 < e₂ (t - u) := by simpa [h0] using e₂.strictMono (tsub_pos_of_lt (not_le.1 ht))
    have hv : ¬ v + e₂ (t - u) ≤ v := not_le.2 (lt_add_of_pos_right v hpos)
    simp [concatFun, ht, hv, add_tsub_cancel_of_le (not_le.1 ht).le]

/-- The concatenation is monotone when the first time change sends `u` to `v`. -/
private theorem monotone_concatFun {e₁ e₂ : ℝ≥0 ≃o ℝ≥0} (h : e₁ u = v) :
    Monotone (concatFun u v e₁ e₂) := by
  intro t t' htt'
  by_cases ht' : t' ≤ u
  · simp [concatFun, htt'.trans ht', ht', e₁.monotone htt']
  by_cases ht : t ≤ u
  · simp only [concatFun, ht, ht', ite_true, ite_false]
    exact (h ▸ e₁.monotone ht).trans le_self_add
  · simp only [concatFun, ht, ht', ite_false]
    gcongr

/-- **Concatenation of time changes.** If `e₁ u = v`, following `e₁` up to `u` and then
`v + e₂ (· - u)` is a time change. -/
theorem exists_concat (e₁ e₂ : ℝ≥0 ≃o ℝ≥0) (h : e₁ u = v) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, (∀ t ≤ u, φ t = e₁ t) ∧ ∀ t, u ≤ t → φ t = v + e₂ (t - u) := by
  have h' : e₁.symm v = u := by rw [← h, symm_apply_apply]
  let φ := Equiv.toOrderIso
    { toFun := concatFun u v e₁ e₂
      invFun := concatFun v u e₁.symm e₂.symm
      left_inv := concatFun_concatFun h
      right_inv t := by simpa using concatFun_concatFun (e₂ := e₂.symm) h' t }
    (monotone_concatFun h) (monotone_concatFun h')
  refine ⟨φ, fun t ht ↦ ite_eq_left ht, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · have h0 : e₂ 0 = 0 := by simpa only [bot_eq_zero'] using e₂.map_bot
    exact (ite_eq_left le_rfl).trans (by simp [h, h0])
  · exact ite_eq_right (not_le.2 ht)

/-- **Shift of a time change.** A time change sending `u` to `v` induces the time change
`t ↦ r (u + t) - v` from the times after `u` to the times after `v`. -/
theorem exists_shift (r : ℝ≥0 ≃o ℝ≥0) (h : r u = v) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, ∀ t, φ t = r (u + t) - v := by
  have inv {u v : ℝ≥0} (r : ℝ≥0 ≃o ℝ≥0) (h : r u = v) (t : ℝ≥0) :
      r.symm (v + (r (u + t) - v)) - u = t := by
    have hv : v ≤ r (u + t) := h.symm.le.trans (r.monotone le_self_add)
    rw [add_tsub_cancel_of_le hv, symm_apply_apply, add_tsub_cancel_left]
  have h' : r.symm v = u := by rw [← h, symm_apply_apply]
  exact ⟨Equiv.toOrderIso
    { toFun t := r (u + t) - v
      invFun t := r.symm (v + t) - u
      left_inv := inv r h
      right_inv t := by simpa using inv r.symm h' t }
    (fun _ _ htt' ↦ tsub_le_tsub_right (r.monotone (by gcongr)) v)
    (fun _ _ htt' ↦ tsub_le_tsub_right (r.symm.monotone (by gcongr)) u), fun _ ↦ rfl⟩

end Concat

/-- A time change can be modified beyond `T` so its distance from the identity remains
constant from `T` onwards. -/
theorem exists_eqOn_Iic_edist_eq (e : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    ∃ m : ℝ≥0 ≃o ℝ≥0, EqOn m e (Iic T) ∧ ∀ t, edist (m t) t = edist (e (min t T)) (min t T) := by
  obtain ⟨m, hm₁, hm₂⟩ := e.exists_concat (.refl ℝ≥0) (rfl : e T = e T)
  have hm (t) : m t = e (min t T) + (t - T) := by
    rcases le_total t T with h | h
    · rw [hm₁ t h, min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [hm₂ t h, min_eq_right h, refl_apply]
  refine ⟨m, fun t ht ↦ hm₁ t ht, fun t ↦ ?_⟩
  simp only [hm, edist_dist, NNReal.dist_eq, NNReal.coe_add]
  have h := congrArg NNReal.toReal (tsub_add_min (a := t) (b := T))
  rw [NNReal.coe_add] at h
  congr 2
  linarith

/-- Time changes approaching the identity uniformly on bounded intervals can be replaced by
globally uniformly convergent ones, eventually unchanged on each such interval. -/
theorem exists_tendsto_iSup_edist_eqOn_Iic
    (hr : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (r i t) t) l (𝓝 0)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, Tendsto (fun i ↦ ⨆ t, edist (m i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, ∀ᶠ i in l, EqOn (m i) (r i) (Iic T) := by
  -- Continue by translation at the largest integer horizon satisfying its own error bound.
  -- If these horizons are unbounded, the original clock already works on the half-line.
  let S (i) := {n : ℕ | (⨆ t ∈ Iic (n : ℝ≥0), edist (r i t) t) ≤ (n : ℝ≥0∞)⁻¹}
  have adapt (i) : ∃ m : ℝ≥0 ≃o ℝ≥0, ∀ n ∈ S i,
      (⨆ t, edist (m t) t) ≤ (n : ℝ≥0∞)⁻¹ ∧ EqOn m (r i) (Iic (n : ℝ≥0)) := by
    have bound {n : ℕ} (hn : n ∈ S i) {t : ℝ≥0} (ht : t ≤ n) :
        edist (r i t) t ≤ (n : ℝ≥0∞)⁻¹ :=
      iSup₂_le_iff.1 (mem_ofPred.1 hn) t ht
    by_cases hb : BddAbove (S i)
    · have hN := Nat.sSup_mem (s := S i) ⟨0, by simp [S]⟩ hb
      obtain ⟨m, he, hd⟩ := (r i).exists_eqOn_Iic_edist_eq ↑(sSup (S i) : ℕ)
      refine ⟨m, fun n hn ↦ ⟨?_, he.mono (Iic_subset_Iic.2 (Nat.cast_le.2 (le_csSup hb hn)))⟩⟩
      refine iSup_le fun t ↦ ?_
      rw [hd]
      exact (bound hN (min_le_right _ _)).trans (ENNReal.inv_le_inv.2
        (Nat.cast_le.2 (le_csSup hb hn)))
    refine ⟨r i, fun n _ ↦ ⟨iSup_le fun t ↦ ?_, fun _ _ ↦ rfl⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    obtain ⟨N, hN, hlt⟩ := not_bddAbove_iff.1 hb (max k n)
    exact (bound hN (hk.trans (Nat.cast_le.2 ((le_max_left _ _).trans hlt.le)))).trans
      (ENNReal.inv_le_inv.2 (Nat.cast_le.2 ((le_max_right _ _).trans hlt.le)))
  choose m hm using adapt
  have hs (n : ℕ) : ∀ᶠ i in l, n ∈ S i :=
    (hr n).eventually_le_const (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine ⟨m, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const hε).exists
    exact (hs n).mono fun i hi ↦ (hm i n hi).1.trans hn
  · obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (hs n).mono fun i hi ↦ (hm i n hi).2.mono (Iic_subset_Iic.2 hn)

/-- Uniform convergence of time changes to the identity gives convergence at every time. -/
theorem tendsto_apply_of_tendsto_iSup_edist
    (hr : Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0)) (t : ℝ≥0) :
    Tendsto (fun i ↦ r i t) l (𝓝 t) := by
  rw [tendsto_iff_edist_tendsto_0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ ↦ zero_le) fun i ↦ le_iSup (fun s ↦ edist (r i s) s) t

end OrderIso

namespace NNReal

section Kink

/-- The time change of the half-line that is the identity on `[0, c]` and has slope `σ > 0` after
`c`: `t ↦ min t c + σ (t - c)`. -/
noncomputable def kinkOrderIso (c σ : ℝ≥0) (hσ : 0 < σ) : ℝ≥0 ≃o ℝ≥0 :=
  have kink_kink {σ τ : ℝ≥0} (h : τ * σ = 1) (t : ℝ≥0) :
      min (min t c + σ * (t - c)) c + τ * (min t c + σ * (t - c) - c) = t := by
    rcases le_total t c with htc | hct
    · simp [htc, tsub_eq_zero_of_le htc]
    · rw [min_eq_right hct, min_eq_right le_self_add, add_tsub_cancel_left, ← mul_assoc, h,
        one_mul, add_tsub_cancel_of_le hct]
  have kink_mono (σ : ℝ≥0) : Monotone fun t : ℝ≥0 ↦ min t c + σ * (t - c) := fun _ _ h ↦
    add_le_add (min_le_min_right c h) (mul_le_mul_right (tsub_le_tsub_right h c) σ)
  Equiv.toOrderIso
    { toFun t := min t c + σ * (t - c)
      invFun t := min t c + σ⁻¹ * (t - c)
      left_inv := kink_kink (inv_mul_cancel₀ hσ.ne')
      right_inv := kink_kink (mul_inv_cancel₀ hσ.ne') }
    (kink_mono σ) (kink_mono σ⁻¹)

variable {c σ t : ℝ≥0} {hσ : 0 < σ}

/-- The kink of slope `σ` at `c` sends `t` to `min t c + σ (t - c)`. -/
@[simp] theorem kinkOrderIso_apply (c σ : ℝ≥0) (hσ : 0 < σ) (t : ℝ≥0) :
    kinkOrderIso c σ hσ t = min t c + σ * (t - c) := (rfl)

/-- The inverse of the kink of slope `σ` at `c` is the kink of slope `σ⁻¹` at `c`. -/
@[simp] theorem kinkOrderIso_symm (c σ : ℝ≥0) (hσ : 0 < σ) :
    (kinkOrderIso c σ hσ).symm = kinkOrderIso c σ⁻¹ (inv_pos.2 hσ) := by
  ext
  rfl

/-- The kink at `c` fixes every time up to `c`. -/
theorem kinkOrderIso_of_le (h : t ≤ c) : kinkOrderIso c σ hσ t = t := by
  simp [h, tsub_eq_zero_of_le h]

/-- After `c`, the kink at `c` is affine of slope `σ`. -/
theorem kinkOrderIso_of_ge (h : c ≤ t) : kinkOrderIso c σ hσ t = c + σ * (t - c) := by
  rw [kinkOrderIso_apply, min_eq_right h]

end Kink

/-- **Moving one time.** For `a < u, v < b` there is a time change sending `u` to `v` and fixing
every time outside `(a, b)`. -/
theorem exists_orderIso_apply_eq_of_lt {a b u v : ℝ≥0} (hau : a < u) (hav : a < v)
    (hub : u < b) (hvb : v < b) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, φ u = v ∧ ∀ t, t ≤ a ∨ b ≤ t → φ t = t := by
  have hσ₁ : 0 < (v - a) / (u - a) := div_pos (tsub_pos_of_lt hav) (tsub_pos_of_lt hau)
  have hσ₂ : 0 < (b - v) / (b - u) := div_pos (tsub_pos_of_lt hvb) (tsub_pos_of_lt hub)
  -- The identity up to `a`, then slope `σ₁` up to `u`.
  set e₁ := kinkOrderIso a _ hσ₁
  have he₁u : e₁ u = v := by
    rw [kinkOrderIso_of_ge hau.le, div_mul_cancel₀ _ (tsub_pos_of_lt hau).ne',
      add_tsub_cancel_of_le hav.le]
  -- Slope `σ₂` on `[0, b - u]`, then a translation.
  have hσ₂b : (b - v) / (b - u) * (b - u) = b - v :=
    div_mul_cancel₀ _ (tsub_pos_of_lt hub).ne'
  obtain ⟨e₂, -, he₂'⟩ := OrderIso.exists_concat (.mulLeft₀ _ hσ₂) (.refl ℝ≥0) hσ₂b
  obtain ⟨φ, hφ, hφ'⟩ := OrderIso.exists_concat e₁ e₂ he₁u
  refine ⟨φ, (hφ u le_rfl).trans he₁u, fun t ht ↦ ?_⟩
  rcases ht with ht | ht
  · rw [hφ t (ht.trans hau.le), kinkOrderIso_of_le ht]
  · rw [hφ' t (hub.le.trans ht), he₂' _ (tsub_le_tsub_right ht u), OrderIso.refl_apply,
      tsub_tsub_tsub_cancel_right hub.le, ← add_assoc, add_tsub_cancel_of_le hvb.le,
      add_tsub_cancel_of_le ht]

/-- For positive `u` and `v` there is a time change sending `u` to `v` that moves only times
within `2 * dist v u` of `u`, and keeps them there. -/
theorem exists_orderIso_apply_eq_of_pos {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, φ u = v ∧ ∀ t, φ t = t ∨
      (dist t u ≤ 2 * dist v u ∧ dist (φ t) u ≤ 2 * dist v u) := by
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨OrderIso.refl _, rfl, fun t ↦ Or.inl rfl⟩
  set D : ℝ≥0 := nnDist v u
  have hDv : (D : ℝ) = dist v u := rfl
  have hD : (0 : ℝ) < D := dist_pos.2 huv.symm
  have hD' : 0 < 2 * D := mul_pos two_pos (by exact_mod_cast hD)
  have habs : |(v : ℝ) - u| = D := by rw [hDv, NNReal.dist_eq]
  obtain ⟨hvu₁, hvu₂⟩ := abs_sub_le_iff.1 habs.le
  have hmem {w : ℝ≥0} (h₁ : u - 2 * D ≤ w) (h₂ : w ≤ u + 2 * D) : dist w u ≤ 2 * dist v u := by
    have h₁ : (u : ℝ) ≤ w + 2 * D := by exact_mod_cast tsub_le_iff_right.1 h₁
    have h₂ : (w : ℝ) ≤ u + 2 * D := by exact_mod_cast h₂
    rw [NNReal.dist_eq, abs_sub_le_iff, ← hDv]
    constructor <;> linarith
  have hau : u - 2 * D < u := tsub_lt_self hu hD'
  have hav : u - 2 * D < v := by
    rcases le_total u (2 * D) with h | h
    · rwa [tsub_eq_zero_of_le h]
    · rw [← NNReal.coe_lt_coe, NNReal.coe_sub h]
      push_cast
      linarith
  have hub : u < u + 2 * D := lt_add_of_pos_right u hD'
  have hvb : v < u + 2 * D := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  obtain ⟨φ, hφu, hφ⟩ := NNReal.exists_orderIso_apply_eq_of_lt hau hav hub hvb
  refine ⟨φ, hφu, fun t ↦ ?_⟩
  by_cases ht : t ≤ u - 2 * D ∨ u + 2 * D ≤ t
  · exact Or.inl (hφ t ht)
  push Not at ht
  have ha := hφ _ (Or.inl le_rfl)
  have hb := hφ _ (Or.inr le_rfl)
  refine Or.inr ⟨hmem ht.1.le ht.2.le, hmem ?_ ?_⟩
  · simpa [ha] using φ.monotone ht.1.le
  · simpa [hb] using φ.monotone ht.2.le

end NNReal

namespace OrderIso

variable {ι : Type*} {l : Filter ι} {s : ℝ≥0}

/-- If `u i → s` and `v i → s`, and `e i` moves only times within `2 * dist (v i) (u i)` of `u i`,
then eventually `e i` fixes `f (i, t)`, for every `f` with a limit other than `s`. -/
private theorem eventually_apply_eq_self {e : ι → ℝ≥0 ≃o ℝ≥0} {u v : ι → ℝ≥0}
    (hu : Tendsto u l (𝓝 s)) (hv : Tendsto v l (𝓝 s))
    (he : ∀ i t, e i t = t ∨ (dist t (u i) ≤ 2 * dist (v i) (u i) ∧
      dist (e i t) (u i) ≤ 2 * dist (v i) (u i)))
    {f : ι × ℝ≥0 → ℝ≥0} {t : ℝ≥0} (ht : t ≠ s) (hf : Tendsto f (l ×ˢ 𝓝 t) (𝓝 t)) :
    ∀ᶠ p in l ×ˢ 𝓝 t, e p.1 (f p) = f p := by
  have h₁ : Tendsto (fun p : ι × ℝ≥0 ↦ 2 * dist (v p.1) (u p.1)) (l ×ˢ 𝓝 t) (𝓝 0) := by
    simpa [Function.comp_def] using ((hv.dist hu).const_mul 2).comp tendsto_fst
  have h₂ := hf.dist (hu.comp (tendsto_fst (g := 𝓝 t)))
  filter_upwards [h₁.eventually_lt h₂ (dist_pos.2 ht)] with p hp
  exact (he p.1 (f p)).resolve_right fun h ↦ hp.not_ge h.1

/-- Time changes converging to the identity at each time before `s` can be replaced by time changes
converging to the identity at every time, eventually unchanged near each time before `s`. -/
private theorem exists_tendsto_eventually_eq_of_lt {r : ι → ℝ≥0 ≃o ℝ≥0}
    (hr : ∀ t < s, Tendsto (fun i ↦ r i t) l (𝓝 t)) :
    ∃ m : ι → ℝ≥0 ≃o ℝ≥0, (∀ t, Tendsto (fun i ↦ m i t) l (𝓝 t)) ∧
      ∀ t < s, ∀ᶠ p in l ×ˢ 𝓝 t, m p.1 p.2 = r p.1 p.2 := by
  -- Continue `r i` by translation from the time `u i`, with `u i ≤ s` and `r i (u i) ≤ s`.
  let u (i : ι) : ℝ≥0 := min s ((r i).symm s)
  have hus (i : ι) : u i ≤ s := min_le_left _ _
  have hrus (i : ι) : r i (u i) ≤ s := (r i).le_symm_apply.1 (min_le_right _ _)
  have hu (t : ℝ≥0) (ht : t < s) : ∀ᶠ i in l, t < u i :=
    ((hr t ht).eventually_lt_const ht).mono fun i hi ↦ lt_min ht ((r i).lt_symm_apply.2 hi)
  choose m hm₁ hm₂ using fun i ↦ (r i).exists_concat (.refl ℝ≥0) (rfl : r i (u i) = r i (u i))
  refine ⟨m, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_or_ge t s with ht | ht
    · exact (hr t ht).congr' ((hu t ht).mono fun i hi ↦ (hm₁ i t hi.le).symm)
    have hu' : Tendsto u l (𝓝 s) :=
      tendsto_order.2 ⟨hu, fun a ha ↦ .of_forall fun i ↦ (hus i).trans_lt ha⟩
    have hru : Tendsto (fun i ↦ r i (u i)) l (𝓝 s) := by
      refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ .of_forall fun i ↦ (hrus i).trans_lt ha⟩
      obtain ⟨b, hab, hb⟩ := exists_between ha
      filter_upwards [hu b hb, (hr b hb).eventually_const_lt hab] with i h₁ h₂
      exact h₂.trans ((r i).strictMono h₁)
    simpa [hm₂ _ t ((hus _).trans ht), add_tsub_cancel_of_le ht] using
      hru.add (hu'.const_sub t)
  · obtain ⟨b, htb, hb⟩ := exists_between ht
    filter_upwards [(hu b hb).prod_mk (Iio_mem_nhds htb)] with p hp
    exact hm₁ _ _ ((mem_Iio.1 hp.2).trans hp.1).le

/-- **Splicing at a moving time.** Let the time changes `r i` converge to the identity at each time
before `s`, let the time changes `q i` converge pointwise to the identity, and let the times
`c i > 0` tend to `s > 0`. Some time changes `φ i` send `s` to `c i`, converge pointwise to the
identity, and eventually agree with `r i` near every time before `s` and with `s + q i (· - s)` near
every time after `s`. -/
theorem exists_tendsto_splice {r q : ι → ℝ≥0 ≃o ℝ≥0} {c : ι → ℝ≥0} (hs : 0 < s)
    (hr : ∀ t < s, Tendsto (fun i ↦ r i t) l (𝓝 t)) (hq : ∀ t, Tendsto (fun i ↦ q i t) l (𝓝 t))
    (hc0 : ∀ i, 0 < c i) (hc : Tendsto c l (𝓝 s)) :
    ∃ φ : ι → ℝ≥0 ≃o ℝ≥0, (∀ i, φ i s = c i) ∧ (∀ t, Tendsto (fun i ↦ φ i t) l (𝓝 t)) ∧
      (∀ t < s, ∀ᶠ p in l ×ˢ 𝓝 t, φ p.1 p.2 = r p.1 p.2) ∧
      ∀ t, s < t → ∀ᶠ p in l ×ˢ 𝓝 t, φ p.1 p.2 = s + q p.1 (p.2 - s) := by
  -- Only the times before `s` matter for `r i`: replace it by `m i`, tending to the identity.
  obtain ⟨m, hm, hmr⟩ := exists_tendsto_eventually_eq_of_lt hr
  -- Splice `m i` and `q i` at `s`, after moving `m i s` to `s` by `ρ i`; then move `s` to `c i`.
  choose ρ hρs hρ using fun i ↦
    NNReal.exists_orderIso_apply_eq_of_pos (pos_of_gt ((m i).strictMono hs)) hs
  choose θ hθs hθ using fun i ↦ NNReal.exists_orderIso_apply_eq_of_pos hs (hc0 i)
  choose ψ hψ₁ hψ₂ using fun i ↦ ((m i).trans (ρ i)).exists_concat (q i) (hρs i)
  have hmt (t : ℝ≥0) : Tendsto (fun p : ι × ℝ≥0 ↦ m p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 t) :=
    Eventually.tendsto_prod_nhds_of_monotone (.of_forall fun i ↦ (m i).monotone) hm continuousAt_id
  have hqt (t : ℝ≥0) (ht : s < t) :
      Tendsto (fun p : ι × ℝ≥0 ↦ s + q p.1 (p.2 - s)) (l ×ˢ 𝓝 t) (𝓝 t) := by
    have hq' : Tendsto (fun p : ι × ℝ≥0 ↦ q p.1 p.2) (l ×ˢ 𝓝 (t - s)) (𝓝 (t - s)) :=
      Eventually.tendsto_prod_nhds_of_monotone (.of_forall fun i ↦ (q i).monotone) hq
        continuousAt_id
    simpa [Function.comp_def, add_tsub_cancel_of_le ht.le] using
      (hq'.comp (tendsto_fst.prodMk (tendsto_snd.sub_const s))).const_add s
  have hlt (t : ℝ≥0) (ht : t < s) :
      ∀ᶠ p in l ×ˢ 𝓝 t, (ψ p.1).trans (θ p.1) p.2 = r p.1 p.2 := by
    filter_upwards [eventually_apply_eq_self (hm s) tendsto_const_nhds hρ ht.ne (hmt t),
      eventually_apply_eq_self tendsto_const_nhds hc hθ ht.ne (hmt t),
      tendsto_snd.eventually (Iio_mem_nhds ht), hmr t ht] with p h₁ h₂ h₃ h₄
    simp [← h₄, hψ₁ _ _ (mem_Iio.1 h₃).le, h₁, h₂]
  have hgt (t : ℝ≥0) (ht : s < t) :
      ∀ᶠ p in l ×ˢ 𝓝 t, (ψ p.1).trans (θ p.1) p.2 = s + q p.1 (p.2 - s) := by
    filter_upwards [eventually_apply_eq_self tendsto_const_nhds hc hθ ht.ne' (hqt t ht),
      tendsto_snd.eventually (Ioi_mem_nhds ht)] with p h₁ h₂
    simp [hψ₂ _ _ (mem_Ioi.1 h₂).le, h₁]
  have hφs (i : ι) : (ψ i).trans (θ i) s = c i := by simp [hψ₁, hρs, hθs]
  refine ⟨fun i ↦ (ψ i).trans (θ i), hφs, fun t ↦ ?_, hlt, hgt⟩
  have hpair : Tendsto (fun i ↦ (i, t)) l (l ×ˢ 𝓝 t) := tendsto_id.prodMk tendsto_const_nhds
  rcases lt_trichotomy t s with ht | rfl | ht
  · exact (hr t ht).congr' (.symm (hpair.eventually (hlt t ht)))
  · exact hc.congr fun i ↦ (hφs i).symm
  · exact ((hqt t ht).congr' (.symm (hgt t ht))).comp hpair

end OrderIso
