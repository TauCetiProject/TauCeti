/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Order.Interval.Set.Interpolation
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Radial control near an end

A deformation over a product with a radial half-line can move a point of radius `t`
by at most `a t` in the base and keep its radius between `b t` and `c t`. For a control
`d` depending on the new radius, `LowerSemicontinuousOn.exists_orderIso_radialControl`
changes the radial coordinate so that both displacements are strictly below the control
near zero. The coordinate change fixes a prescribed outer collar.

The image radii decrease slowly enough that three consecutive steps fit inside the
control at any point of the middle interval. The domain radii decrease fast enough
that each radial track stays within these three intervals after interpolation.
Only a positive minimum on each compact annulus is needed, so the control can be
lower semicontinuous and need not be bounded away from zero at the end.

This is the scalar reparametrization for the point-flattening argument in
M. Freedman and F. Quinn, *Topology of 4-Manifolds*, Theorem 9.7, pp. 147–149.
-/

public section

open Filter Set Topology

namespace LowerSemicontinuousOn

variable {a b c d : ℝ → ℝ} {R : ℝ}

/-- The image radii cannot accumulate at a positive radius: then all the annuli
used to choose the step sizes would lie in a single compact positive interval. -/
private theorem tendsto_imageRadii (hd : LowerSemicontinuousOn d (Ioi 0))
    (hd₀ : ∀ t > 0, 0 < d t) {r : ℕ → ℝ} (hr : Antitone r) (hp : ∀ n, 0 < r n)
    (hstep : ∀ n, ∃ u ∈ Icc (r n / 4) (2 * r n),
      r n - r (n + 1) = min (r n / 4) (d u / 16)) :
    Tendsto r atTop (𝓝 0) := by
  have hb : BddBelow (range r) := ⟨0, forall_mem_range.mpr fun n ↦ (hp n).le⟩
  let L := ⨅ n, r n
  have hL (n : ℕ) : L ≤ r n := ciInf_le hb n
  have lim : Tendsto r atTop (𝓝 L) := tendsto_atTop_ciInf hr hb
  suffices L = 0 by rwa [← this]
  have hL₀ : 0 ≤ L := le_ciInf fun n ↦ (hp n).le
  by_contra! hne
  have hpos : 0 < L / 4 := div_pos (hL₀.lt_of_ne hne.symm) (by norm_num)
  have hsub : Icc (L / 4) (2 * r 0) ⊆ Ioi 0 := fun _ ht ↦ hpos.trans_le ht.1
  obtain ⟨x, hx, hmin⟩ := (hd.mono hsub).exists_isMinOn
    (nonempty_Icc.mpr (by linarith [hL 0])) isCompact_Icc
  have hgap : 0 < min (L / 4) (d x / 16) :=
    lt_min hpos (div_pos (hd₀ x (hsub hx)) (by norm_num))
  have hlim : Tendsto (fun n ↦ r n - r (n + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using lim.sub ((tendsto_add_atTop_iff_nat 1).mpr lim)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hgap).exists
  obtain ⟨u, hu, hstep'⟩ := hstep n
  have hu' : u ∈ Icc (L / 4) (2 * r 0) := by
    constructor <;> linarith [hu.1, hu.2, hL n, hr (Nat.zero_le n)]
  exact hn.not_ge (hstep' ▸ min_le_min (by linarith [hL n])
    (div_le_div_of_nonneg_right (hmin hu') (by norm_num)))

/-- Subtract the smaller of a quarter of the radius and a sixteenth of the
minimum control on its surrounding annulus. -/
private theorem exists_imageRadii (hd : LowerSemicontinuousOn d (Ioi 0))
    (hd₀ : ∀ t > 0, 0 < d t) (hR : 0 < R) :
    ∃ r : ℕ → ℝ, r 0 = R ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, 3 * r n / 4 ≤ r (n + 1) ∧
        ∀ t ∈ Icc (r n / 4) (2 * r n), r n - r (n + 1) ≤ d t / 16 := by
  have hmin (x : ℝ) (hx : 0 < x) :
      ∃ u ∈ Icc (x / 4) (2 * x), IsMinOn d (Icc (x / 4) (2 * x)) u := by
    have hsub : Icc (x / 4) (2 * x) ⊆ Ioi 0 := fun _ ht ↦
      (div_pos hx (by norm_num : (0 : ℝ) < 4)).trans_le ht.1
    exact (hd.mono hsub).exists_isMinOn (nonempty_Icc.mpr (by linarith)) isCompact_Icc
  choose! u hu hleast using hmin
  let step (x : ℝ) := min (x / 4) (d (u x) / 16)
  let r (n : ℕ) : ℝ := Nat.rec R (fun _ x ↦ x - step x) n
  have hrec (n : ℕ) : r (n + 1) = r n - step (r n) := by rfl
  have hlow (n : ℕ) : 3 * r n / 4 ≤ r (n + 1) := by
    rw [hrec]
    have h : step (r n) ≤ r n / 4 := min_le_left _ _
    linarith
  have hp (n : ℕ) : 0 < r n := by
    induction n with
    | zero => exact hR
    | succ n ih => linarith [hlow n]
  have hr : StrictAnti r := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    rw [hrec]
    have h := hd₀ _ ((div_pos (hp n) (by norm_num : (0 : ℝ) < 4)).trans_le (hu _ (hp n)).1)
    exact sub_lt_self _ (lt_min (by linarith [hp n]) (by linarith))
  have hdiff (n : ℕ) : r n - r (n + 1) = step (r n) := by rw [hrec, sub_sub_cancel]
  refine ⟨r, rfl, hr, hd.tendsto_imageRadii hd₀ hr.antitone hp
    (fun n ↦ ⟨_, hu _ (hp n), hdiff n⟩), fun n ↦ ⟨hlow n, fun t ht ↦ ?_⟩⟩
  rw [hdiff]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (hleast _ (hp n) ht) (by norm_num))

/-- Choose radii so that the width of three successive intervals is at most
three sixteenths of the control at every point of the closed middle interval. -/
private theorem exists_strictAnti_tendsto_sub_le (hd : LowerSemicontinuousOn d (Ioi 0))
    (hd₀ : ∀ t > 0, 0 < d t) (hR : 0 < R) :
    ∃ r : ℕ → ℝ, r 0 = R ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ t ∈ Icc (r (n + 2)) (r (n + 1)), r n - r (n + 3) ≤ 3 * d t / 16 := by
  obtain ⟨r, h₀, hr, lim, step⟩ := hd.exists_imageRadii hd₀ hR
  refine ⟨r, h₀, hr, lim, fun n t ht ↦ ?_⟩
  have h₁ := (step n).1
  have h₂ := (step (n + 1)).1
  have hle := hr (Nat.lt_succ_self n)
  have hl := ht.1
  have hu := ht.2
  have h₃ := hr (Nat.lt_succ_self (n + 1))
  have hleft := (step n).2 t (by constructor <;> linarith)
  have hmid := (step (n + 1)).2 t (by constructor <;> linarith)
  have hright := (step (n + 2)).2 t (by constructor <;> linarith)
  linarith

/-- Choose each new domain radius small enough for the control on its entire
image interval. The first interval joins the construction to the fixed outer radius. -/
private theorem exists_domainRadii (hd : LowerSemicontinuousOn d (Ioi 0))
    (hd₀ : ∀ t > 0, 0 < d t) (ha : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hb₀ : ∀ t > 0, 0 < b t) (hc : Tendsto c (𝓝[>] 0) (𝓝 0))
    {r : ℕ → ℝ} (hr : StrictAnti r) (lr : Tendsto r atTop (𝓝 0)) :
    ∃ γ : ℕ → ℝ, γ 0 = r 0 ∧ StrictAnti γ ∧ Tendsto γ atTop (𝓝 0) ∧
      ∀ n, γ (n + 1) < b (γ n) ∧ ∀ t ∈ Ioc 0 (γ (n + 1)),
        c t < γ n ∧ ∀ s ∈ Icc (r (n + 2)) (r (n + 1)), a t < d s / 2 := by
  have hex (n : ℕ) (x : ℝ) (hx : 0 < x) :
      ∃ y > 0, y < x / 2 ∧ y < b x ∧ ∀ t ∈ Ioc 0 y,
        c t < x ∧ ∀ s ∈ Icc (r (n + 2)) (r (n + 1)), a t < d s / 2 := by
    have hsub : Icc (r (n + 2)) (r (n + 1)) ⊆ Ioi 0 :=
      fun _ hs ↦ (hr.lt_of_tendsto lr _).trans_le hs.1
    obtain ⟨u, hu, hmin⟩ := (hd.mono hsub).exists_isMinOn
      (nonempty_Icc.mpr (hr (Nat.lt_succ_self _)).le) isCompact_Icc
    have heu := ha.eventually_lt_const (half_pos (hd₀ u (hsub hu)))
    have hey : ∀ᶠ t in 𝓝[>] 0, t < min (x / 2) (b x) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min (half_pos hx) (hb₀ x hx)))
    obtain ⟨y, hy, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (((hc.eventually_lt_const hx).and heu).and hey)
    have hsmall := lt_min_iff.mp (h (right_mem_Ioc.mpr hy)).2
    refine ⟨y, hy, hsmall.1, hsmall.2, fun t ht ↦ ⟨(h ht).1.1, fun s hs ↦ ?_⟩⟩
    exact (h ht).1.2.trans_le (div_le_div_of_nonneg_right (hmin hs) (by norm_num))
  choose! f hf hhalf hb hbounds using hex
  let γ (n : ℕ) : ℝ := Nat.rec (r 0) f n
  have hp (n : ℕ) : 0 < γ n := by
    induction n with
    | zero => exact hr.lt_of_tendsto lr 0
    | succ n ih => exact hf n _ ih
  have hγ : StrictAnti γ := strictAnti_nat_of_succ_lt fun n ↦
    (hhalf n _ (hp n)).trans (half_lt_self (hp n))
  refine ⟨γ, rfl, hγ, ?_, fun n ↦ ⟨hb n _ (hp n), hbounds n _ (hp n)⟩⟩
  have hnonneg : 0 ≤ ⨅ n, γ n := le_ciInf fun n ↦ (hp n).le
  have hbdd : BddBelow (range γ) := ⟨0, forall_mem_range.mpr fun n ↦ (hp n).le⟩
  have lim := tendsto_atTop_ciInf hγ.antitone hbdd
  have hlim := le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr lim)
    (lim.div_const 2) (fun n ↦ (hhalf n _ (hp n)).le)
  have hzero : (⨅ n, γ n) = 0 := by linarith
  rwa [hzero] at lim

/-- **Radial control near zero.** For base displacement `a` and lower and upper radial
bounds `b,c`, a change of scale fixing the complement of `(0,R)` makes both displacements
strictly smaller than the prescribed positive control at the new radius.

The order isomorphism and its inverse are continuous, including at zero. Only the lower
bound needs to be nondecreasing. Neither upper bound needs to be continuous away from zero.
For a continuous control use `ContinuousOn.lowerSemicontinuousOn`. -/
theorem exists_orderIso_radialControl (hd : LowerSemicontinuousOn d (Ioi 0))
    (hd₀ : ∀ t > 0, 0 < d t) (ha : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hb : MonotoneOn b (Ioi 0)) (hb₀ : ∀ t > 0, 0 < b t)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) (hR : 0 < R) :
    ∃ η ∈ Ioo 0 R, ∃ h : ℝ ≃o ℝ, EqOn h id (Ioo 0 R)ᶜ ∧
      ∀ t ∈ Ioc 0 η, max (a t) (h (c t) - h (b t)) < d (h t) := by
  obtain ⟨r, hr₀, hr, lr, hwidth⟩ := hd.exists_strictAnti_tendsto_sub_le hd₀ hR
  obtain ⟨γ, hγ₀, hγ, lγ, hstep⟩ := hd.exists_domainRadii hd₀ ha hb₀ hc hr lr
  obtain ⟨h, hfix, hgrid, -⟩ := hγ.exists_orderIso_interpolate hr
    (isGLB_of_tendsto_atTop hγ.antitone lγ) (isGLB_of_tendsto_atTop hr.antitone lr) hγ₀
  have hstart := hγ₀.trans hr₀
  rw [hstart] at hfix
  refine ⟨γ 1, ⟨hγ.lt_of_tendsto lγ _, (hγ zero_lt_one).trans_eq hstart⟩, h, hfix, ?_⟩
  intro t ht
  -- Start one interval below the outer endpoint to leave room for the upper track.
  have htail : IsGLB (range fun n ↦ γ (n + 1)) 0 := isGLB_of_tendsto_atTop
    (fun _ _ h ↦ hγ.antitone (Nat.succ_le_succ h))
    ((tendsto_add_atTop_iff_nat 1).mpr lγ)
  obtain ⟨n, hn⟩ := htail.exists_mem_Ioc_succ ht
  have hband : h t ∈ Icc (r (n + 2)) (r (n + 1)) := by
    rw [← hgrid, ← hgrid]
    exact ⟨h.monotone hn.1.le, h.monotone hn.2⟩
  have hp := hd₀ _ ((hr.lt_of_tendsto lr _).trans_le hband.1)
  obtain ⟨hu, hbase⟩ := (hstep n).2 t ⟨ht.1, hn.2⟩
  have hl : γ (n + 3) < b t :=
    (hstep (n + 2)).1.trans_le (hb (hγ.lt_of_tendsto lγ _) ht.1 hn.1.le)
  refine max_lt ((hbase _ hband).trans (half_lt_self hp)) ?_
  calc
    h (c t) - h (b t) < h (γ n) - h (γ (n + 3)) :=
      sub_lt_sub (h.strictMono hu) (h.strictMono hl)
    _ = r n - r (n + 3) := by rw [hgrid, hgrid]
    _ ≤ 3 * d (h t) / 16 := hwidth n _ hband
    _ < d (h t) := by linarith

end LowerSemicontinuousOn
