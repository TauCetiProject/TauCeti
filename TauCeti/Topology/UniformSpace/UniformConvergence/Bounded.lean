/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Boundedness on a strip from uniform convergence at both ends

Uniform convergence on a set `K` as `s → -∞` or `s → ∞` says that, for every `ε > 0`, the maps
are within `ε` of their limit on `K` over a whole half line `s < -R` or `R < s`
(`TendstoUniformlyOn.exists_forall_dist_lt_atBot`,
`TendstoUniformlyOn.exists_forall_dist_lt_atTop`).

A map `f` continuous on a strip `ℝ × T`, with `T` compact, that converges uniformly in the second
variable as the first tends to `-∞` and to `+∞` is bounded on the strip
(`TauCeti.exists_forall_norm_le_of_tendstoUniformlyOn`). No continuity of the limits is needed: far
enough out, `f (s, t)` is within `2` of the value at the end of a compact piece `[Rm, Rp] × T`,
on which `f` is bounded.

This is how the coefficients of linearized operators along Floer cylinders, whose loops converge
uniformly at both ends, are shown to be bounded.

Along a single end, a map `g` continuous on `α × β` is eventually bounded along the graphs
`x ↦ (x, F i x)` of a family converging uniformly on a compact set `s` to a limit continuous on `s`
(`IsCompact.exists_eventually_forall_norm_le_of_tendstoUniformlyOn`): the graphs converge uniformly
to the compact graph of the limit, near which `g` is bounded.

If the limit is continuous at `c` with `‖f c‖ < R`, then on one ball around `c` the limit and,
eventually, every term of a family converging uniformly near `c` have norm at most `R`
(`ContinuousAt.exists_ball_eventually_forall_norm_le_of_tendstoUniformlyOn`).

If maps converge uniformly on a set to a limit of norm at most `c` there, then eventually they all
have norm at most `c + 1` there (`TendstoUniformlyOn.eventually_forall_norm_le_add_one`).

Scalar multiplication is uniformly continuous on bounded sets only, so a product `F i • G i` of
uniformly convergent families converges uniformly when both limits are bounded
(`TendstoUniformlyOn.smul₀_of_isBounded`). In particular the points `c + r i • (G i - c)` of the
lines from `c` to `G i` converge uniformly when `c` and the limit of `G` are bounded
(`TendstoUniformlyOn.add_smul_sub_of_isBounded`).

A sequence of maps continuous on a compact set `K` and converging uniformly on `K` is uniformly
bounded on `K` (`TendstoUniformlyOn.exists_forall_norm_le_of_isCompact`): far out, every term is
within `2` of one fixed term, and the finitely many remaining terms are bounded.

On the cylinder, a continuous map `f` of period one in `t` whose loops converge uniformly at each
end is bounded (`TauCeti.exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn`); in particular
so is one that, far out on each end, does not depend on `s`
(`TauCeti.exists_forall_norm_le_of_periodic_of_eventually_eq`), and one that, far out on each end,
is a continuous function `g± (t, v (s, t))` of a map `v` whose loops converge uniformly on `[0, 1]`
to continuous loops (`TauCeti.exists_forall_norm_le_of_periodic_of_eventually_eq_comp`). With
`v = (u, du)` this bounds frames along maps `u` of the cylinder whose loops and derivatives
converge uniformly at both ends, such as Floer trajectories.
-/

public section

open Filter Set Topology Function

namespace TauCeti

/-- Uniform convergence on `K` as `s → -∞`, as an estimate on a half strip `s < -R`. -/
theorem _root_.TendstoUniformlyOn.exists_forall_dist_lt_atBot {X E : Type*} [PseudoMetricSpace E]
    {F : ℝ → X → E} {g : X → E} {K : Set X} (h : TendstoUniformlyOn F g atBot K) {ε : ℝ}
    (hε : 0 < ε) : ∃ R, ∀ s < -R, ∀ x ∈ K, dist (g x) (F s x) < ε := by
  obtain ⟨S, hS⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 h ε hε)
  exact ⟨-S, fun s hs ↦ hS s (by linarith)⟩

/-- Uniform convergence on `K` as `s → ∞`, as an estimate on a half strip `R < s`. -/
theorem _root_.TendstoUniformlyOn.exists_forall_dist_lt_atTop {X E : Type*} [PseudoMetricSpace E]
    {F : ℝ → X → E} {g : X → E} {K : Set X} (h : TendstoUniformlyOn F g atTop K) {ε : ℝ}
    (hε : 0 < ε) : ∃ R, ∀ s, R < s → ∀ x ∈ K, dist (g x) (F s x) < ε := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h ε hε)
  exact ⟨S, fun s hs ↦ hS s hs.le⟩

/-- A map continuous on a strip `ℝ × T`, with `T` compact, that converges uniformly on `T` as the
first variable tends to `-∞` and to `+∞` is bounded on the strip. -/
theorem exists_forall_norm_le_of_tendstoUniformlyOn {β E : Type*} [TopologicalSpace β]
    [SeminormedAddCommGroup E] {T : Set β} (hT : IsCompact T) {f : ℝ × β → E}
    (hf : ContinuousOn f (univ ×ˢ T))
    {gm gp : β → E} (hm : TendstoUniformlyOn (fun s t ↦ f (s, t)) gm atBot T)
    (hp : TendstoUniformlyOn (fun s t ↦ f (s, t)) gp atTop T) :
    ∃ C, ∀ s, ∀ t ∈ T, ‖f (s, t)‖ ≤ C := by
  obtain ⟨Rm, hRm⟩ := eventually_atBot.1 ((Metric.tendstoUniformlyOn_iff.1 hm) 1 one_pos)
  obtain ⟨Rp, hRp⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hp) 1 one_pos)
  set R := max Rm Rp
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := Rm) (b := R)).prod hT).exists_bound_of_continuousOn
    (hf.mono (prod_mono (subset_univ _) subset_rfl))
  refine ⟨C + 2, fun s t ht ↦ ?_⟩
  -- Near an end, `f (s, t)` is within `2` of `f (r, t)`, through the limit `g t`.
  have hnear : ∀ (g : β → E) (r : ℝ), r ∈ Icc Rm R → dist (g t) (f (s, t)) < 1 →
      dist (g t) (f (r, t)) < 1 → ‖f (s, t)‖ ≤ C + 2 := fun g r hr h₁ h₂ ↦ by
    have h := dist_triangle_left (f (s, t)) (f (r, t)) (g t)
    rw [dist_eq_norm] at h
    linarith [norm_le_insert' (f (s, t)) (f (r, t)), hC (r, t) ⟨hr, ht⟩]
  rcases le_or_gt s Rm with hs | hs
  · exact hnear gm Rm ⟨le_rfl, le_max_left _ _⟩ (hRm s hs t ht) (hRm Rm le_rfl t ht)
  rcases le_or_gt R s with hs' | hs'
  · exact hnear gp R ⟨le_max_left _ _, le_rfl⟩ (hRp s ((le_max_right _ _).trans hs') t ht)
      (hRp R (le_max_right _ _) t ht)
  · linarith [hC (s, t) ⟨⟨hs.le, hs'.le⟩, ht⟩]

/-- A continuous function on the cylinder, of period one in `t`, whose loops converge uniformly on
`[0, 1]` as `s → -∞` and as `s → +∞`, is bounded. -/
theorem exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn {E : Type*}
    [SeminormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {gm gp : ℝ → E}
    (hm : TendstoUniformlyOn (fun s t ↦ f (s, t)) gm atBot (Icc 0 1))
    (hp : TendstoUniformlyOn (fun s t ↦ f (s, t)) gp atTop (Icc 0 1)) :
    ∃ C, ∀ z, ‖f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc hf.continuousOn hm hp
  refine ⟨C, fun ⟨s, t⟩ ↦ ?_⟩
  -- Reduce `t` modulo `1` to `[0, 1)`.
  obtain ⟨t', ht', heq⟩ :=
    (show Periodic (fun t ↦ f (s, t)) 1 from hper s).exists_mem_Ico₀ one_pos t
  rw [show f (s, t) = f (s, t') from heq]
  exact hC s t' (Ico_subset_Icc_self ht')

/-- A continuous function on the cylinder, of period one in `t`, which far out on each end does not
depend on `s`, is bounded. -/
theorem exists_forall_norm_le_of_periodic_of_eventually_eq {E : Type*}
    [SeminormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {gm gp : ℝ → E}
    (hm : ∀ᶠ s in atBot, ∀ t, f (s, t) = gm t) (hp : ∀ᶠ s in atTop, ∀ t, f (s, t) = gp t) :
    ∃ C, ∀ z, ‖f z‖ ≤ C := by
  have hlim {l : Filter ℝ} {g : ℝ → E} (h : ∀ᶠ s in l, ∀ t, f (s, t) = g t) :
      TendstoUniformlyOn (fun s t ↦ f (s, t)) g l (Icc 0 1) :=
    (tendstoUniformlyOn_const g l _).congr (h.mono fun s hs t _ ↦ (hs t).symm)
  exact exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn hf hper (hlim hm) (hlim hp)

/-- A continuous function on the cylinder, of period one in `t`, which far out on each end is a
continuous function `g± (t, v (s, t))` of a map `v` whose loops converge uniformly on `[0, 1]` to
loops continuous on `[0, 1]`, is bounded. -/
theorem exists_forall_norm_le_of_periodic_of_eventually_eq_comp {B E : Type*} [UniformSpace B]
    [SeminormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {v : ℝ × ℝ → B} {ym yp : ℝ → B}
    (hym : ContinuousOn ym (Icc 0 1))
    (hvm : TendstoUniformlyOn (fun s t ↦ v (s, t)) ym atBot (Icc 0 1))
    (hyp : ContinuousOn yp (Icc 0 1))
    (hvp : TendstoUniformlyOn (fun s t ↦ v (s, t)) yp atTop (Icc 0 1)) {gm gp : ℝ × B → E}
    (hgm : Continuous gm) (hgp : Continuous gp)
    (hm : ∀ᶠ s in atBot, ∀ t, f (s, t) = gm (t, v (s, t)))
    (hp : ∀ᶠ s in atTop, ∀ t, f (s, t) = gp (t, v (s, t))) :
    ∃ C, ∀ z, ‖f z‖ ≤ C :=
  exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn hf hper
    ((isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hgm hym hvm).congr
      (hm.mono fun _ hs t _ ↦ (hs t).symm))
    ((isCompact_Icc.tendstoUniformlyOn_comp_prodMk_of_continuous hgp hyp hvp).congr
      (hp.mono fun _ hs t _ ↦ (hs t).symm))

end TauCeti

/-- If `F i → f` uniformly on a compact set `s`, with `f` continuous on `s`, then a continuous map
`g` is eventually bounded along the graphs `x ↦ (x, F i x)` over `s`. -/
theorem IsCompact.exists_eventually_forall_norm_le_of_tendstoUniformlyOn {ι α β E : Type*}
    [UniformSpace α] [UniformSpace β] [SeminormedAddCommGroup E] {F : ι → α → β} {f : α → β}
    {s : Set α} {p : Filter ι} (hs : IsCompact s) (hf : ContinuousOn f s) {g : α × β → E}
    (hg : Continuous g) (h : TendstoUniformlyOn F f p s) :
    ∃ C, ∀ᶠ i in p, ∀ x ∈ s, ‖g (x, F i x)‖ ≤ C := by
  have hK := hs.image_of_continuousOn ((continuousOn_id' s).prodMk hf)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (hK.comp_tendstoUniformlyOn (fun _ _ ↦ hg.continuousAt) h.graph) 1 one_pos] with i hi x hx
  have h₁ := hi x hx
  rw [dist_eq_norm'] at h₁
  linarith [hC _ (mem_image_of_mem _ hx), norm_le_insert' (g (x, F i x)) (g (x, f x))]

/-- **Converging maps near a point.** If `F i → f` uniformly on `ball c ρ` and `f` is continuous
at `c` with `‖f c‖ < R`, then on a smaller ball around `c` the values of `f`, and eventually those
of every `F i`, have norm at most `R`. -/
theorem ContinuousAt.exists_ball_eventually_forall_norm_le_of_tendstoUniformlyOn {ι X E : Type*}
    [PseudoMetricSpace X] [SeminormedAddCommGroup E] {F : ι → X → E} {f : X → E} {p : Filter ι}
    {c : X} {ρ R : ℝ} (hf : ContinuousAt f c) (hR : ‖f c‖ < R) (hρ : 0 < ρ)
    (h : TendstoUniformlyOn F f p (Metric.ball c ρ)) :
    ∃ ρ' > 0, ρ' ≤ ρ ∧ (∀ x ∈ Metric.ball c ρ', ‖f x‖ ≤ R) ∧
      ∀ᶠ i in p, ∀ x ∈ Metric.ball c ρ', ‖F i x‖ ≤ R := by
  set η := (R - ‖f c‖) / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hηR : ‖f c‖ + 2 * η = R := by simp only [η]; ring
  obtain ⟨ρ₁, hρ₁, hρ₁f⟩ := Metric.continuousAt_iff.mp hf η hη
  have hfη : ∀ x ∈ Metric.ball c (min ρ₁ ρ), ‖f x‖ < ‖f c‖ + η := fun x hx ↦ by
    have h₁ := hρ₁f (lt_of_lt_of_le hx (min_le_left _ _))
    rw [dist_eq_norm] at h₁
    linarith [norm_sub_norm_le (f x) (f c)]
  refine ⟨min ρ₁ ρ, lt_min hρ₁ hρ, min_le_right _ _, fun x hx ↦ ?_, ?_⟩
  · linarith [hfη x hx]
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h η hη] with i hi x hx
    have h₁ := hi x (Metric.ball_subset_ball (min_le_right _ _) hx)
    rw [dist_eq_norm] at h₁
    linarith [hfη x hx, norm_sub_norm_le (F i x) (f x), norm_sub_rev (f x) (F i x)]

/-- If maps `F i` converge uniformly on `s` to `f` and `‖f x‖ ≤ c` on `s`, then eventually
`‖F i x‖ ≤ c + 1` on `s`. -/
theorem _root_.TendstoUniformlyOn.eventually_forall_norm_le_add_one {ι α E : Type*}
    [SeminormedAddCommGroup E] {F : ι → α → E} {f : α → E} {l : Filter ι} {s : Set α} {c : ℝ}
    (h : TendstoUniformlyOn F f l s) (hf : ∀ x ∈ s, ‖f x‖ ≤ c) :
    ∀ᶠ i in l, ∀ x ∈ s, ‖F i x‖ ≤ c + 1 := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with i hi x hx
  have := hi x hx
  rw [dist_eq_norm'] at this
  calc ‖F i x‖ ≤ ‖f x‖ + ‖F i x - f x‖ := norm_le_insert' _ _
    _ ≤ c + 1 := add_le_add (hf x hx) this.le

/-- If `F i → f` and `G i → g` uniformly on `s` and the limits `f` and `g` are bounded on `s`, then
`F i • G i → f • g` uniformly on `s`. This is the uniform version of Mathlib's
`TendstoLocallyUniformlyOn.smul₀_of_isBoundedUnder`. -/
theorem TendstoUniformlyOn.smul₀_of_isBounded {ι X α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] [Zero α] [Zero β] [SMul α β] [IsBoundedSMul α β] {s : Set X}
    {F : ι → X → α} {G : ι → X → β} {f : X → α} {g : X → β} {l : Filter ι}
    (hF : TendstoUniformlyOn F f l s) (hG : TendstoUniformlyOn G g l s)
    (hf : Bornology.IsBounded (f '' s)) (hg : Bornology.IsBounded (g '' s)) :
    TendstoUniformlyOn (fun i x ↦ F i x • G i x) (fun x ↦ f x • g x) l s := by
  have hfg (x : X) (hx : x ∈ s) : (f x, g x) ∈ (f '' s) ×ˢ (g '' s) :=
    ⟨mem_image_of_mem f hx, mem_image_of_mem g hx⟩
  have h := hF.prodMk_same hG
  refine (hf.prod hg).thickening (δ := 1).uniformContinuousOn_smul
    |>.comp_tendstoUniformlyOn_eventually ?_
      (fun x hx ↦ Metric.self_subset_thickening one_pos _ (hfg x hx)) h
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with i hi x hx
  exact Metric.mem_thickening_iff.2 ⟨_, hfg x hx, (dist_comm _ _).trans_lt (hi x hx)⟩

/-- If `G i → g` uniformly on `s` and `r i → r₀`, and `g` and `c` are bounded on `s`, then the
points `c + r i • (G i - c)` of the lines from `c` to `G i` converge to `c + r₀ • (g - c)`,
uniformly on `s`. -/
theorem TendstoUniformlyOn.add_smul_sub_of_isBounded {ι X 𝕜 E : Type*} [PseudoMetricSpace 𝕜]
    [Zero 𝕜] [SeminormedAddCommGroup E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] {s : Set X}
    {G : ι → X → E} {g c : X → E} {r : ι → 𝕜} {r₀ : 𝕜} {l : Filter ι}
    (hG : TendstoUniformlyOn G g l s) (hr : Tendsto r l (𝓝 r₀))
    (hg : Bornology.IsBounded (g '' s)) (hc : Bornology.IsBounded (c '' s)) :
    TendstoUniformlyOn (fun i x ↦ c x + r i • (G i x - c x)) (fun x ↦ c x + r₀ • (g x - c x)) l
      s := by
  have hc' := TauCeti.tendstoUniformlyOn_const c l s
  refine hc'.fun_add ((hr.tendstoUniformlyOn_const s).smul₀_of_isBounded (hG.fun_sub hc')
    (Bornology.isBounded_singleton.subset (image_subset_iff.2 fun _ _ ↦ rfl))
    ((hg.sub hc).subset (image_subset_iff.2 fun x hx ↦
      sub_mem_sub (mem_image_of_mem g hx) (mem_image_of_mem c hx))))

/-- A sequence of maps continuous on a compact set `K` that converges uniformly on `K` is uniformly
bounded on `K`. No continuity of the limit is needed. -/
theorem TendstoUniformlyOn.exists_forall_norm_le_of_isCompact {α E : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup E] {F : ℕ → α → E} {f : α → E} {K : Set α}
    (h : TendstoUniformlyOn F f atTop K) (hK : IsCompact K) (hF : ∀ n, ContinuousOn (F n) K) :
    ∃ C, ∀ n, ∀ x ∈ K, ‖F n x‖ ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h 1 one_pos)
  choose B hB using fun n => hK.exists_bound_of_continuousOn (hF n)
  set S := ∑ n ∈ Finset.range (N + 1), |B n|
  have hle (m : ℕ) (hm : m ≤ N) (x : α) (hx : x ∈ K) : ‖F m x‖ ≤ S :=
    (hB m x hx).trans ((le_abs_self _).trans (Finset.single_le_sum (fun n _ => abs_nonneg (B n))
      (Finset.mem_range.2 (by omega))))
  refine ⟨S + 2, fun n x hx => ?_⟩
  rcases le_or_gt n N with hn | hn
  · linarith [hle n hn x hx]
  -- Far out, `F n x` is within `2` of `F N x`, through the limit `f x`.
  have h₁ := hN n hn.le x hx
  have h₂ := hN N le_rfl x hx
  have h₃ := dist_triangle_left (F n x) (F N x) (f x)
  rw [dist_eq_norm] at h₃
  linarith [norm_le_insert' (F n x) (F N x), hle N le_rfl x hx]
