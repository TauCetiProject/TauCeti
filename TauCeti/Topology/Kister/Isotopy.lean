/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Radial
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.InnerRadius
import TauCeti.Analysis.SpecialFunctions.Ramp
import TauCeti.Data.Set.Function

/-!
# Kister's isotopy lemma

Let `g` and `h` be continuous families of self-embeddings of a finite dimensional real normed space
`E` fixing `0`, and suppose that `h p` maps the ball of radius `b` into `g p` of the ball of radius
`c`. Then there is a continuous family of isotopies of `E`, starting at the identity, whose end
stretches the image under `h p` of the ball of radius `b` until it covers the image under `g p` of
the ball of radius `c`. The isotopy is the identity outside `g p` of a larger open ball of radius
`d` and on `h p` of a smaller ball of radius `a`. This is the inductive step in the proof of
Kister's theorem.

## Main results

* `TauCeti.Kister.exists_isotopy`: the isotopy lemma.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199., Lemma.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] [Nontrivial E]

section

variable (g h : EmbeddingFamily E P) {a : P → ℝ}
  (hmem : ∀ p, ∀ x ∈ closedBall (0 : E) (a p), h p x ∈ range (g p))
include hmem

omit [Nontrivial E] in
private theorem continuousOn_pull_ball :
    ContinuousOn (fun w : P × E => g.pull h w.1 w.2) {w | ‖w.2‖ ≤ a w.1} :=
  g.continuousOn_pull.mono fun w hw => hmem w.1 w.2 (mem_closedBall_zero_iff.mpr hw)

omit [Nontrivial E] in
private theorem continuousOn_pull_apply (p : P) :
    ContinuousOn (g.pull h p) (closedBall 0 (a p)) :=
  (continuousOn_pull_ball g h hmem).comp (Continuous.prodMk_right p).continuousOn
    fun _ hx => mem_closedBall_zero_iff.mp hx

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedSpace ℝ E] in
private theorem injOn_pull_ball (p : P) : InjOn (g.pull h p) (closedBall 0 (a p)) :=
  (g.injOn_pull p).mono fun x hx => hmem p x hx

private theorem image_closedBall_subset_iff (p : P) (ha : 0 ≤ a p) {r : ℝ} :
    g p '' closedBall 0 r ⊆ h p '' closedBall 0 (a p) ↔ r ≤ innerRadius (g.pull h p) (a p) := by
  have e : h p '' closedBall 0 (a p) = g p '' (g.pull h p '' closedBall 0 (a p)) := by
    rw [image_image]
    exact image_congr fun x hx => (g.apply_pull (hmem p x hx)).symm
  rw [e, image_subset_image_iff (g.injective p)]
  exact closedBall_subset_image_iff_le_innerRadius rfl (continuousOn_pull_apply g h hmem p)
    (injOn_pull_ball g h hmem p) ⟨0, mem_closedBall_self ha, g.pull_zero h p⟩

omit [Nontrivial E] in
private theorem continuous_innerRadius_pull (hac : Continuous a) (ha : ∀ p, 0 ≤ a p) :
    Continuous fun p => innerRadius (g.pull h p) (a p) :=
  hac.innerRadius ha ((continuousOn_pull_ball g h hmem).mono fun _ hw => hw.le)

private theorem innerRadius_pull_pos (p : P) (ha : 0 < a p) :
    0 < innerRadius (g.pull h p) (a p) :=
  innerRadius_pos_of_injOn ((continuousOn_pull_apply g h hmem p).mono sphere_subset_closedBall)
    (injOn_pull_ball g h hmem p) ⟨0, mem_ball_self ha, g.pull_zero h p⟩

end

/-- Inside `g p` of the ball of radius `innerRadius (g.pull h p) a` there is a continuously
varying image under `h p` of a ball. -/
private theorem exists_radius_image_subset (g h : EmbeddingFamily E P) {a : ℝ} (ha : 0 < a)
    (hmem : ∀ p, ∀ x ∈ closedBall (0 : E) a, h p x ∈ range (g p)) :
    ∃ r : P → ℝ, Continuous r ∧ (∀ p, 0 < r p) ∧ (∀ p, r p ≤ a) ∧
      ∀ p, h p '' closedBall 0 (r p) ⊆ g p '' closedBall 0 (innerRadius (g.pull h p) a) := by
  let a' : P → ℝ := fun p => innerRadius (g.pull h p) a
  have ha'c : Continuous a' :=
    continuous_innerRadius_pull g h hmem continuous_const fun _ => ha.le
  have hpos (p : P) : 0 < a' p := innerRadius_pull_pos g h hmem p ha
  have hsub (p : P) : g p '' closedBall 0 (a' p) ⊆ h p '' closedBall 0 a :=
    (image_closedBall_subset_iff g h hmem p ha.le).mpr le_rfl
  have hgh (p : P) (x : E) (hx : x ∈ closedBall (0 : E) (a' p)) : g p x ∈ range (h p) :=
    image_subset_range _ _ (hsub p (mem_image_of_mem _ hx))
  let r : P → ℝ := fun p => innerRadius (h.pull g p) (a' p)
  have hr (p : P) : h p '' closedBall 0 (r p) ⊆ g p '' closedBall 0 (a' p) :=
    (image_closedBall_subset_iff h g hgh p (hpos p).le).mpr le_rfl
  have hr0 (p : P) : 0 < r p := innerRadius_pull_pos h g hgh p (hpos p)
  refine ⟨r, continuous_innerRadius_pull h g hgh ha'c fun p => (hpos p).le, hr0, fun p => ?_, hr⟩
  simpa using (TauCeti.closedBall_subset_closedBall_iff (hr0 p).le).mp
    ((image_subset_image_iff (h.injective p)).mp ((hr p).trans (hsub p)))

section

variable (g h : EmbeddingFamily E P) {b : ℝ}
  (hmem : ∀ p, ∀ x ∈ closedBall (0 : E) b, h p x ∈ range (g p))
include hmem

/-- A family of homeomorphisms supported in `h p` of the ball of radius `b` which shrinks
`h p` of the ball of radius `a` into `g p` of the ball of radius
`innerRadius (g.pull h p) a`. -/
private theorem exists_shrinkHomeomorph {a : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ σ : P → E ≃ₜ E, Continuous (fun w : P × E => σ w.1 w.2) ∧
      Continuous (fun w : P × E => (σ w.1).symm w.2) ∧
      (∀ p, ∀ y ∉ h p '' ball 0 b, σ p y = y) ∧
      ∀ p, MapsTo (σ p) (h p '' closedBall 0 a)
        (g p '' closedBall 0 (innerRadius (g.pull h p) a)) := by
  rcases ha.lt_or_eq with ha' | ha'
  swap
  · refine ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ _ _ => rfl,
      fun p y hy => ⟨0, mem_closedBall_self (innerRadius_nonneg _ _), ?_⟩⟩
    rw [← ha', closedBall_zero, image_singleton, h.map_zero, mem_singleton_iff] at hy
    rw [g.map_zero, hy, Homeomorph.refl_apply, id_eq]
  obtain ⟨r, hrc, hr0, hra, hrg⟩ := exists_radius_image_subset g h ha' fun p x hx =>
    hmem p x (closedBall_subset_closedBall hab.le hx)
  have hrb (p : P) : r p < b := (hra p).trans_lt hab
  refine ⟨fun p => h.profileHomeomorph p le_rfl ha' hab (hr0 p) (hrb p), ?_, ?_,
    fun p y hy => h.profileHomeomorph_apply_of_notMem _ _ _ _ _ hy,
    fun p => (h.mapsTo_profileHomeomorph _ _ _ _ _).mono_right (hrg p)⟩
  · exact h.continuous_profileHomeomorph_apply continuous_fst continuous_const continuous_const
      (hrc.comp continuous_fst) continuous_const (fun _ => le_rfl) (fun _ => ha')
      (fun _ => hab) (fun w => hr0 w.1) (fun w => hrb w.1) continuous_snd
  · simp only [h.profileHomeomorph_symm]
    exact h.continuous_profileHomeomorph_apply continuous_fst continuous_const
      (hrc.comp continuous_fst) continuous_const continuous_const (fun _ => le_rfl)
      (fun w => hr0 w.1) (fun w => hrb w.1) (fun _ => ha') (fun _ => hab) continuous_snd

end

omit [Nontrivial E] in
/-- A family of isotopies, supported in `g p` of the ball of radius `d` and fixing `g p` of the
ball of radius `a p`, whose end pushes `g p` of the ball of radius `b p` out to `g p` of the ball
of radius `c`. -/
private theorem exists_expandHomeomorph (g : EmbeddingFamily E P) {a b : P → ℝ} {c d : ℝ}
    (hac : Continuous a) (hbc : Continuous b) (ha : ∀ p, 0 ≤ a p) (hab : ∀ p, a p < b p)
    (hb : ∀ p, b p ≤ c) (hcd : c < d) :
    ∃ ψ : P → ℝ → E ≃ₜ E, Continuous (fun w : P × ℝ × E => ψ w.1 w.2.1 w.2.2) ∧
      (∀ p, ψ p 0 = Homeomorph.refl E) ∧
      (∀ p, MapsTo (ψ p 1).symm (g p '' closedBall 0 c) (g p '' closedBall 0 (b p))) ∧
      (∀ p t, ∀ y ∉ g p '' ball 0 d, ψ p t y = y) ∧
      ∀ p t, ∀ y ∈ g p '' closedBall 0 (a p), ψ p t y = y := by
  let τ : ℝ → ℝ := ramp 0 1
  have hτc : Continuous τ := continuous_ramp _ _
  let r : P → ℝ → ℝ := fun p t => b p + τ t * (c - b p)
  have hr_mem (p : P) (t : ℝ) : r p t ∈ Icc (b p) c :=
    (convex_Icc (b p) c).add_smul_sub_mem (left_mem_Icc.2 (hb p)) (right_mem_Icc.2 (hb p))
      ⟨ramp_nonneg _ _ _, ramp_le_one _ _ _⟩
  have hbr (p : P) (t : ℝ) : b p ≤ r p t := (hr_mem p t).1
  have hrc (p : P) (t : ℝ) : r p t ≤ c := (hr_mem p t).2
  have har (p : P) (t : ℝ) : a p < r p t := (hab p).trans_le (hbr p t)
  have hrd (p : P) (t : ℝ) : r p t < d := (hrc p t).trans_lt hcd
  have hbd (p : P) : b p < d := (hb p).trans_lt hcd
  have hr : Continuous fun w : P × ℝ × E => r w.1 w.2.1 :=
    (hbc.comp continuous_fst).add ((hτc.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_const.sub (hbc.comp continuous_fst)))
  have hr1 (p : P) : r p 1 = c := by
    have h1 : τ 1 = 1 := ramp_eq_one one_pos (by rw [zero_add])
    simp only [r, h1, one_mul, add_sub_cancel]
  have hr0 (p : P) : r p 0 = b p := by
    have h0 : τ 0 = 0 := ramp_self _ _
    simp only [r, h0, zero_mul, add_zero]
  refine ⟨fun p t => g.profileHomeomorph p (ha p) (hab p) (hbd p) (har p t) (hrd p t),
    ?_, fun p => g.profileHomeomorph_self _ _ _ _ _ (hr0 p), fun p => ?_,
    fun p t y hy => g.profileHomeomorph_apply_of_notMem _ _ _ _ _ hy,
    fun p t y hy => g.profileHomeomorph_apply_of_mem _ _ _ _ _ hy⟩
  · exact g.continuous_profileHomeomorph_apply continuous_fst (hac.comp continuous_fst)
      (hbc.comp continuous_fst) hr continuous_const (fun w => ha w.1) (fun w => hab w.1)
      (fun w => hbd w.1) (fun w => har w.1 w.2.1) (fun w => hrd w.1 w.2.1)
      (continuous_snd.comp continuous_snd)
  · rw [g.profileHomeomorph_symm]
    exact (g.mapsTo_profileHomeomorph (p := p) (ha p) (har p 1) (hrd p 1) (hab p)
      (hbd p)).mono_left (by rw [hr1 p])

omit [Nontrivial E] in
/-- **Kister's isotopy lemma.** Let `g` and `h` be families of self-embeddings such that `h p` maps
the ball of radius `b` into `g p` of the ball of radius `c`, and let `0 ≤ a < b` and `c < d`. There
is a continuous family of isotopies `φ p t` of `E`, starting at the identity, such that `φ p 1`
maps `h p` of the ball of radius `b` onto a set containing `g p` of the ball of radius `c`, while
every `φ p t` is the identity outside `g p` of the open ball of radius `d` and on `h p` of the ball
of radius `a`. -/
theorem exists_isotopy (g h : EmbeddingFamily E P) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hcd : c < d) (hbc : ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 c) :
    ∃ φ : P → ℝ → E ≃ₜ E, Continuous (fun w : P × ℝ × E => φ w.1 w.2.1 w.2.2) ∧
      (∀ p, φ p 0 = Homeomorph.refl E) ∧
      (∀ p, g p '' closedBall 0 c ⊆ φ p 1 '' (h p '' closedBall 0 b)) ∧
      (∀ p t, ∀ y ∉ g p '' ball 0 d, φ p t y = y) ∧
      ∀ p t, ∀ y ∈ h p '' closedBall 0 a, φ p t y = y := by
  have hb0 : 0 ≤ b := ha.trans hab.le
  cases subsingleton_or_nontrivial E
  · refine ⟨fun _ _ => Homeomorph.refl E, continuous_snd.comp continuous_snd, fun _ => rfl,
      fun p y _ => ⟨0, ⟨0, mem_closedBall_self hb0, h.map_zero p⟩, Subsingleton.elim _ _⟩,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hmem (p : P) (x : E) (hx : x ∈ closedBall (0 : E) b) : h p x ∈ range (g p) :=
    image_subset_range _ _ (hbc p (mem_image_of_mem _ hx))
  have hma (p : P) (x : E) (hx : x ∈ closedBall (0 : E) a) : h p x ∈ range (g p) :=
    hmem p x (closedBall_subset_closedBall hab.le hx)
  let a' : P → ℝ := fun p => innerRadius (g.pull h p) a
  let b' : P → ℝ := fun p => innerRadius (g.pull h p) b
  have hab' (p : P) : a' p < b' p := innerRadius_lt_of_lt rfl hab
    (continuousOn_pull_apply g h hmem p) (injOn_pull_ball g h hmem p)
    ⟨0, mem_closedBall_self ha, g.pull_zero h p⟩
  have hgb' (p : P) : g p '' closedBall 0 (b' p) ⊆ h p '' closedBall 0 b :=
    (image_closedBall_subset_iff g h hmem p hb0).mpr le_rfl
  have hb'c (p : P) : b' p ≤ c := by
    have h₁ : closedBall (0 : E) (b' p) ⊆ closedBall 0 c :=
      (image_subset_image_iff (g.injective p)).mp ((hgb' p).trans (hbc p))
    simpa using (TauCeti.closedBall_subset_closedBall_iff (innerRadius_nonneg _ _)).mp h₁
  obtain ⟨σ, hσc, hσc', hσout, hσa⟩ := exists_shrinkHomeomorph g h hmem ha hab
  obtain ⟨ψ, hψc, hψ0, hψc1, hψout, hψa⟩ := exists_expandHomeomorph g
    (continuous_innerRadius_pull g h hma continuous_const fun _ => ha)
    (continuous_innerRadius_pull g h hmem continuous_const fun _ => hb0)
    (fun p => innerRadius_nonneg _ _) hab' hb'c hcd
  have hσfix (p : P) (y : E) (hy : y ∉ h p '' ball 0 b) : (σ p).symm y = y :=
    (σ p).symm_apply_eq.mpr (hσout p y hy).symm
  have hbd (p : P) : h p '' ball 0 b ⊆ g p '' ball 0 d :=
    (image_mono ball_subset_closedBall).trans
      ((hbc p).trans (image_mono (closedBall_subset_ball hcd)))
  refine ⟨fun p t => (σ p).trans ((ψ p t).trans (σ p).symm), ?_, fun p => ?_, fun p y hy => ?_,
    fun p t y hy => ?_, fun p t y hy => ?_⟩
  · exact hσc'.comp (continuous_fst.prodMk (hψc.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (hσc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))))
  · ext y
    simp [hψ0]
  · have hz : σ p y ∈ g p '' closedBall 0 c :=
      ((σ p).injective.apply_mem_iff_of_eq_self (hσout p)
        ((image_mono ball_subset_closedBall).trans (hbc p)) _).2 hy
    refine ⟨(σ p).symm ((ψ p 1).symm (σ p y)), ?_, by simp⟩
    exact (σ p).symm.injective.mapsTo_of_eq_self
      (fun w hw => hσfix p w fun h' => hw (image_mono ball_subset_closedBall h'))
      (hgb' p (hψc1 p hz))
  · have hyb : y ∉ h p '' ball 0 b := fun h' => hy (hbd p h')
    simp [hσout p y hyb, hψout p t y hy, hσfix p y hyb]
  · simp [hψa p t _ (hσa p hy)]

end TauCeti.Kister
