/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Radial
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Data.Set.Function

/-!
# Kister's isotopy lemma

Let `g` and `h` be continuous families of self-embeddings of a finite dimensional real normed space
`E` fixing `0`, and suppose that `h p` maps the ball of radius `b` into `g p` of the ball of radius
`c`. Then there is a continuous family of isotopies of `E`, starting at the identity, whose end
stretches the image under `h p` of the ball of radius `b` until it covers the image under `g p` of
the ball of radius `c`. The isotopy is the identity outside `g p` of a larger ball of radius `d`
and on `h p` of a smaller ball of radius `a`. This is the inductive step in the proof of Kister's
theorem.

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

variable (g h : EmbeddingFamily E P) {b : ℝ}
  (hmem : ∀ p, ∀ x ∈ closedBall (0 : E) b, h p x ∈ range (g p))
include hmem

omit [Nontrivial E] in
private theorem continuousOn_pull_ball :
    ContinuousOn (fun w : P × E => g.pull h w.1 w.2) {w | ‖w.2‖ ≤ b} :=
  g.continuousOn_pull.mono fun w hw => hmem w.1 w.2 (mem_closedBall_zero_iff.mpr hw)

omit [Nontrivial E] in
private theorem continuousOn_pull_apply (p : P) {a : ℝ} (hab : a ≤ b) :
    ContinuousOn (g.pull h p) (closedBall 0 a) :=
  (continuousOn_pull_ball g h hmem).comp (Continuous.prodMk_right p).continuousOn
    fun _ hx => (mem_closedBall_zero_iff.mp hx).trans hab

omit [FiniteDimensional ℝ E] [Nontrivial E] [NormedSpace ℝ E] in
private theorem injOn_pull_ball (p : P) {a : ℝ} (hab : a ≤ b) :
    InjOn (g.pull h p) (closedBall 0 a) :=
  (g.injOn_pull p).mono fun x hx => hmem p x (closedBall_subset_closedBall hab hx)

private theorem image_closedBall_subset_iff {a r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (p : P) :
    g p '' closedBall 0 r ⊆ h p '' closedBall 0 a ↔ r ≤ innerRadius (g.pull h p) a := by
  have e : h p '' closedBall 0 a = g p '' (g.pull h p '' closedBall 0 a) := by
    rw [image_image]
    exact image_congr fun x hx =>
      (g.apply_pull (hmem p x (closedBall_subset_closedBall hab hx))).symm
  rw [e, image_subset_image_iff (g.injective p)]
  exact closedBall_subset_image_iff ha (continuousOn_pull_apply g h hmem p hab)
    (injOn_pull_ball g h hmem p hab) (g.pull_zero h p)

omit [Nontrivial E] in
private theorem continuous_innerRadius_pull {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Continuous fun p => innerRadius (g.pull h p) a :=
  continuous_const.innerRadius (fun _ => ha)
    ((continuousOn_pull_ball g h hmem).mono fun _ hw => hw.le.trans hab)

private theorem innerRadius_pull_pos {a : ℝ} (ha : 0 < a) (hab : a ≤ b) (p : P) :
    0 < innerRadius (g.pull h p) a := by
  refine innerRadius_pos ha
    ((continuousOn_pull_apply g h hmem p hab).mono sphere_subset_closedBall) fun x hx hx0 => ?_
  have : x = 0 := injOn_pull_ball g h hmem p hab (sphere_subset_closedBall hx)
    (mem_closedBall_self ha.le) (hx0.trans (g.pull_zero h p).symm)
  rw [this, mem_sphere_zero_iff_norm, norm_zero] at hx
  exact ha.ne hx

/-- Inside `g p` of the ball of radius `innerRadius (g.pull h p) a` there is a continuously
varying image under `h p` of a ball. -/
private theorem exists_radius_image_subset {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ r : P → ℝ, Continuous r ∧ (∀ p, 0 < r p) ∧ (∀ p, r p ≤ a) ∧
      ∀ p, h p '' closedBall 0 (r p) ⊆ g p '' closedBall 0 (innerRadius (g.pull h p) a) := by
  let a' : P → ℝ := fun p => innerRadius (g.pull h p) a
  have ha'c : Continuous a' := continuous_innerRadius_pull g h hmem ha.le hab
  have ha'0 (p : P) : 0 ≤ a' p := innerRadius_nonneg _ _
  have hpos (p : P) : 0 < a' p := innerRadius_pull_pos g h hmem ha hab p
  have hgh (p : P) (x : E) (hx : ‖x‖ ≤ a' p) : g p x ∈ h p '' closedBall 0 a :=
    (image_closedBall_subset_iff g h hmem ha.le hab p).mpr le_rfl
      ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩
  have hkc : ContinuousOn (fun w : P × E => h.pull g w.1 w.2) {w | ‖w.2‖ ≤ a' w.1} :=
    h.continuousOn_pull.mono fun w hw => image_subset_range _ _ (hgh w.1 w.2 hw)
  have hk (p : P) : ContinuousOn (h.pull g p) (closedBall 0 (a' p)) :=
    hkc.comp (Continuous.prodMk_right p).continuousOn fun _ hx => mem_closedBall_zero_iff.mp hx
  have hki (p : P) : InjOn (h.pull g p) (closedBall 0 (a' p)) :=
    (h.injOn_pull (h := g) p).mono fun x hx =>
      by
        rw [mem_ofPred_eq]
        exact image_subset_range _ _ (hgh p x (mem_closedBall_zero_iff.mp hx))
  let r : P → ℝ := fun p => innerRadius (h.pull g p) (a' p)
  have hr0 (p : P) : 0 < r p := by
    refine innerRadius_pos (hpos p) ((hk p).mono sphere_subset_closedBall) fun x hx hx0 => ?_
    have : x = 0 := hki p (sphere_subset_closedBall hx) (mem_closedBall_self (ha'0 p))
      (hx0.trans (h.pull_zero g p).symm)
    rw [this, mem_sphere_zero_iff_norm, norm_zero] at hx
    exact (hpos p).ne hx
  have hsubk (p : P) : closedBall 0 (r p) ⊆ h.pull g p '' closedBall 0 (a' p) :=
    closedBall_innerRadius_subset (ha'0 p) (hk p) (hki p) (h.pull_zero g p)
  have happly (p : P) (x : E) (hx : x ∈ closedBall (0 : E) (a' p)) :
      h p (h.pull g p x) = g p x :=
    h.apply_pull (image_subset_range _ _ (hgh p x (mem_closedBall_zero_iff.mp hx)))
  have hka (p : P) : h.pull g p '' closedBall 0 (a' p) ⊆ closedBall 0 a := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hgh p x (mem_closedBall_zero_iff.mp hx)
    rwa [h.pull_def, ← hzx, h.inv_apply]
  refine ⟨r, ha'c.innerRadius ha'0 (hkc.mono fun _ hw => hw.le), hr0, fun p => ?_, fun p => ?_⟩
  · simpa using (TauCeti.closedBall_subset_closedBall_iff (hr0 p).le).mp ((hsubk p).trans (hka p))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hsubk p hz
    rw [happly p x hx]
    exact mem_image_of_mem _ hx

/-- A family of homeomorphisms supported in `h p` of the ball of radius `b` which shrinks
`h p` of the ball of radius `a` into `g p` of the ball of radius
`innerRadius (g.pull h p) a`. -/
private theorem exists_shrinkHomeomorph {a : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ σ : P → E ≃ₜ E, Continuous (fun w : P × E => σ w.1 w.2) ∧
      Continuous (fun w : P × E => (σ w.1).symm w.2) ∧
      (∀ p, ∀ y ∉ h p '' closedBall 0 b, σ p y = y) ∧
      ∀ p, MapsTo (σ p) (h p '' closedBall 0 a)
        (g p '' closedBall 0 (innerRadius (g.pull h p) a)) := by
  rcases ha.lt_or_eq with ha' | ha'
  swap
  · refine ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ _ _ => rfl,
      fun p y hy => ⟨0, mem_closedBall_self (innerRadius_nonneg _ _), ?_⟩⟩
    rw [← ha', closedBall_zero, image_singleton, h.map_zero, mem_singleton_iff] at hy
    rw [g.map_zero, hy, Homeomorph.refl_apply, id_eq]
  obtain ⟨r, hrc, hr0, hra, hrg⟩ := exists_radius_image_subset g h hmem ha' hab.le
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
      (∀ p t, ∀ y ∉ g p '' closedBall 0 d, ψ p t y = y) ∧
      ∀ p t, ∀ y ∈ g p '' closedBall 0 (a p), ψ p t y = y := by
  let τ : ℝ → ℝ := fun t => max 0 (min t 1)
  have hτ0 (t : ℝ) : 0 ≤ τ t := le_max_left _ _
  have hτ1 (t : ℝ) : τ t ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hτc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  let r : P → ℝ → ℝ := fun p t => b p + τ t * (c - b p)
  have hbr (p : P) (t : ℝ) : b p ≤ r p t :=
    le_add_of_nonneg_right (mul_nonneg (hτ0 t) (sub_nonneg.mpr (hb p)))
  have hrc (p : P) (t : ℝ) : r p t ≤ c := by
    have := mul_le_mul_of_nonneg_right (hτ1 t) (sub_nonneg.mpr (hb p))
    simp only [r]
    linarith
  have har (p : P) (t : ℝ) : a p < r p t := (hab p).trans_le (hbr p t)
  have hrd (p : P) (t : ℝ) : r p t < d := (hrc p t).trans_lt hcd
  have hbd (p : P) : b p < d := (hb p).trans_lt hcd
  have hr : Continuous fun w : P × ℝ × E => r w.1 w.2.1 :=
    (hbc.comp continuous_fst).add ((hτc.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_const.sub (hbc.comp continuous_fst)))
  have hr1 (p : P) : r p 1 = c := by
    have h1 : τ 1 = 1 := by simp [τ]
    simp only [r, h1, one_mul, add_sub_cancel]
  have hr0 (p : P) : r p 0 = b p := by
    have h0 : τ 0 = 0 := by simp [τ]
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
every `φ p t` is the identity outside `g p` of the ball of radius `d` and on `h p` of the ball of
radius `a`. -/
theorem exists_isotopy (g h : EmbeddingFamily E P) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hcd : c < d) (hbc : ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 c) :
    ∃ φ : P → ℝ → E ≃ₜ E, Continuous (fun w : P × ℝ × E => φ w.1 w.2.1 w.2.2) ∧
      (∀ p, φ p 0 = Homeomorph.refl E) ∧
      (∀ p, g p '' closedBall 0 c ⊆ φ p 1 '' (h p '' closedBall 0 b)) ∧
      (∀ p t, ∀ y ∉ g p '' closedBall 0 d, φ p t y = y) ∧
      ∀ p t, ∀ y ∈ h p '' closedBall 0 a, φ p t y = y := by
  have hb0 : 0 ≤ b := ha.trans hab.le
  cases subsingleton_or_nontrivial E
  · refine ⟨fun _ _ => Homeomorph.refl E, continuous_snd.comp continuous_snd, fun _ => rfl,
      fun p y _ => ⟨0, ⟨0, mem_closedBall_self hb0, h.map_zero p⟩, Subsingleton.elim _ _⟩,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hmem (p : P) (x : E) (hx : x ∈ closedBall (0 : E) b) : h p x ∈ range (g p) :=
    image_subset_range _ _ (hbc p (mem_image_of_mem _ hx))
  let a' : P → ℝ := fun p => innerRadius (g.pull h p) a
  let b' : P → ℝ := fun p => innerRadius (g.pull h p) b
  have hab' (p : P) : a' p < b' p := innerRadius_lt_of_lt ha hab
    (continuousOn_pull_apply g h hmem p le_rfl) (injOn_pull_ball g h hmem p le_rfl)
    (g.pull_zero h p)
  have hgb' (p : P) : g p '' closedBall 0 (b' p) ⊆ h p '' closedBall 0 b :=
    (image_closedBall_subset_iff g h hmem hb0 le_rfl p).mpr le_rfl
  have hb'c (p : P) : b' p ≤ c := by
    have h₁ : closedBall (0 : E) (b' p) ⊆ closedBall 0 c :=
      (image_subset_image_iff (g.injective p)).mp ((hgb' p).trans (hbc p))
    simpa using (TauCeti.closedBall_subset_closedBall_iff (innerRadius_nonneg _ _)).mp h₁
  obtain ⟨σ, hσc, hσc', hσout, hσa⟩ := exists_shrinkHomeomorph g h hmem ha hab
  obtain ⟨ψ, hψc, hψ0, hψc1, hψout, hψa⟩ := exists_expandHomeomorph g
    (continuous_innerRadius_pull g h hmem ha hab.le)
    (continuous_innerRadius_pull g h hmem hb0 le_rfl) (fun p => innerRadius_nonneg _ _) hab' hb'c
    hcd
  have hσfix (p : P) (y : E) (hy : y ∉ h p '' closedBall 0 b) : (σ p).symm y = y :=
    (σ p).symm_apply_eq.mpr (hσout p y hy).symm
  have hbd (p : P) : h p '' closedBall 0 b ⊆ g p '' closedBall 0 d :=
    (hbc p).trans (image_mono (closedBall_subset_closedBall hcd.le))
  refine ⟨fun p t => (σ p).trans ((ψ p t).trans (σ p).symm), ?_, fun p => ?_, fun p y hy => ?_,
    fun p t y hy => ?_, fun p t y hy => ?_⟩
  · exact hσc'.comp (continuous_fst.prodMk (hψc.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (hσc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))))
  · ext y
    simp [hψ0]
  · have hz : σ p y ∈ g p '' closedBall 0 c :=
      ((σ p).injective.apply_mem_iff_of_eq_self (hσout p) (hbc p) _).2 hy
    refine ⟨(σ p).symm ((ψ p 1).symm (σ p y)), ?_, by simp⟩
    exact (σ p).symm.injective.mapsTo_of_eq_self (hσfix p) (hgb' p (hψc1 p hz))
  · have hyb : y ∉ h p '' closedBall 0 b := fun h' => hy (hbd p h')
    simp [hσout p y hyb, hψout p t y hy, hσfix p y hyb]
  · simp [hψa p t _ (hσa p hy)]

end TauCeti.Kister
