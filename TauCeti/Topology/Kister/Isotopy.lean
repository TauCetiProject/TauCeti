/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Radial

/-!
# Kister's isotopy lemma

Let `g` and `h` be continuous families of self-embeddings of a finite dimensional real normed
space `E` fixing `0`, with the image of `h p` inside that of `g p`, and suppose that `h p` maps the
ball of radius `b` into `g p` of the ball of radius `c`. Then there is a continuous family of
isotopies of `E`, starting at the identity, whose end stretches the image under `h p` of the ball of
radius `b` until it covers the image under `g p` of the ball of radius `c`. The isotopy is the
identity outside `g p` of a larger ball of radius `d` and on `h p` of a smaller ball of radius `a`.
This is the inductive step in the proof of Kister's theorem.

## Main results

* `TauCeti.Kister.exists_isotopy`: the isotopy lemma.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199, Lemma.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] [Nontrivial E]

section

variable (g h : EmbeddingFamily E P)

/-- The family `h` read in the coordinates of `g`: the map `x ↦ (g p)⁻¹ (h p x)`. -/
private def pull (p : P) (x : E) : E := g.inv p (h p x)

variable (hsub : ∀ p, range (h p) ⊆ range (g p))
include hsub

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem apply_pull (p : P) (x : E) : g p (pull g h p x) = h p x :=
  g.apply_inv (hsub p (mem_range_self x))

omit [Nontrivial E] in
private theorem continuous_pull : Continuous fun w : P × E => pull g h w.1 w.2 :=
  g.continuousOn_inv.comp_continuous (continuous_fst.prodMk h.continuous_uncurry)
    fun w => hsub w.1 (mem_range_self w.2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem injective_pull (p : P) : Injective (pull g h p) := fun x y hxy => by
  have := congrArg (g p) hxy
  rw [apply_pull g h hsub, apply_pull g h hsub] at this
  exact h.injective p this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] hsub in
private theorem pull_zero (p : P) : pull g h p 0 = 0 := by
  rw [pull, h.map_zero, g.inv_zero]

private theorem image_closedBall_subset_iff {a r : ℝ} (ha : 0 ≤ a) (p : P) :
    g p '' closedBall 0 r ⊆ h p '' closedBall 0 a ↔ r ≤ innerRadius (pull g h p) a := by
  have e : h p '' closedBall 0 a = g p '' (pull g h p '' closedBall 0 a) := by
    rw [image_image]
    exact image_congr fun x _ => (apply_pull g h hsub p x).symm
  rw [e, image_subset_image_iff (g.injective p)]
  exact closedBall_subset_image_iff ha
    ((continuous_pull g h hsub).comp (Continuous.prodMk_right p)).continuousOn
    (injective_pull g h hsub p).injOn (pull_zero g h p)

omit [Nontrivial E] in
private theorem continuous_innerRadius_pull {a : ℝ} (ha : 0 ≤ a) :
    Continuous fun p => innerRadius (pull g h p) a :=
  continuous_innerRadius continuous_const (fun _ => ha) (continuous_pull g h hsub).continuousOn

/-- Inside `g p` of the ball of radius `innerRadius (pull g h p) a` there is a continuously
varying image under `h p` of a ball. -/
private theorem exists_radius_image_subset {a : ℝ} (ha : 0 < a) :
    ∃ r : P → ℝ, Continuous r ∧ (∀ p, 0 < r p) ∧ (∀ p, r p ≤ a) ∧
      ∀ p, h p '' closedBall 0 (r p) ⊆ g p '' closedBall 0 (innerRadius (pull g h p) a) := by
  let a' : P → ℝ := fun p => innerRadius (pull g h p) a
  have ha'c : Continuous a' := continuous_innerRadius_pull g h hsub ha.le
  have ha'0 : ∀ p, 0 ≤ a' p := fun p => innerRadius_nonneg _
  have hpos : ∀ p, 0 < a' p := fun p => innerRadius_pos ha
    ((continuous_pull g h hsub).comp (Continuous.prodMk_right p)).continuousOn
    (injective_pull g h hsub p).injOn (pull_zero g h p)
  have hgh : ∀ p, ∀ x ∈ closedBall (0 : E) (a' p), g p x ∈ h p '' closedBall 0 a :=
    fun p x hx => (image_closedBall_subset_iff g h hsub ha.le p).mpr le_rfl
      ⟨x, hx, rfl⟩
  let k : P → E → E := fun p x => h.inv p (g p x)
  have hkc : ContinuousOn (fun w : P × E => k w.1 w.2) {w | ‖w.2‖ ≤ a' w.1} :=
    h.continuousOn_inv.comp (continuous_fst.prodMk g.continuous_uncurry).continuousOn
      fun w hw => image_subset_range _ _ (hgh w.1 w.2 (mem_closedBall_zero_iff.mpr hw))
  have hk : ∀ p, ContinuousOn (k p) (closedBall 0 (a' p)) := fun p =>
    hkc.comp (Continuous.prodMk_right p).continuousOn fun x hx =>
      mem_closedBall_zero_iff.mp hx
  have hki : ∀ p, InjOn (k p) (closedBall 0 (a' p)) := fun p x hx y hy hxy => by
    refine g.injective p ?_
    rw [← h.apply_inv (image_subset_range _ _ (hgh p x hx)),
      ← h.apply_inv (image_subset_range _ _ (hgh p y hy))]
    exact congrArg (h p) hxy
  have hk0 : ∀ p, k p 0 = 0 := fun p => by
    change h.inv p (g p 0) = 0
    rw [g.map_zero, h.inv_zero]
  let r : P → ℝ := fun p => innerRadius (k p) (a' p)
  have hr0 : ∀ p, 0 < r p := fun p => innerRadius_pos (hpos p) (hk p) (hki p) (hk0 p)
  have hsubk : ∀ p, closedBall 0 (r p) ⊆ k p '' closedBall 0 (a' p) := fun p =>
    closedBall_innerRadius_subset (ha'0 p) (hk p) (hki p) (hk0 p)
  have hka : ∀ p, k p '' closedBall 0 (a' p) ⊆ closedBall 0 a := fun p => by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hgh p x hx
    change h.inv p (g p x) ∈ _
    rw [← hzx, h.inv_apply]
    exact hz
  refine ⟨r, continuous_innerRadius ha'c ha'0 hkc, hr0, fun p => ?_, fun p => ?_⟩
  · obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).mpr (hr0 p).le
    have := mem_closedBall_zero_iff.mp (hka p (hsubk p (sphere_subset_closedBall hx)))
    rwa [mem_sphere_zero_iff_norm.mp hx] at this
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxz⟩ := hsubk p hz
    rw [← hxz]
    change h p (h.inv p (g p x)) ∈ _
    rw [h.apply_inv (image_subset_range _ _ (hgh p x hx))]
    exact mem_image_of_mem _ hx

/-- A family of homeomorphisms supported in `h p` of the ball of radius `b` which shrinks
`h p` of the ball of radius `a` into `g p` of the ball of radius
`innerRadius (pull g h p) a`. -/
private theorem exists_shrinkHomeomorph {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ σ : P → E ≃ₜ E, Continuous (fun w : P × E => σ w.1 w.2) ∧
      Continuous (fun w : P × E => (σ w.1).symm w.2) ∧
      (∀ p, ∀ y ∉ h p '' closedBall 0 b, σ p y = y) ∧
      ∀ p, MapsTo (σ p) (h p '' closedBall 0 a)
        (g p '' closedBall 0 (innerRadius (pull g h p) a)) := by
  rcases ha.lt_or_eq with ha' | ha'
  swap
  · refine ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ _ _ => rfl,
      fun p y hy => ⟨0, mem_closedBall_self (innerRadius_nonneg _), ?_⟩⟩
    rw [← ha', closedBall_zero, image_singleton, h.map_zero, mem_singleton_iff] at hy
    rw [g.map_zero, hy, Homeomorph.refl_apply, id_eq]
  obtain ⟨r, hrc, hr0, hra, hrg⟩ := exists_radius_image_subset g h hsub ha'
  have hrb : ∀ p, r p < b := fun p => (hra p).trans_lt hab
  refine ⟨fun p => h.profileHomeomorph p le_rfl ha' hab (hr0 p) (hrb p), ?_, ?_,
    fun p y hy => h.profileHomeomorph_apply_of_notMem _ _ _ _ _ hy,
    fun p => (h.mapsTo_profileHomeomorph _ _ _ _ _).mono_right (hrg p)⟩
  · exact h.continuous_profileHomeomorph_apply continuous_fst continuous_const continuous_const
      (hrc.comp continuous_fst) continuous_const (fun _ => le_rfl) (fun _ => ha')
      (fun _ => hab) (fun w => hr0 w.1) (fun w => hrb w.1) continuous_snd
  · exact h.continuous_profileHomeomorph_apply continuous_fst continuous_const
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
      Continuous (fun w : P × ℝ × E => (ψ w.1 w.2.1).symm w.2.2) ∧
      (∀ p, ψ p 0 = Homeomorph.refl E) ∧
      (∀ p, MapsTo (ψ p 1).symm (g p '' closedBall 0 c) (g p '' closedBall 0 (b p))) ∧
      (∀ p t, ∀ y ∉ g p '' closedBall 0 d, ψ p t y = y) ∧
      ∀ p t, ∀ y ∈ g p '' closedBall 0 (a p), ψ p t y = y := by
  let τ : ℝ → ℝ := fun t => max 0 (min t 1)
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => le_max_left _ _
  have hτ1 : ∀ t, τ t ≤ 1 := fun t => max_le zero_le_one (min_le_right _ _)
  have hτc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  let r : P → ℝ → ℝ := fun p t => b p + τ t * (c - b p)
  have hbr : ∀ p t, b p ≤ r p t := fun p t =>
    le_add_of_nonneg_right (mul_nonneg (hτ0 t) (sub_nonneg.mpr (hb p)))
  have hrc : ∀ p t, r p t ≤ c := fun p t => by
    have := mul_le_mul_of_nonneg_right (hτ1 t) (sub_nonneg.mpr (hb p))
    simp only [r]
    linarith
  have har : ∀ p t, a p < r p t := fun p t => (hab p).trans_le (hbr p t)
  have hrd : ∀ p t, r p t < d := fun p t => (hrc p t).trans_lt hcd
  have hbd : ∀ p, b p < d := fun p => (hb p).trans_lt hcd
  have hr : Continuous fun w : P × ℝ × E => r w.1 w.2.1 :=
    (hbc.comp continuous_fst).add ((hτc.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_const.sub (hbc.comp continuous_fst)))
  have hr1 : ∀ p, r p 1 = c := fun p => by
    have h1 : τ 1 = 1 := by simp [τ]
    simp only [r, h1, one_mul, add_sub_cancel]
  have hr0 : ∀ p, r p 0 = b p := fun p => by
    have h0 : τ 0 = 0 := by simp [τ]
    simp only [r, h0, zero_mul, add_zero]
  refine ⟨fun p t => g.profileHomeomorph p (ha p) (hab p) (hbd p) (har p t) (hrd p t),
    ?_, ?_, fun p => ?_, fun p => ?_,
    fun p t y hy => g.profileHomeomorph_apply_of_notMem _ _ _ _ _ hy,
    fun p t y hy => g.profileHomeomorph_apply_of_mem _ _ _ _ _ hy⟩
  · exact g.continuous_profileHomeomorph_apply continuous_fst (hac.comp continuous_fst)
      (hbc.comp continuous_fst) hr continuous_const (fun w => ha w.1) (fun w => hab w.1)
      (fun w => hbd w.1) (fun w => har w.1 w.2.1) (fun w => hrd w.1 w.2.1)
      (continuous_snd.comp continuous_snd)
  · exact g.continuous_profileHomeomorph_apply continuous_fst (hac.comp continuous_fst) hr
      (hbc.comp continuous_fst) continuous_const (fun w => ha w.1) (fun w => har w.1 w.2.1)
      (fun w => hrd w.1 w.2.1) (fun w => hab w.1) (fun w => hbd w.1)
      (continuous_snd.comp continuous_snd)
  · exact g.profileHomeomorph_self _ _ _ _ _ (hr0 p)
  · exact (g.mapsTo_profileHomeomorph (p := p) (ha p) (har p 1) (hrd p 1) (hab p)
      (hbd p)).mono_left (by rw [hr1 p])

omit [Nontrivial E] in
/-- **Kister's isotopy lemma.** Let `g` and `h` be families of self-embeddings with
`range (h p) ⊆ range (g p)` such that `h p` maps the ball of radius `b` into `g p` of the ball of
radius `c`, and let `0 ≤ a < b` and `c < d`. There is a continuous family of isotopies `φ p t` of
`E`, starting at the identity, such that `φ p 1` maps `h p` of the ball of radius `b` onto a set
containing `g p` of the ball of radius `c`, while every `φ p t` is the identity outside `g p` of
the ball of radius `d` and on `h p` of the ball of radius `a`. -/
theorem exists_isotopy (g h : EmbeddingFamily E P) (hsub : ∀ p, range (h p) ⊆ range (g p))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hcd : c < d)
    (hbc : ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 c) :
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
  let a' : P → ℝ := fun p => innerRadius (pull g h p) a
  let b' : P → ℝ := fun p => innerRadius (pull g h p) b
  have hab' : ∀ p, a' p < b' p := fun p => innerRadius_strictMono ha hab
    ((continuous_pull g h hsub).comp (Continuous.prodMk_right p)).continuousOn
    (injective_pull g h hsub p).injOn (pull_zero g h p)
  have hgb' : ∀ p, g p '' closedBall 0 (b' p) ⊆ h p '' closedBall 0 b := fun p =>
    (image_closedBall_subset_iff g h hsub hb0 p).mpr le_rfl
  have hb'c : ∀ p, b' p ≤ c := fun p => by
    have h₁ : closedBall (0 : E) (b' p) ⊆ closedBall 0 c :=
      (image_subset_image_iff (g.injective p)).mp ((hgb' p).trans (hbc p))
    obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).mpr
      (innerRadius_nonneg (k := pull g h p) b)
    have := mem_closedBall_zero_iff.mp (h₁ (sphere_subset_closedBall hx))
    rwa [mem_sphere_zero_iff_norm.mp hx] at this
  obtain ⟨σ, hσc, hσc', hσout, hσa⟩ := exists_shrinkHomeomorph g h hsub ha hab
  obtain ⟨ψ, hψc, -, hψ0, hψc1, hψout, hψa⟩ := exists_expandHomeomorph g
    (continuous_innerRadius_pull g h hsub ha) (continuous_innerRadius_pull g h hsub hb0)
    (fun p => innerRadius_nonneg _) hab' hb'c hcd
  have hσfix : ∀ p, ∀ y ∉ h p '' closedBall 0 b, (σ p).symm y = y := fun p y hy =>
    (σ p).symm_apply_eq.mpr (hσout p y hy).symm
  have hbd : ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 d := fun p =>
    (hbc p).trans (image_mono (closedBall_subset_closedBall hcd.le))
  refine ⟨fun p t => (σ p).trans ((ψ p t).trans (σ p).symm), ?_, fun p => ?_, fun p y hy => ?_,
    fun p t y hy => ?_, fun p t y hy => ?_⟩
  · exact hσc'.comp (continuous_fst.prodMk (hψc.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (hσc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))))
  · ext y
    simp [hψ0]
  · have hz : σ p y ∈ g p '' closedBall 0 c :=
      (σ p).toEquiv.mapsTo_of_forall_notMem_apply_eq (hσout p) (hbc p) hy
    refine ⟨(σ p).symm ((ψ p 1).symm (σ p y)), ?_, by simp⟩
    exact (σ p).symm.toEquiv.mapsTo_of_forall_notMem_apply_eq (hσfix p) Subset.rfl
      (hgb' p (hψc1 p hz))
  · have hyb : y ∉ h p '' closedBall 0 b := fun h' => hy (hbd p h')
    simp [hσout p y hyb, hψout p t y hy, hσfix p y hyb]
  · simp [hψa p t _ (hσa p hy)]

end TauCeti.Kister
