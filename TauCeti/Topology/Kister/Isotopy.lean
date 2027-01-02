/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.AmbientIsotopyConj
public import TauCeti.Topology.Kister.Radial
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain.InnerRadius
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Data.Set.Function

/-!
# Kister's isotopy lemma

Let `g` and `h` be continuous families, parametrised by `P`, of self-embeddings of a finite
dimensional real normed space `E` fixing `0`, and suppose that `h p` maps the closed ball of radius
`b` into the image under `g p` of the open ball of radius `d`. For `c < d` there is an ambient
isotopy of `P × E` preserving the parameter whose end stretches the image under `h p` of the closed
ball of radius `b` until it covers the image under `g p` of the closed ball of radius `c`. It is the
identity outside the image under `g p` of the open ball of radius `d`, and on the image under `h p`
of a smaller closed ball of radius `a`. This is the inductive step in the proof of Kister's theorem.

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

open Set Topology Filter Metric Function unitInterval

namespace TauCeti.Kister

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] [Nontrivial E]

section

variable (g h : ZeroFixingInjectionFamily E P) {a : P → ℝ}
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
  innerRadius_pos_of_injOn
    ((isCompact_sphere _ _).image_of_continuousOn
      ((continuousOn_pull_apply g h hmem p).mono sphere_subset_closedBall)).isClosed
    (injOn_pull_ball g h hmem p) ⟨0, mem_ball_self ha, g.pull_zero h p⟩

end

/-- Inside `g p` of the ball of radius `innerRadius (g.pull h p) a` there is a continuously
varying image under `h p` of a ball. -/
private theorem exists_radius_image_subset (g h : ZeroFixingInjectionFamily E P) {a : ℝ}
    (ha : 0 < a) (hmem : ∀ p, ∀ x ∈ closedBall (0 : E) a, h p x ∈ range (g p)) :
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

/-- A jointly continuous family of isotopies of `E` starting at the identity, as an ambient isotopy
of `P × E` which preserves the parameter. -/
private def ambientOfFamily (φ : P → I → E ≃ₜ E)
    (hφ : Continuous fun w : P × I × E => φ w.1 w.2.1 w.2.2) (h0 : ∀ p x, φ p 0 x = x) :
    AmbientIsotopy (P × E) :=
  let H : I × (P × E) ≃ₜ I × (P × E) :=
    { toFun := fun z => (z.1, (z.2.1, φ z.2.1 z.1 z.2.2))
      invFun := fun z => (z.1, (z.2.1, (φ z.2.1 z.1).symm z.2.2))
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (hφ.comp ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
      continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_uncurry_homeomorph_symm (h := fun q : P × I => φ q.1 q.2) rfl
          (hφ.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).comp
          (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
            (continuous_snd.comp continuous_snd)))) }
  H.toAmbientIsotopy (fun _ => rfl) fun w => Prod.ext rfl (h0 w.1 w.2)

omit [Nontrivial E] in
private theorem ambientOfFamily_apply (φ : P → I → E ≃ₜ E)
    (hφ : Continuous fun w : P × I × E => φ w.1 w.2.1 w.2.2) (h0 : ∀ p x, φ p 0 x = x) (t : I)
    (w : P × E) : (ambientOfFamily φ hφ h0).toContinuousMap (t, w) = (w.1, φ w.1 t w.2) := by
  simp only [ambientOfFamily, Homeomorph.toAmbientIsotopy_apply]
  rfl

/-- A jointly continuous family of homeomorphisms of `E`, as a homeomorphism of `P × E` preserving
the parameter. -/
private def totalOfFamily (θ : P → E ≃ₜ E) (hθ : Continuous fun w : P × E => θ w.1 w.2) :
    P × E ≃ₜ P × E where
  toFun w := (w.1, θ w.1 w.2)
  invFun w := (w.1, (θ w.1).symm w.2)
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := continuous_fst.prodMk hθ
  continuous_invFun := continuous_fst.prodMk (continuous_uncurry_homeomorph_symm rfl hθ)

/-- A family of homeomorphisms supported in `h p` of the open ball of radius `b` which shrinks
`h p` of the closed ball of radius `a` into `g p` of the ball of radius
`innerRadius (g.pull h p) a`. -/
private theorem exists_shrinkHomeomorph (g h : ZeroFixingInjectionFamily E P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hmem : ∀ p, ∀ x ∈ closedBall (0 : E) a, h p x ∈ range (g p)) :
    ∃ θ : P → E ≃ₜ E, Continuous (fun w : P × E => θ w.1 w.2) ∧
      (∀ p, ∀ y ∉ h p '' ball 0 b, θ p y = y) ∧
      ∀ p, MapsTo (θ p) (h p '' closedBall 0 a)
        (g p '' closedBall 0 (innerRadius (g.pull h p) a)) := by
  rcases ha.lt_or_eq with ha' | ha'
  swap
  · refine ⟨fun _ => Homeomorph.refl E, continuous_snd, fun _ _ _ => rfl,
      fun p y hy => ⟨0, mem_closedBall_self (innerRadius_nonneg _ _), ?_⟩⟩
    rw [← ha', closedBall_zero, image_singleton, h.map_zero, mem_singleton_iff] at hy
    simp [hy]
  obtain ⟨r, hrc, hr0, hra, hrg⟩ := exists_radius_image_subset g h ha' hmem
  have hrb (p : P) : r p < b := (hra p).trans_lt hab
  refine ⟨fun p => h.profileHomeomorph p le_rfl ha' hab (hr0 p) (hrb p), ?_,
    fun p y hy => h.profileHomeomorph_apply_of_notMem _ _ _ _ _ hy,
    fun p => (h.mapsTo_profileHomeomorph _ _ _ _ _).mono_right (hrg p)⟩
  exact h.continuous_profileHomeomorph_apply continuous_fst continuous_const continuous_const
    (hrc.comp continuous_fst) continuous_const (fun _ => le_rfl) (fun _ => ha')
    (fun _ => hab) (fun w => hr0 w.1) (fun w => hrb w.1) continuous_snd

omit [Nontrivial E] in
/-- An ambient isotopy of `P × E`, preserving the parameter, supported in `g p` of the open ball of
radius `d` and fixing `g p` of the closed ball of radius `a p`, whose end pushes `g p` of the closed
ball of radius `b p` out to cover `g p` of the closed ball of radius `c p`. -/
private theorem exists_expandIsotopy (g : ZeroFixingInjectionFamily E P) {a b c : P → ℝ} {d : ℝ}
    (hac : Continuous a) (hbc : Continuous b) (hcc : Continuous c) (ha : ∀ p, 0 ≤ a p)
    (hab : ∀ p, a p < b p) (hb : ∀ p, b p ≤ c p) (hcd : ∀ p, c p < d) :
    ∃ Ψ : AmbientIsotopy (P × E), (∀ t w, (Ψ.toContinuousMap (t, w)).1 = w.1) ∧
      (∀ p, g p '' closedBall 0 (c p) ⊆
        (fun x => (Ψ.final (p, x)).2) '' (g p '' closedBall 0 (b p))) ∧
      (∀ t p, ∀ y ∉ g p '' ball 0 d, Ψ.toContinuousMap (t, (p, y)) = (p, y)) ∧
      ∀ t p, ∀ y ∈ g p '' closedBall 0 (a p), Ψ.toContinuousMap (t, (p, y)) = (p, y) := by
  let r : P → I → ℝ := fun p t => b p + (t : ℝ) * (c p - b p)
  have hr_mem (p : P) (t : I) : r p t ∈ Icc (b p) (c p) :=
    (convex_Icc (b p) (c p)).add_smul_sub_mem (left_mem_Icc.2 (hb p)) (right_mem_Icc.2 (hb p))
      t.property
  have har (p : P) (t : I) : a p < r p t := (hab p).trans_le (hr_mem p t).1
  have hrd (p : P) (t : I) : r p t < d := (hr_mem p t).2.trans_lt (hcd p)
  have hbd (p : P) : b p < d := (hb p).trans_lt (hcd p)
  have hr : Continuous fun w : P × I × E => r w.1 w.2.1 :=
    (hbc.comp continuous_fst).add ((continuous_subtypeVal.comp
      (continuous_fst.comp continuous_snd)).mul ((hcc.sub hbc).comp continuous_fst))
  have hr0 (p : P) : r p 0 = b p := by simp [r]
  have hr1 (p : P) : r p 1 = c p := by simp [r]
  let ψ : P → I → E ≃ₜ E := fun p t =>
    g.profileHomeomorph p (ha p) (hab p) (hbd p) (har p t) (hrd p t)
  have hψ : Continuous fun w : P × I × E => ψ w.1 w.2.1 w.2.2 :=
    g.continuous_profileHomeomorph_apply continuous_fst (hac.comp continuous_fst)
      (hbc.comp continuous_fst) hr continuous_const (fun w => ha w.1) (fun w => hab w.1)
      (fun w => hbd w.1) (fun w => har w.1 w.2.1) (fun w => hrd w.1 w.2.1)
      (continuous_snd.comp continuous_snd)
  have h0 (p : P) (x : E) : ψ p 0 x = x := by
    simp only [ψ, g.profileHomeomorph_self _ _ _ _ _ (hr0 p), Homeomorph.refl_apply, id_eq]
  refine ⟨ambientOfFamily ψ hψ h0, fun _ _ => by rw [ambientOfFamily_apply], fun p => ?_,
    fun t p y hy => ?_, fun t p y hy => ?_⟩
  swap
  · rw [ambientOfFamily_apply]
    exact Prod.ext rfl (g.profileHomeomorph_apply_of_notMem _ _ _ _ _ hy)
  swap
  · rw [ambientOfFamily_apply]
    exact Prod.ext rfl (g.profileHomeomorph_apply_of_mem _ _ _ _ _ hy)
  have h1 : ψ p 1 '' (g p '' closedBall 0 (b p)) = g p '' closedBall 0 (r p 1) :=
    g.image_profileHomeomorph_image_closedBall _ _ _ _ _
  rw [hr1 p] at h1
  simp only [AmbientIsotopy.final_apply, ambientOfFamily_apply]
  exact h1.symm.subset

omit [Nontrivial E] in
/-- If `h p` maps the closed ball of radius `b` into `g p` of the open ball of radius `d`, then it
maps it into `g p` of a closed ball whose radius lies between `c` and `d` and depends continuously
on the parameter. -/
private theorem exists_target_radius (g h : ZeroFixingInjectionFamily E P) {b c d : ℝ}
    (hb : 0 ≤ b) (hbc : ∀ p, h p '' closedBall 0 b ⊆ g p '' ball 0 d) (hcd : c < d) :
    ∃ C : P → ℝ, Continuous C ∧ (∀ p, c ≤ C p) ∧ (∀ p, C p < d) ∧
      ∀ p, h p '' closedBall 0 b ⊆ g p '' closedBall 0 (C p) := by
  have hmem (p : P) (x : E) (hx : x ∈ closedBall (0 : E) b) : h p x ∈ range (g p) :=
    image_subset_range _ _ (hbc p (mem_image_of_mem _ hx))
  have : CompactSpace (closedBall (0 : E) b) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let N : P → closedBall (0 : E) b → ℝ := fun p x => ‖g.pull h p x‖
  have hN : Continuous fun w : P × closedBall (0 : E) b => N w.1 w.2 :=
    ((continuousOn_pull_ball g h hmem).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
      fun w => mem_closedBall_zero_iff.mp w.2.property).norm
  have hne : (univ : Set (closedBall (0 : E) b)).Nonempty :=
    ⟨⟨0, mem_closedBall_self hb⟩, trivial⟩
  refine ⟨fun p => max c (sSup (N p '' univ)),
    continuous_const.max (isCompact_univ.continuous_sSup hN), fun p => le_max_left _ _,
    fun p => ?_, fun p => ?_⟩
  · refine max_lt hcd ((isCompact_univ.sSup_lt_iff_of_continuous hne
      (hN.comp (Continuous.prodMk_right p)).continuousOn _).2 fun x _ => ?_)
    obtain ⟨z, hz, hzx⟩ := hbc p (mem_image_of_mem _ x.property)
    change ‖g.pull h p x‖ < d
    rw [g.pull_def, ← hzx, g.inv_apply_apply]
    exact mem_ball_zero_iff.mp hz
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨g.pull h p x, mem_closedBall_zero_iff.mpr (le_max_of_le_right ?_),
      g.apply_pull (hmem p x hx)⟩
    exact le_csSup (isCompact_univ.image (hN.comp (Continuous.prodMk_right p))).bddAbove
      ⟨⟨x, hx⟩, trivial, rfl⟩

omit [Nontrivial E] in
/-- **Kister's isotopy lemma.** Let `g` and `h` be families of self-embeddings such that `h p` maps
the closed ball of radius `b` into `g p` of the open ball of radius `d`, and let `0 ≤ a < b` and
`c < d`. There is an ambient isotopy `Φ` of `P × E` preserving the parameter such that its final
map takes `h p` of the closed ball of radius `b` onto a set containing `g p` of the closed ball of
radius `c`, while `Φ` is stationary outside `g p` of the open ball of radius `d` and on `h p` of the
closed ball of radius `a`. -/
theorem exists_isotopy (g h : ZeroFixingInjectionFamily E P) {a b c d : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hcd : c < d) (hbc : ∀ p, h p '' closedBall 0 b ⊆ g p '' ball 0 d) :
    ∃ Φ : AmbientIsotopy (P × E), (∀ t w, (Φ.toContinuousMap (t, w)).1 = w.1) ∧
      (∀ p, g p '' closedBall 0 c ⊆ (fun x => (Φ.final (p, x)).2) '' (h p '' closedBall 0 b)) ∧
      (∀ t p, ∀ y ∉ g p '' ball 0 d, Φ.toContinuousMap (t, (p, y)) = (p, y)) ∧
      ∀ t p, ∀ y ∈ h p '' closedBall 0 a, Φ.toContinuousMap (t, (p, y)) = (p, y) := by
  have hb0 : 0 ≤ b := ha.trans hab.le
  cases subsingleton_or_nontrivial E
  · exact ⟨AmbientIsotopy.refl (P × E), fun _ _ => by rw [AmbientIsotopy.refl_apply],
      fun p y _ => ⟨0, ⟨0, mem_closedBall_self hb0, h.map_zero p⟩, Subsingleton.elim _ _⟩,
      fun _ _ _ _ => AmbientIsotopy.refl_apply _, fun _ _ _ _ => AmbientIsotopy.refl_apply _⟩
  obtain ⟨C, hCc, hcC, hCd, hC⟩ := exists_target_radius g h hb0 hbc hcd
  have hmem (p : P) (x : E) (hx : x ∈ closedBall (0 : E) b) : h p x ∈ range (g p) :=
    image_subset_range _ _ (hC p (mem_image_of_mem _ hx))
  have hma (p : P) (x : E) (hx : x ∈ closedBall (0 : E) a) : h p x ∈ range (g p) :=
    hmem p x (closedBall_subset_closedBall hab.le hx)
  have hgb' (p : P) : g p '' closedBall 0 (innerRadius (g.pull h p) b) ⊆ h p '' closedBall 0 b :=
    (image_closedBall_subset_iff g h hmem p hb0).mpr le_rfl
  have hb'C (p : P) : innerRadius (g.pull h p) b ≤ C p := by
    simpa using (TauCeti.closedBall_subset_closedBall_iff (innerRadius_nonneg _ _)).mp
      ((image_subset_image_iff (g.injective p)).mp ((hgb' p).trans (hC p)))
  obtain ⟨θ, hθc, hθout, hθa⟩ := exists_shrinkHomeomorph g h ha hab hma
  obtain ⟨Ψ, hΨp, hΨc, hΨout, hΨa⟩ := exists_expandIsotopy g
    (continuous_innerRadius_pull g h hma continuous_const fun _ => ha)
    (continuous_innerRadius_pull g h hmem continuous_const fun _ => hb0) hCc
    (fun p => innerRadius_nonneg _ _)
    (fun p => innerRadius_lt_of_lt rfl hab (continuousOn_pull_apply g h hmem p)
      (injOn_pull_ball g h hmem p) ⟨0, mem_closedBall_self ha, g.pull_zero h p⟩) hb'C hCd
  let S := totalOfFamily θ hθc
  refine ⟨Ψ.conj S.symm, fun t w => ?_, fun p y hy => ?_, fun t p y hy => ?_,
    fun t p y hy => ?_⟩
  · rw [AmbientIsotopy.conj_apply]
    exact hΨp t (S w)
  · obtain ⟨z, hz, hzy⟩ := hΨc p (((θ p).injective.apply_mem_iff_of_eq_self (hθout p)
      ((image_mono ball_subset_closedBall).trans (hC p)) _).2
        (image_mono (closedBall_subset_closedBall (hcC p)) hy))
    refine ⟨(θ p).symm z, (θ p).symm.injective.mapsTo_of_eq_self (fun w hw =>
      (θ p).symm_apply_eq.mpr (hθout p w fun h' => hw (image_mono ball_subset_closedBall h')).symm)
      (hgb' p hz), ?_⟩
    have e : Ψ.final (p, z) = (p, θ p y) :=
      Prod.ext (by rw [AmbientIsotopy.final_apply]; exact hΨp 1 (p, z)) hzy
    dsimp only
    rw [AmbientIsotopy.final_conj]
    change (S.symm (Ψ.final (p, θ p ((θ p).symm z)))).2 = y
    rw [(θ p).apply_symm_apply, e]
    exact (θ p).symm_apply_apply y
  · have hyb : y ∉ h p '' ball 0 b := fun h' =>
      hy ((image_mono ball_subset_closedBall).trans (hbc p) h')
    rw [AmbientIsotopy.conj_apply]
    change S.symm (Ψ.toContinuousMap (t, (p, θ p y))) = (p, y)
    rw [hθout p y hyb, hΨout t p y hy]
    exact Prod.ext rfl ((θ p).symm_apply_eq.mpr (hθout p y hyb).symm)
  · rw [AmbientIsotopy.conj_apply]
    change S.symm (Ψ.toContinuousMap (t, (p, θ p y))) = (p, y)
    rw [hΨa t p _ (hθa p hy)]
    exact S.symm_apply_apply (p, y)

end TauCeti.Kister
