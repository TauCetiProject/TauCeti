/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Kister.Family

/-!
# Radial maps and their conjugates by embeddings

A radial map `x ↦ (ρ ‖x‖ / ‖x‖) • x` moves points along rays. This file records when such a map
is continuous, injective or surjective, and conjugates it by the members of a continuous family of
self-embeddings, extending by the identity. With a piecewise linear profile this gives the
homeomorphisms used in Kister's theorem to push the image of one ball onto the image of another
while fixing everything outside a larger one, continuously in all parameters.

## Main definitions

* `TauCeti.Kister.radial`: the radial map with a given profile.
* `TauCeti.Kister.profile`: the piecewise linear profile sending `b` to `c` and fixing the
  complement of `[a, d]`.
* `TauCeti.Kister.EmbeddingFamily.profileHomeomorph`: its conjugate by a member of a family.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map with profile `ρ`: it sends `x` to the point on the same ray of norm `ρ ‖x‖`,
provided that `ρ 0 = 0` and `ρ` is nonnegative (`norm_radial`). -/
def radial (ρ : ℝ → ℝ) (x : E) : E := (ρ ‖x‖ / ‖x‖) • x

theorem norm_radial {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) (hρ : ∀ s, 0 ≤ s → 0 ≤ ρ s) (x : E) :
    ‖radial ρ x‖ = ρ ‖x‖ := by
  by_cases hx : x = 0
  · simp [radial, hx, h0]
  · rw [radial, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (hρ _ (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

theorem radial_radial {ρ ρ' : ℝ → ℝ} (hρ : ∀ s, 0 < s → 0 < ρ' s)
    (hinv : ∀ s, 0 < s → ρ (ρ' s) = s) (x : E) : radial ρ (radial ρ' x) = x := by
  by_cases hx : x = 0
  · simp [radial, hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h : ‖radial ρ' x‖ = ρ' ‖x‖ := by
    rw [radial, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (hρ _ hn).le,
      div_mul_cancel₀ _ hn.ne']
  rw [radial, h, hinv _ hn, radial, smul_smul]
  have : ‖x‖ / ρ' ‖x‖ * (ρ' ‖x‖ / ‖x‖) = 1 := by
    have := (hρ _ hn).ne'
    field_simp
  rw [this, one_smul]

theorem radial_of_eq {ρ : ℝ → ℝ} {x : E} (h : ρ ‖x‖ = ‖x‖) : radial ρ x = x := by
  by_cases hx : x = 0
  · simp [radial, hx]
  · rw [radial, h, div_self (norm_ne_zero_iff.mpr hx), one_smul]

theorem continuous_radial {Q : Type*} [TopologicalSpace Q] {ρ : Q → ℝ → ℝ} {x : Q → E}
    (hρ : Continuous fun w : Q × ℝ => ρ w.1 w.2) (h0 : ∀ q, ρ q 0 = 0)
    (hx : Continuous x) : Continuous fun q => radial (ρ q) (x q) := by
  have hρx : Continuous fun q => ρ q ‖x q‖ := hρ.comp (continuous_id.prodMk hx.norm)
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  by_cases hq : x q₀ = 0
  · have h₀ : radial (ρ q₀) (x q₀) = 0 := by simp [radial, hq]
    rw [ContinuousAt, h₀]
    have habs : Tendsto (fun q => |ρ q ‖x q‖|) (𝓝 q₀) (𝓝 0) := by
      have := (hρx.abs).tendsto q₀
      rwa [show |ρ q₀ ‖x q₀‖| = 0 by rw [hq, norm_zero, h0, abs_zero]] at this
    refine squeeze_zero_norm (fun q => ?_) habs
    by_cases hx0 : x q = 0
    · simp [radial, hx0]
    · rw [radial, norm_smul, norm_div, norm_norm, Real.norm_eq_abs,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)]
  · exact (hρx.continuousAt.div hx.norm.continuousAt (norm_ne_zero_iff.mpr hq)).smul
      hx.continuousAt

theorem injective_radial {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) (hρ : ∀ s s', 0 ≤ s → s < s' → ρ s < ρ s') :
    Injective (radial (E := E) ρ) := by
  have hpos : ∀ s, 0 < s → 0 < ρ s := fun s hs => h0 ▸ hρ 0 s le_rfl hs
  have hnn : ∀ s, 0 ≤ s → 0 ≤ ρ s := fun s hs => by
    rcases hs.lt_or_eq with h | rfl
    exacts [(hpos s h).le, h0.ge]
  intro x y hxy
  have hn : ‖x‖ = ‖y‖ := by
    have h := congrArg norm hxy
    rw [norm_radial h0 hnn, norm_radial h0 hnn] at h
    rcases lt_trichotomy ‖x‖ ‖y‖ with h' | h' | h'
    · exact absurd h (hρ _ _ (norm_nonneg _) h').ne
    · exact h'
    · exact absurd h (hρ _ _ (norm_nonneg _) h').ne'
  by_cases hx : x = 0
  · rw [hx, norm_zero] at hn
    rw [hx, norm_eq_zero.mp hn.symm]
  rw [radial, radial, hn] at hxy
  have hy : 0 < ‖y‖ := hn ▸ norm_pos_iff.mpr hx
  exact smul_right_injective _ (div_pos (hpos _ hy) hy).ne' hxy

theorem surjective_radial {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) (hρc : Continuous ρ)
    (hu : ∀ R, ∃ s, 0 ≤ s ∧ R ≤ ρ s) : Surjective (radial (E := E) ρ) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [radial, hy]⟩
  obtain ⟨s, hs, hR⟩ := hu ‖y‖
  obtain ⟨r, hr, hry⟩ := intermediate_value_Icc hs hρc.continuousOn
    (show ‖y‖ ∈ Icc (ρ 0) (ρ s) from ⟨h0.le.trans (norm_nonneg _), hR⟩)
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hr0 : 0 < r := by
    rcases hr.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hry
      exact absurd hry hy'.ne
  refine ⟨(r / ‖y‖) • y, ?_⟩
  have hn : ‖(r / ‖y‖) • y‖ = r := by
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hr0.le, div_mul_cancel₀ _ hy'.ne']
  rw [radial, hn, hry, smul_smul]
  have : ‖y‖ / r * (r / ‖y‖) = 1 := by
    have := hy'.ne'
    have := hr0.ne'
    field_simp
  rw [this, one_smul]


/-- The piecewise linear function which is the identity outside `[a, d]` and sends `b` to `c`,
linearly on `[a, b]` and on `[b, d]`. -/
def profile (a b c d r : ℝ) : ℝ := r + (c - b) * max 0 (min ((r - a) / (b - a)) ((d - r) / (d - b)))

section Profile

variable {a b c d r : ℝ} (hab : a < b) (hbd : b < d)
include hab hbd

omit hbd in
theorem profile_of_le (hr : r ≤ a) : profile a b c d r = r := by
  have h : (r - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [profile, max_eq_left ((min_le_left _ _).trans h), mul_zero, add_zero]

omit hab in
theorem profile_of_ge (hr : d ≤ r) : profile a b c d r = r := by
  have h : (d - r) / (d - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [profile, max_eq_left ((min_le_right _ _).trans h), mul_zero, add_zero]

theorem profile_of_mem_left (h₁ : a ≤ r) (h₂ : r ≤ b) :
    profile a b c d r = a + (r - a) * ((c - a) / (b - a)) := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (r - a) / (b - a) := div_nonneg (by linarith) hb.le
  have h1 : (r - a) / (b - a) ≤ 1 := (div_le_one hb).mpr (by linarith)
  have h2 : 1 ≤ (d - r) / (d - b) := (one_le_div hd).mpr (by linarith)
  rw [profile, min_eq_left (h1.trans h2), max_eq_right h0]
  field_simp
  ring

theorem profile_of_mem_right (h₁ : b ≤ r) (h₂ : r ≤ d) :
    profile a b c d r = c + (r - b) * ((d - c) / (d - b)) := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have h0 : 0 ≤ (d - r) / (d - b) := div_nonneg (by linarith) hd.le
  have h1 : (d - r) / (d - b) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have h2 : 1 ≤ (r - a) / (b - a) := (one_le_div hb).mpr (by linarith)
  rw [profile, min_eq_right (h1.trans h2), max_eq_right h0]
  field_simp
  ring

theorem profile_profile (hac : a < c) (hcd : c < d) (r : ℝ) :
    profile a c b d (profile a b c d r) = r := by
  have hb : 0 < b - a := by linarith
  have hd : 0 < d - b := by linarith
  have hc : 0 < c - a := by linarith
  have hdc : 0 < d - c := by linarith
  rcases le_total r a with h | h
  · rw [profile_of_le hab h, profile_of_le hac h]
  rcases le_total r b with h' | h'
  · have h₁ : a ≤ a + (r - a) * ((c - a) / (b - a)) :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (div_nonneg hc.le hb.le))
    have h₂ : a + (r - a) * ((c - a) / (b - a)) ≤ c := by
      have : (r - a) * ((c - a) / (b - a)) ≤ (b - a) * ((c - a) / (b - a)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le hb.le)
      rw [mul_div_cancel₀ _ hb.ne'] at this
      linarith
    rw [profile_of_mem_left hab hbd h h', profile_of_mem_left hac hcd h₁ h₂]
    field_simp
    ring
  rcases le_total r d with h'' | h''
  · have h₁ : c ≤ c + (r - b) * ((d - c) / (d - b)) :=
      le_add_of_nonneg_right (mul_nonneg (by linarith) (div_nonneg hdc.le hd.le))
    have h₂ : c + (r - b) * ((d - c) / (d - b)) ≤ d := by
      have : (r - b) * ((d - c) / (d - b)) ≤ (d - b) * ((d - c) / (d - b)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hdc.le hd.le)
      rw [mul_div_cancel₀ _ hd.ne'] at this
      linarith
    rw [profile_of_mem_right hab hbd h' h'', profile_of_mem_right hac hcd h₁ h₂]
    field_simp
    ring
  · rw [profile_of_ge hbd h'', profile_of_ge hcd h'']

theorem profile_le_of_le (hac : a < c) (hr : r ≤ b) : profile a b c d r ≤ c := by
  rcases le_total r a with h | h
  · rw [profile_of_le hab h]; exact h.trans hac.le
  rw [profile_of_mem_left hab hbd h hr]
  have hb : 0 < b - a := by linarith
  have : (r - a) * ((c - a) / (b - a)) ≤ (b - a) * ((c - a) / (b - a)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) hb.le)
  rw [mul_div_cancel₀ _ hb.ne'] at this
  linarith

omit hbd in
theorem profile_zero (ha : 0 ≤ a) : profile a b c d 0 = 0 :=
  profile_of_le hab ha

theorem profile_pos (ha : 0 ≤ a) (hac : a < c) (hr : 0 < r) (hcd : c < d) :
    0 < profile a b c d r := by
  rcases le_total r a with h | h
  · rwa [profile_of_le hab h]
  rcases le_total r b with h' | h'
  · rw [profile_of_mem_left hab hbd h h']
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg ha'
        (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
    · exact add_pos_of_nonneg_of_pos ha
        (mul_pos (by linarith) (div_pos (by linarith) (by linarith)))
  rcases le_total r d with h'' | h''
  · rw [profile_of_mem_right hab hbd h' h'']
    exact add_pos_of_pos_of_nonneg (by linarith)
      (mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith)))
  · rwa [profile_of_ge hbd h'']

end Profile

theorem continuous_profile {Q : Type*} [TopologicalSpace Q] {a b c d r : Q → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hr : Continuous r) (hab : ∀ q, a q < b q) (hbd : ∀ q, b q < d q) :
    Continuous fun q => profile (a q) (b q) (c q) (d q) (r q) :=
  hr.add ((hc.sub hb).mul (continuous_const.max
    (((hr.sub ha).div (hb.sub ha) fun q => (sub_pos.mpr (hab q)).ne').min
      ((hd.sub hr).div (hd.sub hb) fun q => (sub_pos.mpr (hbd q)).ne'))))

namespace EmbeddingFamily

variable [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] (e : EmbeddingFamily E P)

/-- Conjugation of a map `radial f` by the member `e p`, extended by the identity outside the
range of `e p`. -/
def conj (p : P) (f : ℝ → ℝ) : E → E :=
  Function.extend (e p) (e p ∘ radial f) id

omit [FiniteDimensional ℝ E] in
theorem conj_apply (p : P) (f : ℝ → ℝ) (x : E) : e.conj p f (e p x) = e p (radial f x) :=
  (e.injective p).extend_apply _ _ _

omit [FiniteDimensional ℝ E] in
theorem conj_of_notMem {p : P} (f : ℝ → ℝ) {y : E} (hy : y ∉ range (e p)) : e.conj p f y = y :=
  Function.extend_apply' _ _ _ hy

omit [FiniteDimensional ℝ E] in
theorem conj_of_notMem_closedBall {p : P} {f : ℝ → ℝ} {B : ℝ} (hB : ∀ s, B ≤ s → f s = s)
    {y : E} (hy : y ∉ e p '' closedBall 0 B) : e.conj p f y = y := by
  by_cases h : y ∈ range (e p)
  · obtain ⟨x, rfl⟩ := h
    have hx : B ≤ ‖x‖ := by
      by_contra hx
      exact hy ⟨x, mem_closedBall_zero_iff.mpr (not_le.mp hx).le, rfl⟩
    rw [e.conj_apply, radial_of_eq (hB _ hx)]
  · exact e.conj_of_notMem f h

omit [FiniteDimensional ℝ E] in
theorem conj_conj {p : P} {f f' : ℝ → ℝ} (hf' : ∀ s, 0 < s → 0 < f' s)
    (hinv : ∀ s, 0 < s → f (f' s) = s) (y : E) : e.conj p f (e.conj p f' y) = y := by
  by_cases h : y ∈ range (e p)
  · obtain ⟨x, rfl⟩ := h
    rw [e.conj_apply, e.conj_apply, radial_radial hf' hinv]
  · rw [e.conj_of_notMem f' h, e.conj_of_notMem f h]

/-- Conjugates of radial maps depend continuously on all the data, provided the profiles are
continuous and the identity beyond a continuously varying radius. -/
theorem continuous_conj {Q : Type*} [TopologicalSpace Q] {g : Q → P} (hg : Continuous g)
    {ρ : Q → ℝ → ℝ} (hρ : Continuous fun w : Q × ℝ => ρ w.1 w.2) (h0 : ∀ q, ρ q 0 = 0)
    {B : Q → ℝ} (hB : Continuous B) (hid : ∀ q s, B q ≤ s → ρ q s = s)
    {y : Q → E} (hy : Continuous y) : Continuous fun q => e.conj (g q) (ρ q) (y q) := by
  let O₁ : Set Q := (fun q => (g q, y q)) ⁻¹' e.graph
  let O₂ : Set Q := (fun q => (q, y q)) ⁻¹'
    {w : Q × E | w.2 ∈ e (g w.1) '' closedBall 0 (B w.1)}ᶜ
  have hO₁ : IsOpen O₁ := e.isOpen_graph.preimage (hg.prodMk hy)
  have hO₂ : IsOpen O₂ := by
    let e' : EmbeddingFamily E Q :=
      ⟨fun q => e (g q), e.continuous_uncurry.comp
        ((hg.comp continuous_fst).prodMk continuous_snd), fun q => e.injective _,
        fun q => e.map_zero _⟩
    exact (e'.isClosed_image_closedBall hB).isOpen_compl.preimage (continuous_id.prodMk hy)
  have hcover : O₁ ∪ O₂ = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : y q ∈ range (e (g q))
    · exact Or.inl h
    · exact Or.inr fun ⟨x, _, hx⟩ => h ⟨x, hx⟩
  have h₁ : ContinuousOn (fun q => e.conj (g q) (ρ q) (y q)) O₁ := by
    have hi : ContinuousOn (fun q => e.inv (g q) (y q)) O₁ :=
      e.continuousOn_inv.comp (hg.prodMk hy).continuousOn fun q hq => hq
    have hr : ContinuousOn (fun q => radial (ρ q) (e.inv (g q) (y q))) O₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_radial (Q := O₁) (ρ := fun q => ρ q.val)
        (hρ.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
        (fun q => h0 _) hi.domRestrict
    refine (e.continuous_uncurry.comp_continuousOn (hg.continuousOn.prodMk hr)).congr
      fun q hq => ?_
    have h := e.conj_apply (g q) (ρ q) (e.inv (g q) (y q))
    rwa [e.apply_inv (show y q ∈ range (e (g q)) from hq)] at h
  have h₂ : ContinuousOn (fun q => e.conj (g q) (ρ q) (y q)) O₂ :=
    hy.continuousOn.congr fun q hq =>
      e.conj_of_notMem_closedBall (B := B q) (fun s hs => hid q s hs) hq
  rw [← continuousOn_univ, ← hcover]
  exact h₁.union_of_isOpen h₂ hO₁ hO₂

/-- The homeomorphism of `E` which conjugates by `e p` the radial map with profile
`profile a b c d`; it pushes the image of the ball of radius `b` onto that of radius `c` and is
the identity outside the image of the ball of radius `d`. -/
def profileHomeomorph (p : P) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d)
    (hac : a < c) (hcd : c < d) : E ≃ₜ E where
  toFun := e.conj p (profile a b c d)
  invFun := e.conj p (profile a c b d)
  left_inv y := e.conj_conj (fun _ hs => profile_pos hab hbd ha hac hs hcd)
    (fun s _ => profile_profile hab hbd hac hcd s) y
  right_inv y := e.conj_conj (fun _ hs => profile_pos hac hcd ha hab hs hbd)
    (fun s _ => profile_profile hac hcd hab hbd s) y
  continuous_toFun := e.continuous_conj (Q := E) (g := fun _ => p) continuous_const
    (ρ := fun _ => profile a b c d)
    (continuous_profile continuous_const continuous_const continuous_const continuous_const
      continuous_snd (fun _ => hab) (fun _ => hbd))
    (fun _ => profile_zero hab ha) (B := fun _ => d) continuous_const
    (fun _ _ hs => profile_of_ge hbd hs)
    (y := id) continuous_id
  continuous_invFun := e.continuous_conj (Q := E) (g := fun _ => p) continuous_const
    (ρ := fun _ => profile a c b d)
    (continuous_profile continuous_const continuous_const continuous_const continuous_const
      continuous_snd (fun _ => hac) (fun _ => hcd))
    (fun _ => profile_zero hac ha) (B := fun _ => d) continuous_const
    (fun _ _ hs => profile_of_ge hcd hs)
    (y := id) continuous_id

/-- `profileHomeomorph` depends continuously on the parameter of the family, the four radii and
the point. -/
theorem continuous_profileHomeomorph_apply {Q : Type*} [TopologicalSpace Q] {g : Q → P}
    (hg : Continuous g) {a b c d : Q → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (h0 : ∀ q, 0 ≤ a q) (hab : ∀ q, a q < b q)
    (hbd : ∀ q, b q < d q) (hac : ∀ q, a q < c q) (hcd : ∀ q, c q < d q) {y : Q → E}
    (hy : Continuous y) : Continuous fun q =>
      e.profileHomeomorph (g q) (h0 q) (hab q) (hbd q) (hac q) (hcd q) (y q) :=
  e.continuous_conj hg (ρ := fun q => profile (a q) (b q) (c q) (d q))
    (continuous_profile (ha.comp continuous_fst) (hb.comp continuous_fst)
      (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd
      (fun w => hab w.1) (fun w => hbd w.1))
    (fun q => profile_zero (hab q) (h0 q)) hd
    (fun q _ hs => profile_of_ge (hbd q) hs) hy

section profileHomeomorph

variable {p : P} {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hac : a < c)
  (hcd : c < d)

theorem profileHomeomorph_apply (y : E) :
    e.profileHomeomorph p ha hab hbd hac hcd y = e.conj p (profile a b c d) y :=
  rfl

theorem profileHomeomorph_symm :
    (e.profileHomeomorph p ha hab hbd hac hcd).symm =
      e.profileHomeomorph p ha hac hcd hab hbd :=
  rfl

theorem profileHomeomorph_apply_of_notMem {y : E} (hy : y ∉ e p '' closedBall 0 d) :
    e.profileHomeomorph p ha hab hbd hac hcd y = y :=
  e.conj_of_notMem_closedBall (fun _ hs => profile_of_ge hbd hs) hy

theorem profileHomeomorph_apply_of_mem {y : E} (hy : y ∈ e p '' closedBall 0 a) :
    e.profileHomeomorph p ha hab hbd hac hcd y = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [profileHomeomorph_apply, e.conj_apply, radial_of_eq]
  exact profile_of_le hab (mem_closedBall_zero_iff.mp hx)

theorem mapsTo_profileHomeomorph :
    MapsTo (e.profileHomeomorph p ha hab hbd hac hcd)
      (e p '' closedBall 0 b) (e p '' closedBall 0 c) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [profileHomeomorph_apply, e.conj_apply]
  refine mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ?_)
  rw [norm_radial (profile_zero hab ha)]
  · exact profile_le_of_le hab hbd hac (mem_closedBall_zero_iff.mp hx)
  · intro s hs
    rcases hs.lt_or_eq with hs' | rfl
    · exact (profile_pos hab hbd ha hac hs' hcd).le
    · exact (profile_zero hab ha).ge

theorem profileHomeomorph_self (h : c = b) :
    e.profileHomeomorph p ha hab hbd hac hcd = Homeomorph.refl E := by
  subst h
  refine Homeomorph.ext fun y => ?_
  rw [profileHomeomorph_apply, Homeomorph.refl_apply, id_eq]
  by_cases hy : y ∈ range (e p)
  · obtain ⟨x, rfl⟩ := hy
    rw [e.conj_apply, radial_of_eq]
    rw [profile, sub_self, zero_mul, add_zero]
  · exact e.conj_of_notMem _ hy

end profileHomeomorph

end EmbeddingFamily

end TauCeti.Kister
