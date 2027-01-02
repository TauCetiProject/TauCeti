/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Radial.Profile
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Rescaling
public import TauCeti.Topology.Kister.Family
import TauCeti.Topology.Homeomorph.Extend
import TauCeti.Data.Set.Function

/-!
# Conjugating radial maps by self-embeddings

On a finite dimensional real normed space, a radial map conjugated by a member of a continuous
family of self-embeddings and extended by the identity depends continuously on all data, provided
the profiles are jointly continuous on the nonnegative reals, vanish at `0` and are the identity
beyond a continuously varying radius. With the piecewise linear profile this gives the
homeomorphisms used in Kister's theorem to push the image of one ball onto the image of another
while fixing everything outside a larger one.

## Main definitions

* `TauCeti.Kister.ZeroFixingInjectionFamily.conj`: the conjugate of a radial map, extended by the
  identity.
* `TauCeti.Kister.ZeroFixingInjectionFamily.profileHomeomorph`: the conjugate of the piecewise
  linear radial homeomorphism.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised from `ℝⁿ` with the supremum norm to finite dimensional real normed spaces.
-/

public section

noncomputable section

open Set Topology Filter Metric Function

namespace TauCeti.Kister.ZeroFixingInjectionFamily

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P]
  (e : ZeroFixingInjectionFamily E P)

/-- Conjugation of the radial map with profile `f` by the member `e p`, extended by the identity
outside the range of `e p`. -/
def conj (p : P) (f : ℝ → ℝ) : E → E :=
  Function.extend (e p) (e p ∘ radialMap f) id

@[simp, grind =]
theorem conj_apply (p : P) (f : ℝ → ℝ) (x : E) : e.conj p f (e p x) = e p (radialMap f x) :=
  (e.injective p).extend_apply _ _ _

@[simp]
theorem conj_apply_zero (p : P) (f : ℝ → ℝ) : e.conj p f 0 = 0 := by
  simpa using e.conj_apply p f 0

/-- Outside the range of `e p` the conjugate is the identity. -/
@[simp]
theorem conj_of_notMem {p : P} (f : ℝ → ℝ) {y : E} (hy : y ∉ range (e p)) : e.conj p f y = y :=
  Function.extend_apply' _ _ _ hy

/-- Conjugating the radial map with the identity profile gives the identity. -/
@[simp]
theorem conj_id (p : P) : e.conj p id = id :=
  Function.eq_of_comp_eq_of_eqOn_compl (e p) (funext fun x => by simp) fun _ hy =>
    e.conj_of_notMem id hy

theorem conj_of_notMem_image_ball {p : P} {f : ℝ → ℝ} {B : ℝ} (hB : ∀ s, B ≤ s → f s = s)
    {y : E} (hy : y ∉ e p '' ball 0 B) : e.conj p f y = y := by
  by_cases h : y ∈ range (e p)
  · obtain ⟨x, rfl⟩ := h
    have hx : B ≤ ‖x‖ := le_of_not_gt fun hx => hy ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩
    rw [e.conj_apply, radialMap_eq_self (hB _ hx)]
  · exact e.conj_of_notMem f h

theorem conj_conj {p : P} {f f' : ℝ → ℝ} (hf' : ∀ s, 0 < s → 0 < f' s)
    (hinv : ∀ s, 0 < s → f (f' s) = s) (y : E) : e.conj p f (e.conj p f' y) = y :=
  congrFun (Function.eq_of_comp_eq_of_eqOn_compl (g₁ := e.conj p f ∘ e.conj p f') (g₂ := id) (e p)
    (funext fun x => by simp [radialMap_radialMap hf' hinv]) fun z hz => by
    rw [Function.comp_apply, e.conj_of_notMem f' hz, e.conj_of_notMem f hz, id_eq]) y

variable [FiniteDimensional ℝ E]

/-- Conjugates of radial maps depend continuously on all the data, provided the profiles are jointly
continuous on the nonnegative reals, vanish at `0`, and are the identity beyond a continuously
varying radius. -/
theorem continuous_conj {Q : Type*} [TopologicalSpace Q] {g : Q → P} (hg : Continuous g)
    {ρ : Q → ℝ → ℝ} (hρ : ContinuousOn (fun w : Q × ℝ => ρ w.1 w.2) {w | 0 ≤ w.2})
    (h0 : ∀ q, ρ q 0 = 0) {B : Q → ℝ} (hB : Continuous B) (hid : ∀ q s, B q ≤ s → ρ q s = s)
    {y : Q → E} (hy : Continuous y) : Continuous fun q => e.conj (g q) (ρ q) (y q) := by
  let e' : ZeroFixingInjectionFamily E Q :=
    ⟨fun q => e (g q), e.continuous_uncurry.comp
      ((hg.comp continuous_fst).prodMk continuous_snd), fun q => e.injective _,
      fun q => e.map_zero _⟩
  -- the family as one open embedding `j` of `Q × E`, and the radial maps as a self-map `G`
  let j : Q × E → Q × E := fun w => (w.1, e (g w.1) w.2)
  have hj : IsOpenEmbedding j := e'.isOpenEmbedding_prodMk
  let V : Set (Q × E) := {w | w.2 ∈ e (g w.1) '' closedBall 0 (B w.1)}ᶜ
  have hV : IsOpen V := (e'.isClosed_setOf_mem_image_closedBall hB.upperSemicontinuous).isOpen_compl
  have hjV : (range j)ᶜ ⊆ V := fun w hw ⟨x, _, hx⟩ => hw ⟨(w.1, x), Prod.ext rfl hx⟩
  have hρn : Continuous fun z : Unit × (Q × E) => ρ z.2.1 ‖z.2.2‖ :=
    hρ.comp_continuous ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd).norm) fun _ => norm_nonneg _
  let G : C(Unit × (Q × E), Q × E) := ⟨fun z => (z.2.1, radialMap (ρ z.2.1) z.2.2),
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).radialMap hρn fun z _ => h0 _)⟩
  have hG (z : Unit) (w : Q × E) (hw : j w ∈ V) : G (z, w) = w := by
    refine Prod.ext rfl (radialMap_eq_self (hid _ _ ?_))
    by_contra! h
    exact hw ⟨w.2, mem_closedBall_zero_iff.mpr h.le, rfl⟩
  obtain ⟨Φ, hΦ, hfix⟩ := hj.exists_continuousMap_extend_id hV hjV G hG
  -- compare the total maps, on the range of `j` and on its complement
  have htot : (fun w : Q × E => Φ ((), w)) = fun w => (w.1, e.conj (g w.1) (ρ w.1) w.2) := by
    refine Function.eq_of_comp_eq_of_eqOn_compl j (funext fun w => ?_) fun w hw => ?_
    · exact (hΦ () w).trans (Prod.ext rfl (e.conj_apply (g w.1) (ρ w.1) w.2).symm)
    · refine (hfix () w (hjV hw)).trans (Prod.ext rfl ?_)
      exact (e.conj_of_notMem _ fun ⟨x, hx⟩ => hw ⟨(w.1, x), Prod.ext rfl hx⟩).symm
  have heq : (fun q => e.conj (g q) (ρ q) (y q)) = fun q => (Φ ((), (q, y q))).2 :=
    funext fun q => (congrArg Prod.snd (congrFun htot (q, y q))).symm
  rw [heq]
  exact continuous_snd.comp (Φ.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk hy)))

/-- The conjugates of the piecewise linear radial maps depend continuously on the parameter of the
family, the four radii and the point, if `0 ≤ a < b < d` at every parameter. -/
theorem continuous_conj_radialProfile {Q : Type*} [TopologicalSpace Q] {g : Q → P}
    (hg : Continuous g) {a b c d : Q → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (h0 : ∀ q, 0 ≤ a q) (hab : ∀ q, a q < b q)
    (hbd : ∀ q, b q < d q) {y : Q → E} (hy : Continuous y) :
    Continuous fun q => e.conj (g q) (radialProfile (a q) (b q) (c q) (d q)) (y q) :=
  e.continuous_conj hg (ρ := fun q => radialProfile (a q) (b q) (c q) (d q))
    (Continuous.radialProfile (ha.comp continuous_fst) (hb.comp continuous_fst)
      (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd
      (fun w => (sub_pos.mpr (hab w.1)).ne') fun w => (sub_pos.mpr (hbd w.1)).ne').continuousOn
    (fun q => radialProfile_zero (h0 q) (hab q).le) hd
    (fun q _ hs => radialProfile_of_ge (hbd q).le hs) hy

/-- The homeomorphism of `E` which conjugates by `e p` the radial map with profile
`radialProfile a b c d`; it pushes the image of the ball of radius `b` onto that of radius `c` and
is the identity outside the image of the open ball of radius `d`. -/
def profileHomeomorph (p : P) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d)
    (hac : a < c) (hcd : c < d) : E ≃ₜ E where
  toFun := e.conj p (radialProfile a b c d)
  invFun := e.conj p (radialProfile a c b d)
  left_inv y := e.conj_conj (fun _ hs => radialProfile_pos ha hab.le hbd.le (ha.trans_lt hac) hs)
    (fun s _ => radialProfile_radialProfile hab hbd hac hcd s) y
  right_inv y := e.conj_conj (fun _ hs => radialProfile_pos ha hac.le hcd.le (ha.trans_lt hab) hs)
    (fun s _ => radialProfile_radialProfile hac hcd hab hbd s) y
  continuous_toFun := e.continuous_conj_radialProfile (Q := E) (g := fun _ => p) continuous_const
    continuous_const continuous_const continuous_const continuous_const (fun _ => ha)
    (fun _ => hab) (fun _ => hbd) (y := id) continuous_id
  continuous_invFun := e.continuous_conj_radialProfile (Q := E) (g := fun _ => p) continuous_const
    continuous_const continuous_const continuous_const continuous_const (fun _ => ha)
    (fun _ => hac) (fun _ => hcd) (y := id) continuous_id

theorem profileHomeomorph_apply (p : P) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d)
    (hac : a < c) (hcd : c < d) (y : E) :
    e.profileHomeomorph p ha hab hbd hac hcd y = e.conj p (radialProfile a b c d) y :=
  (rfl)

@[simp]
theorem profileHomeomorph_apply_zero (p : P) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbd : b < d) (hac : a < c) (hcd : c < d) :
    e.profileHomeomorph p ha hab hbd hac hcd 0 = 0 := by
  rw [profileHomeomorph_apply, conj_apply_zero]

/-- `profileHomeomorph` depends continuously on the parameter of the family, the four radii and
the point. -/
theorem continuous_profileHomeomorph_apply {Q : Type*} [TopologicalSpace Q] {g : Q → P}
    (hg : Continuous g) {a b c d : Q → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (h0 : ∀ q, 0 ≤ a q) (hab : ∀ q, a q < b q)
    (hbd : ∀ q, b q < d q) (hac : ∀ q, a q < c q) (hcd : ∀ q, c q < d q) {y : Q → E}
    (hy : Continuous y) : Continuous fun q =>
      e.profileHomeomorph (g q) (h0 q) (hab q) (hbd q) (hac q) (hcd q) (y q) := by
  simp only [profileHomeomorph_apply]
  exact e.continuous_conj_radialProfile hg ha hb hc hd h0 hab hbd hy

variable {p : P} {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hac : a < c)
  (hcd : c < d)

theorem profileHomeomorph_symm :
    (e.profileHomeomorph p ha hab hbd hac hcd).symm =
      e.profileHomeomorph p ha hac hcd hab hbd :=
  (rfl)

/-- Outside the image under `e p` of the open ball of radius `d`, the profile homeomorphism is the
identity. -/
@[simp]
theorem profileHomeomorph_apply_of_notMem {y : E} (hy : y ∉ e p '' ball 0 d) :
    e.profileHomeomorph p ha hab hbd hac hcd y = y := by
  rw [profileHomeomorph_apply]
  exact e.conj_of_notMem_image_ball (fun _ hs => radialProfile_of_ge hbd.le hs) hy

/-- On the image under `e p` of the closed ball of radius `a`, the profile homeomorphism is the
identity. -/
@[simp]
theorem profileHomeomorph_apply_of_mem {y : E} (hy : y ∈ e p '' closedBall 0 a) :
    e.profileHomeomorph p ha hab hbd hac hcd y = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [profileHomeomorph_apply, e.conj_apply, radialMap_eq_self]
  exact radialProfile_of_le hab.le (mem_closedBall_zero_iff.mp hx)

theorem mapsTo_profileHomeomorph :
    MapsTo (e.profileHomeomorph p ha hab hbd hac hcd)
      (e p '' closedBall 0 b) (e p '' closedBall 0 c) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [profileHomeomorph_apply, e.conj_apply]
  refine mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ?_)
  have h0 : radialProfile a b c d 0 = 0 := radialProfile_zero ha hab.le
  have hnn : 0 ≤ radialProfile a b c d ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with hs | hs
    · exact (radialProfile_pos ha hab.le hbd.le (ha.trans_lt hac) hs).le
    · rw [← hs, h0]
  rw [norm_radialMap h0 hnn]
  exact radialProfile_le_of_le hab.le hbd hac.le (mem_closedBall_zero_iff.mp hx)

/-- `profileHomeomorph` maps the image under `e p` of the closed ball of radius `b` onto that of
radius `c`. -/
theorem image_profileHomeomorph_image_closedBall :
    e.profileHomeomorph p ha hab hbd hac hcd '' (e p '' closedBall 0 b) =
      e p '' closedBall 0 c := by
  refine (e.mapsTo_profileHomeomorph ha hab hbd hac hcd).image_subset.antisymm
    (((e.profileHomeomorph p ha hab hbd hac hcd).toEquiv.symm_image_subset _ _).mp ?_)
  exact (e.mapsTo_profileHomeomorph ha hac hcd hab hbd).image_subset

@[simp]
theorem profileHomeomorph_self (h : c = b) :
    e.profileHomeomorph p ha hab hbd hac hcd = Homeomorph.refl E := by
  have hid : radialProfile a b c d = id := by
    rw [h]
    exact funext fun r => radialProfile_self _ _ _ _
  refine Homeomorph.ext fun y => ?_
  rw [profileHomeomorph_apply, hid, conj_id, Homeomorph.refl_apply]

end TauCeti.Kister.ZeroFixingInjectionFamily
