/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.KuratowskiLimit
public import TauCeti.Data.EReal.Epigraph
public import TauCeti.Topology.Semicontinuity.GammaConvergence
public import TauCeti.Topology.Semicontinuity.Regularization

/-!
# Epi-convergence

A sequence of extended-real functions epi-converges when its real epigraphs converge in the
sense of Painlevé and Kuratowski. The outer limit of the epigraphs is the epigraph of the
lower Γ-limit, and the inner limit is the epigraph of the upper Γ-limit. These identities
hold on any topological space, including at points where the limiting epigraph has an empty
vertical section (value `⊤`) or contains the entire vertical line (value `⊥`).

* `TauCeti.epiTendsto_iff` identifies epi-convergence with sequential Γ-convergence on
  first-countable spaces, making the convergence theorems for infima and minimizers in
  `TauCeti.Topology.Semicontinuity.GammaConvergence` available for epi-limits.
* `TauCeti.exists_strictMono_epiTendsto` gives an epi-convergent subsequence on any
  second-countable space.
* `Antitone.epiTendsto` and `Monotone.epiTendsto` compute monotone epi-limits using lower
  semicontinuous regularization.
* `Convex.convex_epigraph_lscRegularization`: the regularization of a convex function is convex.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer,
  1998, Definition 7.1, Propositions 7.2 and 7.4 and Theorem 7.6 (pp. 240–245),
  and Theorem 7.17 (p. 252).
-/

public section

open Filter Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} {f g : X → EReal} [TopologicalSpace X] {F : ℕ → X → EReal}

/-- A sequence of functions *epi-converges* to `f` if its real epigraphs converge to the
real epigraph of `f` in the sense of Painlevé and Kuratowski. -/
def EpiTendsto (F : ℕ → X → EReal) (f : X → EReal) : Prop :=
  IsKuratowskiLimit atTop (fun n ↦ {p : X × ℝ | F n p.1 ≤ p.2}) {p : X × ℝ | f p.1 ≤ p.2}

/-- The set convergence defining epi-convergence. -/
theorem epiTendsto_def :
    EpiTendsto F f ↔
      IsKuratowskiLimit atTop (fun n ↦ {p : X × ℝ | F n p.1 ≤ p.2}) {p : X × ℝ | f p.1 ≤ p.2} :=
  Iff.rfl

-- For both frequent and eventual intersection, test a horizontal neighbourhood and a
-- slightly higher level. The strict inequality avoids assuming that the infimum is attained.
private theorem epigraph_inter_nhds_iff (F : ℕ → X → EReal) (x : X) (r : ℝ)
    (P : (ℕ → Prop) → Prop) (hP : Monotone P) :
    (∀ W ∈ 𝓝 (x, r), P fun n ↦ ({p : X × ℝ | F n p.1 ≤ p.2} ∩ W).Nonempty) ↔
      ∀ U ∈ 𝓝 x, ∀ b : EReal, r < b → P fun n ↦ (⨅ y ∈ U, F n y) < b := by
  constructor
  · intro h U hU b hb
    obtain ⟨s, hrs, hsb⟩ := EReal.exists_between_coe_real hb
    refine hP ?_ (h (U ×ˢ Iio s) (prod_mem_nhds hU (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hrs))))
    rintro n ⟨⟨y, t⟩, hyt, hy, ht⟩
    exact (iInf₂_le y hy).trans_lt (hyt.trans_lt ((EReal.coe_lt_coe_iff.mpr ht).trans hsb))
  · intro h W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨s, hrs, hs⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin (Ioi r) hV)
    refine hP ?_ (h U hU s (EReal.coe_lt_coe_iff.mpr hrs))
    intro n hn
    obtain ⟨y, hy, hys⟩ : ∃ y ∈ U, F n y < s := by
      simpa only [iInf_lt_iff, exists_prop] using hn
    exact ⟨(y, s), hys.le, hUV (mk_mem_prod hy hs)⟩

/-- The outer limit of real epigraphs is the epigraph of the lower Γ-limit. -/
theorem outerLimit_epigraph (F : ℕ → X → EReal) :
    outerLimit atTop (fun n ↦ {p : X × ℝ | F n p.1 ≤ p.2}) =
      {p : X × ℝ | gammaLiminf F p.1 ≤ p.2} := by
  ext ⟨x, r⟩
  rw [mem_outerLimit_iff, mem_ofPred_eq, gammaLiminf_def,
    epigraph_inter_nhds_iff F x r (fun p ↦ ∃ᶠ n in atTop, p n)
      (fun _ _ h hp ↦ hp.mono h)]
  simp only [iSup_le_iff]
  exact forall₂_congr fun _ _ ↦ (liminf_le_iff).symm

/-- The inner limit of real epigraphs is the epigraph of the upper Γ-limit. -/
theorem innerLimit_epigraph (F : ℕ → X → EReal) :
    innerLimit atTop (fun n ↦ {p : X × ℝ | F n p.1 ≤ p.2}) =
      {p : X × ℝ | gammaLimsup F p.1 ≤ p.2} := by
  ext ⟨x, r⟩
  rw [mem_innerLimit_iff, mem_ofPred_eq, gammaLimsup_def,
    epigraph_inter_nhds_iff F x r (fun p ↦ ∀ᶠ n in atTop, p n)
      (fun _ _ h hp ↦ hp.mono h)]
  simp only [iSup_le_iff]
  exact forall₂_congr fun _ _ ↦ (limsup_le_iff).symm

/-- Epi-convergence is equality of both neighbourhood Γ-limits with the proposed limit. -/
theorem epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq :
    EpiTendsto F f ↔ gammaLiminf F = f ∧ gammaLimsup F = f := by
  simp only [epiTendsto_def, isKuratowskiLimit_iff_outerLimit_eq_and_innerLimit_eq,
    outerLimit_epigraph, innerLimit_epigraph, epigraph_inj]

/-- In a first-countable space epi-convergence is equivalent to the sequential liminf
inequality and the existence of recovery sequences. -/
theorem epiTendsto_iff [FirstCountableTopology X] : EpiTendsto F f ↔ TendstoGamma F f :=
  epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq.trans
    tendstoGamma_iff_gammaLiminf_eq_and_gammaLimsup_eq.symm

/-- Every sequence on a second-countable space admits an epi-convergent subsequence. -/
theorem exists_strictMono_epiTendsto [SecondCountableTopology X] (F : ℕ → X → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : X → EReal, EpiTendsto (fun k ↦ F (φ k)) f := by
  obtain ⟨φ, hφ, D, hD⟩ := exists_strictMono_isKuratowskiLimit
    (fun n ↦ {p : X × ℝ | F n p.1 ≤ p.2})
  refine ⟨φ, hφ, gammaLiminf (F ∘ φ), epiTendsto_def.mpr ?_⟩
  rw [← outerLimit_epigraph]
  simpa only [Function.comp_def] using hD.outerLimit_eq.symm ▸ hD

namespace EpiTendsto

/-- An epi-limit is unique. -/
theorem unique (h : EpiTendsto F f) (h' : EpiTendsto F g) : f = g :=
  epigraph_inj.mp ((epiTendsto_def.mp h).unique (epiTendsto_def.mp h'))

/-- Epi-convergence passes to subsequences. -/
theorem comp (h : EpiTendsto F f) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    EpiTendsto (fun k ↦ F (φ k)) f :=
  epiTendsto_def.mpr ((epiTendsto_def.mp h).comp hφ)

/-- Epi-convergence depends only on the eventual values of the sequence. -/
theorem congr' (h : EpiTendsto F f) {G : ℕ → X → EReal} (hFG : F =ᶠ[atTop] G) :
    EpiTendsto G f :=
  epiTendsto_def.mpr ((epiTendsto_def.mp h).congr' (hFG.mono fun _ hn ↦ by simp only [hn]))

/-- An epi-limit is lower semicontinuous, without any countability assumption. -/
theorem lowerSemicontinuous (h : EpiTendsto F f) : LowerSemicontinuous f := by
  rw [← (epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq.mp h).1]
  exact lowerSemicontinuous_gammaLiminf F

/-- An epi-limit of eventually convex functions has convex real epigraph. -/
theorem convex_epigraph [AddCommMonoid X] [SMul ℝ X] [ContinuousAdd X] [ContinuousConstSMul ℝ X]
    (h : EpiTendsto F f) (hF : ∀ᶠ n in atTop, Convex ℝ {p : X × ℝ | F n p.1 ≤ p.2}) :
    Convex ℝ {p : X × ℝ | f p.1 ≤ p.2} :=
  (epiTendsto_def.mp h).convex hF

end EpiTendsto

/-! ### Monotone sequences -/

/-- If the infima over neighbourhoods converge, the epi-limit at each point is the
supremum of the limiting infima over its neighbourhoods. -/
theorem epiTendsto_of_tendsto_iInf {a : Set X → EReal}
    (h : ∀ x, ∀ U ∈ 𝓝 x, Tendsto (fun n ↦ ⨅ y ∈ U, F n y) atTop (𝓝 (a U))) :
    EpiTendsto F (fun x ↦ ⨆ U ∈ 𝓝 x, a U) := by
  rw [epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq]
  constructor <;> funext x
  · rw [gammaLiminf_def]
    exact biSup_congr fun U hU ↦ (h x U hU).liminf_eq
  · rw [gammaLimsup_def]
    exact biSup_congr fun U hU ↦ (h x U hU).limsup_eq

/-- A decreasing sequence epi-converges to the lower semicontinuous regularization of
its pointwise infimum. -/
theorem _root_.Antitone.epiTendsto (hF : Antitone F) :
    EpiTendsto F (lscRegularization (fun y ↦ ⨅ n, F n y)) := by
  have h (U : Set X) : Antitone fun n ↦ ⨅ y ∈ U, F n y :=
    fun _ _ hmn ↦ iInf₂_mono fun y _ ↦ hF hmn y
  simp_rw [funext (lscRegularization_def _), liminf_eq_iSup_iInf]
  refine epiTendsto_of_tendsto_iInf (a := fun U ↦ ⨅ y ∈ U, ⨅ n, F n y) fun _ U _ ↦ ?_
  simpa only [iInf_subtype', iInf_comm (ι := ℕ)] using tendsto_atTop_iInf (h U)

/-- An increasing sequence epi-converges to the pointwise supremum of the lower
semicontinuous regularizations of its terms. -/
theorem _root_.Monotone.epiTendsto (hF : Monotone F) :
    EpiTendsto F (fun x ↦ ⨆ n, lscRegularization (F n) x) := by
  have h (U : Set X) : Monotone fun n ↦ ⨅ y ∈ U, F n y :=
    fun _ _ hmn ↦ iInf₂_mono fun y _ ↦ hF hmn y
  simpa only [lscRegularization_def, liminf_eq_iSup_iInf, iSup_subtype', iSup_comm (ι := ℕ)] using
    epiTendsto_of_tendsto_iInf (a := fun U ↦ ⨆ n, ⨅ y ∈ U, F n y)
      (fun _ U _ ↦ tendsto_atTop_iSup (h U))

/-- A constant sequence has the lower semicontinuous regularization of its value as its
unique epi-limit. -/
@[simp] theorem epiTendsto_const_iff :
    EpiTendsto (fun _ ↦ f) g ↔ lscRegularization f = g := by
  have h : EpiTendsto (fun _ ↦ f) (lscRegularization f) := by
    simpa only [iInf_const] using Antitone.epiTendsto (F := fun _ ↦ f) antitone_const
  exact ⟨h.unique, fun he ↦ he ▸ h⟩

/-- **The lower semicontinuous regularization of a convex function is convex.** -/
theorem _root_.Convex.convex_epigraph_lscRegularization [AddCommMonoid X] [SMul ℝ X]
    [ContinuousAdd X] [ContinuousConstSMul ℝ X] (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {p : X × ℝ | lscRegularization f p.1 ≤ p.2} :=
  (epiTendsto_const_iff.2 rfl).convex_epigraph (.of_forall fun _ ↦ hf)

end TauCeti
