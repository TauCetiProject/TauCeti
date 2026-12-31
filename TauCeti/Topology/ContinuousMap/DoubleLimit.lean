/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Separation.Regular
import TauCeti.Topology.Sequences.Basic

/-!
# Grothendieck's double-limit lemma

Let `f n` be a sequence of continuous functions on a topological space `X`, with values in a compact
subset of a second-countable regular Hausdorff space such as `ℂ`, and let `D ⊆ X` be dense. Suppose
that the two iterated limits of `f (φ n) (x m)` agree whenever they exist, for every subsequence
`φ` and every sequence `x` in `D`. Then some subsequence of `f` converges at every point of `X`, and
its limit is continuous. No compactness or countability is assumed of `X`.

This is the topological half of Grothendieck's criterion for weak compactness in `C(K)`: it turns
the double-limit condition into pointwise convergence to a continuous function.

## Main declarations

* `IsCompact.exists_subseq_tendsto_of_iterated_limits_eq`: the double-limit lemma.

## References

* A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*,
  Amer. J. Math. 74 (1952), 168–186, Théorème 6.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley (1989),
  Appendix A.
-/

public section

open Filter Set Topology

namespace IsCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T3Space Y]
  [SecondCountableTopology Y]

/-- The double-limit lemma on a second-countable space: extract a subsequence converging on a
countable dense subset of `D`, and use the double-limit condition to extend the limit. -/
private theorem exists_subseq_tendsto_of_iterated_limits_eq_aux [SecondCountableTopology X]
    {f : ℕ → C(X, Y)} {s : Set Y} (hs : IsCompact s) (hf : ∀ n x, f n x ∈ s)
    {D : Set X} (hD : Dense D)
    (hlim : ∀ (φ : ℕ → ℕ) (x : ℕ → X), StrictMono φ → (∀ m, x m ∈ D) →
      ∀ (u v : ℕ → Y) (a b : Y),
        (∀ n, Tendsto (fun m ↦ f (φ n) (x m)) atTop (𝓝 (u n))) → Tendsto u atTop (𝓝 a) →
        (∀ m, Tendsto (fun n ↦ f (φ n) (x m)) atTop (𝓝 (v m))) → Tendsto v atTop (𝓝 b) →
        a = b) :
    ∃ (g : C(X, Y)) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ x, Tendsto (fun n ↦ f (σ n) x) atTop (𝓝 (g x)) := by
  obtain ⟨T, hTD, hTc, hT⟩ := hD.exists_countable_dense_subset
  -- A diagonal subsequence converges on the countable dense set `T`, to `g : T → Y`.
  obtain ⟨σ, hσ, hσT⟩ := hTc.exists_strictMono_forall_tendsto hs fun n x _ ↦ hf n x
  choose g hg hσg using fun t : T ↦ hσT t t.property
  -- For `t m → x` in `T`, the sequences `f (σ n) x` and `g (t m)` share all their cluster points.
  have hcluster (x : X) (t : ℕ → T) (ht : Tendsto t atTop (comap (↑) (𝓝 x))) (a b : Y)
      (ha : MapClusterPt a atTop fun n ↦ f (σ n) x) (hb : MapClusterPt b atTop (g ∘ t)) :
      a = b := by
    obtain ⟨φ, hφ, hφa⟩ := ha.tendsto_subseq
    obtain ⟨ψ, hψ, hψb⟩ := hb.tendsto_subseq
    exact hlim (σ ∘ φ) (fun m ↦ t (ψ m)) (hσ.comp hφ) (fun m ↦ hTD (t (ψ m)).property) _ _ a b
      (fun n ↦ ((f _).continuous.tendsto x).comp ((tendsto_comap_iff.1 ht).comp hψ.tendsto_atTop))
      hφa (fun m ↦ (hσg (t (ψ m))).comp hφ.tendsto_atTop) hψb
  -- So both have the same limit, which is the value at `x` of the continuous extension of `g`.
  have hex (x : X) : ∃ b, Tendsto (fun n ↦ f (σ n) x) atTop (𝓝 b) ∧
      Tendsto g (comap (↑) (𝓝 x)) (𝓝 b) := by
    have : (comap ((↑) : T → X) (𝓝 x)).NeBot := hT.isDenseInducing_val.comap_nhds_neBot x
    obtain ⟨t, ht⟩ := exists_seq_tendsto (comap ((↑) : T → X) (𝓝 x))
    obtain ⟨b, -, hb⟩ := hs.exists_mapClusterPt_of_frequently
      (l := atTop) (f := g ∘ t) (.of_forall fun m ↦ hg (t m))
    have hfx : Tendsto (fun n ↦ f (σ n) x) atTop (𝓝 b) :=
      hs.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun n ↦ hf _ x)
        fun a _ ha ↦ hcluster x t ht a b ha hb
    refine ⟨b, hfx, tendsto_of_seq_tendsto fun t' ht' ↦ ?_⟩
    exact hs.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun m ↦ hg (t' m))
      fun a _ ha ↦ (hcluster x t' ht' b a hfx.mapClusterPt ha).symm
  refine ⟨⟨hT.extend g, hT.continuous_extend fun x ↦ (hex x).imp fun _ h ↦ h.2⟩, σ, hσ,
    fun x ↦ ?_⟩
  obtain ⟨b, hfb, hgb⟩ := hex x
  simpa [hT.extend_eq_of_tendsto hgb] using hfb

/-- **Grothendieck's double-limit lemma.** Let `f n` be continuous functions on a topological space
`X` with values in a compact subset `s` of a second-countable regular Hausdorff space, and let `D`
be dense in `X`. If the two iterated limits of `f (φ n) (x m)` agree whenever they exist, for all
subsequences `φ` and all sequences `x` in `D`, then a subsequence of `f` converges pointwise on `X`
to a continuous function. -/
theorem exists_subseq_tendsto_of_iterated_limits_eq
    {f : ℕ → C(X, Y)} {s : Set Y} (hs : IsCompact s) (hf : ∀ n x, f n x ∈ s)
    {D : Set X} (hD : Dense D)
    (hlim : ∀ (φ : ℕ → ℕ) (x : ℕ → X), StrictMono φ → (∀ m, x m ∈ D) →
      ∀ (u v : ℕ → Y) (a b : Y),
        (∀ n, Tendsto (fun m ↦ f (φ n) (x m)) atTop (𝓝 (u n))) → Tendsto u atTop (𝓝 a) →
        (∀ m, Tendsto (fun n ↦ f (φ n) (x m)) atTop (𝓝 (v m))) → Tendsto v atTop (𝓝 b) →
        a = b) :
    ∃ (g : C(X, Y)) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ x, Tendsto (fun n ↦ f (σ n) x) atTop (𝓝 (g x)) := by
  -- The `f n` factor through the second-countable range of `F x = (f n x)ₙ`.
  let F : X → ℕ → Y := fun x n ↦ f n x
  have hF : Continuous (rangeFactorization F) :=
    (continuous_pi fun n ↦ (f n).continuous).rangeFactorization
  let f' (n : ℕ) : C(range F, Y) :=
    ⟨fun z ↦ z.val n, (continuous_apply n).comp continuous_subtypeVal⟩
  have hf' (n : ℕ) (x : X) : f' n (rangeFactorization F x) = f n x := rfl
  obtain ⟨g, σ, hσ, hg⟩ := hs.exists_subseq_tendsto_of_iterated_limits_eq_aux (f := f')
    (fun n ↦ rangeFactorization_surjective.forall.2 fun x ↦ hf n x)
    (rangeFactorization_surjective.denseRange.dense_image hF hD) fun φ z hφ hz u v a b ↦ by
      choose x hxD hxz using hz
      obtain rfl : (fun m ↦ rangeFactorization F (x m)) = z := funext hxz
      simpa only [hf'] using hlim φ x hφ hxD u v a b
  exact ⟨g.comp ⟨_, hF⟩, σ, hσ, fun x ↦ by
    simpa only [hf', ContinuousMap.comp_apply, ContinuousMap.coe_mk] using
      hg (rangeFactorization F x)⟩

end IsCompact
