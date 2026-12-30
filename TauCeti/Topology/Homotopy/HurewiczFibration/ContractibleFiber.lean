/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.GapTrivialization
public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
public import TauCeti.Topology.Homotopy.HurewiczFibration.RelativeLifting
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Numerable bundles with contractible fibre

Let `p : E → B` be a map with a numerable trivializing cover: a partition of unity `ρ` on `B` and
trivializations `e i` of `p` with fibre `F` whose base sets contain the points where `ρ i` does not
vanish. Suppose that `F` is contractible. Then every map to `B` lifts to `E`, and a lift given on a
neighbourhood of a closed set, in the strong sense that it is given where a continuous function `τ`
is less than `1`, can be extended without changing it where `τ ≤ 0`
(`TauCeti.exists_lift_eq_of_contractible_fiber`). In particular `p` has a section, any two lifts of
a map are homotopic through lifts, a lift given on the subspace of an NDR pair extends
(`TauCeti.exists_lift_of_ndrPair_of_contractible_fiber`), and `p` is a homotopy equivalence
(`TauCeti.exists_homotopyEquiv_of_contractible_fiber`), as was proved by Dold.

The base and the test spaces are arbitrary topological spaces.

## Proof

After passing to a countable partition of unity `ρ 0, ρ 1, …`, the lift is extended step by step
over the open sets where `ρ 0 + ⋯ + ρ n` is positive. In step `n`, over the points where `ρ n` is
positive, the old lift is read in the chart `e n` as a function to `F` and moved along a
contraction of `F`, for a time depending on the ratio of `ρ n` to the earlier sum: not at all
where `ρ n` is small in comparison, and to the constant function where it dominates. The new lift is
the old one near the points where `ρ n` vanishes, so that near every point the lift changes only
finitely often.

## References

* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. (2) 78 (1963),
  223–255.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, Theorem 13.3.1.
-/

public section

open Bundle Filter Function Set Topology unitInterval
open scoped ContinuousMap

namespace TauCeti

variable {B E F X : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace X] {p : E → B}

/-- Over the points where `ρ` is positive, inside a chart, a lift defined where `θ` is positive is
contracted in the fibre: not at all where `ρ` is small compared with `θ`, and completely where it
is large. -/
private theorem exists_contracted_lift [ContractibleSpace F] (e : Trivialization F p) (f : C(X, B))
    {θ ρ : X → ℝ} (hθ : Continuous θ) (hρ : Continuous ρ) (hθ₀ : ∀ x, 0 ≤ θ x)
    (he : ∀ x, 0 < ρ x → f x ∈ e.baseSet) {s : X → E}
    (hs : ∀ x, 0 < θ x → p (s x) = f x) (hsc : ∀ x, 0 < θ x → ContinuousAt s x) :
    ∃ G : X → E, ∀ x, 0 < ρ x →
      p (G x) = f x ∧ ContinuousAt G x ∧ (2 * ρ x ≤ θ x → G x = s x) := by
  obtain ⟨v₀, ⟨c⟩⟩ := (contractible_iff_id_nullhomotopic F).1 ‹_›
  let r (x : X) : ℝ := 2 - 3 * (θ x / (θ x + ρ x))
  let G (x : X) : E := e.toOpenPartialHomeomorph.symm
    (f x, c (projIcc 0 1 zero_le_one (r x), (e (s x)).2))
  have hr {x : X} (hx : 0 < ρ x) : ContinuousAt r x :=
    continuousAt_const.sub (continuousAt_const.mul
      (hθ.continuousAt.div (hθ.add hρ).continuousAt (add_pos_of_nonneg_of_pos (hθ₀ x) hx).ne'))
  have hG₀ {x : X} (h : 2 * ρ x ≤ θ x) (hx : 0 < ρ x) : G x = s x := by
    have hθx : 0 < θ x := by linarith
    have hr0 : r x ≤ 0 := by
      have : 2 / 3 ≤ θ x / (θ x + ρ x) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      simp only [r]; linarith
    have hsx : s x ∈ e.source := e.mem_source.2 (by rw [hs x hθx]; exact he x hx)
    have hproj : projIcc (0 : ℝ) 1 zero_le_one (r x) = 0 := projIcc_of_le_left _ hr0
    simp only [G, hproj]
    rw [← hs x hθx]
    exact (congrArg (fun v ↦ e.toOpenPartialHomeomorph.symm (p (s x), v)) (c.apply_zero _)).trans
      (e.symm_apply_mk_proj hsx)
  have hG₁ {x : X} (h : 2 * θ x < ρ x) : G x = e.toOpenPartialHomeomorph.symm (f x, v₀) := by
    have hr1 : 1 ≤ r x := by
      have : θ x / (θ x + ρ x) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith [hθ₀ x]) (by norm_num)]; linarith
      simp only [r]; linarith
    have hproj : projIcc (0 : ℝ) 1 zero_le_one (r x) = 1 := projIcc_of_right_le _ hr1
    simp only [G, hproj]
    exact congrArg (fun v ↦ e.toOpenPartialHomeomorph.symm (f x, v)) (c.apply_one _)
  have hsymm {x : X} (hx : 0 < ρ x) (v : F) :
      ContinuousAt e.toOpenPartialHomeomorph.symm (f x, v) :=
    e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 (he x hx))
  refine ⟨G, fun x h ↦ ⟨e.proj_symm_apply (e.mem_target.2 (he x h)), ?_, fun h' ↦ hG₀ h' h⟩⟩
  rcases (hθ₀ x).eq_or_lt with h' | h'
  · -- Near a zero of `θ` the lift is constant in the chart.
    refine ((hsymm h v₀).comp (f := fun x ↦ (f x, v₀))
      (f.continuous.continuousAt.prodMk continuousAt_const)).congr ?_
    exact ((continuous_const.mul hθ).continuousAt.eventually_lt hρ.continuousAt
      (by linarith : 2 * θ x < ρ x)).mono fun y hy ↦ (hG₁ hy).symm
  · refine (hsymm h _).comp (f := fun x ↦ (f x, c (projIcc 0 1 zero_le_one (r x), (e (s x)).2)))
      (f.continuous.continuousAt.prodMk (c.continuous.continuousAt.comp
        ((continuous_projIcc.continuousAt.comp (hr h)).prodMk ?_)))
    exact (e.toOpenPartialHomeomorph.continuousAt
      (e.mem_source.2 (by rw [hs x h']; exact he x h))).snd.comp (hsc x h')

/-- One step of the construction: a lift defined where `θ` is positive is extended over the points
where `ρ` is positive, inside a chart, by contracting the fibre. -/
private theorem exists_step [ContractibleSpace F] (e : Trivialization F p) (f : C(X, B))
    {θ ρ : X → ℝ} (hθ : Continuous θ) (hρ : Continuous ρ) (hθ₀ : ∀ x, 0 ≤ θ x)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (he : ∀ x, 0 < ρ x → f x ∈ e.baseSet) {s : X → E}
    (hs : ∀ x, 0 < θ x → p (s x) = f x) (hsc : ∀ x, 0 < θ x → ContinuousAt s x) :
    ∃ s' : X → E, (∀ x, 0 < θ x + ρ x → p (s' x) = f x) ∧
      (∀ x, 0 < θ x + ρ x → ContinuousAt s' x) ∧ ∀ x, ρ x = 0 → s' x = s x := by
  classical
  obtain ⟨G, hG⟩ := exists_contracted_lift e f hθ hρ hθ₀ he hs hsc
  refine ⟨fun x ↦ if 2 * ρ x ≤ θ x then s x else G x, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ite_eq_left (by simpa [hx] using hθ₀ x)⟩
  · dsimp only
    split_ifs with h
    · exact hs x (by linarith)
    · exact (hG x (by linarith [hθ₀ x])).1
  · rcases (hρ₀ x).eq_or_lt with h | h
    · -- Near a zero of `ρ` the lift is unchanged.
      have hx : 2 * ρ x < θ x := by linarith
      exact (hsc x (by linarith)).congr <|
        ((continuous_const.mul hρ).continuousAt.eventually_lt hθ.continuousAt hx).mono
          fun y hy ↦ (ite_eq_left hy.le).symm
    · -- Near a point where `ρ` is positive it is the contracted lift.
      exact (hG x h).2.1.congr <| (hρ.continuousAt.eventually_const_lt h).mono fun y hy ↦
        (ite_eq_right_iff.2 fun h ↦ ((hG y hy).2.2 h).symm).symm

/-- The steps for a locally finite sequence of functions, one after the other. -/
private theorem exists_lift_nat [ContractibleSpace F] (e : ℕ → Trivialization F p) (f : C(X, B))
    {θ : X → ℝ} {ρ : ℕ → X → ℝ} (hθ : Continuous θ) (hρ : ∀ n, Continuous (ρ n))
    (hθ₀ : ∀ x, 0 ≤ θ x) (hρ₀ : ∀ n x, 0 ≤ ρ n x)
    (hfin : LocallyFinite fun n ↦ Function.support (ρ n))
    (hpos : ∀ x, 0 < θ x ∨ ∃ n, 0 < ρ n x)
    (he : ∀ n x, 0 < ρ n x → f x ∈ (e n).baseSet) {s : X → E}
    (hs : ∀ x, 0 < θ x → p (s x) = f x) (hsc : ∀ x, 0 < θ x → ContinuousAt s x) :
    ∃ S : C(X, E), (∀ x, p (S x) = f x) ∧ ∀ x, (∀ n, ρ n x = 0) → S x = s x := by
  let τ (n : ℕ) (x : X) : ℝ := θ x + ∑ i ∈ Finset.range n, ρ i x
  have hτ (n : ℕ) : Continuous (τ n) := hθ.add (continuous_finsetSum _ fun i _ ↦ hρ i)
  have hτ₀ (n : ℕ) (x : X) : 0 ≤ τ n x := add_nonneg (hθ₀ x) (Finset.sum_nonneg fun i _ ↦ hρ₀ i x)
  let Good (n : ℕ) (s : X → E) : Prop :=
    (∀ x, 0 < τ n x → p (s x) = f x) ∧ ∀ x, 0 < τ n x → ContinuousAt s x
  have : Nonempty (X → E) := ⟨s⟩
  have hstep (n : ℕ) (u : X → E) (hu : Good n u) :
      ∃ u', Good (n + 1) u' ∧ ∀ x, ρ n x = 0 → u' x = u x := by
    obtain ⟨u', h, h', h''⟩ :=
      exists_step (e n) f (hτ n) (hρ n) (hτ₀ n) (hρ₀ n) (he n) hu.1 hu.2
    have key (x : X) : τ (n + 1) x = τ n x + ρ n x := by
      simp only [τ, Finset.sum_range_succ, add_assoc]
    exact ⟨u', ⟨fun x hx ↦ h x (key x ▸ hx), fun x hx ↦ h' x (key x ▸ hx)⟩, h''⟩
  choose! T hT hT' using hstep
  let u (n : ℕ) : X → E := n.rec s T
  have hu (n : ℕ) : Good n (u n) := by
    induction n with
    | zero => exact ⟨fun x hx ↦ hs x (by simpa [τ] using hx),
        fun x hx ↦ hsc x (by simpa [τ] using hx)⟩
    | succ n ih => exact hT n _ ih
  have hstable {x : X} {m n : ℕ} (hmn : m ≤ n) (h : ∀ i, m ≤ i → ρ i x = 0) : u n x = u m x := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hT' n _ (hu n) x (h n hn)).trans ih
  -- Near every point only finitely many steps change the lift.
  have hloc (x : X) : ∃ m, ∀ᶠ y in 𝓝 x, ∀ i, m ≤ i → ρ i y = 0 := by
    obtain ⟨U, hU, hUfin⟩ := hfin x
    obtain ⟨m, hm⟩ := hUfin.bddAbove
    exact ⟨m + 1, mem_of_superset hU fun y hy i hi ↦ by
      by_contra h
      exact absurd (hm ⟨y, h, hy⟩) (by lia)⟩
  choose m hm using hloc
  have hS {x y : X} (h : ∀ i, m x ≤ i → ρ i y = 0) : u (m y) y = u (m x) y :=
    (hstable (le_max_left _ (m x)) (hm y).self_of_nhds).symm.trans
      (hstable (le_max_right _ _) h)
  have hτpos (x : X) : 0 < τ (m x) x := by
    rcases hpos x with h | ⟨n, hn⟩
    · exact add_pos_of_pos_of_nonneg h (Finset.sum_nonneg fun i _ ↦ hρ₀ i x)
    · refine add_pos_of_nonneg_of_pos (hθ₀ x) (Finset.sum_pos' (fun i _ ↦ hρ₀ i x) ⟨n, ?_, hn⟩)
      exact Finset.mem_range.2 (not_le.1 fun h ↦ hn.ne' ((hm x).self_of_nhds n h))
  refine ⟨⟨fun x ↦ u (m x) x, continuous_iff_continuousAt.2 fun x ↦
    ((hu (m x)).2 x (hτpos x)).congr ((hm x).mono fun y hy ↦ (hS hy).symm)⟩,
    fun x ↦ (hu (m x)).1 x (hτpos x), fun x hx ↦ hstable (Nat.zero_le _) fun i _ ↦ hx i⟩

section Numerable

variable {ι : Type*} [ContractibleSpace F] (ρ : PartitionOfUnity ι B)
  (e : ι → Trivialization F p) (he : ∀ i, support (ρ i) ⊆ (e i).baseSet)

include he

omit [ContractibleSpace F] in
private theorem continuous_of_numeration : Continuous p :=
  continuous_of_forall_exists_trivialization fun b ↦
    let ⟨i, hi⟩ := ρ.exists_pos (mem_univ b)
    ⟨e i, he i hi.ne'⟩

omit [ContractibleSpace F] in
/-- A numerable trivializing cover may be replaced by a countable one. -/
private theorem exists_countable_numeration [Nonempty F] :
    ∃ (ρ' : PartitionOfUnity ℕ B) (e' : ℕ → Trivialization F p),
      ∀ n, support (ρ' n) ⊆ (e' n).baseSet := by
  -- Regard `E` as the total space of the family of fibres of `p`.
  let Φ : TotalSpace F (fun b ↦ {x : E // p x = b}) ≃ E :=
    { toFun y := y.snd.val
      invFun x := ⟨p x, x, rfl⟩
      left_inv := by rintro ⟨b, x, rfl⟩; rfl
      right_inv _ := rfl }
  let _ : TopologicalSpace (TotalSpace F (fun b ↦ {x : E // p x = b})) := .induced Φ ‹_›
  let Ψ := Φ.toHomeomorphOfIsInducing ⟨rfl⟩
  have hΨ (x : E) : (Ψ.symm x).proj = p x := rfl
  have (b : B) : Nonempty {x : E // p x = b} := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ b)
    obtain ⟨x, -, hx⟩ := (e i).proj_surjOn_baseSet (he i hi.ne')
    exact ⟨x, hx⟩
  let e₁ (i : ι) : Trivialization F (π F fun b ↦ {x : E // p x = b}) :=
    (e i).compHomeomorphOfEq Ψ fun y ↦ y.snd.property
  have he₁ (i : ι) : (e i).baseSet ⊆ (e₁ i).baseSet :=
    ((e i).compHomeomorphOfEq_baseSet Ψ fun y ↦ y.snd.property).ge
  refine ⟨ρ.gapPartition, fun n ↦ (ρ.gapTrivialization e₁ n).compHomeomorphOfEq Ψ.symm
    hΨ, fun n b hb ↦ ?_⟩
  rw [Trivialization.compHomeomorphOfEq_baseSet,
    ρ.gapTrivialization_baseSet e₁ fun i b hb ↦ he₁ i (he i (ne_of_gt hb))]
  exact (ρ.gapPartition.nonneg n b).lt_of_ne' hb

/-- **Extension of lifts through a numerable bundle with contractible fibre.** Let `p : E → B` have
a numerable trivializing cover with contractible fibre `F`, let `f : X → B` be a continuous map from
any space, and let `τ : X → ℝ` be continuous. A map `s` which on the open set `{τ < 1}` is a
continuous lift of `f` agrees on `{τ ≤ 0}` with a continuous lift of `f` on all of `X`. -/
theorem exists_lift_eq_of_contractible_fiber (f : C(X, B)) {τ : X → ℝ} (hτ : Continuous τ)
    {s : X → E} (hs : ∀ x, τ x < 1 → p (s x) = f x) (hsc : ∀ x, τ x < 1 → ContinuousAt s x) :
    ∃ S : C(X, E), (∀ x, p (S x) = f x) ∧ ∀ x, τ x ≤ 0 → S x = s x := by
  obtain ⟨ρ, e, he⟩ := exists_countable_numeration ρ e he
  have hpos (x : X) : 0 < max (1 - τ x) 0 ∨ ∃ n, 0 < max (τ x) 0 * ρ n (f x) := by
    rcases lt_or_ge (τ x) 1 with h | h
    · exact .inl (by simpa using h)
    · obtain ⟨n, hn⟩ := ρ.exists_pos (mem_univ (f x))
      exact .inr ⟨n, mul_pos (lt_max_of_lt_left (by linarith)) hn⟩
  obtain ⟨S, hS, hS'⟩ := exists_lift_nat e f (θ := fun x ↦ max (1 - τ x) 0)
    (ρ := fun n x ↦ max (τ x) 0 * ρ n (f x)) (by fun_prop)
    (fun n ↦ (hτ.max continuous_const).mul ((ρ n).continuous.comp f.continuous))
    (fun _ ↦ le_max_right _ _) (fun n x ↦ mul_nonneg (le_max_right _ _) (ρ.nonneg n _))
    ((ρ.locallyFinite.preimage_continuous f.continuous).subset
      fun n x hx ↦ right_ne_zero_of_mul hx)
    hpos (fun n x hx ↦ he n (right_ne_zero_of_mul hx.ne'))
    (fun x hx ↦ hs x (by simpa using hx)) fun x hx ↦ hsc x (by simpa using hx)
  exact ⟨S, hS, fun x hx ↦ hS' x fun n ↦ by simp [hx]⟩

/-- Every map to the base of a numerable bundle with contractible fibre lifts to the total space. -/
theorem exists_lift_of_contractible_fiber (f : C(X, B)) : ∃ S : C(X, E), ∀ x, p (S x) = f x := by
  have h (x : X) : ∃ y, p y = f x := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ (f x))
    obtain ⟨y, -, hy⟩ := (e i).proj_surjOn_baseSet (he i hi.ne')
    exact ⟨y, hy⟩
  choose s hs using h
  obtain ⟨S, hS, -⟩ := exists_lift_eq_of_contractible_fiber ρ e he f (τ := 1) continuous_const
    (fun x _ ↦ hs x) fun x hx ↦ (lt_irrefl _ hx).elim
  exact ⟨S, hS⟩

/-- Any two lifts of a map to the base of a numerable bundle with contractible fibre are homotopic
through lifts. -/
theorem exists_homotopy_lift_of_contractible_fiber (g₀ g₁ : C(X, E))
    (h : ∀ x, p (g₀ x) = p (g₁ x)) :
    ∃ H : g₀.Homotopy g₁, ∀ y : I × X, p (H y) = p (g₀ y.2) := by
  classical
  have hp := continuous_of_numeration ρ e he
  -- Near the two ends of the cylinder take the given lifts.
  let s (y : I × X) : E := if (y.1 : ℝ) < 1 / 2 then g₀ y.2 else g₁ y.2
  have hs (y : I × X) : p (s y) = p (g₀ y.2) := by
    dsimp only [s]
    split_ifs
    exacts [rfl, (h _).symm]
  have hsc (y : I × X) (hy : 4 * min (y.1 : ℝ) (1 - y.1) < 1) : ContinuousAt s y := by
    rcases lt_trichotomy (y.1 : ℝ) (1 / 2) with h | h | h
    · exact (g₀.continuous.comp continuous_snd).continuousAt.congr <|
        ((continuous_subtypeVal.comp continuous_fst).continuousAt.eventually_lt_const h).mono
          fun z hz ↦ (ite_eq_left hz).symm
    · norm_num [h] at hy
    · exact (g₁.continuous.comp continuous_snd).continuousAt.congr <|
        ((continuous_subtypeVal.comp continuous_fst).continuousAt.eventually_const_lt h).mono
          fun z hz ↦ (ite_eq_right hz.not_gt).symm
  obtain ⟨H, hH, hH'⟩ := exists_lift_eq_of_contractible_fiber ρ e he
    ((⟨p, hp⟩ : C(E, B)).comp (g₀.comp .snd)) (τ := fun y : I × X ↦ 4 * min (y.1 : ℝ) (1 - y.1))
    (by fun_prop) (s := s) (fun y _ ↦ hs y) hsc
  refine ⟨⟨H, fun x ↦ ?_, fun x ↦ ?_⟩, hH⟩
  · exact (hH' (0, x) (by simp)).trans (ite_eq_left (by norm_num))
  · exact (hH' (1, x) (by simp)).trans (ite_eq_right (by norm_num))

/-- **Relative lifts through a numerable bundle with contractible fibre.** Let `(X, A)` be an NDR
pair. A continuous lift on `A` of a map `f` from `X` to the base extends to a continuous lift of `f`
on `X`. -/
theorem exists_lift_of_ndrPair_of_contractible_fiber {A : Set X} (N : NDRPair A) (f : C(X, B))
    (g : C(A, E)) (hg : ∀ a, p (g a) = f a) :
    ∃ S : C(X, E), (∀ x, p (S x) = f x) ∧ ∀ a : A, S a = g a := by
  -- Move the restriction to `A` of any lift to `g` through lifts, and lift this homotopy to `X`.
  obtain ⟨S, hS⟩ := exists_lift_of_contractible_fiber ρ e he f
  obtain ⟨K, hK⟩ := exists_homotopy_lift_of_contractible_fiber ρ e he (S.restrict A) g
    fun a ↦ (hS a).trans (hg a).symm
  obtain ⟨H, hH, -, hHA⟩ := (isHurewiczFibration_of_partitionOfUnity_trivialization e ρ
    he).exists_lift_of_ndrPair N S (f.comp .snd) (fun x ↦ (hS x).symm) K.toContinuousMap
      (fun t a ↦ (hK (t, a)).trans (hS a)) fun a ↦ K.apply_zero a
  exact ⟨⟨fun x ↦ H (1, x), by fun_prop⟩, fun x ↦ congrFun hH (1, x),
    fun a ↦ (hHA 1 a).trans (K.apply_one a)⟩

/-- **Dold's theorem: a numerable bundle with contractible fibre is a homotopy equivalence.** The
homotopy inverse of `p` can be taken to be a section `s`. A homotopy from `s ∘ p` to the identity
through maps over `B` is given by `TauCeti.exists_homotopy_lift_of_contractible_fiber`. -/
theorem exists_homotopyEquiv_of_contractible_fiber : ∃ h : E ≃ₕ B, ⇑h = p ∧
    ∀ b, p (h.symm b) = b := by
  have hp := continuous_of_numeration ρ e he
  obtain ⟨s, hs⟩ := exists_lift_of_contractible_fiber ρ e he (.id B)
  obtain ⟨H, -⟩ := exists_homotopy_lift_of_contractible_fiber ρ e he (s.comp ⟨p, hp⟩) (.id E)
    fun x ↦ hs (p x)
  have hs' : (⟨p, hp⟩ : C(E, B)).comp s = .id B := ContinuousMap.ext hs
  exact ⟨⟨⟨p, hp⟩, s, ⟨H⟩, hs' ▸ .refl _⟩, rfl, hs⟩

end Numerable

end TauCeti

/-- Over a normal paracompact base (including every paracompact Hausdorff base), the projection of
a fibre bundle with contractible fibre is a homotopy equivalence, with a section as homotopy
inverse. -/
theorem FiberBundle.exists_homotopyEquiv_proj {B F : Type*} [TopologicalSpace B]
    [TopologicalSpace F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [NormalSpace B] [ParacompactSpace B]
    [ContractibleSpace F] :
    ∃ h : TotalSpace F E ≃ₕ B, ⇑h = π F E ∧ ∀ b, π F E (h.symm b) = b := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b ↦ (trivializationAt F E b).baseSet) (fun b ↦ (trivializationAt F E b).open_baseSet)
    fun b _ ↦ mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt F E b⟩
  exact TauCeti.exists_homotopyEquiv_of_contractible_fiber ρ (trivializationAt F E)
    fun b ↦ (subset_tsupport _).trans (hρ b)
