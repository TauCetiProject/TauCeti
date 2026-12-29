/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Connected.Unicoherent.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Separation.Hausdorff

/-!
# The cocycle criterion needs continuous translations

The cocycle criterion `TauCeti.UnicoherentSpace.of_forall_exists_continuousOn_eq_add` assumes that
the right translations of the coefficients are continuous. For normal spaces and for locally
connected spaces this is not needed. This file shows that it cannot be dropped for all spaces.

The space consists of two points `p₀`, `p₁` and two sequences. Every neighbourhood of `pᵢ` contains
the whole sequence `i`, and the other sequence converges to `pᵢ` along a nonprincipal ultrafilter.
Each sequence together with both points is closed and connected, and the two sets meet in
`{p₀, p₁}`, so the space is not unicoherent. The coefficients are `ℕ ∪ {∞}` with the topology of the
one-point compactification. In the addition, `∞ + m = m`, and for all `m` and `r` there are
arbitrarily large `n : ℕ` with `n + m = r`. Compactness gives limits along the ultrafilter, and the
second property gives solutions of `a + m = r` that converge to `∞`.

## Main results

* `TauCeti.exists_not_unicoherentSpace_forall_exists_continuousOn_eq_add`: a connected space that is
  not unicoherent, with a left-cancellative addition on a totally disconnected compact Hausdorff
  space `A` such that, for every open set `U` and every set `V`, each function `g` to `A` that is
  continuous on `U ∩ V` satisfies `b = a + g` there for some `a` continuous on `U` and `b`
  continuous on `V`.
-/

open Set Filter Topology

namespace TauCeti

namespace CocycleCounterexample

/-- The space: two points `(i, none)` and two sequences `(i, some n)`, for `i : Bool`. -/
def Space : Type := Bool × Option ℕ

namespace Space

/-- The point `i`. -/
def pt (i : Bool) : Space := (i, none)
/-- The term `n` of the sequence `i`. -/
def tm (i : Bool) (n : ℕ) : Space := (i, some n)
/-- The function with values `f i` at the points and `h i n` at the terms of the sequences. -/
def mk {Y : Type*} (f : Bool → Y) (h : Bool → ℕ → Y) : Space → Y
  | (i, none) => f i
  | (i, some n) => h i n

theorem mk_pt {Y : Type*} (f : Bool → Y) (h : Bool → ℕ → Y) (i) : mk f h (pt i) = f i := rfl

theorem mk_tm {Y : Type*} (f : Bool → Y) (h : Bool → ℕ → Y) (i n) : mk f h (tm i n) = h i n := rfl

theorem forall_of {P : Space → Prop} (h : ∀ i, P (pt i)) (h' : ∀ i n, P (tm i n)) : ∀ x, P x
  | (i, none) => h i
  | (i, some n) => h' i n

theorem pt_ne_tm {i j n} : pt i ≠ tm j n := fun h ↦ by cases h

theorem tm_ne {i j n m} (h : i ≠ j) : tm i n ≠ tm j m := fun e ↦ h (congrArg Prod.fst e)

theorem pt_injective {i j} (h : pt i = pt j) : i = j := congrArg Prod.fst h

/-- A set containing the point `i` is open if it contains the whole sequence `i` and, along a fixed
nonprincipal ultrafilter, almost all of the other sequence. -/
instance : TopologicalSpace Space where
  IsOpen U := ∀ i, pt i ∈ U → (∀ n, tm i n ∈ U) ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), tm (!i) n ∈ U
  isOpen_univ := fun _ _ ↦ ⟨fun _ ↦ trivial, .of_forall fun _ ↦ trivial⟩
  isOpen_inter := fun _ _ h h' i hi ↦ ⟨fun n ↦ ⟨(h i hi.1).1 n, (h' i hi.2).1 n⟩,
    (h i hi.1).2.and (h' i hi.2).2⟩
  isOpen_sUnion := fun _ h i ⟨U, hU, hi⟩ ↦ ⟨fun n ↦ ⟨U, hU, (h U hU i hi).1 n⟩,
    (h U hU i hi).2.mono fun _ hn ↦ ⟨U, hU, hn⟩⟩

theorem continuousOn_of_tendsto {Y : Type*} [TopologicalSpace Y] {f : Space → Y} {U : Set Space}
    (h : ∀ i, pt i ∈ U → (∀ n, f (tm i n) = f (pt i)) ∧
      Tendsto (fun n ↦ f (tm (!i) n)) (hyperfilter ℕ) (𝓝 (f (pt i)))) : ContinuousOn f U := by
  refine forall_of (fun i hi ↦ ?_) fun i n _ ↦ ?_
  · refine ContinuousAt.continuousWithinAt fun O hO ↦ ?_
    refine mem_nhds_iff.2 ⟨{x | f x ∈ O ∧ x ≠ pt (!i)}, fun x hx ↦ hx.1, fun j hj ↦ ?_,
      mem_of_mem_nhds hO, fun e ↦ by simpa using pt_injective e⟩
    have hji : j = i := by
      have := fun e ↦ hj.2 (congrArg pt e); revert this; cases i <;> cases j <;> simp
    subst hji
    exact ⟨fun n ↦ ⟨(h j hi).1 n ▸ mem_of_mem_nhds hO, Ne.symm pt_ne_tm⟩,
      ((h j hi).2.eventually_mem hO).mono fun n hn ↦ ⟨hn, Ne.symm pt_ne_tm⟩⟩
  · refine ContinuousAt.continuousWithinAt fun O hO ↦ mem_nhds_iff.2
      ⟨{tm i n}, fun x hx ↦ ?_, fun j hj ↦ (pt_ne_tm hj).elim, rfl⟩
    rw [mem_singleton_iff.1 hx]; exact mem_of_mem_nhds (x := f (tm i n)) hO

theorem eq_of_continuousOn {Y : Type*} [TopologicalSpace Y] [T1Space Y] {f : Space → Y}
    {W : Set Space} (hf : ContinuousOn f W) {i n} (hi : pt i ∈ W) (hn : tm i n ∈ W) :
    f (tm i n) = f (pt i) := by
  by_contra hne
  obtain ⟨O, hO, hiO, hOW⟩ := mem_nhdsWithin.1 (hf _ hi (compl_singleton_mem_nhds (Ne.symm hne)))
  exact hOW ⟨(hO i hiO).1 n, hn⟩ rfl

/-- The sequence `i` together with both points. -/
def arc (i : Bool) : Set Space := {x | ∀ n, x ≠ tm (!i) n}

theorem isClosed_arc (i) : IsClosed (arc i) := ⟨fun _ hj ↦ (hj fun _ ↦ pt_ne_tm).elim⟩

theorem isPreconnected_arc (i) : IsPreconnected (arc i) := by
  -- Open sets containing `pt i` and `pt !i` have a common point in the sequence `i`.
  have key : ∀ U V : Set Space, IsOpen U → IsOpen V → pt i ∈ U → pt (!i) ∈ V →
      (arc i ∩ (U ∩ V)).Nonempty := fun U V hU hV hi hj ↦ by
    obtain ⟨n, hn⟩ := (hV _ hj).2.exists
    rw [Bool.not_not] at hn
    exact ⟨tm i n, fun m ↦ tm_ne (by cases i <;> simp), (hU i hi).1 n, hn⟩
  have one : ∀ U V : Set Space, IsOpen U → IsOpen V → pt i ∈ U → arc i ⊆ U ∪ V →
      (arc i ∩ V).Nonempty → (arc i ∩ (U ∩ V)).Nonempty := by
    rintro U V hU hV hi hUV ⟨x, hx, hxV⟩
    rcases hUV (show pt (!i) ∈ arc i from fun _ ↦ pt_ne_tm) with hj | hj
    · refine ⟨x, hx, ?_, hxV⟩
      clear hxV; revert x
      refine forall_of (fun j _ ↦ ?_) (fun j n hx ↦ ?_)
      · rcases Bool.eq_or_eq_not j i with rfl | rfl <;> assumption
      · rcases Bool.eq_or_eq_not j i with rfl | rfl
        exacts [(hU _ hi).1 n, (hx n rfl).elim]
    · exact key U V hU hV hi hj
  intro U V hU hV hUV hsU hsV
  rcases hUV (show pt i ∈ arc i from fun _ ↦ pt_ne_tm) with hi | hi
  · exact one U V hU hV hi hUV hsV
  · rw [inter_comm U V]; exact one V U hV hU hi (union_comm U V ▸ hUV) hsU

theorem arc_union : arc false ∪ arc true = univ := by
  refine eq_univ_of_forall (forall_of (fun i ↦ .inl fun _ ↦ pt_ne_tm) fun i n ↦ ?_)
  cases i
  · exact .inl fun m ↦ tm_ne (by simp)
  · exact .inr fun m ↦ tm_ne (by simp)

instance : ConnectedSpace Space where
  isPreconnected_univ := arc_union ▸ (isPreconnected_arc _).union (pt true)
    (fun _ ↦ pt_ne_tm) (fun _ ↦ pt_ne_tm) (isPreconnected_arc _)
  toNonempty := ⟨pt true⟩

theorem not_isPreconnected_inter : ¬ IsPreconnected (arc false ∩ arc true) := fun h ↦ by
  have hO (i) : IsOpen {x : Space | x ≠ pt i} := fun _ _ ↦
    ⟨fun _ ↦ pt_ne_tm.symm, .of_forall fun _ ↦ pt_ne_tm.symm⟩
  have hno : ∀ x : Space, x ∈ arc false ∩ arc true → x ≠ pt true → x ≠ pt false → False := by
    refine forall_of (fun i _ h1 h2 ↦ ?_) (fun i n hx _ _ ↦ ?_)
    · cases i
      exacts [h2 rfl, h1 rfl]
    · cases i
      exacts [hx.2 n rfl, hx.1 n rfl]
  obtain ⟨x, hx, h1, h2⟩ := h _ _ (hO true) (hO false)
    (fun x _ ↦ by
      by_cases e : x = pt true
      · exact .inr (e ▸ fun e' ↦ by simpa using pt_injective e')
      · exact .inl e)
    ⟨pt false, ⟨fun _ ↦ pt_ne_tm, fun _ ↦ pt_ne_tm⟩, fun e ↦ by simpa using pt_injective e⟩
    ⟨pt true, ⟨fun _ ↦ pt_ne_tm, fun _ ↦ pt_ne_tm⟩, fun e ↦ by simpa using pt_injective e⟩
  exact hno x hx h1 h2

end Space

/-- The coefficients: `ℕ ∪ {∞}` with the topology of the one-point compactification. -/
def Coeff : Type := OnePoint ℕ

namespace Coeff

noncomputable section

instance : TopologicalSpace Coeff := inferInstanceAs (TopologicalSpace (OnePoint ℕ))
instance : CompactSpace Coeff := inferInstanceAs (CompactSpace (OnePoint ℕ))
instance : T2Space Coeff := inferInstanceAs (T2Space (OnePoint ℕ))
instance : TotallyDisconnectedSpace Coeff :=
  inferInstanceAs (TotallyDisconnectedSpace (OnePoint ℕ))
instance : Nontrivial Coeff := inferInstanceAs (Nontrivial (OnePoint ℕ))
instance : DecidableEq Coeff := Classical.decEq _
instance : Denumerable Coeff := inferInstanceAs (Denumerable (Option ℕ))

/-- The point at infinity. -/
def inf : Coeff := OnePoint.infty
/-- The point `n`. -/
def nat (n : ℕ) : Coeff := OnePoint.some n

/-- Every pair of points is coded by arbitrarily large numbers. -/
def code (n : ℕ) : ℕ × Coeff × Coeff := Denumerable.ofNat _ n

/-- Translations: `∞ + ·` is the identity, and `n + ·` swaps the two points coded by `n`. -/
def row (x : Coeff) : Equiv.Perm Coeff :=
  Option.elim (show Option ℕ from x) (Equiv.refl _) fun n ↦ Equiv.swap (code n).2.1 (code n).2.2

instance : Add Coeff := ⟨fun x m ↦ row x m⟩

theorem inf_add (m : Coeff) : inf + m = m := rfl

instance : IsLeftCancelAdd Coeff := ⟨fun x _ _ h ↦ (row x).injective h⟩

theorem exists_nat_add (N : ℕ) (m r : Coeff) : ∃ n, N ≤ n ∧ nat n + m = r := by
  have hinj : Function.Injective fun k : ℕ ↦ Encodable.encode ((k, m, r) : ℕ × Coeff × Coeff) :=
    fun k l h ↦ congrArg Prod.fst (Encodable.encode_injective h)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (infinite_range_of_injective hinj).exists_gt N
  refine ⟨_, hk.le, ?_⟩
  change Equiv.swap (code _).2.1 (code _).2.2 m = r
  simp [code]

theorem tendsto_nat {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) :
    Tendsto (fun n ↦ nat (f n)) (hyperfilter ℕ) (𝓝 inf) := by
  have h : Tendsto (OnePoint.some : ℕ → OnePoint ℕ) (cocompact ℕ) (𝓝 OnePoint.infty) := by
    simpa using OnePoint.tendsto_coe_infty (X := ℕ)
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  exact (h.comp (tendsto_atTop_mono hf tendsto_id)).mono_left Nat.hyperfilter_le_atTop

end

end Coeff

open Space Coeff in
/-- On `Space`, for an open set `U` and an arbitrary set `V`, every function to `Coeff` that is
continuous on `U ∩ V` is a coboundary. -/
theorem cocycle {U : Set Space} (hU : IsOpen U) (V : Set Space) {g : Space → Coeff}
    (hg : ContinuousOn g (U ∩ V)) : ∃ a b : Space → Coeff, ContinuousOn a U ∧ ContinuousOn b V ∧
      ∀ x ∈ U ∩ V, b x = a x + g x := by
  classical
  choose c hc hcr using exists_nat_add
  by_cases h : ∀ i, pt i ∈ U
  · have hUu : U = univ := eq_univ_of_forall (forall_of h fun i n ↦ (hU i (h i)).1 n)
    subst hUu
    exact ⟨fun _ ↦ inf, g, continuousOn_const, by simpa using hg, fun x _ ↦ rfl⟩
  obtain ⟨i, hi⟩ := not_forall.1 h
  by_cases hj : pt (!i) ∈ U
  · -- The limit `r` of `g` along the other sequence, or the value of `g` on it if `pt !i ∈ V`.
    obtain ⟨r, hr, hrV⟩ : ∃ r, Tendsto (fun n ↦ if tm (!i) n ∈ V then g (tm (!i) n) else r)
        (hyperfilter ℕ) (𝓝 r) ∧ (pt (!i) ∈ V → g (pt (!i)) = r ∧
          ∀ n, tm (!i) n ∈ V → g (tm (!i) n) = r) := by
      by_cases hjV : pt (!i) ∈ V
      · have hgr : ∀ n, tm (!i) n ∈ V → g (tm (!i) n) = g (pt (!i)) := fun n hn ↦
          eq_of_continuousOn hg ⟨hj, hjV⟩ ⟨(hU _ hj).1 n, hn⟩
        exact ⟨_, tendsto_const_nhds.congr fun n ↦ (ite_eq_right_iff.2 (hgr n)).symm,
          fun _ ↦ ⟨rfl, hgr⟩⟩
      · obtain ⟨r, -, hr⟩ := isCompact_univ.ultrafilter_le_nhds
          ((hyperfilter ℕ).map fun n ↦ g (tm (!i) n)) (by simp)
        exact ⟨r, Tendsto.if' hr tendsto_const_nhds, fun h ↦ (hjV h).elim⟩
    refine ⟨mk (fun _ ↦ inf) fun k n ↦ if k = i then nat (c n (g (tm k n)) r) else inf,
      mk (fun _ ↦ r) fun k n ↦ if k = i then r else if tm k n ∈ V then g (tm k n) else r,
      continuousOn_of_tendsto fun k hk ↦ ?_, continuousOn_of_tendsto fun k hk ↦ ?_,
      forall_of (fun k hk ↦ ?_) fun k n hk ↦ ?_⟩ <;>
      rcases Bool.eq_or_eq_not k i with rfl | rfl
    · exact (hi hk).elim
    · exact ⟨fun n ↦ by simp [mk_pt, mk_tm],
        by simpa [mk_pt, mk_tm] using tendsto_nat fun n ↦ hc n (g (tm i n)) r⟩
    · exact ⟨fun n ↦ by simp [mk_pt, mk_tm], by simpa [mk_pt, mk_tm] using hr⟩
    · exact ⟨fun n ↦ by simpa [mk_pt, mk_tm] using (hrV hk).2 n, by simp [mk_pt, mk_tm]⟩
    · exact (hi hk.1).elim
    · rw [mk_pt, mk_pt, inf_add, (hrV hk.2).1]
    · simpa [mk_tm] using (hcr n _ r).symm
    · simp [mk_tm, hk.2, inf_add]
  · refine ⟨fun x ↦ nat (c 0 (g x) inf), fun _ ↦ inf, continuousOn_of_tendsto fun k hk ↦ ?_,
      continuousOn_const, fun x _ ↦ (hcr 0 _ _).symm⟩
    rcases Bool.eq_or_eq_not k i with rfl | rfl
    exacts [(hi hk).elim, (hj hk).elim]

open Space in
theorem not_unicoherentSpace : ¬ UnicoherentSpace Space := fun h ↦
  not_isPreconnected_inter (h.isPreconnected_inter (isClosed_arc _) (isClosed_arc _)
    (isPreconnected_arc _) (isPreconnected_arc _) arc_union)

end CocycleCounterexample

open CocycleCounterexample in
/-- The conclusion of `UnicoherentSpace.of_forall_exists_continuousOn_eq_add` can fail if the right
translations of `A` are not continuous, even if `A` is compact and Hausdorff. In this example the
functions on `U ∩ V` split for every open set `U` and every set `V`: here `V` need not be open, and
the two sets need not cover the space. -/
public theorem exists_not_unicoherentSpace_forall_exists_continuousOn_eq_add :
    ∃ (X A : Type) (_ : TopologicalSpace X) (_ : ConnectedSpace X) (_ : TopologicalSpace A)
      (_ : CompactSpace A) (_ : T2Space A) (_ : TotallyDisconnectedSpace A) (_ : Nontrivial A)
      (_ : Add A) (_ : IsLeftCancelAdd A), ¬ UnicoherentSpace X ∧
        ∀ U V : Set X, IsOpen U → ∀ g : X → A, ContinuousOn g (U ∩ V) →
          ∃ a b : X → A, ContinuousOn a U ∧ ContinuousOn b V ∧ ∀ x ∈ U ∩ V, b x = a x + g x :=
  ⟨Space, Coeff, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, not_unicoherentSpace,
    fun _ V hU _ hg ↦ cocycle hU V hg⟩

end TauCeti
