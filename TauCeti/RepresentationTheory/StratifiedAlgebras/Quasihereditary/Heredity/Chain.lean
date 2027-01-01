/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Heredity.Converse
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Heredity.Step
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.Order.Extension.Refine
import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Basic
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Idempotent

/-!
# Heredity chains and quasihereditary orders

Let `D` be a family of labelled projective covers of the simple modules over a ring `R`. If a
partial order on the labels is quasihereditary, every chain of upper sets which adds one label at
a time gives a heredity chain of trace ideals. Conversely, over a left Noetherian ring every
heredity chain consists of trace ideals, and ordering the labels by the step at which they occur
gives a quasihereditary order.

Two equivalences result for a left Noetherian ring. First, the ring has a heredity chain if and
only if some linear order on the labels is quasihereditary. Secondly, a given partial order is
quasihereditary if and only if it is adapted and some heredity chain consists of trace ideals of
upper sets of labels.

## Main results

* `TauCeti.StratifiedAlgebras.IsQuasihereditary.exists_hereditySeries`: every upper set for a
  quasihereditary order is the last term of a heredity series of trace ideals of upper sets.
* `TauCeti.StratifiedAlgebras.hasHeredityChain_iff_exists_linearOrder_isQuasihereditary`:
  existence of a heredity chain is existence of a quasihereditary linear order.
* `TauCeti.StratifiedAlgebras.isQuasihereditary_iff_isAdapted_and_exists_hereditySeries`:
  the criterion for a given partial order.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  §1, where the definition by standard modules is stated to be equivalent to the one by
  heredity chains.
* T. Conde, [On certain strongly quasihereditary algebras](https://doi.org/10.5287/ora-qxgmokq2b),
  Definition 1.4.9 and Remark 1.4.10, for the definition by standard modules over an Artin algebra.
-/

public section

open CategoryTheory TwoSidedIdeal

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I} {U : Set I}

/-- For a quasihereditary order every upper set of labels is reached by a heredity series from
zero through trace ideals of upper sets. -/
theorem IsQuasihereditary.exists_hereditySeries [PartialOrder I] [Small.{v} R]
    (h : IsQuasihereditary D) (hU : IsUpperSet U) :
    ∃ s : HereditySeries R, s.head = ⊥ ∧ s.last = D.traceIdeal U ∧
      ∀ K ∈ s, ∃ W, IsUpperSet W ∧ D.traceIdeal W = K := by
  have := D.finite
  induction U using WellFoundedLT.induction with
  | ind U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · refine ⟨RelSeries.singleton _ ⊥, by simp, by simp, fun K hK ↦ ⟨∅, isUpperSet_empty, ?_⟩⟩
      obtain ⟨_, rfl⟩ := hK
      exact D.traceIdeal_empty
    · -- Remove a minimal label and adjoin its step at the end of the series.
      obtain ⟨i, hi⟩ := U.toFinite.exists_minimal hne
      have hW : IsUpperSet (U \ {i}) := fun j k hjk hj ↦ ⟨hU hjk hj.1, fun hk ↦
        hj.2 ((hi.eq_of_le hj.1 (hjk.trans_eq (Set.mem_singleton_iff.mp hk))).symm ▸ rfl)⟩
      have hins : insert i (U \ {i}) = U := by simp [hi.prop]
      obtain ⟨s, hs₀, hs₁, hs⟩ := ih (U \ {i})
        (Set.sdiff_singleton_ssubset.mpr hi.prop) hW
      have hstep : IsHeredityStep s.last (D.traceIdeal U) := by
        have := h.isHeredityStep_traceIdeal_insert hW (i := i) (by simp) (hins.symm ▸ hU)
        rwa [hins, ← hs₁] at this
      refine ⟨s.snoc (D.traceIdeal U) hstep, by simpa using hs₀, by simp, fun K hK ↦ ?_⟩
      rcases RelSeries.mem_snoc.mp hK with hK | rfl
      · exact hs K hK
      · exact ⟨U, hU, rfl⟩

/-- A ring with a quasihereditary order on its labelled covers has a heredity chain. -/
theorem IsQuasihereditary.hasHeredityChain [PartialOrder I] [Small.{v} R]
    (h : IsQuasihereditary D) : HasHeredityChain R := by
  obtain ⟨s, h₀, h₁, -⟩ := h.exists_hereditySeries isUpperSet_univ
  exact hasHeredityChain_iff.mpr ⟨s, h₀, h₁.trans D.traceIdeal_univ⟩

/-- **The ideal-theoretic criterion for a given order.** Over a left Noetherian ring a partial
order is quasihereditary if and only if it is adapted and a heredity series from zero to the whole
ring consists of trace ideals of upper sets of labels. -/
theorem isQuasihereditary_iff_isAdapted_and_exists_hereditySeries [PartialOrder I] [Small.{v} R]
    [IsNoetherianRing R] (D : LabelledCovers.{u, v} R I) :
    IsQuasihereditary D ↔ IsAdapted D ∧ ∃ s : HereditySeries R, s.head = ⊥ ∧ s.last = ⊤ ∧
      ∀ K ∈ s, ∃ W, IsUpperSet W ∧ D.traceIdeal W = K := by
  refine ⟨fun h ↦ ⟨h.isAdapted, ?_⟩, fun ⟨h, s, h₀, h₁, hs⟩ ↦
    isQuasihereditary_of_hereditySeries h s h₀ h₁ hs⟩
  obtain ⟨s, h₀, h₁, hs⟩ := h.exists_hereditySeries isUpperSet_univ
  exact ⟨s, h₀, h₁.trans D.traceIdeal_univ, hs⟩

/-- For finitely many sets totally ordered by inclusion, some linear order makes all of them
upper sets. -/
private theorem exists_linearOrder_forall_isUpperSet {κ : Type*} [Finite κ] (W : κ → Set I)
    (hW : ∀ k l, W k ⊆ W l ∨ W l ⊆ W k) :
    ∃ _ : LinearOrder I, ∀ k, IsUpperSet (W k) := by
  -- Order the labels by the number of sets containing them.
  let o : I → ℕ := fun i ↦ {k | i ∈ W k}.ncard
  refine ⟨refineLinearOrder o, fun k i j hij hi ↦ ?_⟩
  by_contra hj
  have hlt : o j < o i := Set.ncard_lt_ncard ⟨fun l hl ↦
    ((hW k l).resolve_right fun h ↦ hj (h hl)) hi, fun h ↦ hj (h (a := k) hi)⟩
  exact (@not_lt I (refineLinearOrder o) j i).mpr hij (refineLinearOrder_lt_of_lt o hlt)

/-- **Heredity chains and quasihereditary orders.** A left Noetherian ring has a heredity chain if
and only if some linear order on the labels of its covering projectives is quasihereditary. -/
theorem hasHeredityChain_iff_exists_linearOrder_isQuasihereditary [Small.{v} R]
    [IsNoetherianRing R] (D : LabelledCovers.{u, v} R I) :
    HasHeredityChain R ↔ ∃ _ : LinearOrder I, IsQuasihereditary D := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.hasHeredityChain⟩
  obtain ⟨s, h₀, h₁⟩ := hasHeredityChain_iff.mp h
  -- Every term of the chain is idempotent, hence the trace ideal of a set of labels.
  have hW (K : TwoSidedIdeal R) (hK : K ∈ s) : ∃ W, D.traceIdeal W = K :=
    ⟨_, D.traceIdeal_setOf_eq (s.asIdeal_mul_self_of_mem
      (by rw [h₀]; exact isLeftHeredity_bot.idempotent) hK) (IsNoetherian.noetherian _)⟩
  choose W hW using fun k : Fin (s.length + 1) ↦ hW (s k) ⟨k, rfl⟩
  have hmono : Monotone s :=
    (show LTSeries (TwoSidedIdeal R) from s.ofLE fun _ h ↦ IsHeredityStep.lt h).monotone
  have hchain (k l : Fin (s.length + 1)) : W k ⊆ W l ∨ W l ⊆ W k := by
    rw [← D.traceIdeal_le_traceIdeal_iff, ← D.traceIdeal_le_traceIdeal_iff, hW, hW]
    exact (le_total k l).imp (fun h ↦ hmono h) fun h ↦ hmono h
  obtain ⟨o, ho⟩ := exists_linearOrder_forall_isUpperSet W hchain
  refine ⟨o, isQuasihereditary_of_hereditySeries (isAdapted_of_total D) s h₀ h₁ ?_⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨W k, ho k, hW k⟩

end TauCeti.StratifiedAlgebras
