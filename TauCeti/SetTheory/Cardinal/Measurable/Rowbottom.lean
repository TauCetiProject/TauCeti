/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Measurable.Normal
public import TauCeti.SetTheory.Cardinal.Ramsey
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Tuple
import TauCeti.Order.Hom.Basic
import TauCeti.SetTheory.Ordinal.ToType

/-!
# Rowbottom's theorem

Let `U` be a normal ultrafilter on a cardinal `κ`. Rowbottom's theorem says that every colouring of
the increasing `n`-tuples of `κ` by fewer than `κ` colours has a homogeneous set in `U`. For `n = 1`
this is the `κ`-completeness of `U`; the step from `n` to `n + 1` fixes the least entry of a tuple
and takes a diagonal intersection. As `U` is closed under countable intersections, a sequence of
colourings, one for every `n`, has a common homogeneous set in `U`.

The sets of `U` have cardinality `κ`, so a measurable cardinal is a Ramsey cardinal. It is never the
least one: a normal ultrafilter on `κ` contains the set of Ramsey cardinals below `κ`.

## Main results

* `Ultrafilter.IsNormal.exists_mem_isHomogeneousOn`: **Rowbottom's theorem**.
* `Ultrafilter.IsNormal.exists_mem_forall_isHomogeneousOn`: Rowbottom's theorem for a sequence of
  colourings.
* `Cardinal.IsMeasurable.isRamsey`: a measurable cardinal is a Ramsey cardinal.
* `Ultrafilter.IsNormal.eventually_isRamsey`: a normal ultrafilter on `κ` contains the set of Ramsey
  cardinals below `κ`.

## References

* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §6,
  pp. 125–126.
* T. Jech, *Set Theory*, Chapter 10.
* A. Kanamori, *The Higher Infinite*, §7.
-/

public section

open Filter Cardinal Set TauCeti

universe u

namespace Ultrafilter

variable {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType} {D : Type u}

/-- Rowbottom's theorem in the form used for the induction: some colour is taken by all the tuples
from some set of `U`. -/
private theorem IsNormal.exists_mem_forall_apply_eq [Nonempty D] (hU : U.IsNormal) (hD : #D < κ)
    (n : ℕ) (c : (Fin n ↪o κ.ord.ToType) → D) :
    ∃ d, ∃ H ∈ U, ∀ s : Fin n ↪o κ.ord.ToType, (∀ k, s k ∈ H) → c s = d := by
  classical
  have := hU.cardinalInterFilter
  induction n with
  | zero =>
    refine ⟨c (.ofIsEmpty), univ, univ_mem, fun s _ ↦ ?_⟩
    exact isHomogeneousOn_def.1 (isHomogeneousOn_zero c univ) _ _ (fun _ ↦ trivial) fun _ ↦ trivial
  | succ n ih =>
    -- Fix the least entry `a`, and choose a colour `d a` and a set `H a` for the other entries.
    choose d H hH hd using fun a : κ.ord.ToType ↦ ih fun s ↦
      if h : ∀ k, a < s k then
        c (.ofStrictMono (Fin.cons a s) (Fin.strictMono_cons.2 ⟨h, s.strictMono⟩))
      else Classical.arbitrary D
    -- The colour `d a` is the same for almost all `a`.
    obtain ⟨e, he⟩ := (U.cardinal_iUnion_mem_iff hD (s := fun e ↦ {a | d a = e})).1
      (univ_mem' fun a ↦ by simp)
    refine ⟨e, _, U.inter_mem he (hU.diag_mem H hH), fun s hs ↦ ?_⟩
    have hlt (k : Fin n) : s 0 < s k.succ := s.strictMono k.succ_pos
    have htail := hd (s 0) ((Fin.succOrderEmb n).trans s) fun k ↦ (hs k.succ).2 (s 0) (hlt k)
    have he₀ : d (s 0) = e := (hs 0).1
    rw [dite_eq_left (by simp), he₀] at htail
    rw [← htail]
    congr 1
    ext k
    cases k using Fin.cases <;> simp

/-- **Rowbottom's theorem.** Let `U` be a normal ultrafilter on `κ`. Every colouring of the
increasing `n`-tuples of `κ` by fewer than `κ` colours has a homogeneous set in `U`. -/
theorem IsNormal.exists_mem_isHomogeneousOn (hU : U.IsNormal) (hD : #D < κ) {n : ℕ}
    (c : (Fin n ↪o κ.ord.ToType) → D) : ∃ H ∈ U, IsHomogeneousOn c H := by
  rcases isEmpty_or_nonempty D with _ | _
  · exact ⟨univ, univ_mem, isHomogeneousOn_def.2 fun s ↦ isEmptyElim (c s)⟩
  · obtain ⟨d, H, hH, hc⟩ := hU.exists_mem_forall_apply_eq hD n c
    exact ⟨H, hH, isHomogeneousOn_def.2 fun s t hs ht ↦ (hc s hs).trans (hc t ht).symm⟩

/-- **Rowbottom's theorem for a sequence of colourings.** Let `U` be a normal ultrafilter on `κ`.
For every sequence of colourings by fewer than `κ` colours, the `n`-th one colouring the increasing
`n`-tuples of `κ`, some set in `U` is homogeneous for all of them. -/
theorem IsNormal.exists_mem_forall_isHomogeneousOn (hU : U.IsNormal) (hD : #D < κ)
    (c : ∀ n : ℕ, (Fin n ↪o κ.ord.ToType) → D) : ∃ H ∈ U, ∀ n, IsHomogeneousOn (c n) H := by
  have := hU.cardinalInterFilter
  have := CardinalInterFilter.toCountableInterFilter (U : Filter κ.ord.ToType)
    hU.isMeasurable.aleph0_lt
  choose H hH hc using fun n ↦ hU.exists_mem_isHomogeneousOn hD (c n)
  exact ⟨⋂ n, H n, countable_iInter_mem.2 hH, fun n ↦ (hc n).mono (iInter_subset H n)⟩

end Ultrafilter

namespace Cardinal

/-- **A measurable cardinal is a Ramsey cardinal.** -/
theorem IsMeasurable.isRamsey {κ : Cardinal.{u}} (h : κ.IsMeasurable) : κ.IsRamsey := by
  obtain ⟨U, hU⟩ := h.exists_isNormal
  have := hU.cardinalInterFilter
  refine ⟨h.aleph0_lt.le, (partitionRelLTOmega_iff_of_mk_eq κ.ord.ToType (by simp)).2
    fun D hD c ↦ ?_⟩
  obtain ⟨H, hH, hc⟩ := hU.exists_mem_forall_isHomogeneousOn
    (hD.trans_lt ((natCast_lt_aleph0 (n := 2)).trans h.aleph0_lt)) c
  exact ⟨H, U.le_mk_of_mem hU.ne_pure hH, hc⟩

end Cardinal

namespace Ultrafilter

variable {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}

/-- An uncountable cardinal `κ` has fewer than `κ` increasing finite tuples below any given
point. -/
private theorem mk_sigma_orderEmbedding_Iic_lt (hκ : ℵ₀ < κ) (b : κ.ord.ToType) :
    #(Σ n : ℕ, Fin n ↪o Iic b) < κ := by
  refine (mk_le_of_injective (f := fun s : Σ n : ℕ, Fin n ↪o Iic b ↦
    List.equivSigmaTuple.symm ⟨s.1, s.2⟩) ?_).trans_lt
      ((mk_list_le_max _).trans_lt (max_lt hκ ?_))
  · rintro ⟨n, s⟩ ⟨m, t⟩ hst
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (List.equivSigmaTuple.symm.injective hst)
    exact congrArg (Sigma.mk n) (DFunLike.coe_injective (eq_of_heq h))
  · simpa using mk_Iic_lt b (by simp) (by simpa using hκ.le)

/-- Let `g a` be, for every `a < κ`, a sequence of colourings of the increasing finite tuples of `κ`
by two colours. Then there is a single sequence `f` of colourings that, for almost all `a`, agrees
with `g a` on the tuples lying below `a`. -/
private theorem IsNormal.exists_eventually_forall_apply_eq (hU : U.IsNormal)
    (g : κ.ord.ToType → ∀ n : ℕ, (Fin n ↪o κ.ord.ToType) → Bool) :
    ∃ f : ∀ n : ℕ, (Fin n ↪o κ.ord.ToType) → Bool, ∀ᶠ a in U, ∀ (n : ℕ)
      (s : Fin (n + 1) ↪o κ.ord.ToType), (∀ k, s k < a) → g a (n + 1) s = f (n + 1) s := by
  classical
  have := hU.cardinalInterFilter
  let f (n : ℕ) (s : Fin n ↪o κ.ord.ToType) : Bool := decide (∀ᶠ a in U, g a n s = true)
  have hf (n : ℕ) (s : Fin n ↪o κ.ord.ToType) : ∀ᶠ a in U, g a n s = f n s := by
    by_cases h : ∀ᶠ a in U, g a n s = true
    · simp [f, h]
    · simpa [f, h] using Ultrafilter.eventually_not.2 h
  -- For every `b`, the colourings agree on all tuples from `Iic b` for almost all `a`.
  let incl (b : κ.ord.ToType) : Iic b ↪o κ.ord.ToType := OrderEmbedding.subtype _
  have hb (b : κ.ord.ToType) : ∀ᶠ a in U, ∀ s : Σ n : ℕ, Fin n ↪o Iic b,
      g a s.1 (s.2.trans (incl b)) = f s.1 (s.2.trans (incl b)) :=
    (eventually_cardinal_forall
      (mk_sigma_orderEmbedding_Iic_lt hU.isMeasurable.aleph0_lt b)).2 fun s ↦ hf _ _
  refine ⟨f, Filter.mem_of_superset (hU.diag_mem _ hb) fun a ha n s hs ↦ ?_⟩
  -- A nonempty tuple below `a` lies in `Iic b`, where `b < a` is its last entry.
  obtain ⟨t, -, ht⟩ := OrderEmbedding.exists_trans_eq_of_forall_mem_image
    (incl (s (Fin.last n))) (H := univ) s fun k ↦ ⟨⟨s k, s.monotone (Fin.le_last k)⟩, trivial, rfl⟩
  simpa only [ht] using ha _ (hs (Fin.last n)) ⟨n + 1, t⟩

/-- For almost all points `a`, a given set of a normal ultrafilter on `κ` has as many points below
`a` as the cofinality of `a`. -/
private theorem IsNormal.eventually_cof_le_mk (hU : U.IsNormal) {H : Set κ.ord.ToType}
    (hH : H ∈ U) : ∀ᶠ a in U, (a.toOrd : Ordinal).cof ≤ #(H ∩ Iio a : Set κ.ord.ToType) := by
  choose h hh using fun b ↦ U.nonempty_of_mem (U.inter_mem hH (hU.Ioi_mem b))
  filter_upwards [hU.eventually_forall_lt h] with a ha
  -- The points of `H` below `a` are cofinal in `Iio a`.
  have hcof : IsCofinal ((↑) ⁻¹' H : Set (Iio a)) := fun x ↦
    ⟨⟨h x, ha x x.property⟩, (hh x).1, (mem_Ioi.1 (hh x).2).le⟩
  have hle := Order.cof_le hcof
  rw [Order.cof_Iio, Ordinal.ToType.typein_lt_eq_toOrd] at hle
  refine hle.trans_eq ?_
  rw [← mk_image_eq Subtype.val_injective, Subtype.image_preimage_coe, inter_comm]

/-- **Almost all points are Ramsey cardinals**: a normal ultrafilter on `κ` contains the set of
Ramsey cardinals below `κ`. -/
theorem IsNormal.eventually_isRamsey (hU : U.IsNormal) :
    ∀ᶠ a : κ.ord.ToType in U, ∃ c : Cardinal.{u}, c.IsRamsey ∧ (a.toOrd : Ordinal) = c.ord := by
  -- For every `a`, take colourings without a large homogeneous set below `a` if there are any.
  have hex (a : κ.ord.ToType) : ∃ g : ∀ n : ℕ, (Fin n ↪o κ.ord.ToType) → Bool,
      (∃ H ⊆ Iio a, #(Iio a) ≤ #H ∧ ∀ n, IsHomogeneousOn (g n) H) →
        PartitionRelLTOmega #(Iio a) #(Iio a) 2 := by
    by_contra! hall
    exact (hall fun _ _ ↦ false).2
      ((partitionRelLTOmega_two_iff_of_mk_set_eq (Iio a) rfl).2 fun c ↦ (hall c).1)
  choose g hg using hex
  obtain ⟨f, hf⟩ := hU.exists_eventually_forall_apply_eq g
  obtain ⟨H, hH, hhom⟩ := hU.exists_mem_forall_isHomogeneousOn (D := ULift Bool)
    ((by simp : #(ULift.{u} Bool) < ℵ₀).trans hU.isMeasurable.aleph0_lt) fun n s ↦ ⟨f n s⟩
  filter_upwards [hf, hU.eventually_isRegular, hU.eventually_cof_le_mk hH]
    with a ha ⟨c, hc, hac⟩ hcard
  have hmk : #(Iio a) = c := by simp [hac]
  refine ⟨c, ⟨hc.aleph0_le, hmk ▸ hg a ⟨H ∩ Iio a, inter_subset_right, ?_, fun n ↦ ?_⟩⟩, hac⟩
  · rwa [hmk, ← hc.cof_ord, ← hac]
  · cases n with
    | zero => exact isHomogeneousOn_zero _ _
    | succ n =>
      refine isHomogeneousOn_def.2 fun s t hs ht ↦ ?_
      rw [ha n s fun k ↦ (hs k).2, ha n t fun k ↦ (ht k).2]
      exact ULift.up_injective (isHomogeneousOn_def.1 (hhom (n + 1)) s t (fun k ↦ (hs k).1)
        fun k ↦ (ht k).1)

end Ultrafilter
