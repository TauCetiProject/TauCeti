/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Subring.Basic
import TauCeti.RingTheory.Valuation.FinsetDvd

/-!
# Blowup chains in valuation rings

For a commutative ring `A`, a finitely generated ideal `I`, and `φ : A →+* V` into a valuation ring
`V` sending some element of `I` to a nonzero element, `Ideal.exists_mem_forall_dvd_map_of_fg` picks
`a ∈ I` dividing `φ '' I`.

Along an increasing local chain `R : ℕ → Subring K` in a DVR `V` of `K` satisfying blowup division,
if every element of `V` is a quotient of two elements of `R 0` with nonzero denominator,
then `⨆ n, R n = V`
(`ValuationSubring.iSup_eq_toSubring_of_blowup_chain`), stabilizing finitely if `V` is a
localization of a subring finitely generated over `R 0` (`exists_eq_toSubring_of_blowup_chain`).
-/

public section

namespace Ideal

section ValuationRing

variable {A V : Type*} [CommRing A] [CommRing V]

/-- **Minimal generator in a valuation ring.** A finitely generated ideal `I` with `φ '' I ≠ {0}`
has `a ∈ I` with `φ a ≠ 0` and `φ a ∣ φ x` for all `x ∈ I`. -/
theorem exists_mem_forall_dvd_map_of_fg [PreValuationRing V] (φ : A →+* V) {I : Ideal A}
    (hfg : I.FG) (hI : ∃ x ∈ I, φ x ≠ 0) : ∃ a ∈ I, φ a ≠ 0 ∧ ∀ x ∈ I, φ a ∣ φ x := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let t : Finset A := s.filter (fun x ↦ φ x ≠ 0)
  have ht : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hxI, hx0⟩ := hI
    have hle : I ≤ (⊥ : Ideal V).comap φ := by
      rw [← hs, span_le]
      intro z hz
      by_contra hz0
      exact (Finset.eq_empty_iff_forall_notMem.mp h z) (Finset.mem_filter.mpr ⟨hz, hz0⟩)
    exact hx0 (hle hxI)
  obtain ⟨a, hat, hadvd⟩ := TauCeti.PreValuationRing.exists_mem_forall_dvd ht φ
  refine ⟨a, hs ▸ subset_span (Finset.mem_filter.mp hat).1, (Finset.mem_filter.mp hat).2, ?_⟩
  have hle : I ≤ (span {φ a}).comap φ := by
    rw [← hs, span_le]
    intro y hy
    change φ y ∈ span {φ a}
    rw [mem_span_singleton]
    by_cases hy0 : φ y = 0
    · simp [hy0]
    · exact hadvd y (Finset.mem_filter.mpr ⟨hy, hy0⟩)
  exact fun x hx ↦ mem_span_singleton.mp (hle hx)

end ValuationRing

end Ideal

namespace ValuationSubring

section BlowupChain

open IsDiscreteValuationRing

variable {K : Type*} [Field K]

/-- Valuation-order reduction step along a blowup chain in a DVR `V`. -/
private theorem div_mem_of_addVal_eq (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (R : ℕ → Subring K) (hle : ∀ n, R n ≤ V.toSubring)
    (hlocal : ∀ n, ∀ x (hx : x ∈ R n), IsUnit (⟨x, hle n hx⟩ : V) → x⁻¹ ∈ R n)
    (hstep : ∀ n, ∃ (t : K) (ht : t ∈ R n), t ≠ 0 ∧ ¬ IsUnit (⟨t, hle n ht⟩ : V) ∧
      ∀ b (hb : b ∈ R n), ¬ IsUnit (⟨b, hle n hb⟩ : V) → b / t ∈ R (n + 1)) :
    ∀ k : ℕ, ∀ n, ∀ a ∈ R n, ∀ b (hb : b ∈ R n), b ≠ 0 → a / b ∈ V →
      addVal V ⟨b, hle n hb⟩ = (k : ℕ∞) → ∃ m, a / b ∈ R m := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n a ha b hb hb0 hab hk
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨n, div_eq_mul_inv a b ▸ (R n).mul_mem ha (hlocal n b hb (addVal_eq_zero_iff.mp hk))⟩
    · have hb_nu : ¬ IsUnit (⟨b, hle n hb⟩ : V) := by
        rw [← addVal_eq_zero_iff, hk]; exact Nat.cast_ne_zero.mpr hk0
      have hmul_a : (⟨a, hle n ha⟩ : V) = (⟨a / b, hab⟩ : V) * (⟨b, hle n hb⟩ : V) :=
        Subtype.ext (div_mul_cancel₀ a hb0).symm
      have ha_nu : ¬ IsUnit (⟨a, hle n ha⟩ : V) :=
        fun ha_u ↦ hb_nu <| isUnit_of_mul_isUnit_right (hmul_a ▸ ha_u)
      obtain ⟨t, ht, ht0, ht_nu, hdiv⟩ := hstep n
      have hbt : b / t ∈ R (n + 1) := hdiv b hb hb_nu
      have hat : a / t ∈ R (n + 1) := hdiv a ha ha_nu
      have ht_ne : (⟨t, hle n ht⟩ : V) ≠ 0 := fun h ↦ ht0 (congrArg Subtype.val h)
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp ht_ne)
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ ht_nu <|
        addVal_eq_zero_iff.mp (by rw [← hd, hd0, Nat.cast_zero])
      have hadd := congrArg (addVal V)
        (Subtype.ext (div_mul_cancel₀ b ht0).symm : (⟨b, hle n hb⟩ : V) =
          ⟨b / t, hle (n + 1) hbt⟩ * ⟨t, hle n ht⟩)
      rw [addVal_mul, hk, ← hd] at hadd
      have hbt_ne : addVal V ⟨b / t, hle (n + 1) hbt⟩ ≠ ⊤ :=
        fun htop ↦ ENat.natCast_ne_top k (by rwa [htop, top_add] at hadd)
      obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.mp hbt_ne
      rw [← hm', ← Nat.cast_add, Nat.cast_inj] at hadd
      simpa [div_div_div_cancel_right₀ ht0 a b] using ih m' (by omega) (n + 1) (a / t) hat (b / t)
        hbt (div_ne_zero hb0 ht0) ((div_div_div_cancel_right₀ ht0 a b).symm ▸ hab) hm'.symm

/-- **Blowup chain exhaustion.** An increasing local chain `R : ℕ → Subring K` in a DVR `V`
satisfying blowup division has `⨆ n, R n = V` if every element of `V` is a quotient of two elements
of `R 0` with nonzero denominator. -/
theorem iSup_eq_toSubring_of_blowup_chain (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (R : ℕ → Subring K) (hmono : Monotone R) (hle : ∀ n, R n ≤ V.toSubring)
    (hfrac : ∀ x ∈ V, ∃ a ∈ R 0, ∃ b ∈ R 0, b ≠ 0 ∧ x = a / b)
    (hlocal : ∀ n, ∀ x (hx : x ∈ R n), IsUnit (⟨x, hle n hx⟩ : V) → x⁻¹ ∈ R n)
    (hstep : ∀ n, ∃ (t : K) (ht : t ∈ R n), t ≠ 0 ∧ ¬ IsUnit (⟨t, hle n ht⟩ : V) ∧
      ∀ b (hb : b ∈ R n), ¬ IsUnit (⟨b, hle n hb⟩ : V) → b / t ∈ R (n + 1)) :
    ⨆ n, R n = V.toSubring := by
  refine le_antisymm (iSup_le hle) fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
  have hb_ne : (⟨b, hle 0 hb⟩ : V) ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (mt addVal_eq_top_iff.mp hb_ne)
  obtain ⟨m, hm⟩ := div_mem_of_addVal_eq V R hle hlocal hstep k 0 a ha b hb hb0 hx hk.symm
  exact (Subring.mem_iSup_of_directed hmono.directed_le).mpr ⟨m, hm⟩

/-- **Finite stabilization of a blowup chain.** If `V` is a localization of a subring `B ≤ V`
finitely generated over `R 0`, the chain reaches `V` in finitely many steps. -/
theorem exists_eq_toSubring_of_blowup_chain (V : ValuationSubring K) [IsDiscreteValuationRing V]
    (R : ℕ → Subring K) (hmono : Monotone R) (hle : ∀ n, R n ≤ V.toSubring)
    (hfrac : ∀ x ∈ V, ∃ a ∈ R 0, ∃ b ∈ R 0, b ≠ 0 ∧ x = a / b)
    (hlocal : ∀ n, ∀ x (hx : x ∈ R n), IsUnit (⟨x, hle n hx⟩ : V) → x⁻¹ ∈ R n)
    (hstep : ∀ n, ∃ (t : K) (ht : t ∈ R n), t ≠ 0 ∧ ¬ IsUnit (⟨t, hle n ht⟩ : V) ∧
      ∀ b (hb : b ∈ R n), ¬ IsUnit (⟨b, hle n hb⟩ : V) → b / t ∈ R (n + 1))
    {B : Subring K} (hB_le : B ≤ V.toSubring)
    (hfg : ∃ s : Finset K, (s : Set K) ⊆ V ∧ B ≤ Subring.closure ((R 0 : Set K) ∪ (s : Set K)))
    (hloc : ∀ x ∈ V, ∃ b ∈ B, ∃ (t : K) (ht : t ∈ B), IsUnit (⟨t, hB_le ht⟩ : V) ∧ x = b / t) :
    ∃ n, R n = V.toSubring := by
  have hsup := iSup_eq_toSubring_of_blowup_chain V R hmono hle hfrac hlocal hstep
  obtain ⟨s, hsV, hsB⟩ := hfg
  obtain ⟨N, hN⟩ := Subring.exists_forall_mem_of_directed hmono.directed_le
    (fun g : ↥s ↦ ⟨g.val, hsup.symm ▸ hsV g.property⟩)
  have hBR : B ≤ R N := hsB.trans <| Subring.closure_le.mpr <| by
    rintro x (hx | hx)
    · exact hmono (Nat.zero_le N) hx
    · exact hN ⟨x, hx⟩
  exact ⟨N, le_antisymm (hle N) fun x hx ↦
    let ⟨b, hb, t, ht, ht_unit, hbt⟩ := hloc x hx
    hbt ▸ div_eq_mul_inv b t ▸ (R N).mul_mem (hBR hb) (hlocal N t (hBR ht) ht_unit)⟩

end BlowupChain

end ValuationSubring
