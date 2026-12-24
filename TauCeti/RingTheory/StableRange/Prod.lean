/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.StableRange
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Unimodular vectors of `Rⁿ × N` in the stable range

Let `R` be a ring of Bass stable range at most `r` (`TauCeti.HasStableRangeLE`), and let `N` be any
`R`-module. Shortening unimodular rows extends to the unimodular vectors of `Rⁿ × N`: for `r ≤ n`,
adding to the component in `Rⁿ` a multiple which depends linearly on the component in `N` makes it
unimodular by itself. In rank at least `r + 1`, two transvections then bring any chosen coordinate
to `1`, without changing the component in `N`.

## Main results

* `TauCeti.HasStableRangeLE.exists_sum_add_mul_mul_eq_one`: shortening a unimodular vector of
  `Rⁿ × N` into `Rⁿ`.
* `TauCeti.HasStableRangeLE.exists_equiv_apply_eq_one`: an automorphism of `Rⁿ × N` fixing the
  component in `N` makes a given coordinate of a unimodular vector equal to `1`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §2 (the condition `SR_n` and the proof of Theorem 2.6).
-/

public section

namespace TauCeti

variable {R ι N : Type*} [Ring R] [Fintype ι] [AddCommGroup N] [Module R N] {r : ℕ}

/-- **Shortening a unimodular vector.** In stable range at most `r ≤ card ι`, a unimodular vector
`v` of `(ι → R) × N` becomes unimodular in `ι → R`, with a functional given by `u`, after adding to
its component in `ι → R` a multiple `q v.2 • c` depending linearly on its component in `N`. -/
theorem HasStableRangeLE.exists_sum_add_mul_mul_eq_one (hR : HasStableRangeLE R r)
    (hr : r ≤ Fintype.card ι) {v : (ι → R) × N} (hv : Module.IsUnimodular R v) :
    ∃ (q : N →ₗ[R] R) (c u : ι → R), ∑ i, (v.1 i + q v.2 * c i) * u i = 1 := by
  classical
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.1 hv
  let q : N →ₗ[R] R := f ∘ₗ LinearMap.inr R _ N
  have hfq : ∑ i, v.1 i * f (fun j ↦ if i = j then 1 else 0, 0) + q v.2 = 1 := by
    have h := (f ∘ₗ LinearMap.inl R (ι → R) N).pi_apply_eq_sum_univ v.1
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul] at h
    rw [← h, LinearMap.comp_apply, LinearMap.inr_apply, ← map_add, Prod.fst_add_snd, hf]
  obtain ⟨c, hc⟩ := hR.exists_isUnimodular_add_mul hr (a := v.1) (d := q v.2)
    (Module.isUnimodular_pi_iff.2
      ⟨Sum.elim (fun i ↦ f (fun j ↦ if i = j then 1 else 0, 0)) 1, by simpa using hfq⟩)
  obtain ⟨u, hu⟩ := Module.isUnimodular_pi_iff.1 hc
  exact ⟨q, c, u, hu⟩

/-- **Normalising a unimodular vector.** In stable range at most `r < card ι`, a linear automorphism
of `(ι → R) × N` fixing the component in `N` makes the coordinate `i₀` of a given unimodular vector
equal to `1`. -/
theorem HasStableRangeLE.exists_equiv_apply_eq_one (hR : HasStableRangeLE R r)
    (hr : r < Fintype.card ι) (i₀ : ι) {v : (ι → R) × N} (hv : Module.IsUnimodular R v) :
    ∃ e : ((ι → R) × N) ≃ₗ[R] ((ι → R) × N), (∀ x, (e x).2 = x.2) ∧ (e v).1 i₀ = 1 := by
  classical
  -- move the coordinate `i₀` of `v` to the complement
  let split : (ι → R) ≃ₗ[R] R × ({i // i ≠ i₀} → R) := (Equiv.funSplitAt i₀ R).toLinearEquiv
    ⟨fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩
  let e₀ : ((ι → R) × N) ≃ₗ[R] ({i // i ≠ i₀} → R) × (R × N) :=
    ((split.trans (LinearEquiv.prodComm R _ _)).prodCongr
      (LinearEquiv.refl R N)).trans (LinearEquiv.prodAssoc R _ _ _)
  have he₀ (x : (ι → R) × N) : e₀ x = (fun i ↦ x.1 i.val, (x.1 i₀, x.2)) := by
    simp [e₀, split, Equiv.toLinearEquiv]
  obtain ⟨q', c, u, hu⟩ := hR.exists_sum_add_mul_mul_eq_one
    (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega) (e₀.isUnimodular_apply_iff.2 hv)
  rw [he₀] at hu
  -- a first transvection shortens the coordinate `i₀` and the component in `N` into the other
  -- coordinates, on which the functional `u` then takes the value `1`; a second one corrects the
  -- coordinate `i₀` by a multiple of this functional
  let q : (ι → R) × N →ₗ[R] R := q' ∘ₗ (LinearMap.proj i₀).prodMap LinearMap.id
  let s : (ι → R) × N →ₗ[R] R :=
    (∑ i : {i // i ≠ i₀}, (LinearMap.proj i.val ∘ₗ LinearMap.fst R _ N).smulRight (u i)).smulRight
      (1 - v.1 i₀)
  have hqa (x : (ι → R) × N) : q x = q' (x.1 i₀, x.2) := by simp [q]
  have hsa (x : (ι → R) × N) :
      s x = (∑ i : {i // i ≠ i₀}, x.1 i * u i) * (1 - v.1 i₀) := by simp [s]
  let c' : ι → R := fun i ↦ if h : i = i₀ then 0 else c ⟨i, h⟩
  have hc' (i : {i // i ≠ i₀}) : c' i = c i := by simp [c', i.property]
  have hc₀ : c' i₀ = 0 := by simp [c']
  have hq : q (c', 0) = 0 := by simp [hqa, hc₀, ← Prod.zero_eq_mk]
  have hs : s (Pi.single i₀ 1, 0) = 0 := by
    rw [hsa, Finset.sum_eq_zero fun i _ ↦ by simp [Pi.single_eq_of_ne i.property], zero_mul]
  refine ⟨(LinearEquiv.transvection hq).trans (LinearEquiv.transvection hs), fun x ↦ ?_, ?_⟩
  · simp [LinearMap.transvection.apply]
  · simp [LinearMap.transvection.apply, hsa, hqa, hc', hc₀, hu]

end TauCeti
