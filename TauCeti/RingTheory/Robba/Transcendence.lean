/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LogarithmBranch
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.Robba.Evaluation
public import TauCeti.RingTheory.Robba.Units
import Mathlib.Algebra.Polynomial.CancelLeads
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# A logarithm is transcendental over the functions on an annulus

Let `K` be a complete ultrametric normed field and `L` a complete ultrametric nontrivially normed
field of characteristic zero over `K` with infinite residue field, for instance `K ⊆ L = ℂ_p`. A
branch `ℓ` of the logarithm on `L` (`TauCeti.IsLogBranch`) is locally analytic on `Lˣ`, but it is
not given by a Laurent series on any annulus: the differential `dt / t` has residue `1`. This file
proves the stronger statement that `ℓ` satisfies no polynomial relation over the Laurent series
converging on a set `I` of radii containing two distinct positive radii. Let `c ∈ L` be nonzero with
`‖c‖ ∈ I`. If `F₀, …, Fₙ ∈ LaurentOn K I` and `∑ₖ Fₖ(w) ℓ(w)ᵏ = 0` at every point `w ∈ L` with
`‖w‖ = ‖c‖`, then every `Fₖ` is zero
(`TauCeti.IsLogBranch.eq_zero_of_forall_norm_eq_eval₂_eq_zero`).
In particular this holds when the relation holds at every nonzero `w ∈ L` with `‖w‖ ∈ I`
(`TauCeti.IsLogBranch.eq_zero_of_forall_eval₂_eq_zero`). Equivalently, realising the formal
logarithm `X` of `(LaurentOn K I)[X]` by `ℓ` is injective; this is what makes the polynomials in a
logarithm a faithful model of the functions with logarithmic terms on an annulus, which Coleman
integration uses near the ends of a curve.

Extending the coefficients from `K` to `L` (`TauCeti.LaurentOn.map`) reduces the statement to
`K = L`. There the proof is by induction on the degree. In degree zero it is the identity principle
on a circle (`TauCeti.LaurentOn.eq_of_laurentSeriesEval_eq`). For the inductive step, a principal
unit `u` of `L` with `log u ≠ 0` preserves every circle, and `ℓ (u w) = ℓ w + log u`. Comparing a
relation of minimal degree `n + 1`, with leading coefficient `f` and next coefficient `g`, with its
transform under `w ↦ u w` gives a relation of degree at most `n`, so all its coefficients vanish;
its coefficient of degree `n` reads `R f · g - f · R g = (n + 1) log u · f · R f`, where `R` is the
substitution `t ↦ u t`. Since `f ≠ 0`, this forces `(n + 1) log u = 0`
(`TauCeti.LaurentOn.eq_zero_of_rescale_mul_sub_mul_rescale_eq`), a contradiction.

## Main results

* `TauCeti.IsLogBranch.eq_zero_of_forall_norm_eq_eval₂_eq_zero`: a polynomial over
  `LaurentOn K I` that vanishes on one circle in `I` after realising its variable by a branch of
  the logarithm is zero.
* `TauCeti.IsLogBranch.eq_zero_of_forall_eval₂_eq_zero`: the same for a polynomial vanishing at
  every nonzero point of the annulus, provided `I` contains the norm of a nonzero point of `L`.
* `TauCeti.IsLogBranch.eq_zero_of_forall_sum_eval_mul_pow_eq_zero`: the same for a branch of the
  logarithm on `ℂ_[p]`, stated for finitely many coefficients.

## References

* H. Furusho, *p-adic multiple zeta values I*, Invent. Math. 155 (2004), §2.1.
* A. Besser, *Coleman integration using the Tannakian formalism*, Math. Ann. 322 (2002), §5.
-/

public section

open Filter Polynomial NormedSpace
open scoped Topology

namespace TauCeti

section Main

open scoped NormedField Valued

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] {p : ℕ} {a : L} {ℓ : L → L}

/-- The realisation of a polynomial over `LaurentOn L I`, with its variable sent to `ℓ w`, vanishes
at every point `w` of the circle of radius `r`. -/
private def RealizationVanishes (ℓ : L → L) (r : ℝ) (F : (LaurentOn L I)[X]) : Prop :=
  ∀ (w : L) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0), ‖w‖ = r →
    F.eval₂ (LaurentOn.eval L I w hw hw₀ : LaurentOn L I →+* L) (ℓ w) = 0

/-- Substituting `t ↦ u t` in the coefficients of `F` and translating its variable by `log u`
realises at `w` what `F` realises at `u w`, for a principal unit `u` of `L`. -/
private theorem eval₂_taylor_map_rescale (hℓ : IsLogBranch p a ℓ) {u : Lˣ}
    (hu1 : ‖1 - (u : L)‖ < 1) (F : (LaurentOn L I)[X]) {w : L} (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0) :
    (taylor (algebraMap L (LaurentOn L I) (log (u : L)))
        (F.map (LaurentOn.rescale (I := I) (J := I) u
          (norm_mul_mem_of_norm_eq_one (norm_eq_one_of_norm_one_sub_lt_one hu1))).toRingHom)).eval₂
        (LaurentOn.eval L I w hw hw₀ : LaurentOn L I →+* L) (ℓ w) =
      F.eval₂ (LaurentOn.eval L I ((u : L) • w)
        (by simpa [norm_smul, norm_eq_one_of_norm_one_sub_lt_one hu1] using hw)
        (smul_ne_zero u.ne_zero hw₀) : LaurentOn L I →+* L) (ℓ ((u : L) • w)) := by
  have hlog : ℓ ((u : L) • w) = ℓ w + log (u : L) := by
    have hu1' : ‖(u : L) - 1‖ < 1 := by rwa [norm_sub_rev]
    rw [smul_eq_mul, hℓ.map_mul (ne_zero_of_norm_sub_one_lt hu1') hw₀,
      hℓ.map_of_norm_sub_one_lt_one hu1', add_comm]
  rw [taylor_apply, eval₂_comp, eval₂_map, hlog]
  congr 1
  · ext x
    simp
  · simp

/-- **The inductive step.** If every relation of degree at most `n` vanishing on the circle of
radius `r` is zero, a relation `F` of degree `n + 1` vanishing on that circle, with leading
coefficient `f` and next coefficient `g`, satisfies `R f · g - f · R g = (n + 1) log u · (f · R f)`,
where `R` is the substitution `t ↦ u t` by a principal unit `u`. It is the coefficient of degree
`n` of a vanishing relation of degree at most `n`, obtained by comparing `F` with its transform
under `w ↦ u w`. -/
private theorem rescale_mul_sub_mul_rescale_eq (hℓ : IsLogBranch p a ℓ) {u : Lˣ}
    (hu1 : ‖1 - (u : L)‖ < 1) {n : ℕ} {r : ℝ}
    (ih : ∀ G : (LaurentOn L I)[X], G.natDegree ≤ n → RealizationVanishes ℓ r G → G = 0)
    {F : (LaurentOn L I)[X]} (hF : RealizationVanishes ℓ r F) (hn : F.natDegree = n + 1) :
    LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one (norm_eq_one_of_norm_one_sub_lt_one hu1))
          F.leadingCoeff * F.coeff n -
        F.leadingCoeff * LaurentOn.rescale u
          (norm_mul_mem_of_norm_eq_one (norm_eq_one_of_norm_one_sub_lt_one hu1)) (F.coeff n) =
      (((n : L) + 1) * log (u : L)) • (F.leadingCoeff * LaurentOn.rescale u
        (norm_mul_mem_of_norm_eq_one (norm_eq_one_of_norm_one_sub_lt_one hu1)) F.leadingCoeff) := by
  have hu := norm_eq_one_of_norm_one_sub_lt_one hu1
  set R := (LaurentOn.rescale (I := I) (J := I) u (norm_mul_mem_of_norm_eq_one hu)).toRingHom
  set c := algebraMap L (LaurentOn L I) (log (u : L))
  set f := F.leadingCoeff
  have hR : Function.Injective R := LaurentOn.rescale_injective u _
  have hFR : (F.map R).natDegree = n + 1 := by rw [natDegree_map_eq_of_injective hR, hn]
  have hP : (taylor c (F.map R)).natDegree = n + 1 := by rw [natDegree_taylor, hFR]
  have hlc : (taylor c (F.map R)).leadingCoeff = R f := by
    rw [leadingCoeff_taylor, leadingCoeff_map_of_injective hR]
  -- the transformed relation, whose leading terms cancel
  set H := (taylor c (F.map R)).cancelLeads F
  have hHC : H = C (R f) * F - C f * taylor c (F.map R) := by
    simp [H, cancelLeads, hP, hn, hlc, f]
  have hH : H = 0 := by
    have hdeg := natDegree_cancelLeads_lt_of_natDegree_le_natDegree (hP.trans hn.symm).le
      (show 0 < F.natDegree by omega)
    rw [hn] at hdeg
    refine ih H (Nat.lt_succ_iff.1 hdeg) fun w hw hw₀ hwr ↦ ?_
    simp only [hHC, eval₂_sub, eval₂_mul, eval₂_C, hF w hw hw₀ hwr, mul_zero, zero_sub,
      neg_eq_zero, mul_eq_zero]
    exact .inr ((eval₂_taylor_map_rescale hℓ hu1 F hw hw₀).trans
      (hF _ _ _ (by rw [norm_smul, hu, one_mul, hwr])))
  have htaylor :
      (taylor c (F.map R)).coeff n = R (F.coeff n) + ((n : LaurentOn L I) + 1) * R f * c := by
    have h := nextCoeff_taylor (F.map R) c
    simp only [nextCoeff, hP, hFR, Nat.add_one_ne_zero, ite_false, add_tsub_cancel_right,
      coeff_map, leadingCoeff_map_of_injective hR, Nat.cast_add_one] at h
    exact h
  have h := congrArg (fun P : (LaurentOn L I)[X] ↦ P.coeff n) (hHC.symm.trans hH)
  simp only [coeff_sub, coeff_C_mul, htaylor, coeff_zero] at h
  rw [Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
  linear_combination h

/-- The transcendence of `ℓ` on one circle, for coefficients in `L` itself: the induction on the
degree. -/
private theorem eq_zero_of_realizationVanishes [CharZero L] [Infinite 𝓀[L]]
    (hℓ : IsLogBranch p a ℓ) (hI : (I ∩ Set.Ioi 0).Nontrivial) {c : L} (hc₀ : c ≠ 0)
    (hcI : ‖c‖ ∈ I) {F : (LaurentOn L I)[X]} (hF : RealizationVanishes ℓ ‖c‖ F) : F = 0 := by
  -- a principal unit of `L` with nonzero logarithm
  obtain ⟨u, hlog, hu1⟩ :=
    ((eventually_log_ne_zero L).and (nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 one_pos))).exists
  rw [dist_eq_norm, norm_sub_rev] at hu1
  have hu0 : u ≠ 0 := ne_zero_of_norm_sub_one_lt (by rwa [norm_sub_rev])
  suffices ∀ n (G : (LaurentOn L I)[X]), G.natDegree ≤ n → RealizationVanishes ℓ ‖c‖ G → G = 0 from
    this _ F le_rfl hF
  intro n
  induction n with
  | zero =>
    -- a relation of degree zero: the identity principle on the circle through `c`
    intro G hG hGv
    rw [eq_C_of_natDegree_le_zero hG] at hGv ⊢
    rw [C_eq_zero]
    refine LaurentOn.eq_of_laurentSeriesEval_eq (L := L) hcI hc₀ fun z hz ↦ ?_
    have hz₀ : z ≠ 0 := norm_pos_iff.1 (hz ▸ norm_pos_iff.2 hc₀)
    simpa [LaurentOn.eval_apply] using hGv z (hz ▸ hcI) hz₀ hz
  | succ n ih =>
    intro G hG hGv
    rcases hG.lt_or_eq with hlt | hn
    · exact ih G (Nat.lt_succ_iff.1 hlt) hGv
    by_contra hG0
    have h := LaurentOn.eq_zero_of_rescale_mul_sub_mul_rescale_eq hI (u := Units.mk0 u hu0)
      (norm_eq_one_of_norm_one_sub_lt_one hu1) (leadingCoeff_ne_zero.2 hG0)
      (rescale_mul_sub_mul_rescale_eq (u := Units.mk0 u hu0) hℓ hu1 ih hGv hn)
    exact hlog ((mul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero n))

/-- **A branch of the logarithm is transcendental over the functions on an annulus, already on
one circle.** Let `K` be a complete ultrametric normed field and `L` a complete ultrametric
nontrivially normed field of characteristic zero over `K` with infinite residue field, such as
`ℂ_p` over a closed subfield. Let `I` be a set of radii containing two distinct positive radii,
`c ∈ L` a nonzero point with `‖c‖ ∈ I`, and `ℓ` a branch of the logarithm on `L`. If a polynomial
`F = ∑ₖ Fₖ Xᵏ` with coefficients in the Laurent series converging on `I` satisfies
`∑ₖ Fₖ(w) ℓ(w)ᵏ = 0` at every `w ∈ L` with `‖w‖ = ‖c‖`, then `F = 0`. -/
theorem IsLogBranch.eq_zero_of_forall_norm_eq_eval₂_eq_zero [CharZero L] [Infinite 𝓀[L]]
    (hℓ : IsLogBranch p a ℓ) (hI : (I ∩ Set.Ioi 0).Nontrivial) {c : L} (hc₀ : c ≠ 0)
    (hcI : ‖c‖ ∈ I) {F : (LaurentOn K I)[X]}
    (hF : ∀ (w : L) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0), ‖w‖ = ‖c‖ →
      F.eval₂ (LaurentOn.eval K I w hw hw₀ : LaurentOn K I →+* L) (ℓ w) = 0) :
    F = 0 := by
  -- extend the coefficients to `L`, where the principal units live
  let M : LaurentOn K I →+* LaurentOn L I := LaurentOn.map _ (algebraMap_isometry K L)
  refine map_injective M (LaurentOn.map_injective _) ?_
  rw [Polynomial.map_zero]
  refine eq_zero_of_realizationVanishes hℓ hI hc₀ hcI fun w hw hw₀ hwc ↦ ?_
  rw [eval₂_map, ← hF w hw hw₀ hwc]
  congr 1
  ext f
  exact LaurentOn.eval_map hw hw₀ f

/-- **A branch of the logarithm is transcendental over the functions on an annulus.** Let `K` be a
complete ultrametric normed field and `L` a complete ultrametric nontrivially normed field of
characteristic zero over `K` with infinite residue field, such as `ℂ_p` over a closed subfield. Let
`I` be a set of radii containing two distinct positive radii and the norm of a nonzero point of
`L`, and let `ℓ` be a branch of the logarithm on `L`. If a polynomial `F = ∑ₖ Fₖ Xᵏ` with
coefficients in the Laurent series converging on `I` satisfies `∑ₖ Fₖ(w) ℓ(w)ᵏ = 0` at every
nonzero `w ∈ L` with `‖w‖ ∈ I`, then `F = 0`. -/
theorem IsLogBranch.eq_zero_of_forall_eval₂_eq_zero [CharZero L] [Infinite 𝓀[L]]
    (hℓ : IsLogBranch p a ℓ) (hI : (I ∩ Set.Ioi 0).Nontrivial) (hc : ∃ c : L, c ≠ 0 ∧ ‖c‖ ∈ I)
    {F : (LaurentOn K I)[X]}
    (hF : ∀ (w : L) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0),
      F.eval₂ (LaurentOn.eval K I w hw hw₀ : LaurentOn K I →+* L) (ℓ w) = 0) :
    F = 0 :=
  let ⟨_, hc₀, hcI⟩ := hc
  hℓ.eq_zero_of_forall_norm_eq_eval₂_eq_zero hI hc₀ hcI fun w hw hw₀ _ ↦ hF w hw hw₀

/-- **A branch of the `p`-adic logarithm is transcendental over the functions on an annulus.** Let
`K` be a complete subfield of `ℂ_[p]`, `I` a set of radii with nonempty positive interior and `ℓ`
a branch of the logarithm on `ℂ_[p]`. If the Laurent series `f₀, …, fₙ₋₁` with coefficients in
`K` converge on `I` and `∑ₖ fₖ(w) ℓ(w)ᵏ = 0` at every nonzero `w ∈ ℂ_[p]` with `‖w‖ ∈ I`, then every
`fₖ` is zero. -/
theorem IsLogBranch.eq_zero_of_forall_sum_eval_mul_pow_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra K ℂ_[p]]
    {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] {a : ℂ_[p]} {ℓ : ℂ_[p] → ℂ_[p]}
    (hℓ : IsLogBranch p a ℓ) (hI : (interior I ∩ Set.Ioi 0).Nonempty) {n : ℕ}
    (f : Fin n → LaurentOn K I)
    (h : ∀ (w : ℂ_[p]) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0),
      ∑ k, LaurentOn.eval K I w hw hw₀ (f k) * ℓ w ^ (k : ℕ) = 0) :
    f = 0 := by
  classical
  obtain ⟨ρ, hρI, hρ⟩ := hI
  have hU : I ∈ 𝓝[≥] ρ := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hρI)
  obtain ⟨c, hc₀, hcI⟩ := NormedField.exists_ne_zero_norm_mem ℂ_[p] (Set.mem_Ioi.1 hρ).le
    (nhdsWithin_mono _ Set.Ioi_subset_Ici_self hU)
  -- two distinct positive radii of `I`
  obtain ⟨β, hρβ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hU
  have hI2 : (I ∩ Set.Ioi 0).Nontrivial := ⟨ρ, ⟨interior_subset hρI, hρ⟩, β,
    ⟨hsub ⟨hρβ.le, le_rfl⟩, (Set.mem_Ioi.1 hρ).trans hρβ⟩, hρβ.ne⟩
  have hF := hℓ.eq_zero_of_forall_eval₂_eq_zero hI2 ⟨c, hc₀, hcI⟩
    (F := Polynomial.ofFn n f) fun w hw hw₀ ↦ by simpa [eval₂_ofFn] using h w hw hw₀
  exact Polynomial.injective_ofFn n (hF.trans (map_zero _).symm)

end Main

end TauCeti
