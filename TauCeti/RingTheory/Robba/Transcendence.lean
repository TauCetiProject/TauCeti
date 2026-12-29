/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LogarithmBranch
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.RingTheory.Robba.Evaluation
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Complex.Valuation
import TauCeti.RingTheory.Robba.ClosedAnnulus
import Mathlib.Analysis.Normed.Ring.Units

/-!
# A logarithm is transcendental over the functions on an annulus

Let `K` be a complete ultrametric field of characteristic zero and `L` a complete ultrametric field
over `K` with infinite residue field, for instance `K ⊆ L = ℂ_p`. A branch `ℓ` of the logarithm on
`L` (`TauCeti.IsLogBranch`) is locally analytic on `Lˣ`, but it is not given by a Laurent series on
any annulus: the differential `dt / t` has residue `1`. This file proves the stronger statement
that `ℓ` satisfies no polynomial relation over the Laurent series converging on an open set `I` of
radii: if `F₀, …, Fₙ ∈ LaurentOn K I` and `∑ₖ Fₖ(w) ℓ(w)ᵏ = 0` at every point `w ∈ L` with
`‖w‖ ∈ I`, then every `Fₖ` is zero (`TauCeti.IsLogBranch.eq_zero_of_forall_eval₂_eq_zero`).
Equivalently, realising the formal logarithm `X` of `(LaurentOn K I)[X]` by `ℓ` is injective; this
is what makes the polynomials in a logarithm a faithful model of the functions with logarithmic
terms on an annulus, which Coleman integration uses near the ends of a curve.

The proof is by induction on the degree. In degree zero it is the identity principle on a circle
(`TauCeti.LaurentOn.eq_of_laurentSeriesEval_eq`). For the inductive step, a principal unit `u` of
`K` with `log u ≠ 0` preserves every circle, and `ℓ (u w) = ℓ w + log u`. Comparing a relation of
minimal degree `n + 1`, with leading coefficient `f` and next coefficient `g`, with its transform
under `w ↦ u w` gives a relation of degree at most `n`, so all its coefficients vanish; its
coefficient of degree `n` reads `R f · g - f · R g = (n + 1) log u · f · R f`, where `R` is the
substitution `t ↦ u t`. On an open set of radii a nonzero `f` has a strictly dominant term on some
circle (`TauCeti.exists_mem_Ioo_forall_ne_norm_mul_zpow_lt`), and there it is a unit of the ring of
series converging on that circle (`TauCeti.LaurentOn.isUnit_of_forall_ne_norm_mul_zpow_lt`), by
the geometric series in the Banach algebra `TauCeti.ClosedAnnulusRing` of that circle. On
that circle `Q = g / f` satisfies `Q - R Q = (n + 1) log u`, but the substitution `R` does not
change constant terms. Hence `(n + 1) log u = 0`, a contradiction.

## Main results

* `TauCeti.LaurentOn.isUnit_of_forall_ne_norm_mul_zpow_lt`: a series with a strictly dominant term
  on its circle of convergence is a unit of the ring of series converging on that circle.
* `TauCeti.IsLogBranch.eq_zero_of_forall_eval₂_eq_zero`: a polynomial over `LaurentOn K I` that
  vanishes after realising its variable by a branch of the logarithm is zero.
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

/-! ### Units of the ring of series converging on a circle -/

section Circle

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **A series with a strictly dominant term is a unit on its circle.** If a Laurent series `f`
converging on the circle `|t| = ρ` has a term `aⱼ tʲ` strictly larger than all the others there,
then `f` is invertible in the ring of series converging on that circle: `f = aⱼ tʲ (1 - h)` with
`|h|_ρ < 1`. -/
theorem LaurentOn.isUnit_of_forall_ne_norm_mul_zpow_lt {ρ : ℝ}
    [hI : Fact (({ρ} : Set ℝ) ∩ Set.Ioi 0).Nonempty] {f : LaurentOn K {ρ}} {j : ℤ}
    (hf : ∀ i ≠ j, ‖(f : ℤ → K) i‖ * ρ ^ i < ‖(f : ℤ → K) j‖ * ρ ^ j) : IsUnit f := by
  have hρ : 0 < ρ := by
    obtain ⟨_, hx, hx₀⟩ := hI.out
    rwa [Set.mem_singleton_iff.1 hx] at hx₀
  have : Fact (0 < ρ) := ⟨hρ⟩
  have hconv : LaurentConvergesAt ρ (f : ℤ → K) := mem_laurentOnCoeff.1 f.property ρ rfl hρ
  set c := (f : ℤ → K) j
  have hc : c ≠ 0 := fun h ↦ by
    simpa [c, h] using (mul_nonneg (norm_nonneg _) (zpow_pos hρ _).le).trans_lt
      (hf (j + 1) (by omega))
  -- `f` is close to the unit `c tʲ` of the Banach algebra of series converging on the circle
  let x := (ClosedAnnulusRing.isUnit_monomial (r := ρ) (s := ρ) j (isUnit_iff_ne_zero.2 hc)).unit
  have hxinv : ((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ) =
      ClosedAnnulusRing.monomial (-j) c⁻¹ :=
    Units.inv_eq_of_mul_eq_one_right <| by simp [x, mul_inv_cancel₀ hc]
  let F : ClosedAnnulusRing K ρ ρ := .ofCoeffs f (mem_closedAnnulusCoeff.2 ⟨hconv, hconv⟩)
  have hnear : ‖F - x‖ < ‖((x⁻¹ : (ClosedAnnulusRing K ρ ρ)ˣ) : ClosedAnnulusRing K ρ ρ)‖⁻¹ := by
    have hcoe : ((F - x : ClosedAnnulusRing K ρ ρ) : ℤ → K) = (f : ℤ → K) - Pi.single j c := by
      simp [F, x]
    rw [hxinv, ClosedAnnulusRing.norm_monomial, ClosedAnnulusRing.norm_def, hcoe, max_self,
      max_self, norm_inv, zpow_neg, mul_inv, inv_inv, inv_inv]
    obtain ⟨k, hk⟩ :=
      (hconv.sub (laurentConvergesAt_single ρ j c)).exists_norm_mul_zpow_eq_laurentGaussNorm
    rw [← hk]
    by_cases hkj : k = j
    · subst hkj
      simpa [c] using mul_pos (norm_pos_iff.2 hc) (zpow_pos hρ k)
    · simpa [Pi.single_apply, hkj] using hf k hkj
  -- transport an inverse of `F` back to the series converging on the circle
  have hFu : IsUnit F := ⟨_, Units.val_ofNearby x F hnear⟩
  obtain ⟨y, hy⟩ := hFu.exists_right_inv
  refine IsUnit.of_mul_eq_one
    (⟨(y : ℤ → K), mem_laurentOnCoeff.2 fun ρ' hρ' _ ↦ ?_⟩ : LaurentOn K {ρ}) ?_
  · rw [Set.mem_singleton_iff.1 hρ']
    exact (mem_closedAnnulusCoeff.1 y.coeff_mem).1
  · ext n
    simpa [F] using congrArg (fun g : ClosedAnnulusRing K ρ ρ ↦ (g : ℤ → K) n) hy

end Circle

/-! ### The logarithm is transcendental -/

section Transcendence

/-- The substitution `t ↦ u t` by a scalar of norm one preserves every set of radii. -/
private theorem norm_mul_mem_of_norm_eq_one {K : Type*} [NormedField K] {I : Set ℝ} {u : Kˣ}
    (hu : ‖(u : K)‖ = 1) : ∀ ρ ∈ I, ‖(u : K)‖ * ρ ∈ I := fun ρ hρ ↦ by rwa [hu, one_mul]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty]

/-- The key identity on a circle. If `f ≠ 0` and `g` are series on an open set of radii with
`R f · g - f · R g = c · (f · R f)`, where `R` is the substitution `t ↦ u t` by a scalar of norm
one, then `c = 0`: on a circle where `f` is a unit, `Q = g / f` satisfies `Q - R Q = c`, and `R`
does not change the constant term of `Q`. -/
private theorem eq_zero_of_rescale_mul_sub_mul_rescale_eq (hI : IsOpen I) {u : Kˣ}
    (hu : ‖(u : K)‖ = 1) {f g : LaurentOn K I} (hf : f ≠ 0) {c : K}
    (h : LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) f * g -
      f * LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) g =
      c • (f * LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) f)) : c = 0 := by
  -- a circle in `I` on which `f` has a strictly dominant term
  obtain ⟨ρ₀, hρ₀I, hρ₀⟩ := (Fact.out : (I ∩ Set.Ioi 0).Nonempty)
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hI.mem_nhds hρ₀I)
  obtain ⟨α, hα, hαρ₀⟩ := exists_between (max_lt hl (Set.mem_Ioi.1 hρ₀))
  obtain ⟨β, hρ₀β, hβ⟩ := exists_between hr
  have hα₀ : 0 < α := (le_max_right _ _).trans_lt hα
  have hsub : Set.Icc α β ⊆ I :=
    fun ρ hρ ↦ hlr ⟨((le_max_left _ _).trans_lt hα).trans_le hρ.1, hρ.2.trans_lt hβ⟩
  have hfa : (f : ℤ → K) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  have hαβ : α < β := hαρ₀.trans hρ₀β
  obtain ⟨ρ, hρ, j, hj⟩ := exists_mem_Ioo_forall_ne_norm_mul_zpow_lt hfa hα₀ hαβ
    (mem_laurentOnCoeff.1 f.property α (hsub ⟨le_rfl, hαβ.le⟩) hα₀)
    (mem_laurentOnCoeff.1 f.property β (hsub ⟨hαβ.le, le_rfl⟩) (hα₀.trans hαβ))
  have hρ0 : 0 < ρ := hα₀.trans hρ.1
  have : Fact (({ρ} : Set ℝ) ∩ Set.Ioi 0).Nonempty := ⟨⟨ρ, rfl, hρ0⟩⟩
  -- restrict the identity to that circle
  let ι := LaurentOn.restrict (R := K)
    (Set.singleton_subset_iff.2 (hsub (Set.Ioo_subset_Icc_self hρ)))
  let R := LaurentOn.rescale (J := {ρ}) u (norm_mul_mem_of_norm_eq_one hu)
  have hι (x : LaurentOn K I) :
      ι (LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) x) = R (ι x) :=
    IsConvolutionRing.ext fun n ↦ by simp [ι, R]
  have h' : R (ι f) * ι g - ι f * R (ι g) = c • (ι f * R (ι f)) := by
    simpa only [map_sub, map_mul, map_smul, hι] using congrArg ι h
  have hF : IsUnit (ι f) :=
    LaurentOn.isUnit_of_forall_ne_norm_mul_zpow_lt (j := j) (by simpa [ι] using hj)
  obtain ⟨Fi, hFi⟩ := hF.exists_right_inv
  have hFi' : R (ι f) * R Fi = 1 := by rw [← map_mul, hFi, map_one]
  -- `Q = g / f` satisfies `Q - R Q = c`
  have hQ : ι g * Fi - R (ι g * Fi) - c • 1 = 0 := by
    refine ((hF.mul (hF.map R)).mul_left_eq_zero).1 ?_
    have hc1 (x : LaurentOn K {ρ}) : c • x = (c • 1) * x := by rw [smul_mul_assoc, one_mul]
    rw [map_mul]
    rw [hc1] at h'
    linear_combination h' + (ι g * R (ι f)) * hFi - (R (ι g) * ι f) * hFi'
  generalize ι g * Fi = Q at hQ
  simpa [R] using congrArg (fun x : LaurentOn K {ρ} ↦ (x : ℤ → K) 0) hQ

end Transcendence

section Main

open scoped NormedField Valued

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] {p : ℕ} {a : L} {ℓ : L → L}

/-- The realisation of a polynomial over `LaurentOn K I`, with its variable sent to `ℓ w`, vanishes
at every point `w` of the annulus. -/
private def RealizationVanishes (ℓ : L → L) (F : (LaurentOn K I)[X]) : Prop :=
  ∀ (w : L) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0),
    F.eval₂ (LaurentOn.eval K I w hw hw₀ : LaurentOn K I →+* L) (ℓ w) = 0

/-- Substituting `t ↦ u t` in the coefficients of `F` and translating its variable by `log u`
realises at `w` what `F` realises at `u w`, for a principal unit `u` of `K`. -/
private theorem eval₂_taylor_map_rescale (hℓ : IsLogBranch p a ℓ) {u : Kˣ}
    (hu1 : ‖(u : K) - 1‖ < 1) (hu : ‖(u : K)‖ = 1) (F : (LaurentOn K I)[X]) {w : L}
    (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0) :
    (taylor (algebraMap K (LaurentOn K I) (log (u : K)))
        (F.map (LaurentOn.rescale (I := I) (J := I) u
          (norm_mul_mem_of_norm_eq_one hu)).toRingHom)).eval₂
        (LaurentOn.eval K I w hw hw₀ : LaurentOn K I →+* L) (ℓ w) =
      F.eval₂ (LaurentOn.eval K I ((u : K) • w) (by simpa [norm_smul, hu] using hw)
        (smul_ne_zero u.ne_zero hw₀) : LaurentOn K I →+* L) (ℓ ((u : K) • w)) := by
  have hlog : ℓ ((u : K) • w) = ℓ w + algebraMap K L (log (u : K)) := by
    have hu1' : ‖algebraMap K L u - 1‖ < 1 := by
      rwa [← map_one (algebraMap K L), ← map_sub, norm_algebraMap']
    rw [Algebra.smul_def, hℓ.map_mul (ne_zero_of_norm_sub_one_lt hu1') hw₀,
      hℓ.map_of_norm_sub_one_lt_one hu1', ← algebraMap_log_comm_of_mem_ball (by
        simpa [Metric.mem_ball, dist_eq_norm] using hu1), add_comm]
  rw [taylor_apply, eval₂_comp, eval₂_map, hlog]
  congr 1
  · ext x
    simp
  · simp

/-- **The inductive step.** If every vanishing relation of degree at most `n` is zero, a vanishing
relation `F` of degree `n + 1`, with leading coefficient `f` and next coefficient `g`, satisfies
`R f · g - f · R g = (n + 1) log u · (f · R f)`, where `R` is the substitution `t ↦ u t` by a
principal unit `u`. It is the coefficient of degree `n` of a vanishing relation of degree at most
`n`, obtained by comparing `F` with its transform under `w ↦ u w`. -/
private theorem rescale_mul_sub_mul_rescale_eq (hℓ : IsLogBranch p a ℓ) {u : Kˣ}
    (hu1 : ‖(u : K) - 1‖ < 1) (hu : ‖(u : K)‖ = 1) {n : ℕ}
    (ih : ∀ G : (LaurentOn K I)[X], G.natDegree ≤ n → RealizationVanishes ℓ G → G = 0)
    {F : (LaurentOn K I)[X]} (hF : RealizationVanishes ℓ F) (hn : F.natDegree = n + 1) :
    LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) F.leadingCoeff * F.coeff n -
        F.leadingCoeff * LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) (F.coeff n) =
      (((n : K) + 1) * log (u : K)) •
        (F.leadingCoeff * LaurentOn.rescale u (norm_mul_mem_of_norm_eq_one hu) F.leadingCoeff) := by
  set R := (LaurentOn.rescale (I := I) (J := I) u (norm_mul_mem_of_norm_eq_one hu)).toRingHom
  set c := algebraMap K (LaurentOn K I) (log (u : K))
  set f := F.leadingCoeff
  have hR : Function.Injective R := fun x y hxy ↦ IsConvolutionRing.ext fun m ↦ by
    simpa [R, zpow_ne_zero m u.ne_zero] using congrArg (fun z : LaurentOn K I ↦ (z : ℤ → K) m) hxy
  have hP : (F.map R).natDegree = n + 1 := by rw [natDegree_map_eq_of_injective hR, hn]
  -- the transformed relation, whose leading terms cancel
  set H := C (R f) * F - C f * taylor c (F.map R)
  have hH : H = 0 := by
    refine ih H (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) fun w hw hw₀ ↦ ?_
    · rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hlt
      · have hf : F.coeff (n + 1) = f := by rw [← hn, coeff_natDegree]
        simp only [H, coeff_sub, coeff_C_mul, coeff_taylor_eq_coeff_of_natDegree_le hP.le,
          coeff_map, Nat.succ_eq_add_one, hf]
        ring
      · rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor, hP]; omega), mul_zero,
          mul_zero, sub_zero]
    · simp only [H, eval₂_sub, eval₂_mul, eval₂_C, hF w hw hw₀, mul_zero, zero_sub, neg_eq_zero,
        mul_eq_zero]
      exact .inr ((eval₂_taylor_map_rescale hℓ hu1 hu F hw hw₀).trans (hF _ _ _))
  have htaylor :
      (taylor c (F.map R)).coeff n = R (F.coeff n) + ((n : LaurentOn K I) + 1) * R f * c := by
    have h := nextCoeff_taylor (F.map R) c
    rwa [nextCoeff_of_natDegree_pos (by rw [natDegree_taylor, hP]; omega),
      nextCoeff_of_natDegree_pos (by omega), natDegree_taylor, hP, coeff_map,
      leadingCoeff_map_of_injective hR, Nat.cast_add_one] at h
  have h := congrArg (fun P : (LaurentOn K I)[X] ↦ P.coeff n) hH
  simp only [H, coeff_sub, coeff_C_mul, htaylor, coeff_zero] at h
  rw [Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
  linear_combination h

/-- **A branch of the logarithm is transcendental over the functions on an annulus.** Let `K` be a
complete ultrametric field of characteristic zero and `L` a complete ultrametric field over `K`
with infinite residue field, such as `ℂ_p` over a closed subfield. Let `I` be an open set of radii
containing the norm of a nonzero point of `L`, and let `ℓ` be a branch of the logarithm on `L`. If
a polynomial `F = ∑ₖ Fₖ Xᵏ` with coefficients in the Laurent series converging on `I` satisfies
`∑ₖ Fₖ(w) ℓ(w)ᵏ = 0` at every nonzero `w ∈ L` with `‖w‖ ∈ I`, then `F = 0`. -/
theorem IsLogBranch.eq_zero_of_forall_eval₂_eq_zero [Infinite 𝓀[L]] (hℓ : IsLogBranch p a ℓ)
    (hI : IsOpen I) (hc : ∃ c : L, c ≠ 0 ∧ ‖c‖ ∈ I) {F : (LaurentOn K I)[X]}
    (hF : ∀ (w : L) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0),
      F.eval₂ (LaurentOn.eval K I w hw hw₀ : LaurentOn K I →+* L) (ℓ w) = 0) :
    F = 0 := by
  obtain ⟨c, hc₀, hcI⟩ := hc
  -- a principal unit of `K` with nonzero logarithm
  obtain ⟨u, hlog, hu1⟩ :=
    ((eventually_log_ne_zero K).and (nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 one_pos))).exists
  rw [dist_eq_norm] at hu1
  have hu : ‖u‖ = 1 := by
    simpa [max_eq_right hu1.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := u - 1) (y := 1) (by simpa using hu1.ne)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  suffices ∀ n (G : (LaurentOn K I)[X]), G.natDegree ≤ n → RealizationVanishes ℓ G → G = 0 from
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
    simpa [LaurentOn.eval_apply] using hGv z (hz ▸ hcI) hz₀
  | succ n ih =>
    intro G hG hGv
    rcases hG.lt_or_eq with hlt | hn
    · exact ih G (Nat.lt_succ_iff.1 hlt) hGv
    by_contra hG0
    have h := eq_zero_of_rescale_mul_sub_mul_rescale_eq hI (u := Units.mk0 u hu0) hu
      (leadingCoeff_ne_zero.2 hG0) (rescale_mul_sub_mul_rescale_eq hℓ hu1 hu ih hGv hn)
    exact hlog ((mul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero n))

/-- **A branch of the `p`-adic logarithm is transcendental over the functions on an annulus.** Let
`K` be a complete subfield of `ℂ_[p]`, `I` an open set of radii and `ℓ` a branch of the logarithm on
`ℂ_[p]`. If the Laurent series `f₀, …, fₙ` with coefficients in `K` converge on `I` and
`∑ₖ fₖ(w) ℓ(w)ᵏ = 0` at every nonzero `w ∈ ℂ_[p]` with `‖w‖ ∈ I`, then every `fₖ` is zero. -/
theorem IsLogBranch.eq_zero_of_forall_sum_eval_mul_pow_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra K ℂ_[p]]
    {I : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] {a : ℂ_[p]} {ℓ : ℂ_[p] → ℂ_[p]}
    (hℓ : IsLogBranch p a ℓ) (hI : IsOpen I) {n : ℕ} (f : Fin (n + 1) → LaurentOn K I)
    (h : ∀ (w : ℂ_[p]) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0),
      ∑ k, LaurentOn.eval K I w hw hw₀ (f k) * ℓ w ^ (k : ℕ) = 0) :
    f = 0 := by
  have : CharZero K := (algebraMap K ℂ_[p]).charZero
  -- `K` contains `p`, whose norm is `p⁻¹`
  let : NontriviallyNormedField K :=
    { ‹NormedField K› with
      non_trivial := ⟨(p : K)⁻¹, by
        rw [norm_inv, ← norm_algebraMap' ℂ_[p], map_natCast, PadicComplex.norm_p, inv_inv]
        exact_mod_cast (Fact.out : p.Prime).one_lt⟩ }
  obtain ⟨ρ, hρI, hρ⟩ := (Fact.out : (I ∩ Set.Ioi 0).Nonempty)
  have hF := hℓ.eq_zero_of_forall_eval₂_eq_zero hI (PadicComplex.exists_ne_zero_norm_mem hI hρI hρ)
    (F := ∑ k : Fin (n + 1), monomial (k : ℕ) (f k))
    fun w hw hw₀ ↦ by simpa [eval₂_finsetSum] using h w hw hw₀
  funext k
  have hk := congrArg (fun P : (LaurentOn K I)[X] ↦ P.coeff k) hF
  rwa [finsetSum_coeff,
    Finset.sum_eq_single (f := fun j : Fin (n + 1) ↦ (monomial (j : ℕ) (f j)).coeff k) k
    (fun j _ hj ↦ coeff_monomial_of_ne _ (Fin.val_injective.ne hj).symm) (by simp),
    coeff_monomial_same, Polynomial.coeff_zero] at hk

end Main

end TauCeti
