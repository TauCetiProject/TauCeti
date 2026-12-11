/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The continuous Vervaat transform

For a continuous path `g : C(I, ℝ)` on the unit interval, the drift-corrected path
`ĝ = driftCorrected g`, `s ↦ g s - s (g 1 - g 0)`, takes the same value at `0` and `1`. Its cyclic
shift by `u ∈ I` is the path `t ↦ ĝ({u + t}) - ĝ(u)`, where `{x}` is the fractional part, and the
Vervaat transform `vervaat g` is the cyclic shift of `ĝ` to its first minimum time.

## Main definitions

* `TauCeti.driftCorrected g`: the path `g` with its linear drift removed.
* `TauCeti.firstArgmin f`: the first time at which `f` attains its minimum.
* `TauCeti.cyclicShift g u`: the cyclic shift by `u` of the drift-corrected path of `g`.
* `TauCeti.vervaat g`: the Vervaat transform of `g`.
* `TauCeti.interpolate n f`: the linear interpolation on `[0, 1]` of `f 0, …, f n`.

## Main results

* `TauCeti.continuous_uncurry_cyclicShift`: the cyclic shift is jointly continuous in the path and
  the shift.
* `TauCeti.vervaat_nonneg_zero_one`: the Vervaat transform is a nonnegative path vanishing at `0`
  and `1`.
* `TauCeti.measurable_firstArgmin`, `TauCeti.measurable_vervaat`: the first minimum time and the
  Vervaat transform are Borel measurable on all of `C(I, ℝ)`.
* `TauCeti.tendsto_nhdsSet_setOf_forall_le`: approximate minimum times of paths converging to `f`
  converge to the set of minimum times of `f`.
* `TauCeti.tendsto_cyclicShift_vervaat`, `TauCeti.continuousAt_vervaat`: the Vervaat transform is
  continuous at every path `g` with `g 0 = g 1` whose minimum over `[0, 1)` is attained at a single
  time; more precisely, cyclic shifts of paths `h → g` at approximate minimum times converge to
  `vervaat g`.
* `TauCeti.interpolate_apply_of_mul_eq`: the interpolation takes the value `f k` at the grid
  point `k / n`.

The set of pairs `(f, s)` such that `s` is a minimum time of `f` is closed in `C(I, ℝ) × I`, and its
projections to `C(I, ℝ)` along the compact factor `I` are closed. This gives the measurability of
`firstArgmin`, since `firstArgmin f ≤ r` exactly when `f` has a minimum time in `[0, r]`, and the
convergence of approximate minimum times. The cyclic shift is jointly continuous because the
drift-corrected path extends to a continuous `1`-periodic function. At a path with a minimum at
`0 ≡ 1`, the first minimum times of nearby paths may lie near `0` or near `1`, but the cyclic shifts
by `0` and by `1` agree.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149.
-/

public section

noncomputable section

open Filter Set Topology unitInterval

namespace TauCeti

/-! ### The drift-corrected path -/

/-- `g` with its linear drift removed: `s ↦ g s - s (g 1 - g 0)`, equal at `0` and `1`. -/
def driftCorrected (g : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun s ↦ g s - (s : ℝ) * (g 1 - g 0), by fun_prop⟩

/-- The values of the drift-corrected path. -/
@[simp] theorem driftCorrected_apply (g : C(I, ℝ)) (s : I) :
    driftCorrected g s = g s - (s : ℝ) * (g 1 - g 0) := (rfl)

/-- The drift-corrected path starts at `g 0`. -/
theorem driftCorrected_apply_zero (g : C(I, ℝ)) : driftCorrected g 0 = g 0 := by
  simp

/-- The drift-corrected path ends at `g 0`. -/
theorem driftCorrected_apply_one (g : C(I, ℝ)) : driftCorrected g 1 = g 0 := by
  simp

/-- A path taking the same value at `0` and `1` is its own drift-corrected path. -/
theorem driftCorrected_of_apply_zero_eq_apply_one {g : C(I, ℝ)} (hg : g 0 = g 1) :
    driftCorrected g = g := by
  ext s
  simp [hg]

/-- Drift correction is continuous on `C(I, ℝ)`. -/
theorem continuous_driftCorrected : Continuous driftCorrected :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simp only [Function.uncurry_def, driftCorrected_apply]
    fun_prop

/-- On `I`, the drift-corrected path composed with the fractional part is the drift-corrected
path. -/
private theorem driftCorrected_projIcc_fract (g : C(I, ℝ)) (s : I) :
    driftCorrected g (projIcc 0 1 zero_le_one (Int.fract (s : ℝ))) = driftCorrected g s := by
  rcases (le_one s).lt_or_eq with hs | hs
  · rw [Int.fract_eq_self.2 ⟨nonneg s, hs⟩, projIcc_val]
  · have : s = 1 := Subtype.ext hs
    subst this
    rw [Set.Icc.coe_one, Int.fract_one, projIcc_left]
    exact (driftCorrected_apply_zero g).trans (driftCorrected_apply_one g).symm

/-- The `1`-periodic extension of the drift-corrected path is jointly continuous in the path and
the time. -/
private theorem continuous_driftCorrected_projIcc_fract :
    Continuous fun p : C(I, ℝ) × ℝ ↦
      driftCorrected p.1 (projIcc 0 1 zero_le_one (Int.fract p.2)) := by
  have hc : Continuous fun p : C(I, ℝ) × ℝ ↦ driftCorrected p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp ((continuous_driftCorrected.comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))
  refine ContinuousOn.comp_fract' (f := fun h x ↦ driftCorrected h (projIcc 0 1 zero_le_one x))
    hc.continuousOn fun h ↦ ?_
  rw [projIcc_left, projIcc_right]
  exact (driftCorrected_apply_zero h).trans (driftCorrected_apply_one h).symm

/-! ### The first minimum time -/

/-- The first time at which `f` attains its minimum. -/
def firstArgmin (f : C(I, ℝ)) : I :=
  sInf {s | ∀ t, f s ≤ f t}

/-- The pairs of a path, a tolerance `ε` and an `ε`-minimum time of the path form a closed set. -/
private theorem isClosed_setOf_forall_le_add :
    IsClosed {p : (C(I, ℝ) × ℝ) × I | ∀ t, p.1.1 p.2 ≤ p.1.1 t + p.1.2} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le (continuous_eval.comp
    (continuous_fst.fst.prodMk continuous_snd))
    ((continuous_eval.comp (continuous_fst.fst.prodMk continuous_const)).add continuous_fst.snd)

/-- The pairs of a path and a minimum time of the path form a closed set. -/
private theorem isClosed_setOf_forall_le :
    IsClosed {p : C(I, ℝ) × I | ∀ t, p.1 p.2 ≤ p.1 t} := by
  simpa using isClosed_setOf_forall_le_add.preimage
    (f := fun p : C(I, ℝ) × I ↦ ((p.1, (0 : ℝ)), p.2)) (by fun_prop)

/-- The minimum times of a path form a closed set. -/
theorem isClosed_setOf_forall_apply_le (f : C(I, ℝ)) : IsClosed {s | ∀ t, f s ≤ f t} :=
  isClosed_setOf_forall_le.preimage (f := fun s : I ↦ (f, s)) (by fun_prop)

/-- The first minimum time is a minimum time. -/
theorem apply_firstArgmin_le (f : C(I, ℝ)) (t : I) : f (firstArgmin f) ≤ f t := by
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  exact (isClosed_setOf_forall_apply_le f).csInf_mem ⟨s, fun t ↦ hs (mem_univ t)⟩
    (OrderBot.bddBelow _) t

/-- The first minimum time is at most every minimum time. -/
theorem firstArgmin_le {f : C(I, ℝ)} {s : I} (hs : ∀ t, f s ≤ f t) : firstArgmin f ≤ s :=
  csInf_le (OrderBot.bddBelow _) hs

/-- The first minimum time is a Borel function of the path: `firstArgmin f ≤ r` exactly when `f`
has a minimum time in `[0, r]`, and the set of such paths is closed. -/
theorem measurable_firstArgmin : Measurable firstArgmin := by
  refine measurable_of_Iic fun r ↦ IsClosed.measurableSet ?_
  have : firstArgmin ⁻¹' Iic r =
      Prod.fst '' ({p : C(I, ℝ) × I | ∀ t, p.1 p.2 ≤ p.1 t} ∩ {p | p.2 ≤ r}) := by
    ext f
    refine ⟨fun h ↦ ⟨(f, firstArgmin f), ⟨apply_firstArgmin_le f, h⟩, rfl⟩, ?_⟩
    rintro ⟨⟨f, s⟩, ⟨hs, hr⟩, rfl⟩
    exact (firstArgmin_le hs).trans hr
  rw [this]
  exact isClosedMap_fst_of_compactSpace _
    (isClosed_setOf_forall_le.inter (isClosed_le continuous_snd continuous_const))

/-- **Approximate minimum times converge to the minimum times.** If paths `h a` converge to `f`
and `u a` is an `ε a`-minimum time of `h a`, with `ε a → 0`, then `u a` converges to the set of
minimum times of `f`. -/
theorem tendsto_nhdsSet_setOf_forall_le {α : Type*} {l : Filter α} {h : α → C(I, ℝ)}
    {f : C(I, ℝ)} (hh : Tendsto h l (𝓝 f)) {ε : α → ℝ} (hε : Tendsto ε l (𝓝 0)) {u : α → I}
    (hu : ∀ a t, h a (u a) ≤ h a t + ε a) :
    Tendsto u l (𝓝ˢ {s | ∀ t, f s ≤ f t}) := by
  refine (hasBasis_nhdsSet _).tendsto_right_iff.2 fun V ⟨hV, hMV⟩ ↦ ?_
  -- The paths and tolerances admitting an approximate minimum time outside `V` form a closed set.
  set C := Prod.fst ''
    ({p : (C(I, ℝ) × ℝ) × I | ∀ t, p.1.1 p.2 ≤ p.1.1 t + p.1.2} ∩ {p | p.2 ∈ Vᶜ})
  have hC : IsClosed C := isClosedMap_fst_of_compactSpace _
    (isClosed_setOf_forall_le_add.inter (hV.isClosed_compl.preimage continuous_snd))
  have hf : (f, (0 : ℝ)) ∈ Cᶜ := by
    rintro ⟨⟨⟨f', e⟩, s⟩, ⟨hs, hsV⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hsV (hMV fun t ↦ by simpa using hs t)
  filter_upwards [(hh.prodMk_nhds hε).eventually (hC.isOpen_compl.mem_nhds hf)] with a ha
  by_contra hua
  exact ha ⟨((h a, ε a), u a), ⟨hu a, hua⟩, rfl⟩

/-! ### The cyclic shift and the Vervaat transform -/

/-- The values of the cyclic shift of `g` by `u`. -/
def cyclicShiftFun (g : C(I, ℝ)) (u t : I) : ℝ :=
  driftCorrected g (projIcc 0 1 zero_le_one (Int.fract ((u : ℝ) + t))) - driftCorrected g u

/-- The values of the cyclic shift are jointly continuous in the path, the shift and the time. -/
theorem continuous_uncurry_cyclicShiftFun :
    Continuous fun p : (C(I, ℝ) × I) × I ↦ cyclicShiftFun p.1.1 p.1.2 p.2 :=
  (continuous_driftCorrected_projIcc_fract.comp (continuous_fst.fst.prodMk
    ((continuous_subtypeVal.comp continuous_fst.snd).add
      (continuous_subtypeVal.comp continuous_snd)))).sub
    (continuous_eval.comp ((continuous_driftCorrected.comp continuous_fst.fst).prodMk
      continuous_fst.snd))

/-- The cyclic shift is continuous, because the drift-corrected path takes the same value at `0`
and `1`. -/
theorem continuous_cyclicShiftFun (g : C(I, ℝ)) (u : I) : Continuous (cyclicShiftFun g u) :=
  continuous_uncurry_cyclicShiftFun.comp (f := fun t : I ↦ ((g, u), t)) (by fun_prop)

/-- The cyclic shift `t ↦ ĝ({u + t}) - ĝ(u)` of the drift-corrected path `ĝ`. -/
def cyclicShift (g : C(I, ℝ)) (u : I) : C(I, ℝ) :=
  ⟨cyclicShiftFun g u, continuous_cyclicShiftFun g u⟩

/-- The values of the cyclic shift. -/
theorem cyclicShift_apply (g : C(I, ℝ)) (u t : I) :
    cyclicShift g u t =
      driftCorrected g (projIcc 0 1 zero_le_one (Int.fract ((u : ℝ) + t))) -
        driftCorrected g u := (rfl)

/-- The cyclic shift is jointly continuous in the path and the shift. -/
theorem continuous_uncurry_cyclicShift :
    Continuous fun p : C(I, ℝ) × I ↦ cyclicShift p.1 p.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_uncurry_cyclicShiftFun

/-- The cyclic shifts by `0` and by `1` agree. -/
theorem cyclicShift_one (g : C(I, ℝ)) : cyclicShift g 1 = cyclicShift g 0 := by
  ext t
  rw [cyclicShift_apply, cyclicShift_apply, Set.Icc.coe_one, Set.Icc.coe_zero, Int.fract_one_add,
    zero_add, driftCorrected_apply_one, driftCorrected_apply_zero]

/-- The cyclic shift starts at `0`. -/
theorem cyclicShift_apply_zero (g : C(I, ℝ)) (u : I) : cyclicShift g u 0 = 0 := by
  rw [cyclicShift_apply, Set.Icc.coe_zero, add_zero, driftCorrected_projIcc_fract, sub_self]

/-- The cyclic shift ends at `0`. -/
theorem cyclicShift_apply_one (g : C(I, ℝ)) (u : I) : cyclicShift g u 1 = 0 := by
  rw [cyclicShift_apply, Set.Icc.coe_one, Int.fract_add_one, driftCorrected_projIcc_fract, sub_self]

/-- **The continuous Vervaat transform**: the cyclic shift to the first minimum of the
drift-corrected path. -/
def vervaat (g : C(I, ℝ)) : C(I, ℝ) :=
  cyclicShift g (firstArgmin (driftCorrected g))

/-- The Vervaat transform is the cyclic shift to the first minimum of the drift-corrected path. -/
theorem vervaat_def (g : C(I, ℝ)) :
    vervaat g = cyclicShift g (firstArgmin (driftCorrected g)) := (rfl)

/-- The Vervaat transform is a nonnegative path vanishing at `0` and `1`. -/
theorem vervaat_nonneg_zero_one (g : C(I, ℝ)) :
    (∀ t, 0 ≤ vervaat g t) ∧ vervaat g 0 = 0 ∧ vervaat g 1 = 0 :=
  ⟨fun _ ↦ sub_nonneg.2 (apply_firstArgmin_le _ _), cyclicShift_apply_zero _ _,
    cyclicShift_apply_one _ _⟩

/-- The Vervaat transform is Borel measurable on all of `C(I, ℝ)`. -/
theorem measurable_vervaat : Measurable vervaat :=
  continuous_uncurry_cyclicShift.measurable.comp
    (measurable_id.prodMk (measurable_firstArgmin.comp continuous_driftCorrected.measurable))

/-- At a path with `g 0 = g 1` and a single minimum time in `[0, 1)`, the cyclic shifts by any
two minimum times agree. -/
private theorem cyclicShift_eq_of_forall_le {g : C(I, ℝ)} (hg : g 0 = g 1)
    (hmin : {s : I | (s : ℝ) < 1 ∧ ∀ t, g s ≤ g t}.Subsingleton) {s s' : I}
    (hs : ∀ t, g s ≤ g t) (hs' : ∀ t, g s' ≤ g t) : cyclicShift g s = cyclicShift g s' := by
  -- Every minimum time has a representative in `[0, 1)` with the same cyclic shift.
  have key (s : I) (hs : ∀ t, g s ≤ g t) :
      ∃ r ∈ {s : I | (s : ℝ) < 1 ∧ ∀ t, g s ≤ g t}, cyclicShift g s = cyclicShift g r := by
    by_cases h1 : (s : ℝ) < 1
    · exact ⟨s, ⟨h1, hs⟩, rfl⟩
    · have : s = 1 := Subtype.ext (le_antisymm (le_one s) (not_lt.1 h1))
      subst this
      exact ⟨0, ⟨zero_lt_one, hg ▸ hs⟩, cyclicShift_one g⟩
  obtain ⟨r, hr, hsr⟩ := key s hs
  obtain ⟨r', hr', hsr'⟩ := key s' hs'
  rw [hsr, hsr', hmin hr hr']

/-- **Continuity of the Vervaat transform, in the form of minimum times.** Let `g` take the same
value at `0` and `1` and attain its minimum over `[0, 1)` at a single time. If paths `h a`
converge to `g` and `u a` is an `ε a`-minimum time of the drift-corrected path of `h a`, with
`ε a → 0`, then the cyclic shifts of `h a` by `u a` converge to the Vervaat transform of `g`. -/
theorem tendsto_cyclicShift_vervaat {g : C(I, ℝ)} (hg : g 0 = g 1)
    (hmin : {s : I | (s : ℝ) < 1 ∧ ∀ t, g s ≤ g t}.Subsingleton) {α : Type*} {l : Filter α}
    {h : α → C(I, ℝ)} (hh : Tendsto h l (𝓝 g)) {ε : α → ℝ} (hε : Tendsto ε l (𝓝 0))
    {u : α → I} (hu : ∀ a t, driftCorrected (h a) (u a) ≤ driftCorrected (h a) t + ε a) :
    Tendsto (fun a ↦ cyclicShift (h a) (u a)) l (𝓝 (vervaat g)) := by
  have hdg := driftCorrected_of_apply_zero_eq_apply_one hg
  have hu' : Tendsto u l (𝓝ˢ {s | ∀ t, g s ≤ g t}) := by
    simpa only [hdg] using tendsto_nhdsSet_setOf_forall_le
      ((continuous_driftCorrected.tendsto g).comp hh) hε hu
  -- The cyclic shift is continuous and constant on `{g} × {minimum times of g}`.
  have hΨ : Tendsto (fun p : C(I, ℝ) × I ↦ cyclicShift p.1 p.2)
      (𝓝ˢ ({g} ×ˢ {s | ∀ t, g s ≤ g t})) (𝓝 (vervaat g)) := by
    refine continuous_uncurry_cyclicShift.tendsto_nhdsSet_nhds ?_
    rintro ⟨g', s⟩ ⟨rfl, hs⟩
    refine cyclicShift_eq_of_forall_le hg hmin hs fun t ↦ ?_
    simpa only [hdg] using apply_firstArgmin_le (driftCorrected g') t
  rw [isCompact_singleton.nhdsSet_prod_eq (isClosed_setOf_forall_apply_le g).isCompact,
    nhdsSet_singleton] at hΨ
  exact hΨ.comp (hh.prodMk hu')

/-- **Continuity of the Vervaat transform at paths with a unique minimum** (Vervaat, p. 144): at
every path `g` with `g 0 = g 1` that attains its minimum over `[0, 1)` at a single time. -/
theorem continuousAt_vervaat {g : C(I, ℝ)} (hg : g 0 = g 1)
    (hmin : {s : I | (s : ℝ) < 1 ∧ ∀ t, g s ≤ g t}.Subsingleton) : ContinuousAt vervaat g :=
  tendsto_cyclicShift_vervaat hg hmin tendsto_id tendsto_const_nhds
    (u := fun h ↦ firstArgmin (driftCorrected h)) fun h t ↦ by
      simpa using apply_firstArgmin_le (driftCorrected h) t

/-! ### Linear interpolation -/

/-- The linear interpolation on `[0, 1]` of `f 0, …, f n`, run at speed `n`. -/
def interpolate (n : ℕ) (f : ℕ → ℝ) : C(I, ℝ) where
  toFun s := ∑ k ∈ Finset.range (n + 1), f k * max 0 (1 - |(n : ℝ) * s - k|)
  continuous_toFun := continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- The values of the interpolation. -/
theorem interpolate_apply (n : ℕ) (f : ℕ → ℝ) (s : I) :
    interpolate n f s = ∑ k ∈ Finset.range (n + 1), f k * max 0 (1 - |(n : ℝ) * s - k|) := (rfl)

/-- The interpolation takes the value `f k` at the grid point `s = k / n`, stated as
`n * s = k` (for `n = 0`, at every `s`, with `k = 0`). -/
theorem interpolate_apply_of_mul_eq {n k : ℕ} (f : ℕ → ℝ) {s : I} (hs : (n : ℝ) * s = k) :
    interpolate n f s = f k := by
  have hk : k ≤ n := by
    have : (k : ℝ) ≤ n := hs ▸ mul_le_of_le_one_right n.cast_nonneg (le_one s)
    exact_mod_cast this
  rw [interpolate_apply, hs, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have : (1 : ℝ) ≤ |(k : ℝ) - j| := by
      have := Int.one_le_abs (sub_ne_zero.2 (show (k : ℤ) ≠ j by exact_mod_cast Ne.symm hjk))
      exact_mod_cast this
    simp [max_eq_left (sub_nonpos.2 this)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h

end TauCeti
