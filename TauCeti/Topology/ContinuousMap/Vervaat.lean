/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.ContinuousMap.Interpolate
public import TauCeti.Topology.ContinuousMap.Minimizers
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.UnitInterval

/-!
# The continuous Vervaat transform

For a continuous path `g : C(I, ℝ)` on the unit interval, the drift-corrected path
`ĝ = driftCorrected g`, `s ↦ g s - s (g 1 - g 0)`, takes the same value at `0` and `1`. Its cyclic
shift by `u ∈ I` is the path `t ↦ ĝ({u + t}) - ĝ(u)`, where `{x}` is the fractional part, and the
Vervaat transform `vervaat g` is the cyclic shift of `ĝ` to its first minimum time.

The operations on paths, and the lemmas whose first explicit argument is a path, are in the
namespace `ContinuousMap`, so that they can be used with dot notation (`g.vervaat`,
`g.cyclicShift u`); the other results are in `TauCeti`.

## Main definitions

* `ContinuousMap.driftCorrected g`: the path `g` with its linear drift removed.
* `ContinuousMap.firstArgmin f`: the first time at which `f` attains its minimum.
* `ContinuousMap.cyclicShift g u`: the cyclic shift by `u` of the drift-corrected path of `g`.
* `ContinuousMap.vervaat g`: the Vervaat transform of `g`.

## Main results

* `TauCeti.continuous_uncurry_cyclicShift`: the cyclic shift is jointly continuous in the path and
  the shift.
* `ContinuousMap.vervaat_nonneg`, `ContinuousMap.vervaat_apply_zero`,
  `ContinuousMap.vervaat_apply_one`, `ContinuousMap.vervaat_nonneg_zero_one`: the Vervaat transform
  is a nonnegative path vanishing at `0` and `1`.
* `ContinuousMap.cyclicShift_driftCorrected`, `ContinuousMap.vervaat_driftCorrected`: a path and
  its drift-corrected path have the same cyclic shifts and the same Vervaat transform.
* `TauCeti.vervaat_pos_of_unique_min`: the Vervaat transform is positive on `(0, 1)` when the
  drift-corrected path attains its minimum over `[0, 1)` at a single time.
* `ContinuousMap.cyclicShift_comp_symm`, `TauCeti.vervaat_comp_symm_of_unique_min`: the cyclic
  shift by `u` of the reversed path `s ↦ g (1 - s)` is the reversed cyclic shift of `g` by `1 - u`,
  and the Vervaat transform commutes with time reversal when the drift-corrected path attains its
  minimum over `[0, 1)` at a single time.
* `TauCeti.measurable_firstArgmin`, `TauCeti.measurable_vervaat`: the first minimum time and the
  Vervaat transform are Borel measurable on all of `C(I, ℝ)`.
* `TauCeti.tendsto_cyclicShift_vervaat`, `TauCeti.continuousAt_vervaat_of_unique_min`: the
  Vervaat transform is continuous at every path `g` whose drift-corrected path attains its minimum
  over `[0, 1)` at a single time; more precisely, cyclic shifts of paths `h → g` at approximate
  minimum times of the drift-corrected paths converge to `vervaat g`.
* `TauCeti.continuousAt_vervaat`: the case of a path `g` with `g 0 = g 1`, which is its own
  drift-corrected path.
* `TauCeti.driftCorrected_interpolate`, `TauCeti.natCast_mul_firstArgmin_interpolate`,
  `TauCeti.cyclicShift_interpolate`, `TauCeti.vervaat_interpolate`: for the linear interpolation
  of a finite sequence, the drift correction, the first minimum time, the cyclic shift by a grid
  point and the Vervaat transform are computed on the sequence.

The set of pairs `(f, s)` such that `s` is a minimum time of `f` is closed in `C(I, ℝ) × I`
(`TauCeti.isClosed_setOf_forall_le`), and its projections to `C(I, ℝ)` along the compact
factor `I` are closed. This gives the measurability of `firstArgmin`, since `firstArgmin f ≤ r`
exactly when `f` has a minimum time in `[0, r]` (`TauCeti.firstArgmin_le_iff`). Approximate minimum
times converge by `Filter.Tendsto.nhdsSet_setOf_forall_le`. The cyclic shift is jointly
continuous because the drift-corrected path extends to a continuous `1`-periodic function. At a
path with a minimum at `0 ≡ 1`, the first minimum times of nearby paths may lie near `0` or near
`1`, but the cyclic shifts by `0` and by `1` agree.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149.
-/

public section

noncomputable section

open Filter Set Topology unitInterval ContinuousMap TauCeti

namespace ContinuousMap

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

/-- The drift-corrected path takes the same value at `1` and at `0`. -/
theorem driftCorrected_apply_one_eq_apply_zero (g : C(I, ℝ)) :
    driftCorrected g 1 = driftCorrected g 0 := by
  simp

/-- The drift-corrected path of the reversed path `s ↦ g (1 - s)` is the reversed drift-corrected
path, up to the constant `g 1 - g 0`. -/
theorem driftCorrected_comp_symm_apply (g : C(I, ℝ)) (s : I) :
    driftCorrected (g.comp ⟨σ, continuous_symm⟩) s = driftCorrected g (σ s) + (g 1 - g 0) := by
  simp only [driftCorrected_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk σ, symm_zero,
    symm_one, coe_symm_eq]
  ring

/-- On `I`, the drift-corrected path composed with the fractional part is the drift-corrected
path. The point `x = s` is a separate argument, so that `s` can be found from the right side. -/
private theorem driftCorrected_projIcc_fract (g : C(I, ℝ)) (s : I) {x : ℝ} (hx : (s : ℝ) = x) :
    driftCorrected g (projIcc 0 1 zero_le_one (Int.fract x)) = driftCorrected g s := by
  subst hx
  rcases (le_one s).lt_or_eq with hs | hs
  · rw [Int.fract_eq_self.2 ⟨nonneg s, hs⟩, projIcc_val]
  · have : s = 1 := Subtype.ext hs
    subst this
    rw [Set.Icc.coe_one, Int.fract_one, projIcc_left]
    exact (driftCorrected_apply_one_eq_apply_zero g).symm

end ContinuousMap

namespace TauCeti

/-- A path taking the same value at `0` and `1` is its own drift-corrected path. -/
@[simp] theorem driftCorrected_eq_self_of_apply_zero_eq_apply_one {g : C(I, ℝ)} (hg : g 0 = g 1) :
    driftCorrected g = g := by
  ext s
  simp [hg]

/-- Drift correction is continuous on `C(I, ℝ)`. -/
theorem continuous_driftCorrected : Continuous driftCorrected :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simp only [Function.uncurry_def, driftCorrected_apply]
    fun_prop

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
  exact (driftCorrected_apply_one_eq_apply_zero h).symm

end TauCeti

/-! ### The first minimum time -/

namespace ContinuousMap

/-- The first time at which `f` attains its minimum. -/
def firstArgmin (f : C(I, ℝ)) : I :=
  sInf {s | ∀ t, f s ≤ f t}

/-- The first minimum time is a minimum time. -/
theorem apply_firstArgmin_le (f : C(I, ℝ)) (t : I) : f (firstArgmin f) ≤ f t := by
  obtain ⟨s, -, hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
  exact f.continuous.isClosed_setOf_forall_apply_le.csInf_mem ⟨s, fun t ↦ hs (mem_univ t)⟩
    (OrderBot.bddBelow _) t

/-- The value at the first minimum time is the infimum of the path. -/
theorem apply_firstArgmin_eq_iInf (f : C(I, ℝ)) : f (firstArgmin f) = ⨅ t, f t :=
  (IsLeast.csInf_eq ⟨mem_range_self _, forall_mem_range.2 f.apply_firstArgmin_le⟩).symm

end ContinuousMap

namespace TauCeti

/-- The first minimum time is at most every minimum time. -/
theorem firstArgmin_le {f : C(I, ℝ)} {s : I} (hs : ∀ t, f s ≤ f t) : firstArgmin f ≤ s :=
  csInf_le (OrderBot.bddBelow _) hs

/-- The first minimum time is at most `r` exactly when the path has a minimum time in `[0, r]`. -/
theorem firstArgmin_le_iff {f : C(I, ℝ)} {r : I} :
    firstArgmin f ≤ r ↔ ∃ s ≤ r, ∀ t, f s ≤ f t :=
  ⟨fun h ↦ ⟨firstArgmin f, h, apply_firstArgmin_le f⟩,
    fun ⟨_, hr, hs⟩ ↦ (firstArgmin_le hs).trans hr⟩

/-- The first minimum time of a path which does not end below its starting value is before `1`. The
hypothesis is needed: the first minimum time of `t ↦ -t` is `1`. -/
theorem firstArgmin_lt_one {f : C(I, ℝ)} (h : f 0 ≤ f 1) : firstArgmin f < 1 := by
  refine lt_of_le_of_ne le_one' fun h1 ↦ zero_ne_one (α := I) ?_
  have h0 : firstArgmin f ≤ 0 :=
    firstArgmin_le fun t ↦ h.trans (h1 ▸ apply_firstArgmin_le f t)
  exact (h1 ▸ h0).antisymm' nonneg'

/-- The first minimum time is a Borel function of the path: `firstArgmin f ≤ r` exactly when `f`
has a minimum time in `[0, r]`, and the set of such paths is closed. -/
theorem measurable_firstArgmin : Measurable firstArgmin := by
  refine measurable_of_Iic fun r ↦ IsClosed.measurableSet ?_
  have : firstArgmin ⁻¹' Iic r =
      Prod.fst '' ({p : C(I, ℝ) × I | ∀ t, p.1 p.2 ≤ p.1 t} ∩ {p | p.2 ≤ r}) := by
    ext f
    simp only [mem_preimage, mem_Iic, firstArgmin_le_iff]
    exact ⟨fun ⟨s, hr, hs⟩ ↦ ⟨(f, s), ⟨hs, hr⟩, rfl⟩,
      fun ⟨⟨_, s⟩, ⟨hs, hr⟩, he⟩ ↦ he ▸ ⟨s, hr, hs⟩⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _
    (isClosed_setOf_forall_le.inter (isClosed_le continuous_snd continuous_const))

end TauCeti

/-! ### The cyclic shift and the Vervaat transform -/

namespace ContinuousMap

/-- The first minimum time of the drift-corrected path is before `1`. -/
theorem firstArgmin_driftCorrected_lt_one (g : C(I, ℝ)) : firstArgmin (driftCorrected g) < 1 :=
  firstArgmin_lt_one (driftCorrected_apply_one_eq_apply_zero g).ge

/-- The values of the cyclic shift of `g` by `u`. -/
def cyclicShiftFun (g : C(I, ℝ)) (u t : I) : ℝ :=
  driftCorrected g (projIcc 0 1 zero_le_one (Int.fract ((u : ℝ) + t))) - driftCorrected g u

/-- The values of the cyclic shift of `g` by `u`, in terms of the drift-corrected path. -/
theorem cyclicShiftFun_apply (g : C(I, ℝ)) (u t : I) :
    cyclicShiftFun g u t =
      driftCorrected g (projIcc 0 1 zero_le_one (Int.fract ((u : ℝ) + t))) -
        driftCorrected g u := (rfl)

end ContinuousMap

namespace TauCeti

/-- The values of the cyclic shift are jointly continuous in the path, the shift and the time. -/
theorem continuous_uncurry_cyclicShiftFun :
    Continuous fun p : (C(I, ℝ) × I) × I ↦ cyclicShiftFun p.1.1 p.1.2 p.2 :=
  (continuous_driftCorrected_projIcc_fract.comp (continuous_fst.fst.prodMk
    ((continuous_subtypeVal.comp continuous_fst.snd).add
      (continuous_subtypeVal.comp continuous_snd)))).sub
    (continuous_eval.comp ((continuous_driftCorrected.comp continuous_fst.fst).prodMk
      continuous_fst.snd))

end TauCeti

namespace ContinuousMap

/-- The cyclic shift is continuous, because the drift-corrected path takes the same value at `0`
and `1`. -/
theorem continuous_cyclicShiftFun (g : C(I, ℝ)) (u : I) : Continuous (cyclicShiftFun g u) :=
  continuous_uncurry_cyclicShiftFun.comp (f := fun t : I ↦ ((g, u), t)) (by fun_prop)

/-- The cyclic shift `t ↦ ĝ({u + t}) - ĝ(u)` of the drift-corrected path `ĝ`. -/
def cyclicShift (g : C(I, ℝ)) (u : I) : C(I, ℝ) :=
  ⟨cyclicShiftFun g u, continuous_cyclicShiftFun g u⟩

/-- The cyclic shift, as a function, is `cyclicShiftFun`. -/
theorem coe_cyclicShift (g : C(I, ℝ)) (u : I) : ⇑(cyclicShift g u) = cyclicShiftFun g u := (rfl)

/-- The values of the cyclic shift. -/
theorem cyclicShift_apply (g : C(I, ℝ)) (u t : I) :
    cyclicShift g u t =
      driftCorrected g (projIcc 0 1 zero_le_one (Int.fract ((u : ℝ) + t))) -
        driftCorrected g u := (rfl)

/-- Up to the time `1 - u` of wrapping around, the shifted path samples the drift-corrected path
at `u + t`. -/
theorem cyclicShift_apply_of_add_le_one (g : C(I, ℝ)) {u t : I} (h : (u : ℝ) + t ≤ 1) :
    cyclicShift g u t =
      driftCorrected g ⟨(u : ℝ) + t, add_nonneg (nonneg u) (nonneg t), h⟩ -
        driftCorrected g u := by
  rw [cyclicShift_apply]
  congr 1
  exact driftCorrected_projIcc_fract g _ rfl

/-- From the time `1 - u` of wrapping around on, the shifted path samples the drift-corrected path
at `u + t - 1`. -/
theorem cyclicShift_apply_of_one_le_add (g : C(I, ℝ)) {u t : I} (h : 1 ≤ (u : ℝ) + t) :
    cyclicShift g u t =
      driftCorrected g ⟨(u : ℝ) + t - 1, sub_nonneg.mpr h,
        sub_le_iff_le_add.mpr (add_le_add (le_one u) (le_one t))⟩ - driftCorrected g u := by
  rw [cyclicShift_apply, ← Int.fract_sub_one]
  congr 1
  exact driftCorrected_projIcc_fract g _ rfl

/-- The cyclic shifts by `0` and by `1` agree. -/
@[simp] theorem cyclicShift_one (g : C(I, ℝ)) : cyclicShift g 1 = cyclicShift g 0 := by
  ext t
  simp [cyclicShift_apply, Int.fract_one_add]

/-- The cyclic shift starts at `0`. -/
@[simp] theorem cyclicShift_apply_zero (g : C(I, ℝ)) (u : I) : cyclicShift g u 0 = 0 := by
  rw [cyclicShift_apply, Set.Icc.coe_zero, add_zero, driftCorrected_projIcc_fract g u rfl,
    sub_self]

/-- The cyclic shift ends at `0`. -/
@[simp] theorem cyclicShift_apply_one (g : C(I, ℝ)) (u : I) : cyclicShift g u 1 = 0 := by
  rw [cyclicShift_apply, Set.Icc.coe_one, Int.fract_add_one,
    driftCorrected_projIcc_fract g u rfl, sub_self]

/-- A path and its drift-corrected path have the same cyclic shifts. -/
@[simp] theorem cyclicShift_driftCorrected (g : C(I, ℝ)) (u : I) :
    cyclicShift (driftCorrected g) u = cyclicShift g u := by
  ext t
  simp [cyclicShift_apply]

/-- Time reversal exchanges the cyclic shifts by `u` and by `1 - u`: the cyclic shift by `u` of the
reversed path `s ↦ g (1 - s)` is the reversed cyclic shift of `g` by `1 - u`. -/
theorem cyclicShift_comp_symm (g : C(I, ℝ)) (u : I) :
    cyclicShift (g.comp ⟨σ, continuous_symm⟩) u =
      (cyclicShift g (σ u)).comp ⟨σ, continuous_symm⟩ := by
  ext t
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_mk σ]
  have hadd : (σ u : ℝ) + σ t = 2 - (u + t) := by
    rw [coe_symm_eq, coe_symm_eq]
    ring
  -- One of the two shifted paths wraps around exactly when the other one does not.
  rcases le_total ((u : ℝ) + t) 1 with h | h
  on_goal 1 =>
    rw [cyclicShift_apply_of_add_le_one _ h, cyclicShift_apply_of_one_le_add g (by linarith)]
  on_goal 2 =>
    rw [cyclicShift_apply_of_one_le_add _ h, cyclicShift_apply_of_add_le_one g (by linarith)]
  all_goals
    rw [driftCorrected_comp_symm_apply, driftCorrected_comp_symm_apply, add_sub_add_right_eq_sub]
    congr 2
    ext
    simp only [coe_symm_eq]
    ring

/-- **The continuous Vervaat transform**: the cyclic shift to the first minimum of the
drift-corrected path. -/
def vervaat (g : C(I, ℝ)) : C(I, ℝ) :=
  cyclicShift g (firstArgmin (driftCorrected g))

/-- The Vervaat transform is the cyclic shift to the first minimum of the drift-corrected path. -/
theorem vervaat_def (g : C(I, ℝ)) :
    vervaat g = cyclicShift g (firstArgmin (driftCorrected g)) := (rfl)

/-- The Vervaat transform is nonnegative. -/
theorem vervaat_nonneg (g : C(I, ℝ)) (t : I) : 0 ≤ vervaat g t := by
  rw [vervaat_def, cyclicShift_apply]
  exact sub_nonneg.2 (apply_firstArgmin_le _ _)

/-- The Vervaat transform starts at `0`. -/
@[simp] theorem vervaat_apply_zero (g : C(I, ℝ)) : vervaat g 0 = 0 := by
  rw [vervaat_def, cyclicShift_apply_zero]

/-- The Vervaat transform ends at `0`. -/
@[simp] theorem vervaat_apply_one (g : C(I, ℝ)) : vervaat g 1 = 0 := by
  rw [vervaat_def, cyclicShift_apply_one]

/-- The Vervaat transform is a nonnegative path vanishing at `0` and `1`. -/
theorem vervaat_nonneg_zero_one (g : C(I, ℝ)) :
    (∀ t, 0 ≤ vervaat g t) ∧ vervaat g 0 = 0 ∧ vervaat g 1 = 0 :=
  ⟨vervaat_nonneg g, vervaat_apply_zero g, vervaat_apply_one g⟩

/-- A path and its drift-corrected path have the same Vervaat transform. -/
@[simp] theorem vervaat_driftCorrected (g : C(I, ℝ)) : vervaat (driftCorrected g) = vervaat g := by
  simp [vervaat_def]

end ContinuousMap

namespace TauCeti

/-- The cyclic shift is jointly continuous in the path and the shift. -/
theorem continuous_uncurry_cyclicShift :
    Continuous fun p : C(I, ℝ) × I ↦ cyclicShift p.1 p.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simpa only [Function.uncurry_def, coe_cyclicShift] using continuous_uncurry_cyclicShiftFun

/-- The Vervaat transform is Borel measurable on all of `C(I, ℝ)`. -/
theorem measurable_vervaat : Measurable vervaat := by
  have hv : vervaat = fun g ↦ cyclicShift g (firstArgmin (driftCorrected g)) := funext vervaat_def
  rw [hv]
  exact continuous_uncurry_cyclicShift.measurable.comp
    (measurable_id.prodMk (measurable_firstArgmin.comp continuous_driftCorrected.measurable))

/-- If the drift-corrected path of `g` has a single minimum time in `[0, 1)`, then the cyclic
shifts of `g` by any two minimum times of the drift-corrected path agree. -/
private theorem cyclicShift_eq_of_forall_le {g : C(I, ℝ)}
    (hmin : {s : I | (s : ℝ) < 1 ∧
      ∀ t, driftCorrected g s ≤ driftCorrected g t}.Subsingleton) {s s' : I}
    (hs : ∀ t, driftCorrected g s ≤ driftCorrected g t)
    (hs' : ∀ t, driftCorrected g s' ≤ driftCorrected g t) :
    cyclicShift g s = cyclicShift g s' := by
  -- Every minimum time has a representative in `[0, 1)` with the same cyclic shift.
  have key (s : I) (hs : ∀ t, driftCorrected g s ≤ driftCorrected g t) :
      ∃ r ∈ {s : I | (s : ℝ) < 1 ∧ ∀ t, driftCorrected g s ≤ driftCorrected g t},
        cyclicShift g s = cyclicShift g r := by
    by_cases h1 : (s : ℝ) < 1
    · exact ⟨s, ⟨h1, hs⟩, rfl⟩
    · have : s = 1 := Subtype.ext (le_antisymm (le_one s) (not_lt.1 h1))
      subst this
      exact ⟨0, ⟨zero_lt_one, driftCorrected_apply_one_eq_apply_zero g ▸ hs⟩, cyclicShift_one g⟩
  obtain ⟨r, hr, hsr⟩ := key s hs
  obtain ⟨r', hr', hsr'⟩ := key s' hs'
  rw [hsr, hsr', hmin hr hr']

/-- **The Vervaat transform commutes with time reversal at paths whose drift-corrected path has a
unique minimum**: if the drift-corrected path of `g` attains its minimum over `[0, 1)` at a single
time, then the Vervaat transform of the reversed path `s ↦ g (1 - s)` is the reversed Vervaat
transform of `g`. The hypothesis cannot be dropped: with several minimum times, `vervaat` starts
from the first one, and time reversal exchanges the first one and the last one. -/
theorem vervaat_comp_symm_of_unique_min {g : C(I, ℝ)}
    (hmin : {s : I | (s : ℝ) < 1 ∧
      ∀ t, driftCorrected g s ≤ driftCorrected g t}.Subsingleton) :
    vervaat (g.comp ⟨σ, continuous_symm⟩) = (vervaat g).comp ⟨σ, continuous_symm⟩ := by
  have hu := apply_firstArgmin_le (driftCorrected (g.comp ⟨σ, continuous_symm⟩))
  simp only [driftCorrected_comp_symm_apply, add_le_add_iff_right] at hu
  rw [vervaat_def, cyclicShift_comp_symm, vervaat_def, cyclicShift_eq_of_forall_le hmin
    (fun t ↦ symm_symm t ▸ hu (σ t)) (apply_firstArgmin_le _)]

/-- **Continuity of the Vervaat transform, in the form of minimum times.** Let the drift-corrected
path of `g` attain its minimum over `[0, 1)` at a single time. If paths `h a` converge to `g` and
`u a` is an `ε a`-minimum time of the drift-corrected path of `h a`, with `ε a → 0`, then the
cyclic shifts of `h a` by `u a` converge to the Vervaat transform of `g`. -/
theorem tendsto_cyclicShift_vervaat {g : C(I, ℝ)}
    (hmin : {s : I | (s : ℝ) < 1 ∧
      ∀ t, driftCorrected g s ≤ driftCorrected g t}.Subsingleton) {α : Type*} {l : Filter α}
    {h : α → C(I, ℝ)} (hh : Tendsto h l (𝓝 g)) {ε : α → ℝ} (hε : Tendsto ε l (𝓝 0))
    {u : α → I} (hu : ∀ a t, driftCorrected (h a) (u a) ≤ driftCorrected (h a) t + ε a) :
    Tendsto (fun a ↦ cyclicShift (h a) (u a)) l (𝓝 (vervaat g)) := by
  have hu' : Tendsto u l (𝓝ˢ {s | ∀ t, driftCorrected g s ≤ driftCorrected g t}) :=
    ((continuous_driftCorrected.tendsto g).comp hh).nhdsSet_setOf_forall_le hε hu
  -- The cyclic shift is continuous and constant on `{g} × {minimum times of ĝ}`.
  have hΨ : Tendsto (fun p : C(I, ℝ) × I ↦ cyclicShift p.1 p.2)
      (𝓝ˢ ({g} ×ˢ {s | ∀ t, driftCorrected g s ≤ driftCorrected g t})) (𝓝 (vervaat g)) := by
    refine continuous_uncurry_cyclicShift.tendsto_nhdsSet_nhds ?_
    rintro ⟨g', s⟩ ⟨rfl, hs⟩
    rw [vervaat_def]
    exact cyclicShift_eq_of_forall_le hmin hs (apply_firstArgmin_le (driftCorrected g'))
  rw [isCompact_singleton.nhdsSet_prod_eq
    (driftCorrected g).continuous.isClosed_setOf_forall_apply_le.isCompact,
    nhdsSet_singleton] at hΨ
  exact hΨ.comp (hh.prodMk hu')

/-- If the drift-corrected path of `g` attains its minimum over `[0, 1)` at a single time, then the
Vervaat transform of `g` is positive on `(0, 1)`. -/
theorem vervaat_pos_of_unique_min {g : C(I, ℝ)}
    (hmin : {s : I | (s : ℝ) < 1 ∧
      ∀ t, driftCorrected g s ≤ driftCorrected g t}.Subsingleton) {t : I} (h0 : 0 < t)
    (h1 : t < 1) : 0 < vervaat g t := by
  have hu1 : (firstArgmin (driftCorrected g) : ℝ) < 1 :=
    coe_lt_one.2 (firstArgmin_driftCorrected_lt_one g)
  have hle := apply_firstArgmin_le (driftCorrected g)
  have hne (x : I) (hx : (x : ℝ) < 1) (hxu : x ≠ firstArgmin (driftCorrected g)) :
      driftCorrected g (firstArgmin (driftCorrected g)) < driftCorrected g x :=
    (hle x).lt_of_ne fun h ↦ hxu (hmin ⟨hx, fun t ↦ h ▸ hle t⟩ ⟨hu1, hle⟩)
  have h0' : (0 : ℝ) < t := coe_pos.2 h0
  have h1' : (t : ℝ) < 1 := coe_lt_one.2 h1
  rw [vervaat_def]
  rcases lt_or_ge ((firstArgmin (driftCorrected g) : ℝ) + t) 1 with h | h
  · rw [cyclicShift_apply_of_add_le_one g h.le, sub_pos]
    exact hne _ h (by simp [Subtype.ext_iff, h0'.ne'])
  · rw [cyclicShift_apply_of_one_le_add g h, sub_pos]
    exact hne _ (by simp only; linarith) fun h ↦ by
      have := congrArg Subtype.val h
      simp only at this
      linarith

/-- **Continuity of the Vervaat transform at paths whose drift-corrected path has a unique
minimum**: at every path `g` whose drift-corrected path attains its minimum over `[0, 1)` at a
single time. -/
theorem continuousAt_vervaat_of_unique_min {g : C(I, ℝ)}
    (hmin : {s : I | (s : ℝ) < 1 ∧
      ∀ t, driftCorrected g s ≤ driftCorrected g t}.Subsingleton) : ContinuousAt vervaat g :=
  (tendsto_cyclicShift_vervaat hmin tendsto_id tendsto_const_nhds
    (u := fun h ↦ firstArgmin (driftCorrected h)) fun h t ↦ by
      simpa using apply_firstArgmin_le (driftCorrected h) t).congr fun h ↦ (vervaat_def h).symm

/-- **Continuity of the Vervaat transform at loops with a unique minimum** (Vervaat, p. 144): at
every path `g` with `g 0 = g 1` that attains its minimum over `[0, 1)` at a single time. -/
theorem continuousAt_vervaat {g : C(I, ℝ)} (hg : g 0 = g 1)
    (hmin : {s : I | (s : ℝ) < 1 ∧ ∀ t, g s ≤ g t}.Subsingleton) : ContinuousAt vervaat g :=
  continuousAt_vervaat_of_unique_min <| by
    rwa [driftCorrected_eq_self_of_apply_zero_eq_apply_one hg]

/-! ### Interpolated paths -/

/-- The drift-corrected path of the interpolation of `f 0, …, f n` is the interpolation of the
sequence `f` with its linear drift removed. -/
theorem driftCorrected_interpolate (n : ℕ) (f : ℕ → ℝ) :
    driftCorrected (interpolate n f) =
      interpolate n fun k ↦ f k - (k : ℝ) / n * (f n - f 0) := by
  ext s
  rw [driftCorrected_apply, interpolate_apply_zero, interpolate_apply_one]
  simp only [interpolate_apply_eq_linearInterpolate, linearInterpolate_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · push_cast
    field_simp
    ring

/-- On each grid interval, the drift-corrected path of an interpolation is affine. -/
private theorem driftCorrected_interpolate_apply_of_mem_Icc {n k : ℕ} (f : ℕ → ℝ) {s : I}
    (hs : (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1)) :
    driftCorrected (interpolate n f) s =
      f k + ((n : ℝ) * s - k) * (f (k + 1) - f k) - s * (f n - f 0) := by
  rw [driftCorrected_apply, interpolate_apply_zero, interpolate_apply_one,
    interpolate_apply_of_mem_Icc f hs]

/-- If the first minimum of `f 0, …, f n` is `f m`, then the interpolation at speed `n` first
attains its minimum at the grid point `m / n`, stated as `n * firstArgmin _ = m` (for `n = 0`,
both sides are `0`). -/
theorem natCast_mul_firstArgmin_interpolate {n m : ℕ} {f : ℕ → ℝ} (hm : m ≤ n)
    (hlt : ∀ k < m, f m < f k) (hle : ∀ k, m ≤ k → k ≤ n → f m ≤ f k) :
    (n : ℝ) * firstArgmin (interpolate n f) = m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.1 hm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let u : I := ⟨m / n, by positivity, (div_le_one hn').2 (by exact_mod_cast hm)⟩
  have hu : (n : ℝ) * u = m := mul_div_cancel₀ _ hn'.ne'
  have hfu : interpolate n f u = f m := interpolate_apply_of_mul_eq f hu
  have hle' (k : ℕ) (hk : k ≤ n) : f m ≤ f k :=
    (lt_or_ge k m).elim (fun h ↦ (hlt k h).le) fun h ↦ hle k h hk
  have hmin (s : I) : f m ≤ interpolate n f s := by
    simpa using ContinuousMap.le_def.1 (interpolate_mono hle') s
  -- Before `u`, the interpolation is a barycentre of `f k > f m` and `f (k + 1) ≥ f m`, with a
  -- positive weight on `f k`.
  have hstrict (s : I) (hs : s < u) : f m < interpolate n f s := by
    have hs' : (n : ℝ) * s < m := hu ▸ mul_lt_mul_of_pos_left hs hn'
    obtain ⟨h₀, h₁⟩ := natCast_mul_mem_Ico_floor n s
    rw [interpolate_apply_of_mem_Icc f ⟨h₀, h₁.le⟩]
    have hk : ⌊(n : ℝ) * s⌋₊ < m := by exact_mod_cast h₀.trans_lt hs'
    nlinarith [hlt _ hk, hle' _ (hk.trans_le hm)]
  have : firstArgmin (interpolate n f) = u := by
    refine le_antisymm (firstArgmin_le fun t ↦ hfu.trans_le (hmin t)) (not_lt.1 fun h ↦ ?_)
    exact (hstrict _ h).not_ge (hfu ▸ apply_firstArgmin_le _ u)
  rw [this, hu]

/-- The cyclic shift by a grid point `u = m / n`, stated as `n * u = m` (for `n = 0`, every `u`,
with `m = 0`), of the interpolation of `f 0, …, f n` is the drift-corrected path of the
interpolation of the rotated sequence: this sequence starts at `0` and has the increments
`f (m + 1) - f m, …, f n - f (n - 1), f 1 - f 0, …, f m - f (m - 1)`. -/
theorem cyclicShift_interpolate {n m : ℕ} (f : ℕ → ℝ) {u : I} (hu : (n : ℝ) * u = m) :
    cyclicShift (interpolate n f) u =
      driftCorrected (interpolate n fun k ↦
        (if m + k ≤ n then f (m + k) else f (m + k - n) + (f n - f 0)) - f m) := by
  have hm : m ≤ n :=
    Nat.cast_le.1 (hu.symm.trans_le (mul_le_of_le_one_right n.cast_nonneg (le_one u)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext s
    simp [cyclicShift_apply]
  set F : ℕ → ℝ := fun k ↦
    (if m + k ≤ n then f (m + k) else f (m + k - n) + (f n - f 0)) - f m with hF
  have hF₀ : F 0 = 0 := by simp [hF, hm]
  -- From the wrap `m + k = n` on, where both branches agree, `F` is given by the second one.
  have hF_wrap {k : ℕ} (hk : n ≤ m + k) : F k = f (m + k - n) + (f n - f 0) - f m := by
    rcases hk.eq_or_lt with h | h
    · simp [hF, ← h]
    · simp [hF, h.not_ge]
  have hFn : F n = f n - f 0 := by rw [hF_wrap (by omega), Nat.add_sub_cancel]; ring
  ext s
  obtain ⟨k, hs⟩ : ∃ k : ℕ, (n : ℝ) * s ∈ Icc (k : ℝ) (k + 1) :=
    ⟨_, Ico_subset_Icc_self (natCast_mul_mem_Ico_floor n s)⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfu : driftCorrected (interpolate n f) u = f m - u * (f n - f 0) := by
    simp [interpolate_apply_of_mul_eq f hu]
  rw [driftCorrected_interpolate_apply_of_mem_Icc F hs, hF₀, hFn]
  rcases lt_or_ge (m + k) n with hk | hk
  · have hle : (u : ℝ) + s ≤ 1 := by
      have : (m + k + 1 : ℝ) ≤ n := by exact_mod_cast hk
      exact le_of_mul_le_mul_left (by linarith [hs.2]) hn'
    have hF₁ : F k = f (m + k) - f m := by simp [hF, hk.le]
    have hF₂ : F (k + 1) = f (m + k + 1) - f m := by simp [hF, ← add_assoc, Nat.succ_le_of_lt hk]
    rw [cyclicShift_apply_of_add_le_one _ hle, hfu, hF₁, hF₂,
      driftCorrected_interpolate_apply_of_mem_Icc (k := m + k)]
    all_goals push_cast
    · linear_combination (f (m + k + 1) - f (m + k)) * hu
    · constructor <;> linarith [hs.1, hs.2]
  · have hge : (n : ℝ) ≤ m + k := by exact_mod_cast hk
    have hle : 1 ≤ (u : ℝ) + s := le_of_mul_le_mul_left (by linarith [hs.1]) hn'
    have hcast : ((m + k - n : ℕ) : ℝ) = m + k - n := by push_cast [Nat.cast_sub hk]; ring
    have hF₂ : F (k + 1) = f (m + k - n + 1) + (f n - f 0) - f m := by
      rw [hF_wrap (by omega), ← add_assoc, Nat.sub_add_comm hk]
    rw [cyclicShift_apply_of_one_le_add _ hle, hfu, hF_wrap hk, hF₂,
      driftCorrected_interpolate_apply_of_mem_Icc (k := m + k - n)]
    all_goals rw [hcast]
    · linear_combination (f (m + k - n + 1) - f (m + k - n)) * hu
    · constructor <;> linarith [hs.1, hs.2]

/-- If the sequence `f 0, …, f n` with its linear drift removed has its first minimum at the index
`m`, then the Vervaat transform of the interpolation of `f 0, …, f n` is the drift-corrected path of
the interpolation of the sequence rotated by `m`. -/
theorem vervaat_interpolate {n m : ℕ} {f : ℕ → ℝ} (hm : m ≤ n)
    (hlt : ∀ k < m, f m - (m : ℝ) / n * (f n - f 0) < f k - (k : ℝ) / n * (f n - f 0))
    (hle : ∀ k, m ≤ k → k ≤ n →
      f m - (m : ℝ) / n * (f n - f 0) ≤ f k - (k : ℝ) / n * (f n - f 0)) :
    vervaat (interpolate n f) =
      driftCorrected (interpolate n fun k ↦
        (if m + k ≤ n then f (m + k) else f (m + k - n) + (f n - f 0)) - f m) := by
  rw [vervaat_def]
  refine cyclicShift_interpolate f ?_
  rw [driftCorrected_interpolate]
  exact natCast_mul_firstArgmin_interpolate hm hlt hle

end TauCeti
