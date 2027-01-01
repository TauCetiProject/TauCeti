/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Stream.Init
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Homotopy.Contractible

/-!
# The nonzero sequences form a contractible space

For a nontrivial topological vector space `W`, the space of nonzero sequences `ℕ → W`, with the
product topology, is contractible: it is deformed by straight lines first onto the sequences
beginning with `0`, by the shift, and then to a single sequence. So it is a contractible space on
which `v ↦ -v` acts without fixed points, a model of the infinite sphere.

## Main results

* `TauCeti.contractibleSpace_sequence_ne_zero`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 1B.3, for the contractibility of the infinite sphere by the shift.
-/

public section

noncomputable section

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The shift `(v₀, v₁, …) ↦ (0, v₀, v₁, …)`. -/
private abbrev shiftSequence (v : ℕ → W) : ℕ → W := Stream'.cons 0 v

omit [Module ℝ W] in
private theorem shiftSequence_ne_zero {v : ℕ → W} (hv : v ≠ 0) : shiftSequence v ≠ 0 := fun h ↦
  hv ((Stream'.tail_cons (0 : W) v).symm.trans (congrArg Stream'.tail h))

private theorem segment_shiftSequence_ne_zero {v : ℕ → W} (hv : v ≠ 0) (t : ℝ) :
    (1 - t) • v + t • shiftSequence v ≠ 0 := by
  classical
  intro h
  have hex : ∃ n, v n ≠ 0 := Function.ne_iff.1 hv
  have hlt : shiftSequence v (Nat.find hex) = 0 := by
    rcases h0 : Nat.find hex with _ | m
    · exact Stream'.get_zero_cons 0 v
    · exact (Stream'.get_succ_cons m v 0).trans
        (not_not.1 (Nat.find_min hex (h0 ▸ m.lt_succ_self)))
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [sub_self, zero_smul, one_smul, zero_add] at h
    exact shiftSequence_ne_zero hv h
  · have hn := congrFun h (Nat.find hex)
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hlt, smul_zero, add_zero, Pi.zero_apply,
      smul_eq_zero, sub_eq_zero] at hn
    exact hn.elim (fun h' ↦ ht h'.symm) (Nat.find_spec hex)

private theorem segment_single_ne_zero {v : ℕ → W} (hv : v ≠ 0) {w : W} (hw : w ≠ 0) (t : ℝ) :
    (1 - t) • shiftSequence v + t • Pi.single (M := fun _ : ℕ ↦ W) 0 w ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using shiftSequence_ne_zero hv
  · intro h
    have h0 := congrFun h 0
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
      show shiftSequence v 0 = 0 from Stream'.get_zero_cons 0 v, smul_zero, zero_add,
      Pi.zero_apply] at h0
    exact (smul_eq_zero.1 h0).elim ht hw

variable [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]

omit [Module ℝ W] [ContinuousAdd W] [ContinuousSMul ℝ W] in
private theorem continuous_shiftSequence : Continuous (shiftSequence : (ℕ → W) → ℕ → W) := by
  refine continuous_pi fun n ↦ ?_
  cases n
  · exact continuous_const
  · exact continuous_apply _

/-- **The nonzero sequences in a nontrivial topological vector space form a contractible
space.** -/
theorem contractibleSpace_sequence_ne_zero [Nontrivial W] :
    ContractibleSpace {v : ℕ → W // v ≠ 0} := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have he : (Pi.single (M := fun _ : ℕ ↦ W) 0 w : ℕ → W) ≠ 0 :=
    Function.ne_iff.2 ⟨0, by simpa using hw⟩
  have hshift := continuous_shiftSequence (W := W)
  let sh : C({v : ℕ → W // v ≠ 0}, {v : ℕ → W // v ≠ 0}) :=
    ⟨fun v ↦ ⟨shiftSequence v.val, shiftSequence_ne_zero v.property⟩, by fun_prop⟩
  let H₁ : (ContinuousMap.id {v : ℕ → W // v ≠ 0}).Homotopy sh :=
    { toFun z := ⟨(1 - (z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • shiftSequence z.2.val,
        segment_shiftSequence_ne_zero z.2.property _⟩
      continuous_toFun := by fun_prop
      map_zero_left v := Subtype.ext (by simp)
      map_one_left v := Subtype.ext (by simp [sh]) }
  let H₂ : sh.Homotopy (ContinuousMap.const _ ⟨Pi.single (M := fun _ : ℕ ↦ W) 0 w, he⟩) :=
    { toFun z := ⟨(1 - (z.1 : ℝ)) • shiftSequence z.2.val +
          (z.1 : ℝ) • Pi.single (M := fun _ : ℕ ↦ W) 0 w,
        segment_single_ne_zero z.2.property hw _⟩
      continuous_toFun := by fun_prop
      map_zero_left v := Subtype.ext (by simp [sh])
      map_one_left v := Subtype.ext (by simp) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨H₁.trans H₂⟩⟩

end TauCeti
