/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.ArrowOpposite
public import TauCeti.RepresentationTheory.Species.BranchReflection
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Rank-two dimension sequences of bimodules

In the right-module convention of Dowbor, Ringel and Simson, the coefficients
are the right dimensions of consecutive *left* duals, starting with the arrow
itself. A certificate records these dimensions over a full semilinear period.
Its length is the first step at which the branch recurrence reaches the terminal
pair `((1, 0), (0, -1))`, even when the arrow has a shorter semilinear period.
The left dual moves the first coefficient to the end, so the sink reflections
use the successive coefficients in order.

For left modules one applies the certificate to the opposite arrow.
`isRankTwoCertificate_op_iff` tests it directly on the original arrow using
left dimensions of *right* duals. These are statements about bimodules and
dimension vectors. Identifying branches with indecomposable representations
also requires the reflection functors.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §§1–2, pp. 232–236, especially Proposition 1.
-/

public section

open TauCeti.DimensionSequence

namespace TauCeti.Species.Arrow

/-- A finite dualization orbit with a semilinear return at the length of the
specified dimension sequence. The two endpoint isomorphisms in `Iso` account
for the exchange of division rings in odd length. -/
structure IsRankTwoCertificate (X : Arrow) (l : List ℕ) : Prop where
  /-- The coefficients satisfy the branch recurrence with both prescribed endpoints. -/
  isDimensionSequence : IsDimensionSequence l
  /-- All duals in both directions are finite dimensional on both sides. -/
  hasFiniteDualization : X.HasFiniteDualization
  /-- After the indicated number of left duals the original bimodule is recovered. -/
  period : Nonempty ((leftDual^[l.length] X).Iso X)
  /-- Entry `i`, indexed from zero, is the right dimension after `i` left duals. -/
  getElem_eq (i : ℕ) (hi : i < l.length) :
    l[i] = Module.finrank (leftDual^[i] X).rightᵐᵒᵖ (leftDual^[i] X).carrier

variable {X Y : Arrow} {l s : List ℕ}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- With the return isomorphism in hand, only finitely many right dimensions
need checking. Explicit finiteness keeps an infinite-dimensional space from
being counted as a zero entry by `Module.finrank`. -/
theorem isRankTwoCertificate_iff (X : Arrow) (l : List ℕ) :
    X.IsRankTwoCertificate l ↔ IsDimensionSequence l ∧
      Nonempty ((leftDual^[l.length] X).Iso X) ∧
      ∀ (i : ℕ) (hi : i < l.length), (leftDual^[i] X).FiniteRight ∧
        l[i] = Module.finrank (leftDual^[i] X).rightᵐᵒᵖ (leftDual^[i] X).carrier := by
  constructor
  · intro h
    exact ⟨h.isDimensionSequence, h.period, fun i hi ↦
      ⟨h.hasFiniteDualization.finiteRight_leftDualIterate i, h.getElem_eq i hi⟩⟩
  · rintro ⟨hl, ⟨e⟩, h⟩
    have hd := (hasFiniteDualization_iff_of_leftDualPeriod hl.length_pos e).mpr
      (fun i hi ↦ (h i hi).1)
    exact ⟨hl, hd, ⟨e⟩, fun i hi ↦ (h i hi).2⟩

/-- For a left-module arrow, the finite test on the opposite bimodule reads
the left dimensions of its successive right duals. -/
theorem isRankTwoCertificate_op_iff (X : Arrow) (l : List ℕ) :
    X.op.IsRankTwoCertificate l ↔ IsDimensionSequence l ∧
      Nonempty ((rightDual^[l.length] X).Iso X) ∧
      ∀ (i : ℕ) (hi : i < l.length), (rightDual^[i] X).FiniteLeft ∧
        l[i] = Module.finrank (rightDual^[i] X).left (rightDual^[i] X).carrier := by
  rw [isRankTwoCertificate_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine Iff.trans ?_ nonempty_iso_op_iff
    let e := X.leftDualIterateOpIso l.length
    exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  · refine forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
    let e := X.leftDualIterateOpIso i
    let := (rightDual^[i] X).op.rightModule
    rw [e.finiteRight_iff, finiteRight_op_iff, e.toRight.finrank_eqₛₗ, finrank_right_op]

namespace IsRankTwoCertificate

/-- A change of division rings and a compatible semilinear isomorphism
preserve the entire coefficient list. -/
theorem of_iso (h : X.IsRankTwoCertificate l) (e : X.Iso Y) :
    Y.IsRankTwoCertificate l := by
  obtain ⟨f⟩ := h.period
  refine ⟨h.isDimensionSequence, e.hasFiniteDualization_iff.mp h.hasFiniteDualization,
    ⟨((e.leftDualIterate l.length).symm.trans f).trans e⟩, fun i hi ↦ ?_⟩
  exact (h.getElem_eq i hi).trans (e.leftDualIterate i).toRight.finrank_eqₛₗ

/-- The certificate is unique. In particular its length is independent of
the chosen semilinear isomorphism and cannot be a proper multiple of the
length of another certificate. -/
theorem unique (hl : X.IsRankTwoCertificate l) (hs : X.IsRankTwoCertificate s) :
    l = s := by
  wlog h : l.length ≤ s.length generalizing l s
  · exact (this hs hl (le_of_not_ge h)).symm
  apply hl.isDimensionSequence.valid.eq_of_prefix hs.isDimensionSequence.valid
  exact List.prefix_iff_getElem.mpr ⟨h, fun i hi ↦
    (hl.getElem_eq i hi).trans (hs.getElem_eq i (hi.trans_le h)).symm⟩

/-- Starting at the `k`th left dual rotates the coefficient list by `k`
positions to the left. -/
theorem leftDualIterate (h : X.IsRankTwoCertificate l) (k : ℕ) :
    (leftDual^[k] X).IsRankTwoCertificate (l.rotate k) := by
  obtain ⟨e⟩ := h.period
  apply (isRankTwoCertificate_iff _ _).mpr
  refine ⟨h.isDimensionSequence.rotate k, ?_, fun i hi ↦ ?_⟩
  · rw [List.length_rotate, ← Function.iterate_add_apply, Nat.add_comm]
    exact ⟨leftDualIteratePeriodIso e k⟩
  · rw [← Function.iterate_add_apply]
    refine ⟨h.hasFiniteDualization.finiteRight_leftDualIterate _, ?_⟩
    rw [List.getElem_rotate, h.getElem_eq]
    exact (leftDualIterateModIso e (i + k)).toRight.finrank_eqₛₗ.symm

/-- Each right dual moves one place backwards in the same cyclic list. -/
theorem rightDualIterate (h : X.IsRankTwoCertificate l) (k : ℕ) :
    (rightDual^[k] X).IsRankTwoCertificate (l.rotate ((l.length - 1) * k)) := by
  obtain ⟨e⟩ := h.period
  exact (h.leftDualIterate _).of_iso
    (rightDualIterateIsoOfLeftDualPeriod h.isDimensionSequence.length_pos e
      (fun i _ ↦ h.hasFiniteDualization.finiteRight_leftDualIterate i) k).symm

end IsRankTwoCertificate

/-- Semilinearly isomorphic arrows have exactly the same certificates. -/
theorem Iso.isRankTwoCertificate_iff (e : X.Iso Y) :
    X.IsRankTwoCertificate l ↔ Y.IsRankTwoCertificate l :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A sink reflection preserves and detects certificates, with the first
coefficient moved to the back. The reverse implication uses mixed biduality. -/
theorem isRankTwoCertificate_leftDual_iff (X : Arrow) (l : List ℕ) :
    X.leftDual.IsRankTwoCertificate (l.rotate 1) ↔ X.IsRankTwoCertificate l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.leftDualIterate 1⟩
  have hd := (hasFiniteDualization_leftDual_iff X).mp h.hasFiniteDualization
  have hpos := h.isDimensionSequence.length_pos
  rw [List.length_rotate] at hpos
  have hr := (h.rightDualIterate 1).of_iso (X.leftRightIso hd.finiteLeft).symm
  rwa [List.length_rotate, Nat.mul_one, List.rotate_rotate, Nat.add_sub_of_le hpos,
    List.rotate_length] at hr

/-- A source reflection reverses the change of coefficients at a sink. -/
theorem isRankTwoCertificate_rightDual_iff (X : Arrow) (l : List ℕ) :
    X.rightDual.IsRankTwoCertificate l ↔ X.IsRankTwoCertificate (l.rotate 1) := by
  rw [← isRankTwoCertificate_leftDual_iff X.rightDual l]
  constructor
  · intro h
    have hd := (hasFiniteDualization_rightDual_iff X).mp
      ((hasFiniteDualization_leftDual_iff _).mp h.hasFiniteDualization)
    exact h.of_iso (X.rightLeftIso hd.finiteRight).symm
  · intro h
    exact h.of_iso (X.rightLeftIso h.hasFiniteDualization.finiteRight)

/-- Numerical sink reflections in source–sink order, with the arrow updated at
each step. The coefficient is the right `finrank` of the current arrow, so the
dimension interpretation requires right finiteness along the run. -/
noncomputable def sinkOrbit (X : Arrow) (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  sinkReflections (List.ofFn fun i : Fin k ↦
    Module.finrank (leftDual^[i.val] X).rightᵐᵒᵖ (leftDual^[i.val] X).carrier) v

/-- The orbit uses the right `finrank` values of the successive left duals,
even before a dimension sequence or a return isomorphism is known. -/
theorem sinkOrbit_def (X : Arrow) (k : ℕ) (v : ℤ × ℤ) :
    X.sinkOrbit k v = sinkReflections (List.ofFn fun i : Fin k ↦
      Module.finrank (leftDual^[i.val] X).rightᵐᵒᵖ (leftDual^[i.val] X).carrier) v := (rfl)

/-- The empty orbit fixes the input. -/
@[simp] theorem sinkOrbit_zero (X : Arrow) (v : ℤ × ℤ) : X.sinkOrbit 0 v = v := by
  simp [sinkOrbit_def]

/-- After one step the next sink belongs to the left dual. -/
theorem sinkOrbit_succ (X : Arrow) (k : ℕ) (v : ℤ × ℤ) :
    X.sinkOrbit (k + 1) v =
      X.leftDual.sinkOrbit k (sinkReflection (Module.finrank X.rightᵐᵒᵖ X.carrier) v) := by
  -- The tail at index i uses the equation f^[i+1] X = f^[i] (f X).
  rw [sinkOrbit_def, List.ofFn_succ, sinkReflections_cons, sinkOrbit_def]
  refine congrArg₂ sinkReflections (congrArg List.ofFn (funext fun i ↦ ?_)) rfl
  exact congrArg (fun Y : Arrow ↦ Module.finrank Y.rightᵐᵒᵖ Y.carrier)
    (Function.iterate_succ_apply leftDual i X)

/-- Semilinear isomorphisms preserve the numerical action, including the
coefficients encountered after the initial arrow has been reversed. -/
theorem Iso.sinkOrbit_eq (e : X.Iso Y) (k : ℕ) (v : ℤ × ℤ) :
    X.sinkOrbit k v = Y.sinkOrbit k v := by
  induction k generalizing X Y v with
  | zero => simp
  | succ k ih =>
    rw [sinkOrbit_succ, sinkOrbit_succ, e.toRight.finrank_eqₛₗ]
    exact ih e.leftDual _

/-- In the left-module convention a sink reflection uses the left dimension
of the arrow and continues with its right dual. -/
theorem sinkOrbit_op_succ (X : Arrow) (k : ℕ) (v : ℤ × ℤ) :
    X.op.sinkOrbit (k + 1) v =
      X.rightDual.op.sinkOrbit k (sinkReflection (Module.finrank X.left X.carrier) v) := by
  rw [sinkOrbit_succ, X.finrank_right_op, X.leftDualOpIso.sinkOrbit_eq]

/-- A run can be resumed at the reached arrow and dimension vector. -/
theorem sinkOrbit_add (X : Arrow) (i j : ℕ) (v : ℤ × ℤ) :
    X.sinkOrbit (i + j) v = (leftDual^[i] X).sinkOrbit j (X.sinkOrbit i v) := by
  induction i generalizing X v with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, sinkOrbit_succ, ih, sinkOrbit_succ X, Function.iterate_succ_apply]

namespace IsRankTwoCertificate

/-- A certificate computes the numerical orbit up to its return time. -/
theorem sinkOrbit_eq (h : X.IsRankTwoCertificate l) {k : ℕ} (hk : k ≤ l.length)
    (v : ℤ × ℤ) : X.sinkOrbit k v = sinkReflections (l.take k) v := by
  rw [sinkOrbit_def, ← Fin.ofFn_take_get l hk]
  refine congrArg (fun f ↦ sinkReflections (List.ofFn f) v) (funext fun i ↦ ?_)
  simp only [Fin.take_apply, List.get_eq_getElem, Fin.val_castLE, h.getElem_eq]

/-- Reflecting through the full certificate list negates the dimension vector. -/
theorem sinkOrbit_length (h : X.IsRankTwoCertificate l) (v : ℤ × ℤ) :
    X.sinkOrbit l.length v = -v := by
  rw [h.sinkOrbit_eq le_rfl, List.take_length, h.isDimensionSequence.sinkReflections_eq_neg]

/-- A nonzero nonnegative vector cannot stay nonnegative through a full run. -/
theorem not_nonneg_sinkOrbit_length (h : X.IsRankTwoCertificate l) {v : ℤ × ℤ}
    (hv : 0 ≤ v) (hne : v ≠ 0) : ¬ 0 ≤ X.sinkOrbit l.length v := by
  rw [h.sinkOrbit_eq le_rfl, List.take_length]
  exact h.isDimensionSequence.not_nonneg_sinkReflections hv hne

/-- For a nonzero nonnegative vector there is a first step out of the
nonnegative cone. This locates the step at which a surviving indecomposable
would have to be the sink simple. -/
theorem exists_first_exit (h : X.IsRankTwoCertificate l) {v : ℤ × ℤ}
    (hv : 0 ≤ v) (hne : v ≠ 0) :
    ∃ i < l.length, (∀ j ≤ i, 0 ≤ X.sinkOrbit j v) ∧ ¬ 0 ≤ X.sinkOrbit (i + 1) v := by
  obtain ⟨i, hi, hbefore, hout⟩ := h.isDimensionSequence.exists_first_exit hv hne
  refine ⟨i, hi, fun j hj ↦ ?_, ?_⟩
  · rw [h.sinkOrbit_eq (hj.trans hi.le)]
    exact hbefore j hj
  · rw [h.sinkOrbit_eq hi]
    exact hout

/-- Reaching the simple at any proper prefix suffices for branch membership.
This direction can be used before the uniqueness of the hitting time is known. -/
theorem mem_branchSystem_iff_exists (h : X.IsRankTwoCertificate l) (v : ℤ × ℤ) :
    v ∈ branchSystem l ↔ ∃ i < l.length, X.sinkOrbit i v = (0, 1) := by
  rw [DimensionSequence.mem_branchSystem_iff_exists]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [h.sinkOrbit_eq hi.le]

/-- Each branch reaches the sink simple at a unique proper prefix of the certificate list.
Conversely every vector that does so is a branch. -/
theorem mem_branchSystem_iff_existsUnique (h : X.IsRankTwoCertificate l) (v : ℤ × ℤ) :
    v ∈ branchSystem l ↔ ∃! i : ℕ, i < l.length ∧ X.sinkOrbit i v = (0, 1) := by
  rw [DimensionSequence.mem_branchSystem_iff_existsUnique h.isDimensionSequence.valid.nodup]
  exact (Equiv.refl ℕ).existsUnique_congr fun i ↦
    and_congr_right fun hi ↦ by rw [Equiv.refl_apply, h.sinkOrbit_eq hi.le]

/-- If a proper prefix of the certificate list takes `v` to the sink simple, then
at each step up to and including that hit the vector is a branch for the rotated
certificate of the corresponding left dual. -/
theorem sinkOrbit_mem_branchSystem_rotate (h : X.IsRankTwoCertificate l) {i j : ℕ}
    {v : ℤ × ℤ} (hi : i < l.length) (hj : j ≤ i) (hv : X.sinkOrbit i v = (0, 1)) :
    X.sinkOrbit j v ∈ branchSystem (l.rotate j) := by
  rw [h.sinkOrbit_eq (hj.trans hi.le)]
  rw [h.sinkOrbit_eq hi.le] at hv
  exact sinkReflections_take_mem_branchSystem_rotate hi hj hv

end IsRankTwoCertificate

/-- The empty edge, with dimension sequence `[0, 0]`, occurs exactly for
the zero bimodule. The two division rings may be unrelated. -/
@[simp]
theorem isRankTwoCertificate_zero_iff (X : Arrow) :
    X.IsRankTwoCertificate [0, 0] ↔ Subsingleton X.carrier := by
  constructor
  · intro h
    have := (finiteRight_def X).mp h.hasFiniteDualization.finiteRight
    exact (Module.finrank_eq_zero_iff_of_free X.rightᵐᵒᵖ X.carrier).mp
      (h.getElem_eq 0 (by decide)).symm
  · intro h
    let : Unique X.carrier := uniqueOfSubsingleton 0
    let e : X.leftDual.leftDual.Iso X :=
      { left := .refl _
        right := .refl _
        map := .ofUnique
        map_left := fun _ _ ↦ Subsingleton.elim _ _
        map_right := fun _ _ ↦ Subsingleton.elim _ _ }
    refine (isRankTwoCertificate_iff _ _).mpr ⟨.base, ⟨e⟩, fun i hi ↦ ?_⟩
    have hsub : Subsingleton (leftDual^[i] X).carrier := by
      clear hi
      induction i with
      | zero => exact h
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        infer_instance
    exact ⟨(finiteRight_def _).mpr inferInstance,
      (List.getElem_replicate (a := (0 : ℕ)) (n := 2) (i := i) hi).trans
        (Module.finrank_eq_zero_of_subsingleton _ _).symm⟩

/-- The regular bimodule has a one-step semilinear period but its certificate
has length three, the number of branches of type A₂. -/
theorem isRankTwoCertificate_regular (D : Type*) [DivisionRing D] :
    (regular D).IsRankTwoCertificate [1, 1, 1] := by
  have e (i : ℕ) : (leftDual^[i] (regular D)).Iso (regular D) := by
    simpa only [one_mul] using leftDualIterateMulIso (m := 1) (regularLeftDualIso D) i
  refine ⟨typeA₂.1, hasFiniteDualization_regular D, ⟨e _⟩, fun i hi ↦ ?_⟩
  rw [(e i).toRight.finrank_eqₛₗ]
  have hr : Module.finrank Dᵐᵒᵖ D = 1 :=
    (MulOpposite.opLinearEquiv Dᵐᵒᵖ (M := D)).finrank_eq.trans (Module.finrank_self Dᵐᵒᵖ)
  exact (List.getElem_replicate (a := (1 : ℕ)) (n := 3) (i := i) hi).trans hr.symm

end TauCeti.Species.Arrow
