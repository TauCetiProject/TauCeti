/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Verschiebung on truncated Witt ideals

For an ideal `I` of a commutative ring `A`, the finite Verschiebung `V : W_n(A) → W_{n+1}(A)`
shifts the Witt coordinates one place to the right and inserts a zero, so it carries the truncated
Witt ideal `W_n(I)` into `W_{n+1}(I)` and reflects membership. The elements of `W_{n+k}(I)` whose
first `k` coordinates vanish are exactly the iterated Verschiebungs `V^k y` with `y ∈ W_n(I)`.
This is the affine form of the exactness of the Verschiebung sequences
`0 → W_nI → W_{n+k}I → W_kI → 0` of Witt ideal sheaves; the analogue for full Witt vectors is
`WittVector.mem_ideal_inf_ker_truncate_iff`.

## Main results

* `TruncatedWittVector.verschiebung_mem_ideal_iff`,
  `TruncatedWittVector.iterateVerschiebung_mem_ideal_iff`: `V x ∈ W_{n+1}(I)` iff `x ∈ W_n(I)`,
  and `V^k x ∈ W_{n+k}(I)` iff `x ∈ W_n(I)`.
* `TruncatedWittVector.mem_ideal_inf_ker_truncate_iff`: the elements of `W_{n+k}(I)` with
  vanishing first `k` coordinates are the `V^k y`, `y ∈ W_n(I)`.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

/-- A finite Verschiebung `V x` lies in `W_{n+1}(I)` exactly when `x` lies in `W_n(I)`. -/
theorem verschiebung_mem_ideal_iff {n : ℕ} {I : Ideal A} {x : TruncatedWittVector p n A} :
    verschiebung n x ∈ ideal p (n + 1) I ↔ x ∈ ideal p n I := by
  simp only [mem_ideal_iff]
  refine ⟨fun h i ↦ verschiebung_coeff_succ n x i ▸ h i.succ, fun h i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => simpa only [verschiebung_coeff_zero] using I.zero_mem
  | succ i => simpa only [verschiebung_coeff_succ] using h i

/-- An iterated finite Verschiebung `V^k x` lies in `W_{n+k}(I)` exactly when `x` lies in
`W_n(I)`. -/
theorem iterateVerschiebung_mem_ideal_iff {n : ℕ} {I : Ideal A} {x : TruncatedWittVector p n A}
    (k : ℕ) : iterateVerschiebung n k x ∈ ideal p (n + k) I ↔ x ∈ ideal p n I := by
  induction k with
  | zero => simp only [iterateVerschiebung_zero, AddMonoidHom.id_apply, Nat.add_zero]
  | succ k ih =>
    rw [iterateVerschiebung_succ, AddMonoidHom.comp_apply, ← ih]
    exact verschiebung_mem_ideal_iff

/-- The elements of `W_{n+k}(I)` whose first `k` coordinates vanish are exactly the iterated
Verschiebungs `V^k y` of elements `y ∈ W_n(I)`. -/
theorem mem_ideal_inf_ker_truncate_iff {n k : ℕ} {I : Ideal A}
    {x : TruncatedWittVector p (n + k) A} :
    x ∈ ideal p (n + k) I ⊓ RingHom.ker (truncate (Nat.le_add_left k n)) ↔
      ∃ y ∈ ideal p n I, iterateVerschiebung n k y = x := by
  rw [Submodule.mem_inf, ← SetLike.mem_coe (x := x) (p := RingHom.ker _),
    ker_truncate_eq_range_iterateVerschiebung]
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ⟨y, (iterateVerschiebung_mem_ideal_iff k).1 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(iterateVerschiebung_mem_ideal_iff k).2 hy, y, rfl⟩

end TruncatedWittVector
