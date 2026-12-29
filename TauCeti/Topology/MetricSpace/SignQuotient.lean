/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The metric on vectors up to sign

The fibre of a two-valued section consists of vectors up to simultaneous reversal of sign.
The distance between classes is attained with either representative of the first class fixed.
Consequently the projection maps balls onto balls and induces the quotient topology.
-/

public section

namespace TauCeti

/-- Elements of a type with involutive negation modulo identification with their negatives. -/
@[expose] def SignQuotient (E : Type*) [InvolutiveNeg E] :=
  Quotient (α := E) {
    r := fun x y ↦ x = y ∨ x = -y
    iseqv := {
      refl := fun _ ↦ Or.inl rfl
      symm := by rintro x y (rfl | rfl) <;> simp
      trans := by rintro x y z (rfl | rfl) (rfl | rfl) <;> simp_all
    }
  }

namespace SignQuotient

variable {E : Type*}

section
variable [InvolutiveNeg E]

/-- Forget the sign of a vector. -/
def mk (x : E) : SignQuotient E := Quotient.mk _ x

/-- Two representatives give the same class precisely when they agree up to sign. -/
theorem mk_eq_mk {x y : E} : mk x = mk y ↔ x = y ∨ x = -y :=
  Quotient.eq

/-- Changing the sign preserves the class. -/
@[simp] theorem mk_neg (x : E) : mk (-x) = mk x :=
  mk_eq_mk.mpr (.inr rfl)

end

section
variable [AddGroup E] [PseudoMetricSpace E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

private theorem min_dist_neg (x y : E) :
    min (dist (-x) y) (dist (-x) (-y)) = min (dist x y) (dist x (-y)) := by
  rw [← dist_neg_neg (-x) y, neg_neg, dist_neg_neg, min_comm]

noncomputable instance : Dist (SignQuotient E) where
  dist := Quotient.lift₂ (fun x y : E ↦ min (dist x y) (dist x (-y))) (by
    intro x y a b hx hy
    change x = a ∨ x = -a at hx
    change y = b ∨ y = -b at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp only [min_dist_neg, neg_neg, min_comm])

/-- Distance is the smaller of the two possible distances between representatives. -/
theorem dist_mk_mk (x y : E) : dist (mk x) (mk y) = min (dist x y) (dist x (-y)) := by
  rfl

/-- A fixed representative admits a closest representative of any other class. -/
theorem exists_dist_eq (x : E) (q : SignQuotient E) :
    ∃ y, mk y = q ∧ dist x y = dist (mk x) q := by
  induction q using Quotient.inductionOn with
  | _ y =>
    change ∃ z, mk z = mk y ∧ dist x z = dist (mk x) (mk y)
    rw [dist_mk_mk]
    rcases le_total (dist x y) (dist x (-y)) with h | h
    · exact ⟨y, rfl, (min_eq_left h).symm⟩
    · exact ⟨-y, mk_neg y, (min_eq_right h).symm⟩

noncomputable instance : PseudoMetricSpace (SignQuotient E) where
  dist_self := by
    rintro ⟨x⟩
    exact (dist_mk_mk x x).trans (by simp)
  dist_comm := by
    rintro ⟨x⟩ ⟨y⟩
    change dist (mk x) (mk y) = dist (mk y) (mk x)
    rw [dist_mk_mk, dist_mk_mk, dist_comm x y, dist_comm x (-y),
      ← dist_neg_neg (-y) x, neg_neg]
  dist_triangle := by
    rintro ⟨x⟩ q r
    obtain ⟨y, rfl, hy⟩ := exists_dist_eq x q
    obtain ⟨z, rfl, hz⟩ := exists_dist_eq y r
    change dist (mk x) (mk z) ≤ dist (mk x) (mk y) + dist (mk y) (mk z)
    rw [← hy, ← hz, dist_mk_mk]
    exact (min_le_left _ _).trans (dist_triangle x y z)

/-- Forgetting sign is nonexpanding. -/
theorem lipschitzWith_mk : LipschitzWith 1 (mk (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_mk_mk] using
    min_le_left (dist x y) (dist x (-y))

/-- The projection sends each open ball onto the ball of the same radius. -/
theorem image_ball (x : E) (r : ℝ) :
    mk '' Metric.ball x r = Metric.ball (mk x) r := by
  ext q
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_mk_mk]
    exact lt_of_le_of_lt (min_le_left _ _) hy
  · intro h
    obtain ⟨y, hy, hd⟩ := exists_dist_eq x q
    exact ⟨y, by rwa [Metric.mem_ball, dist_comm, hd, dist_comm], hy⟩

/-- The metric topology on sign classes is the quotient topology. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (E := E)) := by
  have ho : IsOpenMap (mk (E := E)) := by
    intro s hs
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp hs x hx
    exact ⟨r, hr, by rw [← image_ball]; exact Set.image_mono h⟩
  exact ho.isQuotientMap lipschitzWith_mk.continuous (by rintro ⟨x⟩; exact ⟨x, rfl⟩)

end

variable [AddGroup E] [MetricSpace E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

noncomputable instance : MetricSpace (SignQuotient E) where
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ q h
    obtain ⟨y, rfl, hy⟩ := exists_dist_eq x q
    exact congrArg mk (dist_eq_zero.mp (hy.trans h))

end SignQuotient

end TauCeti
