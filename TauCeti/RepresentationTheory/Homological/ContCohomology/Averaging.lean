/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic

/-!
# Averaging continuous cochains of a finite group

For a finite topological group `G`, summing evaluation over `G` descends from the coinduced
resolution to the homogeneous continuous cochains. Its homotopy identity with the differential is
multiplication by `#G`. When `#G` is invertible in the coefficient ring, division gives a
continuous contracting homotopy in positive degrees, so continuous cohomology vanishes there.
The coefficients carry their given topology; no discreteness assumption is needed.

The construction applies in particular to finite groups acting on Banach spaces over a
characteristic-zero valued field, including groups whose order is divisible by the residue
characteristic. This allows finite-quotient descent without discarding the quotient action.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §14.3,
  Proposition 14.3.3 and Theorem 14.3.4, for finite descent with topological coefficients.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §10, for finite-group averaging.

Reuse Mathlib's coinduced-resolution differential `TopRep.d` and Tau Ceti's evaluation identity
`TopRep.d_sum_apply_add_sum_d_apply`.
-/

public noncomputable section

open CategoryTheory

namespace TopRep.homogeneousCochains

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Fintype G] (X : TopRep k G)

/-- Summed evaluation of a homogeneous cochain over a finite group. It lowers positive degree
by one and is continuous for the subspace topologies on the homogeneous cochains. -/
def sumEval (n : ℕ) :
    (resolutionX X (n + 1)).ρ.coind₁.invariants →L[k] (resolutionX X n).ρ.coind₁.invariants :=
  (∑ g : G, ContinuousMap.evalCLM k g).restrict fun f hf => by
    intro g
    simp only [sum_apply, ContinuousMap.evalCLM_apply]
    rw [map_sum]
    have hfg (h : G) : (resolutionX X (n + 1)).ρ g (f h) = f (g * h) := by
      simpa only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel_left]
        using DFunLike.congr_fun (hf g) (g * h)
    simp only [hfg]
    exact Equiv.sum_comp (Equiv.mulLeft g) f

/-- Summed evaluation is the sum of values of the outermost variable. -/
@[simp]
theorem coe_sumEval (n : ℕ) (f : (resolutionX X (n + 1)).ρ.coind₁.invariants) :
    (sumEval X n f).val = ∑ g : G, f.val g := by
  simp [sumEval, sum_apply, ContinuousMap.evalCLM_apply]

/-- Summed evaluation contracts the homogeneous cochains up to multiplication by the group
order. No invertibility hypothesis on the coefficient ring is required. -/
theorem d_sumEval_add_sumEval_d (n : ℕ)
    (f : (resolutionX X (n + 1)).ρ.coind₁.invariants) :
    (d X (n + 1)).hom.mapInvariants (sumEval X n f) +
      sumEval X (n + 1) ((d X (n + 1 + 1)).hom.mapInvariants f) = Fintype.card G • f := by
  apply Subtype.ext
  rw [Submodule.coe_add, ContIntertwiningMap.mapInvariants_apply, coe_sumEval, coe_sumEval,
    ContIntertwiningMap.mapInvariants_apply]
  exact d_sum_apply_add_sum_d_apply X (fun g : G => g) (n + 1) f.val

/-- Summed evaluation gives a primitive for the group order times a homogeneous cocycle
of positive degree, without any invertibility hypothesis. -/
theorem d_sumEval_of_d_eq_zero {n : ℕ}
    (f : (homogeneousCochains X).X (n + 1))
    (hf : ((homogeneousCochains X).d (n + 1) (n + 1 + 1)).hom f = 0) :
    ((homogeneousCochains X).d n (n + 1)).hom (sumEval X n f) = Fintype.card G • f := by
  have hz : (d X (n + 1 + 1)).hom.mapInvariants f = 0 := by
    apply Subtype.ext
    exact (homogeneousCochains.d_apply X (n + 1) f).symm.trans (congrArg Subtype.val hf)
  have h := d_sumEval_add_sumEval_d X n f
  rw [hz, map_zero, add_zero] at h
  apply Subtype.ext
  rw [homogeneousCochains.d_apply]
  exact congrArg Subtype.val h

end TopRep.homogeneousCochains

namespace TopRep

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G)

/-- The group order kills every positive-degree continuous cohomology class, with arbitrary
topological coefficients. For infinite groups, `Nat.card G = 0`. -/
theorem natCard_nsmul_continuousCohomology_eq_zero (n : ℕ) (x : continuousCohomology (n + 1) X) :
    Nat.card G • x = 0 := by
  cases finite_or_infinite G with
  | inl _ =>
    let := Fintype.ofFinite G
    set K := homogeneousCochains X
    obtain ⟨z, rfl⟩ := K.homologyπ_surjective (n + 1) x
    let b : K.X n := homogeneousCochains.sumEval X n (K.iCycles (n + 1) z)
    have hb : K.toCycles n (n + 1) b = Nat.card G • z := by
      apply K.iCycles_injective (n + 1)
      have h := ConcreteCategory.congr_hom (K.toCycles_i n (n + 1)) b
      simp only [ConcreteCategory.comp_apply] at h
      rw [h, map_nsmul, Nat.card_eq_fintype_card]
      exact homogeneousCochains.d_sumEval_of_d_eq_zero X _ (K.d_iCycles_apply (n + 1 + 1) z)
    rw [← map_nsmul, ← hb]
    exact (K.homologyπ_eq_zero_iff (n + 1) (by simp)).2 ⟨_, rfl⟩
  | inr _ => rw [Nat.card_eq_zero_of_infinite, zero_smul]

/-- A group has vanishing positive-degree continuous cohomology when its `Nat.card` is a
unit in the coefficient ring. This uses the given topology on the coefficients. -/
theorem subsingleton_continuousCohomology_of_isUnit_natCard (hG : IsUnit (Nat.card G : k)) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) X) := by
  refine subsingleton_of_forall_eq 0 fun x => hG.smul_eq_zero.mp ?_
  rw [Nat.cast_smul_eq_nsmul]
  exact natCard_nsmul_continuousCohomology_eq_zero X n x

/-- In particular, a finite group acting on a topological vector space over a field of
characteristic zero has no continuous cohomology in positive degrees. -/
theorem subsingleton_continuousCohomology_of_charZero [Finite G] {K : Type*} [DivisionRing K]
    [CharZero K] [TopologicalSpace K] (Y : TopRep K G) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) Y) :=
  subsingleton_continuousCohomology_of_isUnit_natCard Y
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) n

end TopRep

namespace TopRep.homogeneousCochains

variable {k G : Type*} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Fintype G] [Invertible (Fintype.card G : k)] (X : TopRep k G)

/-- The continuous averaging homotopy from degree `n + 1` to degree `n` of the homogeneous
cochain complex of a finite group: divide summed evaluation by the group order. -/
def averageEval (n : ℕ) :
    (resolutionX X (n + 1)).ρ.coind₁.invariants →L[k] (resolutionX X n).ρ.coind₁.invariants :=
  ⅟(Fintype.card G : k) • sumEval X n

/-- Averaged evaluation divides the sum of values of the outermost variable by the group order. -/
@[simp]
theorem coe_averageEval (n : ℕ) (f : (resolutionX X (n + 1)).ρ.coind₁.invariants) :
    (averageEval X n f).val = ⅟(Fintype.card G : k) • ∑ g : G, f.val g := by
  rw [averageEval, smul_apply]
  exact congrArg (fun z => ⅟(Fintype.card G : k) • z) (coe_sumEval X n f)

/-- The averaging homotopy contracts the identity in every positive cochain degree. -/
theorem d_averageEval_add_averageEval_d (n : ℕ)
    (f : (resolutionX X (n + 1)).ρ.coind₁.invariants) :
    (d X (n + 1)).hom.mapInvariants (averageEval X n f) +
      averageEval X (n + 1) ((d X (n + 1 + 1)).hom.mapInvariants f) = f := by
  simp only [averageEval, smul_apply, map_smul, ← smul_add]
  rw [d_sumEval_add_sumEval_d, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]

/-- Averaged evaluation gives a continuous linear choice of primitive for every homogeneous
cocycle of positive degree. -/
theorem d_averageEval_of_d_eq_zero {n : ℕ}
    (f : (homogeneousCochains X).X (n + 1))
    (hf : ((homogeneousCochains X).d (n + 1) (n + 1 + 1)).hom f = 0) :
    ((homogeneousCochains X).d n (n + 1)).hom (averageEval X n f) = f := by
  simp only [averageEval, smul_apply, map_smul]
  rw [d_sumEval_of_d_eq_zero X f hf, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    invOf_mul_self, one_smul]

end TopRep.homogeneousCochains
