/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.PValuation
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The graded Lie algebra of a p-valued group over the prime field

For a valuation `v`, the piece at a finite weight `r` is the quotient of elements of
weight at least `r` by those of weight strictly greater than `r`. The group commutator
induces a Lie bracket on their direct sum. Conjugation acts trivially on each piece,
so the Hall–Witt identity gives Jacobi even when the weights are not discrete.

The quotient and direct sum constructions follow the lower p-series development
in `TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Basic` and its companion
`LieRing`. Here degrees add without a shift.

## References

* M. Lazard, *Groupes analytiques p-adiques*, II.1.2 and III.2.1.
* P. Schneider, *p-Adic Lie Groups*, §§23–26.
-/

public section

noncomputable section

open scoped NNReal ENNReal commutatorElement
open DirectSum

namespace TauCeti.PValuation

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (v : PValuation p G) {r s t : ℝ≥0} {x y : G}

/-- The strict filtration subgroup at a finite weight. -/
def filtrationGT (r : ℝ≥0) : Subgroup G where
  carrier := {x | ↑r < v x}
  one_mem' := by simp
  mul_mem' hx hy := (lt_min hx hy).trans_le (v.min_le_mul _ _)
  inv_mem' hx := by simpa using hx

@[simp]
theorem mem_filtrationGT : x ∈ v.filtrationGT r ↔ ↑r < v x :=
  (Iff.rfl)

theorem filtrationGT_le (r : ℝ≥0) : v.filtrationGT r ≤ v.filtration r :=
  fun _ hx => (v.mem_filtration _ _).mpr (v.mem_filtrationGT.mp hx).le

/-- Commuting with an arbitrary group element strictly raises any finite lower bound. -/
theorem commutator_mem_filtrationGT (x : G) (hy : y ∈ v.filtration r) :
    ⁅x, y⁆ ∈ v.filtrationGT r := by
  have hx : 0 < v x := zero_le.trans_lt (v.inv_lt x)
  rw [mem_filtrationGT]
  exact (ENNReal.lt_add_right ENNReal.coe_ne_top hx.ne').trans_le
    ((add_le_add_left ((v.mem_filtration _ _).mp hy) _).trans
      ((add_comm _ _).le.trans (v.add_le_commutator x y)))

instance (r : ℝ≥0) : (v.filtrationGT r).Normal where
  conj_mem x hx y := by
    rw [← MulAut.conj_apply, conj_eq_commutatorElement_mul]
    exact (v.filtrationGT r).mul_mem (v.commutator_mem_filtrationGT y
      (v.filtrationGT_le r hx)) hx

theorem commutator_mem_filtration (hx : x ∈ v.filtration r) (hy : y ∈ v.filtration s) :
    ⁅x, y⁆ ∈ v.filtration ↑(r + s) := by
  rw [mem_filtration, ENNReal.coe_add]
  rw [mem_filtration] at hx hy
  exact (add_le_add hx hy).trans (v.add_le_commutator x y)

/-- The homogeneous component of weight `r`, written additively. -/
abbrev gradedPiece (r : ℝ≥0) :=
  Additive (v.filtration r ⧸ (v.filtrationGT r).subgroupOf (v.filtration r))

instance (r : ℝ≥0) :
    CommGroup (v.filtration r ⧸ (v.filtrationGT r).subgroupOf (v.filtration r)) where
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← QuotientGroup.mk'_apply,
      ← QuotientGroup.mk'_apply, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact v.commutator_mem_filtrationGT x y.property

/-- The symbol in weight `r` of an element in the corresponding filtration subgroup. -/
def gradedMk (r : ℝ≥0) (x : v.filtration r) : v.gradedPiece r :=
  Additive.ofMul (QuotientGroup.mk x)

theorem gradedMk_def (r : ℝ≥0) (x : v.filtration r) :
    v.gradedMk r x = Additive.ofMul (QuotientGroup.mk x) :=
  (rfl)

theorem gradedMk_surjective (r : ℝ≥0) : Function.Surjective (v.gradedMk r) := by
  intro a
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
  exact ⟨x, (congrArg Additive.ofMul hx).trans (ofMul_toMul a)⟩

@[simp]
theorem gradedMk_eq_zero_iff (a : v.filtration r) :
    v.gradedMk r a = 0 ↔ ↑r < v a := by
  rw [gradedMk_def, ofMul_eq_zero, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    mem_filtrationGT]

theorem gradedMk_eq_gradedMk_iff (a b : v.filtration r) :
    v.gradedMk r a = v.gradedMk r b ↔ ↑r < v ((a : G)⁻¹ * b) := by
  rw [gradedMk_def, gradedMk_def, Additive.ofMul.apply_eq_iff_eq, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, mem_filtrationGT, Subgroup.coe_mul, Subgroup.coe_inv]

@[simp]
theorem gradedMk_mul (a b : v.filtration r) :
    v.gradedMk r (a * b) = v.gradedMk r a + v.gradedMk r b := by
  simp only [gradedMk_def, QuotientGroup.mk_mul, ofMul_mul]

@[simp]
theorem gradedMk_inv (a : v.filtration r) :
    v.gradedMk r a⁻¹ = -v.gradedMk r a := by
  simp only [gradedMk_def, QuotientGroup.mk_inv, ofMul_inv]

@[simp]
theorem gradedMk_one (r : ℝ≥0) : v.gradedMk r 1 = 0 := by simp

@[simp]
theorem gradedMk_pow (a : v.filtration r) (n : ℕ) :
    v.gradedMk r (a ^ n) = n • v.gradedMk r a := by
  rw [gradedMk_def, QuotientGroup.mk_pow, ofMul_pow, gradedMk_def]

@[simp]
theorem nsmul_gradedPiece_eq_zero (a : v.gradedPiece r) : p • a = 0 := by
  obtain ⟨x, rfl⟩ := v.gradedMk_surjective r a
  rw [← gradedMk_pow, gradedMk_eq_zero_iff, Subgroup.coe_pow, map_pow]
  exact (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero).trans_le
    (add_le_add_left ((v.mem_filtration _ _).mp x.property) _)

instance (r : ℝ≥0) : Module (ZMod p) (v.gradedPiece r) :=
  AddCommGroup.zmodModule (v.nsmul_gradedPiece_eq_zero (r := r))

/-- Conjugation acts trivially on the homogeneous components. -/
@[simp]
theorem gradedMk_conj (a : v.filtration r) (g : G)
    (h : g * (a : G) * g⁻¹ ∈ v.filtration r) :
    v.gradedMk r ⟨g * (a : G) * g⁻¹, h⟩ = v.gradedMk r a := by
  have hc := v.commutator_mem_filtrationGT g a.property
  let c : v.filtration r := ⟨⁅g, (a : G)⁆, v.filtrationGT_le r hc⟩
  have he : (⟨g * (a : G) * g⁻¹, h⟩ : v.filtration r) = c * a :=
    Subtype.ext conj_eq_commutatorElement_mul
  rw [he, gradedMk_mul, (v.gradedMk_eq_zero_iff c).mpr hc, zero_add]

section Lift

variable {A : Type*} [AddGroup A] (f : v.filtration r → A)
  (hm : ∀ a b, f (a * b) = f a + f b)
  (hz : ∀ a, ↑r < v a.val → f a = 0)

/-- Descend an additive function on the filtration term that kills the strict term. -/
def gradedLift : v.gradedPiece r →+ A :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift _
    (MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a)) fun a b => by
      simp only [hm, ofAdd_add]) (by
        intro a ha
        rw [MonoidHom.mem_ker, MonoidHom.mk'_apply, hz a ha, ofAdd_zero]))

@[simp]
theorem gradedLift_gradedMk (a : v.filtration r) :
    v.gradedLift f hm hz (v.gradedMk r a) = f a :=
  (rfl)

end Lift

/-- The commutator of representatives in the filtration at the sum of the weights. -/
def filteredCommutator (a : v.filtration r) (b : v.filtration s) :
    v.filtration ↑(r + s) :=
  ⟨⁅(a : G), (b : G)⁆, v.commutator_mem_filtration a.property b.property⟩

@[simp]
theorem coe_filteredCommutator (a : v.filtration r) (b : v.filtration s) :
    (v.filteredCommutator a b : G) = ⁅(a : G), (b : G)⁆ :=
  (rfl)

private theorem symbol_mul_left (a b : v.filtration r) (c : v.filtration s) :
    v.gradedMk (r + s) (v.filteredCommutator (a * b) c) =
      v.gradedMk (r + s) (v.filteredCommutator a c) +
        v.gradedMk (r + s) (v.filteredCommutator b c) := by
  have h := Subgroup.Normal.conj_mem
    _ (v.filteredCommutator b c).property (a : G)
  have e : v.filteredCommutator (a * b) c = ⟨_, h⟩ * v.filteredCommutator a c :=
    Subtype.ext (commutatorElement_mul_left_eq_conj_mul (a : G) b c)
  rw [e, gradedMk_mul, gradedMk_conj]
  exact add_comm _ _

private theorem symbol_mul_right (a : v.filtration r) (b c : v.filtration s) :
    v.gradedMk (r + s) (v.filteredCommutator a (b * c)) =
      v.gradedMk (r + s) (v.filteredCommutator a b) +
        v.gradedMk (r + s) (v.filteredCommutator a c) := by
  have h := Subgroup.Normal.conj_mem
    _ (v.filteredCommutator a c).property (b : G)
  have e : v.filteredCommutator a (b * c) = v.filteredCommutator a b * ⟨_, h⟩ := by
    apply Subtype.ext
    simp only [coe_filteredCommutator, Subgroup.coe_mul,
      commutatorElement_mul_right_eq_mul_conj, mul_assoc]
  rw [e, gradedMk_mul, gradedMk_conj]

private def bracketRight (s : ℝ≥0) (a : v.filtration r) :
    v.gradedPiece s →+ v.gradedPiece (r + s) :=
  v.gradedLift (fun b => v.gradedMk _ (v.filteredCommutator a b)) (v.symbol_mul_right a)
    fun b hb => by
      rw [gradedMk_eq_zero_iff, coe_filteredCommutator, ENNReal.coe_add]
      exact (ENNReal.add_lt_add_left ENNReal.coe_ne_top hb).trans_le
        ((add_le_add_left ((v.mem_filtration _ _).mp a.property) _).trans
          (v.add_le_commutator a b))

private theorem bracketRight_mk (a : v.filtration r) (b : v.filtration s) :
    v.bracketRight s a (v.gradedMk s b) = v.gradedMk (r + s) (v.filteredCommutator a b) :=
  (rfl)

/-- The biadditive commutator pairing between homogeneous components. -/
def gradedBracket (r s : ℝ≥0) :
    v.gradedPiece r →+ v.gradedPiece s →+ v.gradedPiece (r + s) :=
  v.gradedLift (v.bracketRight s) (by
    intro a b
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨c, rfl⟩ := v.gradedMk_surjective s z
    simp only [_root_.add_apply, bracketRight_mk, symbol_mul_left]) (by
    intro a ha
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨b, rfl⟩ := v.gradedMk_surjective s z
    rw [_root_.zero_apply, bracketRight_mk, gradedMk_eq_zero_iff,
      coe_filteredCommutator, ENNReal.coe_add]
    exact (ENNReal.add_lt_add_right ENNReal.coe_ne_top ha).trans_le
      ((add_le_add_right ((v.mem_filtration _ _).mp b.property) _).trans
        (v.add_le_commutator a b)))

@[simp]
theorem gradedBracket_gradedMk (a : v.filtration r) (b : v.filtration s) :
    v.gradedBracket r s (v.gradedMk r a) (v.gradedMk s b) =
      v.gradedMk (r + s) (v.filteredCommutator a b) :=
  (rfl)

/-- The associated graded vector space, indexed by finite nonnegative weights. -/
abbrev Graded := ⨁ r, v.gradedPiece r

/-- The biadditive extension of the homogeneous bracket to the direct sum. -/
def gradedLieBracket : v.Graded →+ v.Graded →+ v.Graded :=
  toAddMonoid fun r => (toAddMonoid fun s =>
    ((v.gradedBracket r s).compr₂ (of v.gradedPiece (r + s))).flip).flip

/-- The bracket on the direct sum extends the commutator pairing. -/
instance : Bracket v.Graded v.Graded where
  bracket x y := v.gradedLieBracket x y

@[simp]
theorem gradedLieBracket_apply (x y : v.Graded) : v.gradedLieBracket x y = ⁅x, y⁆ :=
  (rfl)

/-- The bracket of homogeneous elements lies in the component at the sum of their degrees. -/
@[simp]
theorem of_lie_of (a : v.gradedPiece r) (b : v.gradedPiece s) :
    ⁅of v.gradedPiece r a, of v.gradedPiece s b⁆ =
      of v.gradedPiece (r + s) (v.gradedBracket r s a b) := by
  simp [Bracket.bracket, gradedLieBracket]

private theorem of_mk_eq_neg (h : r = s) (a : v.filtration r) (b : v.filtration s)
    (hab : (a : G) = (b : G)⁻¹) :
    of v.gradedPiece r (v.gradedMk r a) = -of v.gradedPiece s (v.gradedMk s b) := by
  subst s
  have he : a = b⁻¹ := Subtype.ext hab
  rw [he, gradedMk_inv, map_neg]

private theorem bracket_flip : v.gradedLieBracket.flip = -v.gradedLieBracket :=
  addHom_ext fun r x => addHom_ext fun s y => by
    obtain ⟨a, rfl⟩ := v.gradedMk_surjective r x
    obtain ⟨b, rfl⟩ := v.gradedMk_surjective s y
    rw [AddMonoidHom.flip_apply, _root_.neg_apply v.gradedLieBracket, _root_.neg_apply]
    simp only [gradedLieBracket_apply, of_lie_of, gradedBracket_gradedMk]
    apply v.of_mk_eq_neg (add_comm s r)
    simp only [coe_filteredCommutator, commutatorElement_inv]

private theorem of_mk_add_of_mk_add_of_mk (hs : s = r) (ht : t = r)
    (a : v.filtration r) (b : v.filtration s) (c : v.filtration t)
    (h : (a : G) * b * c = 1) :
    of v.gradedPiece r (v.gradedMk r a) + of v.gradedPiece s (v.gradedMk s b) +
      of v.gradedPiece t (v.gradedMk t c) = 0 := by
  subst s t
  have he : a * b * c = 1 := Subtype.ext h
  rw [← map_add, ← map_add, ← gradedMk_mul, ← gradedMk_mul, he, gradedMk_one, map_zero]

private theorem bracket_jacobi_mk (a : v.filtration r) (b : v.filtration s)
    (c : v.filtration t) :
    of v.gradedPiece (r + s + t)
        (v.gradedBracket _ _ (v.gradedBracket _ _ (v.gradedMk r a) (v.gradedMk s b))
          (v.gradedMk t c)) +
      of v.gradedPiece (s + t + r)
        (v.gradedBracket _ _ (v.gradedBracket _ _ (v.gradedMk s b) (v.gradedMk t c))
          (v.gradedMk r a)) +
      of v.gradedPiece (t + r + s)
        (v.gradedBracket _ _ (v.gradedBracket _ _ (v.gradedMk t c) (v.gradedMk r a))
          (v.gradedMk s b)) = 0 := by
  -- Insert the three conjugations before evaluating the outer commutators.
  have e {i j : ℝ≥0} (u : v.gradedPiece i) (w : v.filtration j) (g : G) :
      v.gradedBracket i j u (v.gradedMk j w) =
        v.gradedBracket i j u (v.gradedMk j
          ⟨g * (w : G) * g⁻¹, Subgroup.Normal.conj_mem _ w.property g⟩) := by
    rw [gradedMk_conj]
  rw [e _ c b, e (v.gradedBracket s t _ _) a c, e (v.gradedBracket t r _ _) b a]
  simp only [gradedBracket_gradedMk]
  apply v.of_mk_add_of_mk_add_of_mk (by ac_rfl) (by ac_rfl)
  simp only [coe_filteredCommutator, commutatorElement_commutatorElement_conj_mul]

private theorem bracket_jacobi (x y z : v.Graded) :
    v.gradedLieBracket (v.gradedLieBracket x y) z + v.gradedLieBracket (v.gradedLieBracket y z) x +
      v.gradedLieBracket (v.gradedLieBracket z x) y = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, _root_.zero_apply, add_zero]
  | add x x' hx hx' =>
    simp only [map_add, _root_.add_apply] at *
    linear_combination (norm := abel) hx + hx'
  | of r a =>
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero, _root_.zero_apply, add_zero]
    | add y y' hy hy' =>
      simp only [map_add, _root_.add_apply] at *
      linear_combination (norm := abel) hy + hy'
    | of s b =>
      induction z using DirectSum.induction_on with
      | zero => simp only [map_zero, _root_.zero_apply, add_zero]
      | add z z' hz hz' =>
        simp only [map_add, _root_.add_apply] at *
        linear_combination (norm := abel) hz + hz'
      | of t c =>
        obtain ⟨a, rfl⟩ := v.gradedMk_surjective r a
        obtain ⟨b, rfl⟩ := v.gradedMk_surjective s b
        obtain ⟨c, rfl⟩ := v.gradedMk_surjective t c
        simp only [gradedLieBracket_apply, of_lie_of]
        exact v.bracket_jacobi_mk a b c

/-- The associated graded Lie ring of the valuation filtration. -/
instance : LieRing v.Graded where
  add_lie x y z := by
    simp only [Bracket.bracket, map_add, _root_.add_apply]
  lie_add x y z := map_add (v.gradedLieBracket x) y z
  lie_self x := by
    simp only [← gradedLieBracket_apply]
    induction x using DirectSum.induction_on with
    | zero => simp
    | of r a =>
      obtain ⟨b, rfl⟩ := v.gradedMk_surjective r a
      have h : v.filteredCommutator b b = 1 := Subtype.ext (by simp)
      rw [gradedLieBracket_apply, of_lie_of, gradedBracket_gradedMk, h, gradedMk_one, map_zero]
    | add x y hx hy =>
      simp only [map_add, _root_.add_apply, hx, hy, zero_add, add_zero]
      rw [← AddMonoidHom.flip_apply v.gradedLieBracket x y, bracket_flip,
        _root_.neg_apply v.gradedLieBracket, _root_.neg_apply, add_neg_cancel]
  leibniz_lie x y z := by
    have swap (a b) : v.gradedLieBracket b a = -v.gradedLieBracket a b := by
      rw [← AddMonoidHom.flip_apply, bracket_flip,
        _root_.neg_apply v.gradedLieBracket, _root_.neg_apply]
    simp only [← gradedLieBracket_apply]
    rw [swap (v.gradedLieBracket y z) x, swap (v.gradedLieBracket x z) y, swap z x,
      map_neg, _root_.neg_apply]
    linear_combination (norm := abel) -v.bracket_jacobi x y z

/-- The commutator makes the associated graded vector space a Lie algebra over the prime field. -/
instance : LieAlgebra (ZMod p) v.Graded where
  lie_smul c x y := ZMod.map_smul (v.gradedLieBracket x) c y

end TauCeti.PValuation
