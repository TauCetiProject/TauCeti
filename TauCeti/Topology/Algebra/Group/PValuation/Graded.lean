/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.PValuation
public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Lie.Graded.DirectSum
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic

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
  [IsTopologicalGroup G] (v : PValuation p G) {r s t : ℝ≥0}

/-- The homogeneous component of weight `r`, written additively. -/
abbrev gradedPiece (r : ℝ≥0) :=
  Additive (v.filtration r ⧸ (v.filtrationGT r).subgroupOf (v.filtration r))

instance (r : ℝ≥0) :
    CommGroup (v.filtration r ⧸ (v.filtrationGT r).subgroupOf (v.filtration r)) where
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    apply Commute.eq
    exact QuotientGroup.commute_mk_iff.mpr (v.commutator_mem_filtrationGT x y.property)

/-- The symbol in weight `r` of an element in the corresponding filtration subgroup. -/
def gradedMk (r : ℝ≥0) (x : v.filtration r) : v.gradedPiece r :=
  Additive.ofMul (QuotientGroup.mk x)

theorem gradedMk_def (r : ℝ≥0) (x : v.filtration r) :
    v.gradedMk r x = Additive.ofMul (QuotientGroup.mk x) :=
  (rfl)

theorem gradedMk_surjective (r : ℝ≥0) : Function.Surjective (v.gradedMk r) :=
  Additive.ofMul.surjective.comp QuotientGroup.mk_surjective

@[simp]
theorem gradedMk_eq_zero_iff (a : v.filtration r) :
    v.gradedMk r a = 0 ↔ ↑r < v a := by
  rw [gradedMk_def, ofMul_eq_zero, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    mem_filtrationGT]

theorem gradedMk_eq_gradedMk_iff (a b : v.filtration r) :
    v.gradedMk r a = v.gradedMk r b ↔ ↑r < v ((a : G)⁻¹ * b) := by
  rw [gradedMk_def, gradedMk_def, Additive.ofMul.apply_eq_iff_eq,
    QuotientGroup.eq_subgroupOf, QuotientGroup.eq, mem_filtrationGT]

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
  simpa only [add_zero] using ENNReal.add_lt_add_of_le_of_lt ENNReal.coe_ne_top
    ((v.mem_filtration _ _).mp x.property) zero_lt_one

instance (r : ℝ≥0) : Module (ZMod p) (v.gradedPiece r) :=
  AddCommGroup.zmodModule (v.nsmul_gradedPiece_eq_zero (r := r))

/-- Conjugation acts trivially on the homogeneous components. -/
@[simp]
theorem gradedMk_conj (a : v.filtration r) (g : G)
    (h : g * (a : G) * g⁻¹ ∈ v.filtration r) :
    v.gradedMk r ⟨g * (a : G) * g⁻¹, h⟩ = v.gradedMk r a := by
  rw [gradedMk_def, gradedMk_def, Additive.ofMul.apply_eq_iff_eq,
    QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  exact v.commutator_mem_filtrationGT g a.property

section Lift

variable {A : Type*}

/-- Additive maps from a graded piece are determined by their values on symbols. -/
theorem gradedPiece_ext [AddZero A] {φ ψ : v.gradedPiece r →+ A}
    (h : ∀ a, φ (v.gradedMk r a) = ψ (v.gradedMk r a)) : φ = ψ := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := v.gradedMk_surjective r z
  exact h a

variable [AddMonoid A] (f : v.filtration r → A)
  (hm : ∀ a b, f (a * b) = f a + f b)
  (hz : ∀ a, ↑r < v a.val → f a = 0)

/-- Descend an additive function on the filtration term that kills the strict term. -/
def gradedLift : v.gradedPiece r →+ A :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift _
    { toFun := fun a => Multiplicative.ofAdd (f a)
      map_one' := by simp only [hz 1 (by simp), ofAdd_zero]
      map_mul' := fun a b => by simp only [hm, ofAdd_add] } (by
        intro a ha
        rw [MonoidHom.mem_ker]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, hz a (v.mem_filtrationGT.mp ha), ofAdd_zero]))

@[simp]
theorem gradedLift_gradedMk (a : v.filtration r) :
    v.gradedLift f hm hz (v.gradedMk r a) = f a := by
  simp only [gradedLift, gradedMk_def, MonoidHom.toAdditiveLeft_apply_apply, toMul_ofMul,
    QuotientGroup.lift_mk, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]

end Lift

/-- The filtered commutator indexed by the sum of the finite degrees of its inputs. -/
def gradedCommutator (a : v.filtration r) (b : v.filtration s) : v.filtration ↑(r + s) :=
  ⟨v.filteredCommutator a b, by
    rw [ENNReal.coe_add]
    exact (v.filteredCommutator a b).property⟩

@[simp]
theorem coe_gradedCommutator (a : v.filtration r) (b : v.filtration s) :
    (v.gradedCommutator a b : G) = ⁅(a : G), (b : G)⁆ :=
  v.coe_filteredCommutator a b

private theorem symbol_mul_left (a b : v.filtration r) (c : v.filtration s) :
    v.gradedMk (r + s) (v.gradedCommutator (a * b) c) =
      v.gradedMk (r + s) (v.gradedCommutator a c) +
        v.gradedMk (r + s) (v.gradedCommutator b c) := by
  have h := Subgroup.Normal.conj_mem
    _ (v.gradedCommutator b c).property (a : G)
  have e : v.gradedCommutator (a * b) c = ⟨_, h⟩ * v.gradedCommutator a c := by
    apply Subtype.ext
    simp only [coe_gradedCommutator, Subgroup.coe_mul, commutatorElement_mul_left_eq_conj_mul]
  rw [e, gradedMk_mul, gradedMk_conj]
  exact add_comm _ _

private theorem symbol_mul_right (a : v.filtration r) (b c : v.filtration s) :
    v.gradedMk (r + s) (v.gradedCommutator a (b * c)) =
      v.gradedMk (r + s) (v.gradedCommutator a b) +
        v.gradedMk (r + s) (v.gradedCommutator a c) := by
  have h := Subgroup.Normal.conj_mem
    _ (v.gradedCommutator a c).property (b : G)
  have e : v.gradedCommutator a (b * c) = v.gradedCommutator a b * ⟨_, h⟩ := by
    apply Subtype.ext
    simp only [coe_gradedCommutator, Subgroup.coe_mul,
      commutatorElement_mul_right_eq_mul_conj, mul_assoc]
  rw [e, gradedMk_mul, gradedMk_conj]

private def bracketRight (s : ℝ≥0) (a : v.filtration r) :
    v.gradedPiece s →+ v.gradedPiece (r + s) :=
  v.gradedLift (fun b => v.gradedMk _ (v.gradedCommutator a b)) (v.symbol_mul_right a)
    fun b hb => by
      rw [gradedMk_eq_zero_iff, coe_gradedCommutator, ENNReal.coe_add]
      exact (ENNReal.add_lt_add_of_le_of_lt ENNReal.coe_ne_top
        ((v.mem_filtration _ _).mp a.property) hb).trans_le (v.add_le_commutator a b)

private theorem bracketRight_mk (a : v.filtration r) (b : v.filtration s) :
    v.bracketRight s a (v.gradedMk s b) = v.gradedMk (r + s) (v.gradedCommutator a b) := by
  rw [bracketRight, gradedLift_gradedMk]

/-- The biadditive commutator pairing between homogeneous components. -/
def gradedBracket (r s : ℝ≥0) :
    v.gradedPiece r →+ v.gradedPiece s →+ v.gradedPiece (r + s) :=
  v.gradedLift (v.bracketRight s) (by
    intro a b
    refine v.gradedPiece_ext fun c => ?_
    simp only [_root_.add_apply, bracketRight_mk, symbol_mul_left]) (by
    intro a ha
    refine v.gradedPiece_ext fun b => ?_
    rw [_root_.zero_apply, bracketRight_mk, gradedMk_eq_zero_iff,
      coe_gradedCommutator, ENNReal.coe_add]
    exact (ENNReal.add_lt_add_of_lt_of_le ENNReal.coe_ne_top ha
      ((v.mem_filtration _ _).mp b.property)).trans_le (v.add_le_commutator a b))

@[simp]
theorem gradedBracket_gradedMk (a : v.filtration r) (b : v.filtration s) :
    v.gradedBracket r s (v.gradedMk r a) (v.gradedMk s b) =
      v.gradedMk (r + s) (v.gradedCommutator a b) := by
  rw [gradedBracket, gradedLift_gradedMk, bracketRight_mk]

/-- The homogeneous commutator pairing is alternating, including in characteristic two. -/
@[simp]
theorem gradedBracket_self (a : v.gradedPiece r) : v.gradedBracket r r a a = 0 := by
  obtain ⟨b, rfl⟩ := v.gradedMk_surjective r a
  have h : v.gradedCommutator b b = 1 := Subtype.ext (by simp)
  rw [gradedBracket_gradedMk, h, gradedMk_one]

/-- The associated graded vector space, indexed by finite nonnegative weights. -/
abbrev Graded := ⨁ r, v.gradedPiece r

/-- The biadditive extension of the homogeneous bracket to the direct sum. -/
def gradedLieBracket : v.Graded →+ v.Graded →+ v.Graded :=
  TauCeti.DirectSum.bracketOfGraded (· + ·) v.gradedBracket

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
    simp only [coe_gradedCommutator, commutatorElement_inv]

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
  simp only [coe_gradedCommutator]
  exact commutatorElement_commutatorElement_conj_mul (a : G) b c

/-- The associated graded Lie ring of the valuation filtration. -/
instance : LieRing v.Graded :=
  v.gradedLieBracket.lieRingOfHomogeneous (by exact v.bracket_flip) (by
    intro r a
    rw [gradedLieBracket_apply, of_lie_of, gradedBracket_self, map_zero]) (by
    intro r s t a b c
    obtain ⟨a, rfl⟩ := v.gradedMk_surjective r a
    obtain ⟨b, rfl⟩ := v.gradedMk_surjective s b
    obtain ⟨c, rfl⟩ := v.gradedMk_surjective t c
    simp only [gradedLieBracket_apply, of_lie_of]
    exact v.bracket_jacobi_mk a b c)

/-- The commutator makes the associated graded vector space a Lie algebra over the prime field. -/
instance : LieAlgebra (ZMod p) v.Graded where
  lie_smul c x y := ZMod.map_smul (v.gradedLieBracket x) c y

end TauCeti.PValuation
