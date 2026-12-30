/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Topology.Algebra.ContinuousZModDual
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Topology.Algebra.Group.Profinite.ProP.DualRank
import TauCeti.Topology.Algebra.Monoid

/-!
# Finite characters of p-adic integers and their products

For a continuous character of `ℤ_p` with finite image, the order and the kernel
determine the same level. If the order is `p ^ r`, the kernel is precisely
`p ^ r ℤ_p`. This identifies the subgroup on which the character is trivial in a
choice of coordinate on a procyclic tower.

On a product of copies of the p-adic integers, the coordinate characters form a basis
of the continuous mod-`p` dual. By the cardinal form of Burnside's basis
theorem (`TauCeti.IsProP.topologicalGeneratorRank_eq_rank_continuousZModDual`), its dimension
and the topological generator rank both recover the index cardinality.
-/

public section

open TauCeti Multiplicative

namespace ContinuousMonoidHom

/-- A continuous character of the additive group of `ℤ_p` with finite image has order
`p ^ r` and kernel `p ^ r ℤ_p` for the same `r`. -/
theorem exists_orderOf_eq_pow_and_ker_eq_padicIntLevel
    {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommGroup A] [TopologicalSpace A]
    [ContinuousMul A] [T2Space A] (χ : Multiplicative ℤ_[p] →ₜ* A)
    [Finite χ.toMonoidHom.range] :
    ∃ r : ℕ, orderOf χ = p ^ r ∧ χ.toMonoidHom.ker = (padicIntLevel p r).toSubgroup := by
  let g := ofAdd (1 : ℤ_[p])
  have hg := topologicallyGenerates_ofAdd_one_padicInt p
  have himage := (isProP_multiplicative_padicInt p).isPGroup_range χ.toMonoidHom
    (χ.toMonoidHom.ker.isOpen_of_isClosed_of_finiteIndex χ.isClosed_ker)
  obtain ⟨r, hr⟩ := himage.exists_orderOf_eq_pow (χ.toMonoidHom.rangeRestrict g)
  have hχ : orderOf (χ g) = p ^ r := by
    simpa [← Subgroup.orderOf_coe] using hr
  refine ⟨r, (χ.orderOf_apply_eq_orderOf_of_topologicalClosure_closure_eq_top hg).symm.trans hχ, ?_⟩
  let q := (PadicInt.toZModPow (p := p) r).toAddMonoidHom.toMultiplicative
  have hq : orderOf (q g) = p ^ r := by
    simp [q, g, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hqclosed : IsClosed (q.ker : Set (Multiplicative ℤ_[p])) := by
    rw [← padicIntLevel_toSubgroup p r]
    exact (padicIntLevel p r).isClosed
  -- Both kernels are generated topologically by the same power of the generator.
  have hgen : (Subgroup.closure (insert g ∅)).topologicalClosure = ⊤ := by simp [g]
  have hpos : 0 < p ^ r := pow_pos hp.out.pos r
  rw [padicIntLevel_toSubgroup]
  exact (χ.toMonoidHom.ker_eq_topologicalClosure_normalClosure_insert_pow_of_orderOf_eq
    (a := g) (S := ∅) χ.isClosed_ker hgen (by simp) hpos hχ).trans
    (q.ker_eq_topologicalClosure_normalClosure_insert_pow_of_orderOf_eq
      (a := g) (S := ∅) hqclosed hgen (by simp) hpos hq).symm

end ContinuousMonoidHom

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (X : Type*)

/-! ### The coordinate characters -/

/-- **The coordinate character** `ℤ_p^X → 𝔽_p` at `i`: the `i`-th coordinate, reduced modulo
`p`. -/
noncomputable def piPadicIntCoordinateCharacter (i : X) :
    continuousZModDual p (Multiplicative (X → ℤ_[p])) :=
  Additive.ofMul
    { toMonoidHom := MonoidHom.mk' (fun g ↦ ofAdd (PadicInt.toZMod (toAdd g i))) fun g h ↦ by
        rw [toAdd_mul, Pi.add_apply, map_add, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp
        (PadicInt.continuous_toZMod.comp ((continuous_apply i).comp continuous_toAdd)) }

/-- The coordinate character at `i` reduces the `i`-th coordinate modulo `p`. This is the
unfolding lemma; the `simp` normal form is given by the two evaluations on the coordinate vectors
`TauCeti.piPadicIntCoordinateCharacter_ofAdd_single_self` and
`TauCeti.piPadicIntCoordinateCharacter_ofAdd_single_of_ne`, which it would otherwise subsume. -/
theorem piPadicIntCoordinateCharacter_apply (i : X) (g : Multiplicative (X → ℤ_[p])) :
    toAdd (Additive.toMul (piPadicIntCoordinateCharacter p X i) g) = PadicInt.toZMod (toAdd g i) :=
  (rfl)

/-- The coordinate characters are dual to the coordinate vectors: `e_i^* (e_i) = 1`. -/
@[simp]
theorem piPadicIntCoordinateCharacter_ofAdd_single_self [DecidableEq X] (i : X) :
    toAdd (Additive.toMul (piPadicIntCoordinateCharacter p X i)
      (ofAdd (Pi.single i (1 : ℤ_[p])))) = 1 := by
  rw [piPadicIntCoordinateCharacter_apply, toAdd_ofAdd, Pi.single_eq_same, map_one]

/-- The coordinate characters are dual to the coordinate vectors: `e_i^* (e_j) = 0` for `i ≠ j`. -/
@[simp]
theorem piPadicIntCoordinateCharacter_ofAdd_single_of_ne [DecidableEq X] {i j : X} (hij : i ≠ j) :
    toAdd (Additive.toMul (piPadicIntCoordinateCharacter p X i)
      (ofAdd (Pi.single j (1 : ℤ_[p])))) = 0 := by
  rw [piPadicIntCoordinateCharacter_apply, toAdd_ofAdd, Pi.single_eq_of_ne hij, map_zero]

/-- A continuous character of `ℤ_p^X` that vanishes on every coordinate vector is zero. -/
theorem continuousZModDual_eq_zero_of_forall_ofAdd_single [DecidableEq X]
    {χ : continuousZModDual p (Multiplicative (X → ℤ_[p]))}
    (h : ∀ i, toAdd (Additive.toMul χ (ofAdd (Pi.single i (1 : ℤ_[p])))) = 0) : χ = 0 := by
  apply Additive.toMul.injective
  rw [toMul_zero]
  exact continuousMonoidHom_ext_multiplicative_pi_padicInt p X fun i ↦
    toAdd_eq_zero.mp (h i)

/-- The coordinate characters of a product of p-adic integers are linearly independent. -/
theorem linearIndependent_piPadicIntCoordinateCharacter :
    LinearIndependent (ZMod p) (piPadicIntCoordinateCharacter p X) := by
  classical
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i ↦ continuousZModDual.evalₗ (ofAdd (Pi.single i (1 : ℤ_[p])))) ?_ ?_
  · intro i j hij
    simp [piPadicIntCoordinateCharacter_ofAdd_single_of_ne p X hij.symm]
  · intro i
    simp

/-- The coordinate characters form a basis of the continuous mod-`p` dual, including
for infinite products. The coefficient of a character at `i` is its value on the `i`-th
coordinate vector. -/
noncomputable def piPadicIntCoordinateBasis :
    Module.Basis X (ZMod p) (continuousZModDual p (Multiplicative (X → ℤ_[p]))) :=
  Module.Basis.mk (linearIndependent_piPadicIntCoordinateCharacter p X) <| by
    classical
    intro χ _
    let e (j : X) : continuousZModDual p (Multiplicative (X → ℤ_[p])) →ₗ[ZMod p] ZMod p :=
      continuousZModDual.evalₗ (ofAdd (Pi.single j (1 : ℤ_[p])))
    -- The coordinate vectors converge to one, and the character has open kernel.
    have ht := (continuous_ofAdd.tendsto (0 : X → ℤ_[p])).comp
      (tendsto_single_cofinite fun _ : X ↦ (1 : ℤ_[p]))
    have hopen := (MonoidHom.continuous_iff_isOpen_ker _).mp χ.toMul.continuous
    have hfin : {j | e j χ ≠ 0}.Finite := by
      simp only [e, continuousZModDual.evalₗ_apply]
      exact Filter.mem_cofinite.mp ((ht.eventually (hopen.mem_nhds (Subgroup.one_mem _))).mono
        fun _ h ↦ toAdd_eq_zero.mpr (MonoidHom.mem_ker.mp h))
    let s := hfin.toFinset
    have heq : χ = ∑ i ∈ s, e i χ • piPadicIntCoordinateCharacter p X i := by
      rw [← sub_eq_zero]
      apply continuousZModDual_eq_zero_of_forall_ofAdd_single p X
      intro j
      rw [← continuousZModDual.evalₗ_apply, map_sub, map_sum]
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hij
        simp [piPadicIntCoordinateCharacter_ofAdd_single_of_ne p X hij]
      · intro hj
        simp [show e j χ = 0 by simpa [s] using hj]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))

/-- The basis vector indexed by `i` is projection onto the corresponding coordinate modulo `p`. -/
@[simp]
theorem piPadicIntCoordinateBasis_apply (i : X) :
    piPadicIntCoordinateBasis p X i = piPadicIntCoordinateCharacter p X i :=
  Module.Basis.mk_apply _ _ _

/-- Reading a basis coefficient amounts to evaluation at the corresponding coordinate vector. -/
@[simp]
theorem piPadicIntCoordinateBasis_repr_apply [DecidableEq X]
    (χ : continuousZModDual p (Multiplicative (X → ℤ_[p]))) (i : X) :
    (piPadicIntCoordinateBasis p X).repr χ i =
      toAdd (χ.toMul (ofAdd (Pi.single i (1 : ℤ_[p])))) := by
  let b := piPadicIntCoordinateBasis p X
  have h : b.coord i = continuousZModDual.evalₗ (ofAdd (Pi.single i (1 : ℤ_[p]))) := by
    apply b.ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply, continuousZModDual.evalₗ_apply]
    by_cases hji : j = i
    · simp [b, hji]
    · simp [b, hji, piPadicIntCoordinateCharacter_ofAdd_single_of_ne p X hji]
  exact (DFunLike.congr_fun h χ).trans (continuousZModDual.evalₗ_apply _ _)

/-- The continuous mod-`p` character space of a p-adic product recovers its index cardinality. -/
@[simp]
theorem rank_continuousZModDual_multiplicative_pi_padicInt :
    Module.rank (ZMod p) (continuousZModDual p (Multiplicative (X → ℤ_[p]))) = Cardinal.mk X :=
  (piPadicIntCoordinateBasis p X).mk_eq_rank''.symm

/-- The topological generator rank of a product of p-adic integers is the cardinality
of its index type, including for empty and infinite products. -/
@[simp]
theorem topologicalGeneratorRank_multiplicative_pi_padicInt :
    topologicalGeneratorRank (Multiplicative (X → ℤ_[p])) = Cardinal.mk X := by
  rw [(isProP_multiplicative_pi_padicInt p X).topologicalGeneratorRank_eq_rank_continuousZModDual,
    rank_continuousZModDual_multiplicative_pi_padicInt]

/-- The natural-number version of the rank formula for finitely generated products. -/
@[simp]
theorem topologicalGeneratorRankNat_multiplicative_pi_padicInt
    (h : IsTopologicallyFinitelyGenerated (Multiplicative (X → ℤ_[p]))) :
    topologicalGeneratorRankNat (Multiplicative (X → ℤ_[p])) h = Nat.card X := by
  rw [Nat.card, ← topologicalGeneratorRank_multiplicative_pi_padicInt p X,
    ← topologicalGeneratorRankNat_eq_topologicalGeneratorRank h, Cardinal.toNat_natCast]

end TauCeti

namespace ContinuousMulEquiv

open TauCeti

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {κ : Type v}

/-- The coordinate cardinality is an invariant of the topological group, even across
universes and for products presented at a priori different primes. -/
theorem lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi {q : ℕ} [Fact q.Prime]
    (e : Multiplicative (ι → ℤ_[p]) ≃ₜ* Multiplicative (κ → ℤ_[q])) :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ) := by
  simpa using lift_topologicalGeneratorRank_congr e

end ContinuousMulEquiv
