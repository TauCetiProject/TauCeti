/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InverseTranspose
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.Continuous
import TauCeti.LinearAlgebra.Matrix.SimilarityClass
import TauCeti.LinearAlgebra.Matrix.SimilarityClass.Rank
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.EquivariantDistribution.Involution
import TauCeti.RingTheory.Polynomial.Monic.Divisors
import TauCeti.Topology.Algebra.Group.ConjAct
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Conjugation invariant distributions on `GLₙ` are invariant under transpose

Let `F` be a nonarchimedean local field. This file proves that every distribution on `GLₙ(F)` which
is invariant under conjugation is invariant under transpose, a theorem of Gelfand and Kazhdan. The
distributions may take values in any vector space over a field of characteristic zero. It is the
analytic input for the description of the smooth dual of an irreducible admissible representation
of `GLₙ(F)` as its twist by the inverse transpose.

A matrix is conjugate to its transpose, so transpose preserves every conjugacy class. That is not
enough for distributions, since the conjugacy classes need not be closed. The proof applies the
criterion `TauCeti.sub_congrLeftₗ_mem_eigendistributionKer` to the action of `GLₙ(F)` on itself by
conjugation.

* The coefficients of the characteristic polynomial are continuous and conjugation invariant, so
  one may work on the set of matrices with a given characteristic polynomial `P`.
* On this set the conjugacy classes are separated by the ranks of `p(g) ^ i`, for the monic
  irreducible factors `p` of `P` and `i ≤ n` (`Matrix.isConj_iff_charpoly_eq_and_rank_eq`). These
  are finitely many lower semicontinuous functions, so they are locally constant where their sum is
  constant.

## Main results

* `TauCeti.apply_congrLeftₗ_transposeHomeomorph_eq`: conjugation invariant distributions on
  `GLₙ(F)` are invariant under transpose.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n,K)` where `K` is a local
  field*, in: Lie groups and their representations (Budapest, 1971), Halsted, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n,F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys 31 (1976), no. 3, 1–68, §7.
-/

public section

open Matrix Matrix.GeneralLinearGroup MulAction Polynomial Representation TauCeti.Polynomial

namespace TauCeti

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-! ### The ranks which separate conjugacy classes -/

section Rank

/-- The ranks of the matrices `p(g) ^ i`, for the monic irreducible factors `p` of `P` and `i ≤ n`.
On the matrices with characteristic polynomial `P` they separate the conjugacy classes. -/
private noncomputable def factorRank (P : F[X])
    (j : {p : MonicIrreducible F // p.val ∣ P} × Fin (Fintype.card n + 1)) (g : GL n F) : ℕ :=
  (aeval (g : Matrix n n F) j.1.val.val ^ (j.2 : ℕ)).rank

private theorem isConj_iff_factorRank_eq {P : F[X]} {g h : GL n F}
    (hg : (g : Matrix n n F).charpoly = P) (hh : (h : Matrix n n F).charpoly = P) :
    IsConj g h ↔ ∀ j, factorRank P j g = factorRank P j h := by
  rw [← IsConj.units_val_iff, isConj_iff_charpoly_eq_and_rank_eq, and_iff_right (hg.trans hh.symm),
    hg]
  exact ⟨fun H j ↦ H _ j.1.property _ (Nat.lt_succ_iff.1 j.2.isLt),
    fun H p hp i hi ↦ H (⟨p, hp⟩, ⟨i, Nat.lt_succ_iff.2 hi⟩)⟩

private theorem factorRank_le (P : F[X]) (j) (g : GL n F) :
    factorRank P j g ≤ Fintype.card n :=
  rank_le_card_width _

private theorem lowerSemicontinuous_factorRank [TopologicalSpace F] [IsTopologicalRing F]
    [T1Space F] (P : F[X]) (j) : LowerSemicontinuous (factorRank (n := n) P j) :=
  lowerSemicontinuous_rank.comp <|
    ((Polynomial.continuous_aeval j.1.val.val).comp Units.continuous_val).pow _

end Rank

/-! ### Transpose and the action by conjugation -/

section Conj

private theorem isConj_conjAct_smul (h : ConjAct (GL n F)) (g : GL n F) : IsConj g (h • g) :=
  (ConjAct.mem_orbit_conjAct.1 (mem_orbit g h)).symm

variable [TopologicalSpace F]

/-- Transpose intertwines conjugation by `h` with conjugation by the inverse transpose of `h`. -/
private theorem transposeHomeomorph_smul (h : ConjAct (GL n F)) (g : GL n F) :
    transposeHomeomorph F n (h • g) =
      ConjAct.toConjAct (inverseTranspose (ConjAct.ofConjAct h)) • transposeHomeomorph F n g := by
  simp [ConjAct.smul_def, mul_assoc]

/-- Transpose preserves the orbits of the action by conjugation. -/
private theorem isConj_transposeHomeomorph (g : GL n F) : IsConj g (transposeHomeomorph F n g) := by
  simpa [unop_transposeMulEquiv_eq_inverseTranspose_inv] using
    GeneralLinearGroup.isConj_transpose g

/-- The action of a topological group on itself by conjugation is continuous. -/
private theorem continuousSMul_conjAct {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ContinuousSMul (ConjAct G) G where
  continuous_smul := by
    -- the topology of `ConjAct G` is by definition that of `G`
    have h : Continuous (ConjAct.ofConjAct : ConjAct G → G) := continuous_id
    simp only [ConjAct.smul_def]
    exact ((h.comp continuous_fst).mul continuous_snd).mul (h.comp continuous_fst).inv

end Conj

section LocalField

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k : Type*} [Field k] [CharZero k]

/-- On a closed conjugation invariant set `Y` of matrices with characteristic polynomial `P`, on
which transpose restricts to `τ`, the difference `f - f ∘ τ` is a linear combination of functions
`h • f' - f'`, for the action by conjugation. -/
private theorem sub_transpose_mem_of_charpoly_eq {P : F[X]} (hP : P ≠ 0)
    {Y : SubMulAction (ConjAct (GL n F)) (GL n F)} (hY : IsClosed (Y : Set (GL n F)))
    (hYP : ∀ g : Y, (g.val : Matrix n n F).charpoly = P) {τ : Y ≃ₜ Y}
    (hτ : ∀ g, (τ g : GL n F) = transposeHomeomorph F n g)
    (f : LocallyConstant.compactlySupported k Y k) :
    f - LocallyConstant.compactlySupported.congrLeftₗ k k τ f ∈
      eigendistributionKer Y (1 : ConjAct (GL n F) →* kˣ) := by
  -- the topology and the group law of `ConjAct (GL n F)` are by definition those of `GL n F`
  have : LocallyCompactSpace (ConjAct (GL n F)) := inferInstanceAs (LocallyCompactSpace (GL n F))
  have : SigmaCompactSpace (ConjAct (GL n F)) := inferInstanceAs (SigmaCompactSpace (GL n F))
  have : NonarchimedeanGroup (GL n F) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  have : NonarchimedeanGroup (ConjAct (GL n F)) := inferInstanceAs (NonarchimedeanGroup (GL n F))
  have : ContinuousSMul (ConjAct (GL n F)) (GL n F) := continuousSMul_conjAct
  have : LocallyCompactSpace Y := hY.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : Finite {p : MonicIrreducible F // p.val ∣ P} :=
    (((finite_setOf_monic_dvd hP).preimage Subtype.val_injective.injOn).subset
      fun p hp ↦ ⟨p.property.1, hp⟩ : {p : MonicIrreducible F | p.val ∣ P}.Finite)
  have := Fintype.ofFinite {p : MonicIrreducible F // p.val ∣ P}
  have hrank {g h : Y} (hgh : IsConj g.val h.val) (j) :
      factorRank P j h.val = factorRank P j g.val :=
    ((isConj_iff_factorRank_eq (hYP g) (hYP h)).1 hgh j).symm
  have hlsc (j) : LowerSemicontinuous fun g : Y ↦ factorRank P j g.val :=
    (lowerSemicontinuous_factorRank P j).comp continuous_subtypeVal
  refine sub_congrLeftₗ_mem_eigendistributionKer
    (θ := fun h ↦ ConjAct.toConjAct (inverseTranspose (ConjAct.ofConjAct h)))
    (r := fun g ↦ ∑ j, factorRank P j g.val) (q := fun g j ↦ factorRank P j g.val)
    (fun g ↦ Subtype.ext <| by simp [hτ])
    (fun h g ↦ Subtype.ext <| by simp only [hτ, SubMulAction.val_smul, transposeHomeomorph_smul])
    (fun _ ↦ rfl) (lowerSemicontinuous_sum fun j _ ↦ hlsc j)
    (fun g ↦ Finset.sum_le_sum fun j _ ↦ factorRank_le P j _)
    (fun h g ↦ Finset.sum_congr rfl fun j _ ↦ hrank (isConj_conjAct_smul h g.val) j)
    (fun g ↦ Finset.sum_congr rfl fun j _ ↦ hrank (hτ g ▸ isConj_transposeHomeomorph g.val) j)
    (fun m g hg ↦ ?_) (fun h g ↦ funext fun j ↦ hrank (isConj_conjAct_smul h g.val) j)
    (fun g h _ hgh ↦ ?_) (fun g ↦ .inl ?_) f
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds
      (LowerSemicontinuous.eventually_forall_eq_of_sum_eq hlsc g), self_mem_nhdsWithin] with h hh hm
    exact funext (hh (hm.trans hg.symm))
  · obtain ⟨c, hc⟩ := ConjAct.mem_orbit_conjAct.2
      ((isConj_iff_factorRank_eq (hYP g) (hYP h)).2 (congrFun hgh)).symm
    exact ⟨c, Subtype.ext hc⟩
  · obtain ⟨c, hc⟩ := ConjAct.mem_orbit_conjAct.2 (isConj_transposeHomeomorph g.val).symm
    exact ⟨c, rfl, Subtype.ext (hc.trans (hτ g).symm)⟩

/-- For every test function `f` on `GLₙ(F)`, the difference of `f` and its composition with
transpose is a linear combination of functions `h • f' - f'`, for the action by conjugation. -/
private theorem sub_transpose_mem (f : LocallyConstant.compactlySupported k (GL n F) k) :
    f - LocallyConstant.compactlySupported.congrLeftₗ k k (transposeHomeomorph F n) f ∈
      eigendistributionKer (GL n F) (1 : ConjAct (GL n F) →* kˣ) := by
  have : ContinuousSMul (ConjAct (GL n F)) (GL n F) := continuousSMul_conjAct
  refine sub_congrLeftₗ_mem_eigendistributionKer_of_forall_fiber
    (q := fun (g : GL n F) (i : Fin (Fintype.card n + 1)) ↦ (g : Matrix n n F).charpoly.coeff i)
    (continuous_pi fun i ↦ (continuous_charpoly_coeff i).comp Units.continuous_val)
    (fun h g ↦ by rw [charpoly_eq_of_isConj (IsConj.units_val_iff.2 (isConj_conjAct_smul h g))])
    (fun g ↦ by
      rw [← charpoly_eq_of_isConj (IsConj.units_val_iff.2 (isConj_transposeHomeomorph g))])
    (fun y Y τ hY hYm hτ f ↦ ?_) f
  rcases isEmpty_or_nonempty Y with hE | ⟨⟨g₀⟩⟩
  · exact sub_transpose_mem_of_charpoly_eq one_ne_zero hY (fun g ↦ hE.elim g) hτ f
  · refine sub_transpose_mem_of_charpoly_eq (charpoly_monic (g₀.val : Matrix n n F)).ne_zero hY
      (fun g ↦ ?_) hτ f
    exact (ext_iff_natDegree_le (charpoly_natDegree_eq_dim _).le (charpoly_natDegree_eq_dim _).le).2
      fun i hi ↦ congrFun (((hYm _).1 g.property).trans ((hYm _).1 g₀.property).symm)
        ⟨i, Nat.lt_succ_iff.2 hi⟩

/-- **Conjugation invariant distributions on `GLₙ(F)` are invariant under transpose** (Gelfand and
Kazhdan). Let `F` be a nonarchimedean local field and `T` a distribution on `GLₙ(F)`, with values in
a vector space over a field `k` of characteristic zero, such that `T(f(g⁻¹ · g)) = T(f)` for all
`g ∈ GLₙ(F)` and all test functions `f`. Then `T(f(·ᵀ)) = T(f)` for all `f`. -/
theorem apply_congrLeftₗ_transposeHomeomorph_eq {M : Type*} [AddCommGroup M] [Module k M]
    {T : LocallyConstant.compactlySupported k (GL n F) k →ₗ[k] M}
    (hT : ∀ (g : GL n F) f,
      T (compactlySupportedRep k (ConjAct (GL n F)) (GL n F) k (ConjAct.toConjAct g) f) = T f)
    (f : LocallyConstant.compactlySupported k (GL n F) k) :
    T (LocallyConstant.compactlySupported.congrLeftₗ k k (transposeHomeomorph F n) f) = T f := by
  have hD : eigendistributionKer (GL n F) (1 : ConjAct (GL n F) →* kˣ) ≤ LinearMap.ker T :=
    eigendistributionKer_le_ker_iff.2 fun g f ↦ by simpa using hT (ConjAct.ofConjAct g) f
  have := hD (sub_transpose_mem f)
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
  exact this.symm

end LocalField

end TauCeti
