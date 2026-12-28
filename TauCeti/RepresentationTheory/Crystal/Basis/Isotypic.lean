/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
public import TauCeti.RepresentationTheory.Crystal.IsotypicLattice
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.LinearIndependent.Quotient.SMul
import TauCeti.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.Ideal.Operations.LinearMap
import TauCeti.RingTheory.Localization.Module.Basis

/-!
# Uniqueness of crystal bases

Let `O` be a local ring with maximal ideal `𝔪` and fraction field `K`. Let `V_λ` be `K`-vector
spaces with lowering operators `Fₖ` and raising operators `Eₖ`, and with raising bases `β_λ`
(`TauCeti.IsRaisingBasis`) whose distinguished members `u_λ` have different weights. Let `(L, B)` be
a crystal basis of `M = ⨁ V_λ ⊗ H_λ`, on which the operators act through the `V_λ`.

We show that `(L, B)` is a direct sum of copies of the pairs `(L_λ, β_λ)`, where `L_λ` is the
`O`-span of `β_λ`. The copies of `(L_λ, β_λ)` are indexed by the members of `B` of the weight of
`u_λ` that are killed by all `Eₖ` modulo `𝔪 L`. More precisely, `H_λ` has a basis `t` indexed by
these members whose `O`-span is `T_λ = {h ∈ H_λ | u_λ ⊗ h ∈ L}` (`TauCeti.multiplicityLattice`), so
that `L = ⨁ L_λ ⊗ T_λ`, and modulo `𝔪 L` the set `B` consists of the `c ⊗ t_b` with `c ∈ β_λ`.

For this we assume that every member of `β_λ` is a word in the `Fₖ` applied to `u_λ`, modulo
`𝔪 L_λ`. We also assume that the `H_λ` are finite-dimensional, or that `O` is a principal ideal ring
and the quotient map from `O` to its residue field has a ring homomorphism as a section. An example
of the latter is the localization of `k[v]` at `v`.

## Main definitions

* `TauCeti.isotypicHighest`: the members of `B` of the weight of `u_λ` that are killed by all `Eₖ`
  modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.multiplicityResidueBasis`: the basis of `T_λ / 𝔪 T_λ` formed by the
  classes of the coefficients of these members at `u_λ`.

## Main results

* `TauCeti.IsCrystalBasis.isotypicCoord_mem_multiplicityLattice`: the coefficients of the members of
  `B` at the members of `β_λ` lie in `T_λ`.
* `TauCeti.IsCrystalBasis.nonempty_basis_isotypicHighest`,
  `TauCeti.IsCrystalBasis.finrank_eq_card_isotypicHighest`: the dimension of `H_λ` is the number of
  members of `B` in `isotypicHighest`, if `O` is a principal ideal ring or `H_λ` is
  finite-dimensional.
* `TauCeti.IsCrystalBasis.exists_basis_of_isotypic`: the decomposition of a crystal basis of
  `⨁ V_λ ⊗ H_λ`, under the assumptions above.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing _root_.DirectSum TensorProduct

namespace TauCeti

variable {Λ κ X K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra O K]
  {V H : Λ → Type*} {ι : Λ → Type*}
  [∀ l, AddCommGroup (V l)] [∀ l, Module K (V l)] [∀ l, Module O (V l)]
  [∀ l, IsScalarTower O K (V l)]
  [∀ l, AddCommGroup (H l)] [∀ l, Module K (H l)] [∀ l, Module O (H l)]
  [∀ l, IsScalarTower O K (H l)]
  {F E : ∀ l, κ → End K (V l)} {shift : κ → X → X} {β : ∀ l, Basis (ι l) K (V l)}
  {wt : ∀ l, ι l → X} {u : ∀ l, ι l}
  {L : Submodule O (⨁ l, V l ⊗[K] H l)} {B : Set (⨁ l, V l ⊗[K] H l)}

/-! ### Highest members -/

/-- The members of `B` of the weight of `u_λ`, the distinguished member of the basis `β_λ` of `V_λ`,
that are killed by all raising operators `Eₖ` modulo `𝔪 L`, where `𝔪` is the maximal ideal of
`O`. -/
def isotypicHighest (E : ∀ l, κ → End K (V l)) (β : ∀ l, Basis (ι l) K (V l)) (wt : ∀ l, ι l → X)
    (u : ∀ l, ι l) (L : Submodule O (⨁ l, V l ⊗[K] H l)) (B : Set (⨁ l, V l ⊗[K] H l)) (l : Λ) :
    Set (⨁ l, V l ⊗[K] H l) :=
  {b | b ∈ B ∧ b ∈ isotypicWeightSpace H β wt (wt l (u l)) ∧
    ∀ k, isotypicMap H (fun l => E l k) b ∈ maximalIdeal O • L}

@[simp]
theorem mem_isotypicHighest_iff {l : Λ} {b : ⨁ l, V l ⊗[K] H l} :
    b ∈ isotypicHighest E β wt u L B l ↔ b ∈ B ∧ b ∈ isotypicWeightSpace H β wt (wt l (u l)) ∧
      ∀ k, isotypicMap H (fun l => E l k) b ∈ maximalIdeal O • L :=
  Iff.rfl

theorem isotypicHighest_subset (l : Λ) : isotypicHighest E β wt u L B l ⊆ B :=
  fun _ hb => (mem_isotypicHighest_iff.mp hb).left

variable [DecidableEq Λ]

variable (hβ : ∀ l, IsRaisingBasis O (F l) (E l) shift (β l) (wt l) (u l))
  (hwt : Function.Injective fun l => wt l (u l))
  (h : IsCrystalBasis (fun k => isotypicMap H fun l => F l k)
    (fun k => isotypicMap H fun l => E l k) (isotypicWeightSpace H β wt) L B)
include hβ hwt h

/-! ### The lattices `T_λ` -/

/-- An element lies in `L` if and only if its coefficients lie in the `T_λ`. -/
private theorem mem_iff_coord_mem {x : ⨁ l, V l ⊗[K] H l} :
    x ∈ L ↔ ∀ l j, isotypicCoord β l j x ∈ multiplicityLattice β u L l :=
  mem_iff_forall_isotypicCoord_mem hβ hwt h.F_mem h.E_mem h.le_iSup

/-- An element lies in `𝔪 L` if and only if its coefficients lie in the `𝔪 T_λ`. -/
private theorem mem_smul_iff_coord_mem {x : ⨁ l, V l ⊗[K] H l} :
    x ∈ maximalIdeal O • L ↔
      ∀ l j, isotypicCoord β l j x ∈ maximalIdeal O • multiplicityLattice β u L l :=
  mem_smul_iff_forall_isotypicCoord_mem hβ hwt h.F_mem h.E_mem h.le_iSup

/-- Let `(L, B)` be a crystal basis of `⨁ V_λ ⊗ H_λ` over a local ring `O`, where each `V_λ` has a
raising basis `β_λ` with distinguished member `u_λ`, and the weights of the `u_λ` are different. The
coefficients of every member of `B` at the members of `β_λ` lie in `T_λ = {h ∈ H_λ | u_λ ⊗ h ∈ L}`
(`TauCeti.multiplicityLattice`). -/
theorem IsCrystalBasis.isotypicCoord_mem_multiplicityLattice {b : ⨁ l, V l ⊗[K] H l} (hb : b ∈ B)
    (l : Λ) (j : ι l) : isotypicCoord β l j b ∈ multiplicityLattice β u L l :=
  (mem_iff_coord_mem hβ hwt h).mp (h.subset hb) l j

/-- A highest member `b` is `u_λ ⊗ t` modulo `𝔪 L`, where `t ∈ T_λ` is its coefficient at `u_λ`. -/
private theorem sub_isotypicIncl_mem {l : Λ} {b : ⨁ l, V l ⊗[K] H l}
    (hb : b ∈ isotypicHighest E β wt u L B l) :
    b - isotypicIncl β l (u l) (isotypicCoord β l (u l) b) ∈ maximalIdeal O • L := by
  obtain ⟨-, hbw, hbE⟩ := mem_isotypicHighest_iff.mp hb
  refine (mem_smul_iff_coord_mem hβ hwt h).mpr <| isotypicCoord_sub_isotypicIncl_mem
    (T := fun l => maximalIdeal O • multiplicityLattice β u L l) (hβ l).eq_of_wt_eq hbw
    fun l' hl => ?_
  -- `u_λ'` has another weight, so the raising operators detect the coefficients at `V_λ'`.
  exact (hβ l').isotypicCoord_mem_of_wt_ne (hwt.ne hl.symm) hbw
    fun k j => (mem_smul_iff_coord_mem hβ hwt h).mp (hbE k) l' j

/-- The coefficients at `u_λ` of the highest members are independent modulo `𝔪 T_λ`. -/
private theorem mem_maximalIdeal_of_sum_coord_mem {l : Λ}
    (c : isotypicHighest E β wt u L B l →₀ O)
    (hc : (c.sum fun b a => a • isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)) ∈
      maximalIdeal O • multiplicityLattice β u L l)
    (b : isotypicHighest E β wt u L B l) : c b ∈ maximalIdeal O := by
  have hs : isotypicHighest E β wt u L B l ⊆ B := isotypicHighest_subset l
  rw [← Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective hs) c b]
  refine h.mem_maximalIdeal_of_sum_mem (c.mapDomain (Set.inclusion hs)) ?_ (Set.inclusion hs b)
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  have h1 := isotypicIncl_mem_smul (hβ l).mem_span h.F_mem (u l) hc
  have h2 : (c.sum fun b a => a • ((b : ⨁ l, V l ⊗[K] H l) -
      isotypicIncl β l (u l) (isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)))) ∈
        maximalIdeal O • L :=
    sum_mem fun b _ => Submodule.smul_mem _ _ (sub_isotypicIncl_mem hβ hwt h b.property)
  rw [← LinearMap.restrictScalars_apply O, map_finsuppSum] at h1
  simp only [map_smul, LinearMap.restrictScalars_apply] at h1
  simpa only [Set.coe_inclusion, smul_sub, Finsupp.sum_sub, sub_add_cancel] using add_mem h2 h1

/-- The coefficients at `u_λ` of the highest members generate `T_λ` modulo `𝔪 T_λ`. -/
private theorem multiplicityLattice_le_span_sup (l : Λ) :
    multiplicityLattice β u L l ≤
      Submodule.span O (Set.range fun b : isotypicHighest E β wt u L B l =>
        isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)) ⊔
        maximalIdeal O • multiplicityLattice β u L l := by
  intro t ht
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp
    (h.le_span_sup (isotypicIncl_mem (hβ l).mem_span h.F_mem (u l) ht))
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_iff_linearCombination O B y).mp hy
  rw [Finsupp.linearCombination_apply] at hyz
  -- The raising operators kill `u_λ ⊗ t`, so they map the combination `y` into `𝔪 L`.
  have hE (k : κ) : isotypicMap H (fun l => E l k)
      (c.sum fun b a => a • (b : ⨁ l, V l ⊗[K] H l)) ∈ maximalIdeal O • L := by
    rw [eq_sub_of_add_eq hyz, map_sub, isotypicIncl_apply, isotypicMap_lof_tmul,
      (hβ l).raising_apply_eq_zero, TensorProduct.zero_tmul, map_zero, zero_sub]
    exact neg_mem (h.E_mem_smul k hz)
  have ht' : (c.sum fun b a => a • isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)) +
      isotypicCoord β l (u l) z = t := by
    have h1 := congrArg ((isotypicCoord β l (u l)).restrictScalars O) hyz
    rw [map_add, map_finsuppSum] at h1
    simpa only [map_smul, LinearMap.restrictScalars_apply, isotypicCoord_isotypicIncl_self] using h1
  rw [← ht']
  refine add_mem (sum_mem fun b _ => ?_) (Submodule.mem_sup_right
    ((mem_smul_iff_coord_mem hβ hwt h).mp hz l (u l)))
  -- A member of `B` is highest, or its coefficient at `u_λ` is `0`, or `c` at it lies in `𝔪`.
  beta_reduce
  by_cases hbh : (b : ⨁ l, V l ⊗[K] H l) ∈ isotypicHighest E β wt u L B l
  · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hbh⟩, rfl⟩))
  obtain ⟨μ, hμ⟩ := h.exists_mem b b.property
  rcases ne_or_eq (wt l (u l)) μ with hne | rfl
  · rw [mem_isotypicWeightSpace_iff.mp hμ l (u l) hne, smul_zero]
    exact zero_mem _
  · obtain ⟨k, hk⟩ : ∃ k, isotypicMap H (fun l => E l k) (b : ⨁ l, V l ⊗[K] H l) ∉
        maximalIdeal O • L := by
      by_contra! hall
      exact hbh (mem_isotypicHighest_iff.mpr ⟨b.property, hμ, hall⟩)
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul
      (h.mem_maximalIdeal_of_E_sum_mem k (hE k) hk)
      (h.isotypicCoord_mem_multiplicityLattice hβ hwt b.property l (u l)))

/-- **The residue basis of a multiplicity lattice.** Let `(L, B)` be a crystal basis of
`⨁ V_λ ⊗ H_λ` over a local ring `O` with maximal ideal `𝔪`, where each `V_λ` has a raising basis
with distinguished member `u_λ`, and the weights of the `u_λ` are different. The classes of the
coefficients at `u_λ` of the members of `isotypicHighest` form a basis of `T_λ / 𝔪 T_λ` over the
residue field, where `T_λ = {h ∈ H_λ | u_λ ⊗ h ∈ L}` (`TauCeti.multiplicityLattice`). -/
noncomputable def IsCrystalBasis.multiplicityResidueBasis (l : Λ) :
    Basis (isotypicHighest E β wt u L B l) (O ⧸ maximalIdeal O)
      (multiplicityLattice β u L l ⧸
        (maximalIdeal O • ⊤ : Submodule O (multiplicityLattice β u L l))) :=
  .mk ((Submodule.linearIndependent_mk_smul_top_iff fun b : isotypicHighest E β wt u L B l =>
      h.isotypicCoord_mem_multiplicityLattice hβ hwt (isotypicHighest_subset l b.property) l
        (u l)).mpr
        (mem_maximalIdeal_of_sum_coord_mem hβ hwt h))
    ((Submodule.top_le_span_mk_smul_top_iff fun b : isotypicHighest E β wt u L B l =>
      h.isotypicCoord_mem_multiplicityLattice hβ hwt (isotypicHighest_subset l b.property) l
        (u l)).mpr
        (multiplicityLattice_le_span_sup hβ hwt h l))

/-- The member of `multiplicityResidueBasis` at `b` is the class of the coefficient of `b` at
`u_λ`. -/
@[simp]
theorem IsCrystalBasis.multiplicityResidueBasis_apply (l : Λ)
    (b : isotypicHighest E β wt u L B l) :
    h.multiplicityResidueBasis hβ hwt l b = Submodule.Quotient.mk
      ⟨_, h.isotypicCoord_mem_multiplicityLattice hβ hwt (isotypicHighest_subset l b.property) l
        (u l)⟩ :=
  Basis.mk_apply _ _ b

/-- If `H_λ` is finite-dimensional, then `T_λ` is finitely generated. -/
private theorem finite_multiplicityLattice (l : Λ) [FiniteDimensional K (H l)] :
    Module.Finite O (multiplicityLattice β u L l) := by
  have := h.isFractionRing
  have := h.free
  have := projective_multiplicityLattice hβ hwt h.F_mem h.E_mem h.le_iSup l
  exact Submodule.finite_of_projective_of_fg_span (K := K) _ (nonZeroDivisors O)
    ((Submodule.fg_iff_finiteDimensional _).mpr inferInstance)

/-- If `O` is a principal ideal ring or `H_λ` is finite-dimensional, then `T_λ` is free. -/
private theorem free_multiplicityLattice {l : Λ}
    (hO : IsPrincipalIdealRing O ∨ FiniteDimensional K (H l)) :
    Module.Free O (multiplicityLattice β u L l) := by
  have := h.free
  have := projective_multiplicityLattice hβ hwt h.F_mem h.E_mem h.le_iSup l
  obtain hO | hO := hO
  · have := h.isDomain
    have := Submodule.free_of_projective_of_isPrincipalIdealRing
      (⊤ : Submodule O (multiplicityLattice β u L l))
    exact .of_equiv Submodule.topEquiv
  · have := finite_multiplicityLattice hβ hwt h l
    exact Module.free_of_flat_of_isLocalRing

/-- The `K`-basis of `H_λ` given by an `O`-basis of `T_λ`. -/
private noncomputable def basisOfMultiplicityLattice {l : Λ} {α : Type*}
    (e : Basis α O (multiplicityLattice β u L l)) : Basis α K (H l) :=
  have := h.isFractionRing
  have hspan :=
    span_multiplicityLattice_eq_top hβ hwt h.F_mem h.E_mem h.le_iSup h.span_eq_top l
  e.ofFractionRingOfSpan (multiplicityLattice β u L l).subtype Subtype.val_injective
    (by rwa [← LinearMap.coe_range, Submodule.range_subtype])

private theorem basisOfMultiplicityLattice_apply {l : Λ} {α : Type*}
    (e : Basis α O (multiplicityLattice β u L l)) (a : α) :
    basisOfMultiplicityLattice hβ hwt h e a = e a :=
  have := h.isFractionRing
  e.ofFractionRingOfSpan_apply _ _ _ a

omit [DecidableEq Λ] in
/-- **Multiplicities are numbers of highest members.** Let `(L, B)` be a crystal basis of
`⨁ V_λ ⊗ H_λ` over a local ring `O` with maximal ideal `𝔪` and fraction field `K`, where each `V_λ`
has a raising basis with distinguished member `u_λ`, and the weights of the `u_λ` are different. If
`O` is a principal ideal ring or `H_λ` is finite-dimensional, then `H_λ` has a basis indexed by the
members of `B` of the weight of `u_λ` that all raising operators map into `𝔪 L`. -/
theorem IsCrystalBasis.nonempty_basis_isotypicHighest {l : Λ}
    (hO : IsPrincipalIdealRing O ∨ FiniteDimensional K (H l)) :
    Nonempty (Basis (isotypicHighest E β wt u L B l) K (H l)) := by
  classical
  have := free_multiplicityLattice hβ hwt h hO
  let e := Module.Free.chooseBasis O (multiplicityLattice β u L l)
  -- The classes of `e` and those of the highest members are bases of `T_λ / 𝔪 T_λ`.
  let e' : Basis _ (O ⧸ maximalIdeal O) _ := .mk (e.linearIndependent_mk_smul_top (maximalIdeal O))
    (e.span_mk_smul_top (maximalIdeal O)).ge
  exact ⟨basisOfMultiplicityLattice hβ hwt h
    (e.reindex (e'.indexEquiv (h.multiplicityResidueBasis hβ hwt l)))⟩

omit [DecidableEq Λ] in
/-- Under the hypotheses of `TauCeti.IsCrystalBasis.nonempty_basis_isotypicHighest`, the dimension
of `H_λ` is the number of members of `B` of the weight of `u_λ` that all raising operators map into
`𝔪 L`, as natural numbers: if `H_λ` is infinite-dimensional, both sides are `0`. -/
theorem IsCrystalBasis.finrank_eq_card_isotypicHighest {l : Λ}
    (hO : IsPrincipalIdealRing O ∨ FiniteDimensional K (H l)) :
    finrank K (H l) = Nat.card (isotypicHighest E β wt u L B l) :=
  (h.nonempty_basis_isotypicHighest hβ hwt hO).elim finrank_eq_nat_card_basis

/-! ### The decomposition -/

/-- `H_λ` has a basis that generates `T_λ` over `O` and consists of the coefficients at `u_λ` of the
highest members, modulo `𝔪 T_λ`. -/
private theorem exists_basis_sub_mem {l : Λ}
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      FiniteDimensional K (H l)) :
    ∃ t : Basis (isotypicHighest E β wt u L B l) K (H l),
      Submodule.span O (Set.range t) = multiplicityLattice β u L l ∧
        ∀ b, t b - isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l) ∈
          maximalIdeal O • multiplicityLattice β u L l := by
  have := free_multiplicityLattice hβ hwt h (hO.imp_left And.left)
  let b' := h.multiplicityResidueBasis hβ hwt l
  have hb' := h.multiplicityResidueBasis_apply hβ hwt l
  obtain ⟨e, he⟩ : ∃ e : Basis _ O (multiplicityLattice β u L l),
      ∀ b, Submodule.Quotient.mk (e b) = b' b := by
    obtain ⟨-, σ, hσ⟩ | hfin := hO
    · exact b'.exists_basis_mk_eq_of_section σ hσ
    · have := finite_multiplicityLattice hβ hwt h l
      exact ⟨.liftOfLeJacobson (ringJacobson_eq_maximalIdeal O).ge b'
        (fun b => ⟨_, h.isotypicCoord_mem_multiplicityLattice hβ hwt
          (isotypicHighest_subset l b.property) l (u l)⟩)
        fun b => (hb' b).symm, fun b => by rw [Basis.liftOfLeJacobson_apply, hb']⟩
  let t := basisOfMultiplicityLattice hβ hwt h e
  have ht (b) : t b = e b := basisOfMultiplicityLattice_apply hβ hwt h e b
  refine ⟨t, ?_, fun b => ?_⟩
  · rw [show ⇑t = fun b => (e b : H l) from funext ht]
    exact e.span_range_coe
  · have h1 := (he b).trans (hb' b)
    rw [Submodule.Quotient.eq, Submodule.mem_smul_top_iff] at h1
    rw [ht]
    exact h1

/-- If `t` is congruent modulo `𝔪 T_λ` to the coefficient at `u_λ` of a highest member `b`, then
`u_λ ⊗ t` is congruent to `b` modulo `𝔪 L`. -/
private theorem isotypicIncl_sub_mem {l : Λ} {b : ⨁ l, V l ⊗[K] H l}
    (hb : b ∈ isotypicHighest E β wt u L B l) {t : H l}
    (ht : t - isotypicCoord β l (u l) b ∈ maximalIdeal O • multiplicityLattice β u L l) :
    isotypicIncl β l (u l) t - b ∈ maximalIdeal O • L := by
  have h1 := isotypicIncl_mem_smul (hβ l).mem_span h.F_mem (u l) ht
  rw [map_sub] at h1
  simpa using sub_mem h1 (sub_isotypicIncl_mem hβ hwt h hb)

/-- If `t` is congruent modulo `𝔪 T_λ` to the coefficient at `u_λ` of a highest member, and `c` is a
member of `β_λ` that is a word in the `Fₖ` applied to `u_λ` modulo `𝔪 L_λ`, where `L_λ` is the
`O`-span of `β_λ`, then `c ⊗ t` is congruent to a member of `B` modulo `𝔪 L`. -/
private theorem exists_isotypicIncl_sub_mem {l : Λ} {b : ⨁ l, V l ⊗[K] H l}
    (hb : b ∈ isotypicHighest E β wt u L B l) {t : H l}
    (ht : t - isotypicCoord β l (u l) b ∈ maximalIdeal O • multiplicityLattice β u L l) {j : ι l}
    (hgen : ∃ w : List κ, (w.map (F l)).prod (β l (u l)) - β l j ∈
      maximalIdeal O • Submodule.span O (Set.range (β l))) :
    ∃ b' ∈ B, isotypicIncl β l j t - b' ∈ maximalIdeal O • L := by
  have hbB := isotypicHighest_subset l hb
  have htT : t ∈ multiplicityLattice β u L l := by
    simpa only [sub_add_cancel] using add_mem (Submodule.smul_le_right ht)
      (h.isotypicCoord_mem_multiplicityLattice hβ hwt hbB l (u l))
  have hu := isotypicIncl_sub_mem hβ hwt h hb ht
  obtain ⟨w, hw⟩ := hgen
  -- `c ⊗ t` is the word `w` applied to `b`.
  have hc : isotypicIncl β l j t - (w.map fun k => isotypicMap H fun l => F l k).prod b ∈
      maximalIdeal O • L := by
    let φ : V l →ₗ[K] ⨁ l, V l ⊗[K] H l :=
      lof K Λ (fun l => V l ⊗[K] H l) l ∘ₗ (TensorProduct.mk K (V l) (H l)).flip t
    have hφ (v : V l) : φ v = lof K Λ (fun l => V l ⊗[K] H l) l (v ⊗ₜ t) := by
      rw [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    have hφL : Submodule.span O (Set.range (β l)) ≤ L.comap (φ.restrictScalars O) :=
      Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i => by
        simpa [hφ, isotypicIncl_apply] using isotypicIncl_mem (hβ l).mem_span h.F_mem i htT
    have h1 := Submodule.map_mem_smul (g := φ) (fun v hv => by simpa using hφL hv) hw
    have h2 := h.list_prod_F_mem_smul w hu
    rw [map_sub, isotypicIncl_apply, prod_isotypicMap_lof_tmul] at h2
    rw [map_sub, hφ, hφ] at h1
    simpa [isotypicIncl_apply] using sub_mem h2 h1
  obtain h0 | ⟨b', hb', hbb'⟩ := h.list_prod_F_mem_or_exists hbB w
  · -- Otherwise `t`, and with it `b`, would vanish modulo `𝔪`.
    refine absurd ?_ (h.notMem_smul hbB)
    have h1 : isotypicIncl β l j t ∈ maximalIdeal O • L := by simpa using add_mem hc h0
    have h2 := (mem_smul_iff_coord_mem hβ hwt h).mp h1 l j
    rw [isotypicCoord_isotypicIncl_self] at h2
    simpa using sub_mem (isotypicIncl_mem_smul (hβ l).mem_span h.F_mem (u l) h2) hu
  · exact ⟨b', hb', by simpa using add_mem hc hbb'⟩

/-- **Uniqueness of crystal bases.** Let `(L, B)` be a crystal basis of `⨁ V_λ ⊗ H_λ` over a local
ring `O` with maximal ideal `𝔪` and fraction field `K`, for lowering operators `Fₖ` and raising
operators `Eₖ`, where each `V_λ` has a raising basis `β_λ` with distinguished member `u_λ` and the
weights of the `u_λ` are different. Suppose that every member of `β_λ` is a word in the `Fₖ` applied
to `u_λ` modulo `𝔪 L_λ`, where `L_λ` is the `O`-span of `β_λ`. Suppose also that `O` is a principal
ideal ring and the quotient map from `O` to its residue field has a ring homomorphism as a section,
or that all `H_λ` are finite-dimensional. Then the `H_λ` have bases `t`, indexed by the members of
`B` of the weight of `u_λ` that all `Eₖ` map into `𝔪 L`, such that

* the `O`-span of `t` is `T_λ = {h ∈ H_λ | u_λ ⊗ h ∈ L}` (`TauCeti.multiplicityLattice`), so `L` is
  the direct sum of the `L_λ ⊗ T_λ`;
* `u_λ ⊗ t_b` is `b` modulo `𝔪 L`;
* modulo `𝔪 L`, the `c ⊗ t_b` for `c` in `β_λ` are the members of `B`. -/
theorem IsCrystalBasis.exists_basis_of_isotypic
    (hgen : ∀ l j, ∃ w : List κ, (w.map (F l)).prod (β l (u l)) - β l j ∈
      maximalIdeal O • Submodule.span O (Set.range (β l)))
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ l, FiniteDimensional K (H l)) :
    ∃ t : ∀ l, Basis (isotypicHighest E β wt u L B l) K (H l),
      (∀ l, Submodule.span O (Set.range (t l)) = multiplicityLattice β u L l) ∧
      (∀ l b, lof K Λ (fun l => V l ⊗[K] H l) l (β l (u l) ⊗ₜ t l b) - b ∈
        maximalIdeal O • L) ∧
      (∀ l j b, ∃ b' ∈ B, lof K Λ (fun l => V l ⊗[K] H l) l (β l j ⊗ₜ t l b) - b' ∈
        maximalIdeal O • L) ∧
      ∀ b' ∈ B, ∃ l j b, lof K Λ (fun l => V l ⊗[K] H l) l (β l j ⊗ₜ t l b) - b' ∈
        maximalIdeal O • L := by
  choose t hspan ht using fun l => exists_basis_sub_mem hβ hwt h (hO.imp_right fun hO => hO l)
  simp only [← isotypicIncl_apply]
  have hmem (l j b) := exists_isotypicIncl_sub_mem hβ hwt h (Subtype.property b) (ht l b) (hgen l j)
  refine ⟨t, hspan, fun l b => isotypicIncl_sub_mem hβ hwt h b.property (ht l b), hmem, ?_⟩
  -- The members of `B` that are congruent to some `c ⊗ t_b` generate `L` modulo `𝔪 L`.
  let A := {b' ∈ B | ∃ l j b, isotypicIncl β l j (t l b) - b' ∈ maximalIdeal O • L}
  suffices hA : L ≤ Submodule.span O A ⊔ maximalIdeal O • L from
    fun b' hb' => (h.subset_of_le_span_sup (Set.sep_subset B _) hA hb').right
  intro x hx
  refine mem_of_forall_lof_tmul_isotypicCoord_mem β
    (A := (Submodule.span O A ⊔ maximalIdeal O • L).toAddSubmonoid) fun l j => ?_
  have hle : multiplicityLattice β u L l ≤
      (Submodule.span O A ⊔ maximalIdeal O • L).comap ((isotypicIncl β l j).restrictScalars O) := by
    rw [← hspan l]
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun b => ?_)
    obtain ⟨c, hc, hcb⟩ := hmem l j b
    simpa using add_mem (Submodule.mem_sup_right (S := Submodule.span O A) hcb)
      (Submodule.mem_sup_left (Submodule.subset_span ⟨hc, l, j, b, hcb⟩))
  simpa [isotypicIncl_apply] using hle ((mem_iff_coord_mem hβ hwt h).mp hx l j)

end TauCeti
