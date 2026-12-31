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
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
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

For this we assume that the `H_λ` are finite-dimensional, or that `O` is a principal ideal ring and
the quotient map from `O` to its residue field has a ring homomorphism as a section. An example of
the latter is the localization of `k[v]` at `v`.

For the statement on `B` we show that every coordinate of `L / 𝔪 L` for the basis of the `c ⊗ t_b`
is a coordinate for the basis given by `B`. For `c = u_λ` this is the description of the highest
members. For another `c`, some `Eₖ` detects `c` by its coefficient at some `c'`, so the coordinate
at `c ⊗ t_b` is that at `c' ⊗ t_b` after `Eₖ`, on elements of the weight of `c`. The transpose of
`Eₖ` maps the coordinate at a member of `B` to `0` or to the coordinate at another member.

## Main definitions

* `TauCeti.isotypicHighest`: the members of `B` of the weight of `u_λ` that are killed by all `Eₖ`
  modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.multiplicityResidueBasis`: the basis of `T_λ / 𝔪 T_λ` formed by the
  classes of the coefficients of these members at `u_λ`.

## Main results

* `TauCeti.IsRaisingBasis.isotypicIncl_mem_isotypicHighest_iff`: an element `u_λ ⊗ h` lies in
  `isotypicHighest` if and only if it lies in `B`. Here `K` can be a ring without zero divisors.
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

/-! ### Highest members -/

section Highest

variable {Λ κ X K O : Type*} [CommRing K] [CommRing O] [IsLocalRing O] [Algebra O K]
  {V H : Λ → Type*} {ι : Λ → Type*}
  [∀ l, AddCommGroup (V l)] [∀ l, Module K (V l)] [∀ l, Module O (V l)]
  [∀ l, IsScalarTower O K (V l)]
  [∀ l, AddCommGroup (H l)] [∀ l, Module K (H l)] [∀ l, Module O (H l)]
  [∀ l, IsScalarTower O K (H l)]
  {F E : ∀ l, κ → End K (V l)} {shift : κ → X → X} {β : ∀ l, Basis (ι l) K (V l)}
  {wt : ∀ l, ι l → X} {u : ∀ l, ι l}
  {L : Submodule O (⨁ l, V l ⊗[K] H l)} {B : Set (⨁ l, V l ⊗[K] H l)}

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

/-- The members of `isotypicHighest` are members of `B`. -/
theorem isotypicHighest_subset (l : Λ) : isotypicHighest E β wt u L B l ⊆ B :=
  fun _ hb => (mem_isotypicHighest_iff.mp hb).left

/-- Suppose that `K` has no zero divisors, and let `β_λ` be a raising basis of `V_λ` with
distinguished member `u_λ`. Then `u_λ ⊗ h` lies in `isotypicHighest` if and only if it lies in `B`:
it has the weight of `u_λ`, and the raising operators kill it. -/
theorem IsRaisingBasis.isotypicIncl_mem_isotypicHighest_iff [DecidableEq Λ] [NoZeroDivisors K]
    {l : Λ}
    (hβ : IsRaisingBasis O (F l) (E l) shift (β l) (wt l) (u l)) {h : H l} :
    isotypicIncl β l (u l) h ∈ isotypicHighest E β wt u L B l ↔ isotypicIncl β l (u l) h ∈ B := by
  refine mem_isotypicHighest_iff.trans <| and_iff_left
    ⟨isotypicIncl_mem_isotypicWeightSpace β wt l (u l) h, fun k => ?_⟩
  rw [isotypicMap_isotypicIncl, hβ.raising_apply_eq_zero, TensorProduct.zero_tmul, map_zero]
  exact zero_mem _

end Highest

variable {Λ κ X K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra O K]
  {V H : Λ → Type*} {ι : Λ → Type*}
  [∀ l, AddCommGroup (V l)] [∀ l, Module K (V l)] [∀ l, Module O (V l)]
  [∀ l, IsScalarTower O K (V l)]
  [∀ l, AddCommGroup (H l)] [∀ l, Module K (H l)] [∀ l, Module O (H l)]
  [∀ l, IsScalarTower O K (H l)]
  {F E : ∀ l, κ → End K (V l)} {shift : κ → X → X} {β : ∀ l, Basis (ι l) K (V l)}
  {wt : ∀ l, ι l → X} {u : ∀ l, ι l}
  {L : Submodule O (⨁ l, V l ⊗[K] H l)} {B : Set (⨁ l, V l ⊗[K] H l)} [DecidableEq Λ]

/-- Two elements of `T_λ` have the same class in `T_λ / 𝔪 T_λ` if and only if their difference lies
in `𝔪 T_λ`. -/
private theorem mk_eq_mk_iff {l : Λ} {x y : multiplicityLattice β u L l} :
    (Submodule.Quotient.mk x : multiplicityLattice β u L l ⧸
      (maximalIdeal O • ⊤ : Submodule O (multiplicityLattice β u L l))) =
      Submodule.Quotient.mk y ↔ (x : H l) - y ∈ maximalIdeal O • multiplicityLattice β u L l := by
  rw [Submodule.Quotient.eq, Submodule.mem_smul_top_iff, Submodule.coe_sub]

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

/-- The coefficients at `u_λ` of the members of `B` that are not highest lie in `𝔪 T_λ`. -/
private theorem isotypicCoord_mem_smul_of_notMem {l : Λ} {d : ⨁ l, V l ⊗[K] H l} (hd : d ∈ B)
    (hdl : d ∉ isotypicHighest E β wt u L B l) :
    isotypicCoord β l (u l) d ∈ maximalIdeal O • multiplicityLattice β u L l := by
  obtain ⟨μ, hμ⟩ := h.exists_mem d hd
  rcases ne_or_eq (wt l (u l)) μ with hne | rfl
  · rw [mem_isotypicWeightSpace_iff.mp hμ l (u l) hne]
    exact zero_mem _
  obtain ⟨k, hk⟩ : ∃ k, isotypicMap H (fun l => E l k) d ∉ maximalIdeal O • L := by
    by_contra! hall
    exact hdl (mem_isotypicHighest_iff.mpr ⟨hd, hμ, hall⟩)
  -- `d` is `Fₖ Eₖ d` modulo `𝔪 L`, and `Eₖ` kills the part of `d` at `V_λ`.
  obtain ⟨c, hc, hdc⟩ := (h.E_mem_or_exists k d hd).resolve_left hk
  have hFE := (h.F_sub_mem_iff_of_sub_mem k hdc (y := d) (y' := d) (by simp)).mpr
    ((h.F_sub_mem_iff k c hc d hd).mpr hdc)
  have hE (j : ι l) : isotypicCoord β l j (isotypicMap H (fun l => E l k) d) = 0 := by
    rw [isotypicCoord_isotypicMap (s := {u l}) _ l j fun m hm => mem_isotypicWeightSpace_iff.mp hμ l
      m (mt ((hβ l).eq_of_wt_eq m) (by simpa using hm)), Finset.sum_singleton,
      (hβ l).raising_apply_eq_zero, map_zero, _root_.zero_apply, zero_smul]
  have hF := (mem_smul_iff_coord_mem hβ hwt h).mp hFE l (u l)
  rw [map_sub, isotypicCoord_isotypicMap (s := ∅) _ l (u l) fun m _ => hE m, Finset.sum_empty,
    zero_sub] at hF
  exact neg_mem_iff.mp hF

/-- The coefficients at `u_λ` of the highest members generate `T_λ` modulo `𝔪 T_λ`. -/
private theorem multiplicityLattice_le_span_sup (l : Λ) :
    multiplicityLattice β u L l ≤
      Submodule.span O (Set.range fun b : isotypicHighest E β wt u L B l =>
        isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)) ⊔
        maximalIdeal O • multiplicityLattice β u L l := by
  have hle : L ≤ (Submodule.span O (Set.range fun b : isotypicHighest E β wt u L B l =>
      isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)) ⊔
        maximalIdeal O • multiplicityLattice β u L l).comap
          ((isotypicCoord β l (u l)).restrictScalars O) := by
    refine h.le_span_sup.trans (sup_le (Submodule.span_le.mpr fun d hd => ?_) fun x hx => ?_)
    · rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.restrictScalars_apply]
      by_cases hdl : d ∈ isotypicHighest E β wt u L B l
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨d, hdl⟩, rfl⟩)
      · exact Submodule.mem_sup_right (isotypicCoord_mem_smul_of_notMem hβ hwt h hd hdl)
    · rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
      exact Submodule.mem_sup_right ((mem_smul_iff_coord_mem hβ hwt h).mp hx l (u l))
  intro t ht
  simpa using hle (isotypicIncl_mem (hβ l).mem_span h.F_mem (u l) ht)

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

/-- Under the hypotheses of `TauCeti.IsCrystalBasis.multiplicityResidueBasis`, the member of this
basis at `b` is the class of the coefficient of `b` at `u_λ`. -/
@[simp]
theorem IsCrystalBasis.multiplicityResidueBasis_apply (l : Λ)
    (b : isotypicHighest E β wt u L B l) :
    h.multiplicityResidueBasis hβ hwt l b = Submodule.Quotient.mk
      ⟨_, h.isotypicCoord_mem_multiplicityLattice hβ hwt (isotypicHighest_subset l b.property) l
        (u l)⟩ := by
  rw [IsCrystalBasis.multiplicityResidueBasis, Basis.mk_apply]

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
  e.ofFractionRingOfSpan (multiplicityLattice β u L l).subtype (Submodule.subtype_injective _)
    (by rwa [← LinearMap.coe_range, Submodule.range_subtype])

private theorem basisOfMultiplicityLattice_apply {l : Λ} {α : Type*}
    (e : Basis α O (multiplicityLattice β u L l)) (a : α) :
    basisOfMultiplicityLattice hβ hwt h e a = e a := by
  simp only [basisOfMultiplicityLattice, Basis.ofFractionRingOfSpan_apply, Submodule.subtype_apply]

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
  · rw [ht]
    exact mk_eq_mk_iff.mp ((he b).trans (hb' b))

/-- If `t` is congruent modulo `𝔪 T_λ` to the coefficient at `u_λ` of a highest member `b`, then
`u_λ ⊗ t` is congruent to `b` modulo `𝔪 L`. -/
private theorem isotypicIncl_sub_mem {l : Λ} {b : ⨁ l, V l ⊗[K] H l}
    (hb : b ∈ isotypicHighest E β wt u L B l) {t : H l}
    (ht : t - isotypicCoord β l (u l) b ∈ maximalIdeal O • multiplicityLattice β u L l) :
    isotypicIncl β l (u l) t - b ∈ maximalIdeal O • L := by
  have h1 := isotypicIncl_mem_smul (hβ l).mem_span h.F_mem (u l) ht
  rw [map_sub] at h1
  simpa using sub_mem h1 (sub_isotypicIncl_mem hβ hwt h hb)

/-! ### Coordinates modulo `𝔪` -/

/-- The coordinate of the class of an element of `L` at `c ⊗ t_b`, where `c` is a member of `β_λ`
and `t_b ∈ T_λ` is the coefficient at `u_λ` of the highest member `b`. -/
private noncomputable def residueCoord (l : Λ) (j : ι l) (b : isotypicHighest E β wt u L B l) :
    L →ₗ[O] O ⧸ maximalIdeal O :=
  ((h.multiplicityResidueBasis hβ hwt l).coord b).restrictScalars O ∘ₗ
    (maximalIdeal O • ⊤ : Submodule O (multiplicityLattice β u L l)).mkQ ∘ₗ
      ((isotypicCoord β l j).restrictScalars O).restrict
        fun _ hx => (mem_iff_coord_mem hβ hwt h).mp hx l j

/-- `residueCoord` is a coordinate for `multiplicityResidueBasis` of the class of a coefficient. -/
private theorem residueCoord_apply {l : Λ} (j : ι l) (b : isotypicHighest E β wt u L B l) (x : L) :
    residueCoord hβ hwt h l j b x = (h.multiplicityResidueBasis hβ hwt l).repr
      (Submodule.Quotient.mk ⟨isotypicCoord β l j x,
        (mem_iff_coord_mem hβ hwt h).mp x.property l j⟩) b := by
  rw [residueCoord, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.mkQ_apply, Basis.coord_apply]
  exact congrArg (fun z => (h.multiplicityResidueBasis hβ hwt l).repr (Submodule.Quotient.mk z) b)
    (LinearMap.restrict_apply _ x)

/-- `residueCoord` at `c ⊗ t_b` depends only on the coefficient at `c` modulo `𝔪 T_λ`. -/
private theorem residueCoord_eq_of_sub_mem {l : Λ} {j j' : ι l}
    (b : isotypicHighest E β wt u L B l) {x y : L}
    (hxy : isotypicCoord β l j x - isotypicCoord β l j' y ∈
      maximalIdeal O • multiplicityLattice β u L l) :
    residueCoord hβ hwt h l j b x = residueCoord hβ hwt h l j' b y := by
  rw [residueCoord_apply, residueCoord_apply]
  exact congrArg (fun z => (h.multiplicityResidueBasis hβ hwt l).repr z b) (mk_eq_mk_iff.mpr hxy)

/-- `residueCoord` at `c ⊗ t_b` vanishes if the coefficient at `c` lies in `𝔪 T_λ`. -/
private theorem residueCoord_eq_zero {l : Λ} {j : ι l} (b : isotypicHighest E β wt u L B l) {x : L}
    (hx : isotypicCoord β l j x ∈ maximalIdeal O • multiplicityLattice β u L l) :
    residueCoord hβ hwt h l j b x = 0 :=
  (residueCoord_eq_of_sub_mem hβ hwt h (j' := j) b (y := 0) (by simpa using hx)).trans (map_zero _)

/-- If the coefficient of `x` at a member `c` of `β_λ` is `t_b'` modulo `𝔪 T_λ`, then the coordinate
of `x` at `c ⊗ t_b` is `1` for `b = b'` and `0` otherwise. -/
private theorem residueCoord_eq_single {l : Λ} {j : ι l} (b b' : isotypicHighest E β wt u L B l)
    {x : L} (hx : isotypicCoord β l j x - isotypicCoord β l (u l) (b' : ⨁ l, V l ⊗[K] H l) ∈
      maximalIdeal O • multiplicityLattice β u L l) :
    residueCoord hβ hwt h l j b x = Finsupp.single b' 1 b := by
  rw [← (h.multiplicityResidueBasis hβ hwt l).repr_self b', h.multiplicityResidueBasis_apply,
    residueCoord_apply]
  exact congrArg (fun z => (h.multiplicityResidueBasis hβ hwt l).repr z b) (mk_eq_mk_iff.mpr hx)

/-- Elements of `L` with the same coordinates are congruent modulo `𝔪 L`. -/
private theorem sub_mem_smul_of_residueCoord_eq {x y : L}
    (hxy : ∀ l j b, residueCoord hβ hwt h l j b x = residueCoord hβ hwt h l j b y) :
    (x : ⨁ l, V l ⊗[K] H l) - y ∈ maximalIdeal O • L := by
  refine (mem_smul_iff_coord_mem hβ hwt h).mpr fun l j => ?_
  rw [map_sub]
  exact mk_eq_mk_iff.mp <| (h.multiplicityResidueBasis hβ hwt l).ext_elem fun b => by
    simpa only [residueCoord_apply] using hxy l j b

/-- An element of `L` all of whose coordinates vanish lies in `𝔪 L`. -/
private theorem mem_smul_of_residueCoord_eq_zero {x : L}
    (hx : ∀ l j b, residueCoord hβ hwt h l j b x = 0) :
    (x : ⨁ l, V l ⊗[K] H l) ∈ maximalIdeal O • L := by
  simpa using sub_mem_smul_of_residueCoord_eq hβ hwt h (y := 0)
    fun l j b => (hx l j b).trans (map_zero _).symm

/-- `residueCoord` at `u_λ ⊗ t_b` is the coordinate at the member `b` of `B`. -/
private theorem residueCoord_highest {l : Λ} (b : isotypicHighest E β wt u L B l) (d : B) :
    residueCoord hβ hwt h l (u l) b ⟨d, h.subset d.property⟩ =
      Finsupp.single (⟨b, isotypicHighest_subset l b.property⟩ : B) 1 d := by
  classical
  by_cases hd : (d : ⨁ l, V l ⊗[K] H l) ∈ isotypicHighest E β wt u L B l
  · rw [residueCoord_eq_single hβ hwt h b ⟨d, hd⟩ (by simp), Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [Subtype.ext_iff, eq_comm]
  · rw [residueCoord_eq_zero hβ hwt h b (isotypicCoord_mem_smul_of_notMem hβ hwt h d.property hd),
      Finsupp.single_eq_of_ne]
    rintro rfl
    exact hd b.property

/-- Let `Eₖ` detect the member `c` of `β_λ` by its coefficient at `c'`. If the coordinate at
`c' ⊗ t_b` is the coordinate at a member of `B`, then so is the coordinate at `c ⊗ t_b`. -/
private theorem exists_residueCoord_eq_single_of_raising {l : Λ} {k : κ} {j j' : ι l}
    (hdet : ∀ m, wt l m = wt l j → ∃ a ∈ maximalIdeal O,
      (β l).repr (E l k (β l m)) j' = Finsupp.single j (1 : K) m + algebraMap O K a)
    (b : isotypicHighest E β wt u L B l) {c' : B}
    (hc' : ∀ d : B, residueCoord hβ hwt h l j' b ⟨d, h.subset d.property⟩ =
      Finsupp.single c' 1 d) :
    ∃ c : B, ∀ d : B, residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ =
      Finsupp.single c 1 d := by
  -- If the coordinate does not vanish at `d`, then it is `1`, and `Eₖ d` is `c'` modulo `𝔪 L`.
  have hB (d : B) (hd : residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ ≠ 0) :
      residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ = 1 ∧
        isotypicMap H (fun l => E l k) (d : ⨁ l, V l ⊗[K] H l) - c' ∈ maximalIdeal O • L := by
    obtain ⟨μ, hμ⟩ := h.exists_mem d d.property
    obtain rfl : wt l j = μ := by
      by_contra hne
      refine hd (residueCoord_eq_zero hβ hwt h b ?_)
      rw [mem_isotypicWeightSpace_iff.mp hμ l j hne]
      exact zero_mem _
    have hE := residueCoord_eq_of_sub_mem hβ hwt h b
      (x := ⟨_, h.E_mem k d (h.subset d.property)⟩) (y := ⟨d, h.subset d.property⟩)
      (isotypicCoord_isotypicMap_sub_mem hdet hμ
        ((mem_iff_coord_mem hβ hwt h).mp (h.subset d.property) l))
    obtain h0 | ⟨d', hd', hdd'⟩ := h.E_mem_or_exists k d d.property
    · exact absurd (hE.symm.trans <| residueCoord_eq_zero hβ hwt h b <|
        (mem_smul_iff_coord_mem hβ hwt h).mp h0 l j') hd
    · have h1 := residueCoord_eq_of_sub_mem hβ hwt h (j := j') (j' := j') b
        (x := ⟨_, h.E_mem k d (h.subset d.property)⟩) (y := ⟨d', h.subset hd'⟩)
        (by simpa only [map_sub] using (mem_smul_iff_coord_mem hβ hwt h).mp hdd' l j')
      have h2 := (hE.symm.trans h1).trans (hc' ⟨d', hd'⟩)
      obtain rfl : (⟨d', hd'⟩ : B) = c' := by
        by_contra hne
        exact hd (h2.trans (Finsupp.single_eq_of_ne hne))
      exact ⟨h2.trans Finsupp.single_eq_same, hdd'⟩
  -- The coordinate does not vanish on `B`, as it is `1` at `c ⊗ t_b`.
  obtain ⟨c, hc⟩ : ∃ c : B, residueCoord hβ hwt h l j b ⟨c, h.subset c.property⟩ ≠ 0 := by
    by_contra! hall
    have h0 : residueCoord hβ hwt h l j b = 0 :=
      h.linearMap_eq_of_eqOn (fun _ ha => ResidueField.smul_eq_zero_of_mem_maximalIdeal ha)
        fun d hd => (hall ⟨d, hd⟩).trans (LinearMap.zero_apply _).symm
    have h1 := residueCoord_eq_single hβ hwt h (j := j) b b (x := ⟨_, isotypicIncl_mem
      (hβ l).mem_span h.F_mem j (h.isotypicCoord_mem_multiplicityLattice hβ hwt
        (isotypicHighest_subset l b.property) l (u l))⟩) (by simp)
    rw [h0, LinearMap.zero_apply, Finsupp.single_eq_same] at h1
    exact zero_ne_one h1
  refine ⟨c, fun d => ?_⟩
  by_cases hd : residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ = 0
  · rw [hd, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hc hd
  · -- `c` and `d` are both `Fₖ c'` modulo `𝔪 L`.
    have hF (d : B) (hd : residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ ≠ 0) :=
      (h.F_sub_mem_iff k c' c'.property d d.property).mpr (hB d hd).right
    obtain rfl : d = c := Subtype.ext <| h.eq_of_sub_mem_smul d.property c.property <| by
      simpa using sub_mem (hF c hc) (hF d hd)
    rw [(hB d hd).left, Finsupp.single_eq_same]

/-- Every coordinate at `c ⊗ t_b` is the coordinate at a member of `B`. The proof is by induction on
the length `n` of the words in the raising operators that kill some `x ∈ L` of the weight of `c`
whose coefficient at `c` does not vanish modulo `𝔪 T_λ`. -/
private theorem exists_residueCoord_eq_single {l : Λ} (b : isotypicHighest E β wt u L B l) (n : ℕ) :
    ∀ j, ∀ x ∈ L, x ∈ isotypicWeightSpace H β wt (wt l j) →
      x ∈ End.wordKer (fun k => isotypicMap H fun l => E l k) n →
      isotypicCoord β l j x ∉ maximalIdeal O • multiplicityLattice β u L l →
      ∃ c : B, ∀ d : B, residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ =
        Finsupp.single c 1 d := by
  induction n with
  | zero =>
    intro j x _ _ h0 hx
    rw [show x = 0 by simpa using h0, map_zero] at hx
    exact absurd (zero_mem _) hx
  | succ n ih =>
    intro j x hxL hxw h0 hx
    by_cases hj : j = u l
    · subst hj
      exact ⟨_, residueCoord_highest hβ hwt h b⟩
    obtain ⟨k, j', hdet⟩ := (hβ l).exists_repr_eq_single_add j hj
    have hE : isotypicCoord β l j' (isotypicMap H (fun l => E l k) x) ∉
        maximalIdeal O • multiplicityLattice β u L l := fun hE => hx <| by
      simpa using sub_mem hE (isotypicCoord_isotypicMap_sub_mem (g := fun l => E l k) hdet hxw
        ((mem_iff_coord_mem hβ hwt h).mp hxL l))
    have hEw := isotypicMap_mem_isotypicWeightSpace (fun l => (hβ l).wt_eq_shift k) hxw
    have hj' : wt l j' = shift k (wt l j) := by
      by_contra hne
      rw [mem_isotypicWeightSpace_iff.mp hEw l j' hne] at hE
      exact hE (zero_mem _)
    obtain ⟨c', hc'⟩ := ih j' _ (h.E_mem k x hxL) (hj' ▸ hEw) ((End.mem_wordKer_succ _).mp h0 k) hE
    exact exists_residueCoord_eq_single_of_raising hβ hwt h hdet b hc'

/-- For every member `c` of `β_λ` and every highest member `b` there is a member `c_b` of `B` such
that the coordinate at `c ⊗ t_b` is the coordinate at `c_b`. -/
private theorem exists_forall_residueCoord_eq_single (l : Λ) (j : ι l)
    (b : isotypicHighest E β wt u L B l) :
    ∃ c : B, ∀ d : B, residueCoord hβ hwt h l j b ⟨d, h.subset d.property⟩ =
      Finsupp.single c 1 d := by
  have hbT := h.isotypicCoord_mem_multiplicityLattice hβ hwt (isotypicHighest_subset l b.property) l
    (u l)
  obtain ⟨n, hn⟩ := (End.iSup_wordKer_eq_top_iff _).mp
    (iSup_wordKer_isotypicMap_eq_top fun l => (hβ l).iSup_wordKer_eq_top)
    (isotypicIncl β l j (isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l)))
  refine exists_residueCoord_eq_single hβ hwt h b n j _
    (isotypicIncl_mem (hβ l).mem_span h.F_mem j hbT)
    (isotypicIncl_mem_isotypicWeightSpace β wt l j _) hn fun h0 => ?_
  rw [isotypicCoord_isotypicIncl_self] at h0
  refine (h.multiplicityResidueBasis hβ hwt l).ne_zero b ?_
  rwa [h.multiplicityResidueBasis_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_top_iff]

/-- Let `t_b ∈ T_λ` be congruent modulo `𝔪 T_λ` to the coefficients at `u_λ` of the highest members
`b`. Then the `c ⊗ t_b` for `c` in `β_λ` are the members of `B`, modulo `𝔪 L`. -/
private theorem exists_isotypicIncl_sub_mem {t : ∀ l, isotypicHighest E β wt u L B l → H l}
    (ht : ∀ l b, t l b - isotypicCoord β l (u l) (b : ⨁ l, V l ⊗[K] H l) ∈
      maximalIdeal O • multiplicityLattice β u L l) :
    (∀ l j b, ∃ b' ∈ B, isotypicIncl β l j (t l b) - b' ∈ maximalIdeal O • L) ∧
      ∀ b' ∈ B, ∃ l j b, isotypicIncl β l j (t l b) - b' ∈ maximalIdeal O • L := by
  choose c hc using exists_forall_residueCoord_eq_single hβ hwt h
  have htT (l b) : t l b ∈ multiplicityLattice β u L l := by
    simpa only [sub_add_cancel] using add_mem (Submodule.smul_le_right (ht l b))
      (h.isotypicCoord_mem_multiplicityLattice hβ hwt (isotypicHighest_subset l b.property) l (u l))
  have hL (l j b) := isotypicIncl_mem (hβ l).mem_span h.F_mem j (htT l b)
  have hself (l) (j : ι l) (b b') :
      residueCoord hβ hwt h l j b' ⟨_, hL l j b⟩ = Finsupp.single b 1 b' :=
    residueCoord_eq_single hβ hwt h b' b (by simpa using ht l b)
  have hmem (l j b) : isotypicIncl β l j (t l b) - c l j b ∈ maximalIdeal O • L := by
    refine sub_mem_smul_of_residueCoord_eq hβ hwt h (x := ⟨_, hL l j b⟩)
      (y := ⟨_, h.subset (c l j b).property⟩) fun l' j' b' => ?_
    refine Eq.trans ?_ (hc l' j' b' (c l j b)).symm
    by_cases hcc : c l j b = c l' j' b'
    · -- The two coordinates agree on `B`, so they are equal.
      have heq : residueCoord hβ hwt h l' j' b' = residueCoord hβ hwt h l j b :=
        h.linearMap_eq_of_eqOn (fun _ ha => ResidueField.smul_eq_zero_of_mem_maximalIdeal ha)
          fun d hd => (hc l' j' b' ⟨d, hd⟩).trans (hcc ▸ (hc l j b ⟨d, hd⟩).symm)
      rw [heq, hself, hcc, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hcc]
      rcases eq_or_ne l l' with rfl | hl
      · rcases eq_or_ne j' j with rfl | hj
        · rw [hself, Finsupp.single_eq_of_ne]
          rintro rfl
          exact hcc rfl
        · exact residueCoord_eq_zero hβ hwt h b' (by simp [hj])
      · exact residueCoord_eq_zero hβ hwt h b' (by simp [hl])
  refine ⟨fun l j b => ⟨_, (c l j b).property, hmem l j b⟩, fun d hd => ?_⟩
  by_contra! hno
  refine h.notMem_smul hd (mem_smul_of_residueCoord_eq_zero hβ hwt h (x := ⟨d, h.subset hd⟩)
    fun l j b => ?_)
  rw [hc l j b ⟨d, hd⟩, Finsupp.single_eq_of_ne]
  intro hdc
  have hd' := hmem l j b
  rw [← hdc] at hd'
  exact hno l j b hd'

/-- **Uniqueness of crystal bases.** Let `(L, B)` be a crystal basis of `⨁ V_λ ⊗ H_λ` over a local
ring `O` with maximal ideal `𝔪` and fraction field `K`, for lowering operators `Fₖ` and raising
operators `Eₖ`, where each `V_λ` has a raising basis `β_λ` with distinguished member `u_λ` and the
weights of the `u_λ` are different. Suppose that `O` is a principal ideal ring and the quotient map
from `O` to its residue field has a ring homomorphism as a section, or that all `H_λ` are
finite-dimensional. Then the `H_λ` have bases `t`, indexed by the members of `B` of the weight of
`u_λ` that all `Eₖ` map into `𝔪 L`, such that

* the `O`-span of `t` is `T_λ = {h ∈ H_λ | u_λ ⊗ h ∈ L}` (`TauCeti.multiplicityLattice`), so `L` is
  the direct sum of the `L_λ ⊗ T_λ`, where `L_λ` is the `O`-span of `β_λ`;
* `u_λ ⊗ t_b` is `b` modulo `𝔪 L`;
* modulo `𝔪 L`, the `c ⊗ t_b` for `c` in `β_λ` are the members of `B`. -/
theorem IsCrystalBasis.exists_basis_of_isotypic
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
  exact ⟨t, hspan, fun l b => isotypicIncl_sub_mem hβ hwt h b.property (ht l b),
    exists_isotypicIncl_sub_mem hβ hwt h ht⟩

end TauCeti
