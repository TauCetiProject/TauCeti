/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Levi
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.Order.Extension.Refine
import TauCeti.Order.Preorder.StrictRank
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Coinvariants.Unitriangular
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
import TauCeti.RepresentationTheory.Smooth.Jacquet.Embedding
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RepresentationTheory.Smooth.UOperator.LocallyFinite
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Nonarchimedean
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import TauCeti.Topology.Instances.Matrix

/-!
# Irreducible smooth representations of `GL_n(F)` are admissible

Let `F` be a nonarchimedean local field and `k` an uncountable algebraically closed field, such as
`ℂ`, in which the order of the residue field of `F` is nonzero. This file proves that every
irreducible smooth representation `V` of `GL_n(F)`, or of a standard Levi subgroup of `GL_n(F)`,
over `k` is admissible: the vectors fixed by a compact open subgroup form a finite-dimensional
space. Neither a central character nor a classification of the irreducible representations is
assumed.

## The proof

For a ranking `c` of the indices let `P_c = M_c N_c` be the standard parabolic subgroup, its
standard Levi subgroup and its unipotent radical. A representation of `M_c` is treated as a
representation `V` of `P_c` that is trivial on `N_c`; for constant `c` this is a representation of
`GL_n(F)`. We may assume that `c` is monotone. For `P_b ≤ P_c` let `V(N_b)` be the span of the
vectors `n v - v` with `n ∈ N_b`. Choose a monotone `b` with `P_b ≤ P_c`, `V ≠ V(N_b)` and `N_b` as
large as possible (`Representation.exists_monotone_coinvariantsKer_unitriangularSubgroup_ne_top`).
As `P_c ⧸ P_b` is compact, `V` is finitely generated over `P_b`, so `V ⧸ V(N_b)` has an irreducible
quotient `σ`, inflated from `M_b` (`TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist`).
By `Representation.IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero` it suffices that `σ` is
admissible. Now write `c` for `b`.

Let `C` be the trace on `P_c` of a small principal congruence subgroup, and for a diagonal matrix
`t` with entries `ϖ ^ a i`, where `a` is antitone, let `U_t = e_C ∘ σ(t)` on `σ^C`. These operators
commute, and by the Cartan decomposition of `M_c`
(`TauCeti.exists_eq_map_mul_diagGL_zpow_mul_map_of_mem_leviSubgroup`) together with Schur's lemma
they generate `σ^C`, up to the action of the integral points of `P_c`, from any nonzero vector. So
`σ^C` is finite-dimensional if each `U_t` is locally finite
(`Representation.finite_invariants_of_forall_isLocallyFinite`). If `t` is central in `M_c`, then
`σ(t)` is a scalar. Otherwise `t` contracts `N_{c'} ∩ M_c` for some standard parabolic subgroup
`P_{c'}` strictly contained in `P_c`. The choice of `c` gives `σ = σ(N_{c'} ∩ M_c)`, and `U_t` is
locally nilpotent.

## Main results

* `Representation.IsIrreducible.isAdmissible_blockTriangularGroup`: irreducible smooth
  representations of a standard parabolic subgroup that are trivial on its unipotent radical are
  admissible.
* `Representation.IsIrreducible.isAdmissible_leviSubgroup`: irreducible smooth representations of a
  standard Levi subgroup of `GL_n(F)` are admissible.
* `Representation.IsIrreducible.isAdmissible_generalLinearGroup`: irreducible smooth representations
  of `GL_n(F)` are admissible.

## References

* J. N. Bernstein, *Representations of p-adic groups*, lecture notes by K. E. Rumelhart, Harvard
  University, 1992, Chapter II, §1.3, Theorem 12, p. 37 (irreducible representations of reductive
  groups are admissible), and Harish-Chandra's theorem, pp. 34–36. The proof here follows the same
  two steps, the reduction to a representation with `σ = σ(N)` for all smaller parabolic subgroups
  and the action of the elements `e_K λ e_K` on it, with an irreducible quotient over the parabolic
  subgroup in place of an embedding in an induced representation, and with local finiteness in place
  of compactness of matrix coefficients modulo the centre.
-/

public section

open Filter Matrix OrderDual Topology ValuativeRel TauCeti

namespace Representation

universe w

variable {I F k : Type*} {V : Type w} [Fintype I] [LinearOrder I] [DecidableEq I] [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field k] [AddCommGroup V]
  [Module k V]

/-! ### Irreducible representations of a standard parabolic trivial on its unipotent radical -/

section Parabolic

variable {α : Type*} [LinearOrder α] {c : I → α} {σ : Representation k (blockTriangularGroup F c) V}

omit [LinearOrder I] in
/-- The block-central torus acts by scalars on an irreducible smooth representation of `P_c`
trivial on `N_c`. -/
private theorem exists_apply_blockCocharacter_eq_smul [IsAlgClosed k] [Uncountable k]
    [σ.IsIrreducible] [IsSmooth σ]
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (ϖ : Fˣ) (s : α → ℤ) {t : blockTriangularGroup F c}
    (ht : (t : GL I F) = blockCocharacter c ϖ s) : ∃ x : k, ∀ v, σ t v = x • v := by
  refine IsIrreducible.exists_forall_apply_eq_smul_of_isSmooth (ρ := σ)
    (fun _ ↦ QuotientGroup.countable_of_isOpen) (σ t) fun g v ↦ ?_
  rw [← map_inclusion_leviProjection hN g, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← map_mul, ← map_mul]
  congr 2
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ht]
  exact (commute_blockCocharacter (leviProjection c F g).property ϖ s).eq

/-- The trace `C` on `P_c` of a principal congruence subgroup of positive level splits along any two
decreasing diagonal matrices of uniformizer powers. -/
private theorem exists_eq_mul_forall_conj_mem (hc : Monotone c) {r : ℕ} (hr : r ≠ 0)
    {π : 𝒪[F]} {ϖ : Fˣ} (hϖ : (π : F) = ϖ) {C : Subgroup (blockTriangularGroup F c)}
    (hC : C = ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf (blockTriangularGroup F c))
    {a a' : I → ℤ} (ha : Antitone a) (ha' : Antitone a') {t t' : blockTriangularGroup F c}
    (ht : (t : GL I F) = blockCocharacter id ϖ a) (ht' : (t' : GL I F) = blockCocharacter id ϖ a')
    {g : blockTriangularGroup F c} (hg : g ∈ C) :
    ∃ x y : blockTriangularGroup F c, g = x * y ∧ t * x * t⁻¹ ∈ C ∧
      ∀ j : ℕ, (t' ^ j)⁻¹ * y * t' ^ j ∈ C := by
  subst hC
  exact exists_eq_mul_forall_blockCocharacter_conj_mem (b := id) (fun _ _ h ↦ hc h.le)
    ((Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪[F]).ge)
    ((Algebra.algebraMap_ofSubsemiring_apply 𝒪[F] π).trans hϖ) (ha.antitoneOn _)
    (ha'.antitoneOn _) ht ht' hg

/-- Let `σ` be a smooth representation of `P_c`, trivial on `N_c`, such that `σ = σ(N_{c'})` for
every standard parabolic subgroup `P_{c'}` strictly contained in `P_c`. Then the operator `U_t` of a
decreasing diagonal matrix `t` of uniformizer powers is locally finite if `t` is not central in
`M_c`. -/
private theorem isLocallyFinite_invariantsUOperator_of_lt [IsSmooth σ] (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (hσ : ∀ c' : I → ℤ, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
      (∃ i j, c i = c j ∧ c' i < c' j) →
      Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) = ⊤)
    {r : ℕ} (hr : r ≠ 0) {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ} (hϖ : (π : F) = ϖ)
    {C : Subgroup (blockTriangularGroup F c)} [CompactSpace C] (hA : HasUnitProOrder k C)
    (hC : C = ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf (blockTriangularGroup F c))
    {a : I → ℤ} (ha : Antitone a) {t : blockTriangularGroup F c}
    (ht : (t : GL I F) = blockCocharacter id ϖ a) {i₀ j₀ : I} (hij : c i₀ = c j₀)
    (hlt : a j₀ < a i₀) : (σ.invariantsUOperator C hA t).IsLocallyFinite ⊥ := by
  -- Split every block between the exponents that are `< a i₀` and those that are not.
  let e : I → ℕ := fun i ↦ if a i < a i₀ then 1 else 0
  have he : Monotone e := fun i j h ↦ by
    have := ha h
    simp only [e]; split_ifs <;> omega
  have hcr {i j : I} (h : c i = c j) : strictRank c i = strictRank c j := by
    simp only [strictRank_def, h]
  have hcc' (i j : I) (h : c i < c j) :
      2 * (strictRank c i : ℤ) + e i < 2 * (strictRank c j : ℤ) + e j := by
    have := strictRank_lt_strictRank_of_lt h
    have : e i ≤ 1 := by simp only [e]; split_ifs <;> omega
    omega
  have htop := hσ (fun i ↦ 2 * (strictRank c i : ℤ) + e i)
    (fun i j h ↦ by
      have := strictRank_le_strictRank_of_le (hc h); have := he h; dsimp; omega) hcc'
    ⟨i₀, j₀, hij, by simp [e, hcr hij, hlt]⟩
  have hker := htop.ge.trans <|
    coinvariantsKer_unitriangularSubgroup_subgroupOf_le (e := e) hN fun i j hij h ↦ by
      have := hcr hij; omega
  -- So every vector is killed by a power of `U_t`.
  refine Module.End.isLocallyFinite_of_forall_exists_pow_apply_eq_zero fun v ↦ ?_
  -- Large powers of `t` conjugate every element of `N_e` into `C`.
  have hev : ∀ n ∈ (unitriangularSubgroup e F ⊓ leviSubgroup c F).subgroupOf
      (blockTriangularGroup F c), ∀ᶠ j : ℕ in atTop, t ^ j * n * (t ^ j)⁻¹ ∈ C := fun n hn ↦ by
    have h := eventually_blockCocharacter_nsmul_mul_mul_inv_mem_map_ker
      (b := (id : I → I)) (lev := e) ((IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit) hϖ (a := a)
      (fun i j h ↦ by simp only [e] at h; split_ifs at h <;> simp <;> omega) r
      (Subgroup.mem_subgroupOf.1 hn).1
    filter_upwards [h] with j hj
    rw [blockCocharacter_nsmul] at hj
    rw [hC, Subgroup.mem_subgroupOf]
    simpa [ht] using hj
  obtain ⟨j, hj⟩ := (eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer hA hev
    (hker (Submodule.mem_top (x := (v : V))))).exists
  refine ⟨j, Subtype.ext ?_⟩
  rw [invariantsUOperator_pow _ _ _ fun l g hg ↦ ?_, coe_invariantsUOperator_apply, hj,
    ZeroMemClass.coe_zero]
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_eq_mul_forall_conj_mem hc hr hϖ hC ha ha ht ht hg
  exact ⟨x, y, hxy, hx, hy l⟩

/-- Let `σ` be an irreducible smooth representation of `P_c`, trivial on `N_c`, such that
`σ = σ(N_{c'})` for every standard parabolic subgroup `P_{c'}` strictly contained in `P_c`. Then the
operator `U_t` of a decreasing diagonal matrix `t` of uniformizer powers is locally finite. -/
private theorem isLocallyFinite_invariantsUOperator [IsAlgClosed k] [Uncountable k]
    [σ.IsIrreducible] [IsSmooth σ] (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (hσ : ∀ c' : I → ℤ, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
      (∃ i j, c i = c j ∧ c' i < c' j) →
      Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) = ⊤)
    {r : ℕ} (hr : r ≠ 0) {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ} (hϖ : (π : F) = ϖ)
    {C : Subgroup (blockTriangularGroup F c)} [CompactSpace C] (hA : HasUnitProOrder k C)
    (hC : C = ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf (blockTriangularGroup F c))
    {a : I → ℤ} (ha : Antitone a) {t : blockTriangularGroup F c}
    (ht : (t : GL I F) = blockCocharacter id ϖ a) :
    (σ.invariantsUOperator C hA t).IsLocallyFinite ⊥ := by
  by_cases h : ∀ i j, c i = c j → a i = a j
  · -- `t` is central in `M_c`, so `U_t` is a scalar.
    obtain ⟨s, hs⟩ : ∃ s : α → ℤ, s ∘ c = a := ⟨Function.extend c a 0, funext fun i ↦
      Function.FactorsThrough.extend_apply (fun i j ↦ h i j) 0 i⟩
    obtain ⟨x, hx⟩ := exists_apply_blockCocharacter_eq_smul hN ϖ s (t := t) <| by
      rw [ht, blockCocharacter_def, blockCocharacter_def, ← hs]; simp
    have hU : σ.invariantsUOperator C hA t = algebraMap k _ x := by
      ext v
      rw [coe_invariantsUOperator_apply, uOperator_apply, hx, map_smul,
        smoothAverage_apply_of_mem_invariants _ hA v.property, Module.algebraMap_end_apply,
        Submodule.coe_smul]
    exact hU ▸ Module.End.isLocallyFinite_algebraMap x
  · push Not at h
    obtain ⟨i, j, hij, hne⟩ := h
    rcases hne.lt_or_gt with hlt | hlt
    · exact isLocallyFinite_invariantsUOperator_of_lt hc hN hσ hr hπ hϖ hA hC ha ht hij.symm hlt
    · exact isLocallyFinite_invariantsUOperator_of_lt hc hN hσ hr hπ hϖ hA hC ha ht hij hlt

/-- The Cartan decomposition, read on an irreducible smooth representation of `P_c` trivial on
`N_c`: up to a scalar, every operator is that of an element of `K T K`, with `K` the integral points
of `P_c` and `T` the decreasing diagonal matrices of uniformizer powers. -/
private theorem exists_apply_eq_smul_apply_mul_mul [IsAlgClosed k] [Uncountable k]
    [σ.IsIrreducible] [IsSmooth σ] (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ} (hϖ : (π : F) = ϖ) (g : blockTriangularGroup F c) :
    ∃ x ∈ (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range.subgroupOf
        (blockTriangularGroup F c),
      ∃ t ∈ (positiveCocharacterSubmonoid (id : I → I) ϖ).comap (blockTriangularGroup F c).subtype,
      ∃ y ∈ (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range.subgroupOf
        (blockTriangularGroup F c), ∃ z : k, σ g = z • σ (x * t * y) := by
  have hπ' : algebraMap 𝒪[F] F π = ϖ := (Algebra.algebraMap_ofSubsemiring_apply 𝒪[F] π).trans hϖ
  obtain ⟨a, ha, x, hx, y, hy, hxy⟩ := exists_eq_map_mul_diagGL_zpow_mul_map_of_mem_leviSubgroup
    hπ hπ' (leviProjection c F g).property
  have hP {h : GL I F} (hh : h ∈ leviSubgroup c F) : h ∈ blockTriangularGroup F c :=
    leviSubgroup_le_blockTriangularGroup hh
  -- Add to `a` a function of `c` that decreases fast enough to make the sum decreasing.
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : I × I ↦ a p.2 - a p.1
  let s : α → ℤ := fun x ↦ -(B * (Finset.univ.filter fun i ↦ c i < x).card)
  have hs : Antitone (s ∘ c + a) := fun i j hij ↦ by
    simp only [s, Pi.add_apply, Function.comp_apply, ← strictRank_def]
    rcases (hc hij).eq_or_lt with h | h
    · simp only [strictRank_def, h]; gcongr; exact ha i j h hij
    · have hr : (strictRank c i : ℤ) + 1 ≤ strictRank c j := by
        exact_mod_cast strictRank_lt_strictRank_of_lt h
      nlinarith [hB (i, j), hB (i, i)]
  have hdiag : blockCocharacter id ϖ (s ∘ c + a) =
      blockCocharacter c ϖ s * GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i := by
    rw [blockCocharacter_add, blockCocharacter_def, blockCocharacter_def, blockCocharacter_def]
    simp
  let z : blockTriangularGroup F c := ⟨_, hP (blockCocharacter_mem_leviSubgroup ϖ s)⟩
  obtain ⟨l, hl⟩ := exists_apply_blockCocharacter_eq_smul hN ϖ (-s) (t := z⁻¹)
    (blockCocharacter_neg ϖ s).symm
  have hx' := map_mem_leviSubgroup (algebraMap 𝒪[F] F) hx
  have hy' := map_mem_leviSubgroup (algebraMap 𝒪[F] F) hy
  refine ⟨⟨_, hP hx'⟩, Subgroup.mem_subgroupOf.2 ⟨x, rfl⟩,
    ⟨_, hP (hdiag ▸ mul_mem (blockCocharacter_mem_leviSubgroup ϖ s) (diagGL_mem_leviSubgroup c _))⟩,
    ϖ.blockCocharacter_mem_positiveCocharacterSubmonoid hs,
    ⟨_, hP hy'⟩, Subgroup.mem_subgroupOf.2 ⟨y, rfl⟩, l, ?_⟩
  rw [← map_inclusion_leviProjection hN g]
  ext v
  rw [LinearMap.smul_apply, ← hl, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  refine Subtype.ext ?_
  have hcomm := (commute_blockCocharacter hx' ϖ s).eq
  simp only [z, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, hdiag, hxy]
  rw [← mul_assoc (GeneralLinearGroup.map _ x), ← hcomm]
  group

/-- Let `σ` be an irreducible smooth representation of `P_c`, trivial on `N_c`, such that
`σ = σ(N_{c'})` for every standard parabolic subgroup `P_{c'}` strictly contained in `P_c`. If the
trace `C` on `P_c` of a principal congruence subgroup of positive level has invertible pro-order,
then `σ^C` is finite-dimensional. -/
private theorem finite_invariants_of_forall_coinvariantsKer_eq_top [IsAlgClosed k] [Uncountable k]
    [σ.IsIrreducible] [IsSmooth σ] (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (hσ : ∀ c' : I → ℤ, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
      (∃ i j, c i = c j ∧ c' i < c' j) →
      Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) = ⊤)
    {r : ℕ} (hr : r ≠ 0) {C : Subgroup (blockTriangularGroup F c)} [CompactSpace C]
    (hA : HasUnitProOrder k C)
    (hC : C = ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf (blockTriangularGroup F c)) :
    Module.Finite k (invariants (σ.comp C.subtype)) := by
  rcases eq_or_ne (invariants (σ.comp C.subtype)) ⊥ with h₀ | h₀
  · rw [h₀]; infer_instance
  -- A nonzero vector of `σ^C` generates `σ`, so the criterion in terms of the `U_t` applies.
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) (by simpa using hπ.ne_zero)
  have hT {t : blockTriangularGroup F c} (ht : t ∈ (positiveCocharacterSubmonoid (id : I → I)
      ϖ).comap (blockTriangularGroup F c).subtype) :
      ∃ a : I → ℤ, Antitone a ∧ (t : GL I F) = blockCocharacter id ϖ a :=
    let ⟨a, ha, h⟩ := mem_positiveCocharacterSubmonoid_iff.1 ht
    ⟨a, ha, h.symm⟩
  have hK : (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range ≤
      Subgroup.normalizer ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk
        (𝓂[F] ^ r))).ker.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) : Set (GL I F)) :=
    le_trans (by rw [Subgroup.normalizer_eq_top, MonoidHom.range_eq_map])
      (Subgroup.le_normalizer_map _)
  -- The principal congruence subgroup has finite index in `GL_n(𝒪[F])`, as `𝒪[F] ⧸ 𝓂[F] ^ r` is
  -- finite.
  have hindex : ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).relIndex
        (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range ≠ 0 := by
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
    exact (Subgroup.finiteIndex_of_le le_sup_left).index_ne_zero
  refine σ.finite_invariants_of_forall_isLocallyFinite C hA
    (hC ▸ (Subgroup.comap_mono hK).trans (Subgroup.le_normalizer_comap _))
    (hC ▸ Subgroup.relIndex_comap_ne_zero _ hindex)
    (T := (positiveCocharacterSubmonoid (id : I → I) ϖ).comap (blockTriangularGroup F c).subtype)
    (fg_comap_subtype_positiveCocharacterSubmonoid id ϖ c)
    (fun t ht t' ht' ↦ Subtype.ext (commute_of_mem_positiveCocharacterSubmonoid ht ht').eq)
    (fun t ht t' ht' g hg ↦ ?_) (fun t ht ↦ ?_)
    (exists_apply_eq_smul_apply_mul_mul hc hN hπ (Units.val_mk0 _).symm)
    (Set.finite_singleton v) (Set.singleton_subset_iff.2 hv) ?_
  · obtain ⟨a, ha, hta⟩ := hT ht
    obtain ⟨a', ha', hta'⟩ := hT ht'
    obtain ⟨x, y, hxy, hx, hy⟩ :=
      exists_eq_mul_forall_conj_mem hc hr (Units.val_mk0 _).symm hC ha ha' hta hta' hg
    exact ⟨x, y, hxy, hx, by simpa using hy 1⟩
  · obtain ⟨a, ha, hta⟩ := hT ht
    exact isLocallyFinite_invariantsUOperator hc hN hσ hr hπ (Units.val_mk0 _).symm hA hC ha hta
  · simpa using IsIrreducible.span_range_apply_eq_top (ρ := σ) hv₀

/-- **Irreducible cuspidal representations of standard Levi subgroups are admissible.** Let `σ` be
an irreducible smooth representation of `P_c`, trivial on `N_c`, such that `σ = σ(N_{c'})` for every
standard parabolic subgroup `P_{c'}` strictly contained in `P_c`. Then `σ` is admissible. -/
private theorem isAdmissible_of_forall_coinvariantsKer_eq_top
    [IsAlgClosed k] [Uncountable k] [σ.IsIrreducible] [IsSmooth σ]
    (hq : IsUnit (Nat.card 𝓀[F] : k)) (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (hσ : ∀ c' : I → ℤ, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
      (∃ i j, c i = c j ∧ c' i < c' j) →
      Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) = ⊤) : IsAdmissible σ := by
  let K (r : ℕ) : OpenSubgroup (GL I F) :=
    ⟨(GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)), isOpen_map_ker_map_quotientMk r⟩
  refine IsAdmissible.of_forall_le (p := fun r ↦ r ≠ 0 ∧ HasUnitProOrder k (K r))
    (U := fun r ↦ (K r : Subgroup (GL I F)).subgroupOf (blockTriangularGroup F c))
    (fun U _ ↦ ?_) fun r ⟨hr, hA⟩ ↦ ?_
  · -- The subgroups `K r` of invertible pro-order are arbitrarily small.
    obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ _ _ |>.1 U.mem_nhds_one
    obtain ⟨W', hW'c, hW', hW'W⟩ :=
      (GeneralLinear.hasCofinalUnitProOrder F I hq).exists_openSubgroup_subset hW
    obtain ⟨r, hr, hrW⟩ :=
      (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1 W'.mem_nhds_one
    exact ⟨r, ⟨hr, hW'.mono_openSubgroup (H := K r) hW'c hrW⟩,
      fun g hg ↦ hWU (hW'W (hrW (Subgroup.mem_subgroupOf.1 hg)))⟩
  · have hKc : IsCompact (K r : Set (GL I F)) := isCompact_map_ker_map_quotientMk r
    let C : Subgroup (blockTriangularGroup F c) :=
      (K r : Subgroup (GL I F)).subgroupOf (blockTriangularGroup F c)
    have : CompactSpace C := isCompact_iff_compactSpace.1
      (OpenSubgroup.isCompact_comap_subtype hKc isClosed_blockTriangularGroup)
    have : Module.Finite k (invariants (σ.comp C.subtype)) :=
      finite_invariants_of_forall_coinvariantsKer_eq_top hc hN hσ hr (hA.comap_subtype hKc _) rfl
    infer_instance

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Let `σ` be a nonzero representation of `P_c`, trivial on `N_c`. Among the standard parabolic
subgroups `P_{c'} ≤ P_c` with `σ ≠ σ(N_{c'})` there is a minimal one. -/
private theorem exists_minimal_coinvariantsKer_ne_top [Nontrivial V] (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1) :
    ∃ c' : I → ℤ, Monotone c' ∧ (∀ i j, c i < c j → c' i < c' j) ∧
      Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) ≠ ⊤ ∧
      ∀ c'' : I → ℤ, Monotone c'' → (∀ i j, c' i < c' j → c'' i < c'' j) →
        (∃ i j, c' i = c' j ∧ c'' i < c'' j) →
        Coinvariants.ker (σ.comp ((unitriangularSubgroup c'' F).subgroupOf
          (blockTriangularGroup F c)).subtype) = ⊤ := by
  -- Start from `c` itself, with its values replaced by integers.
  have : IsTrivial (σ.comp ((unitriangularSubgroup (fun i ↦ (strictRank c i : ℤ)) F).subgroupOf
      (blockTriangularGroup F c)).subtype) :=
    ⟨fun u ↦ hN u <| unitriangularSubgroup_le_of_lt_imp_lt
      (fun i j h ↦ strictRank_lt_strictRank_iff.1 (Int.ofNat_lt.1 h))
        (Subgroup.mem_subgroupOf.1 u.property)⟩
  obtain ⟨c', hc', hcc', h⟩ := exists_monotone_coinvariantsKer_unitriangularSubgroup_ne_top
    (σ := σ) (c₀ := fun i ↦ (strictRank c i : ℤ))
    (fun i j h ↦ Int.ofNat_le.2 (strictRank_le_strictRank_of_le (hc h)))
    (coinvariantsKer_eq_bot.trans_ne bot_ne_top)
  exact ⟨c', hc', fun i j h ↦ hcc' i j (Int.ofNat_lt.2 (strictRank_lt_strictRank_of_lt h)), h⟩

omit [LinearOrder I] in
/-- Let `σ` be a finitely generated smooth representation of `P_c`, and let `P_{c'} ≤ P_c` be a
standard parabolic subgroup with `σ ≠ σ(N_{c'})`. Then the restriction of `σ` to `P_{c'}` has an
irreducible smooth quotient that is inflated from `M_{c'}`. -/
private theorem exists_surjective_intertwiningMap_comp_leviProjection {β : Type*}
    [LinearOrder β] [Module.Finite (MonoidAlgebra k (blockTriangularGroup F c)) σ.asModule]
    [IsSmooth σ] {c' : I → β} (hle : blockTriangularGroup F c' ≤ blockTriangularGroup F c)
    (hσ : Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
      (blockTriangularGroup F c)).subtype) ≠ ⊤) :
    ∃ (σ' : SmoothRep.{w} k (leviSubgroup c' F)) (_ : σ'.obj.ρ.IsIrreducible)
      (f : IntertwiningMap (σ.comp ((blockTriangularGroup F c').subgroupOf
          (blockTriangularGroup F c)).subtype)
        ((σ'.obj.ρ.comp (leviProjection c' F)).comp
          (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)), Function.Surjective f := by
  have := compactSpace_quotient_blockTriangularGroup_subgroupOf hle
  let P := (blockTriangularGroup F c').subgroupOf (blockTriangularGroup F c)
  let τ : Representation k P V := σ.comp P.subtype
  -- The Levi projection of `P_{c'}`, as a quotient map from `P` with kernel `N_{c'}`.
  let e : P ≃ₜ* blockTriangularGroup F c' := Subgroup.subgroupOfContinuousMulEquivOfLe hle
  let ψ : P →ₜ* leviSubgroup c' F :=
    (continuousLeviProjection c' F).comp e.toContinuousMonoidHom
  have hψ : (ψ : P →* leviSubgroup c' F) =
      (leviProjection c' F).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom := by
    rw [ContinuousMonoidHom.toMonoidHom_comp, toMonoidHom_continuousLeviProjection]
    exact MonoidHom.ext fun p ↦ congrArg (leviProjection c' F)
      (DFunLike.congr_fun (Subgroup.subgroupOfContinuousMulEquivOfLe_toMulEquiv hle) p)
  have hker : (ψ : P →* leviSubgroup c' F).ker = ((unitriangularSubgroup c' F).subgroupOf
      (blockTriangularGroup F c')).map (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom := by
    rw [hψ, ← ker_leviProjection]
    exact (leviProjection c' F).ker_comp_mulEquiv (Subgroup.subgroupOfEquivOfLe hle)
  -- `V ⧸ V(N_{c'})` is finitely generated over `P` and nonzero.
  have : Module.Finite (MonoidAlgebra k P) τ.asModule :=
    finite_asModule_comp_subtype_of_compactSpace_quotient (ρ := σ) P
  have : Module.Finite (MonoidAlgebra k P)
      (τ.toCoinvariants (ψ : P →* leviSubgroup c' F).ker).asModule :=
    finite_asModule_of_surjective (toCoinvariantsMkQ _ _) (Coinvariants.mk_surjective _)
  have : Nontrivial (Coinvariants (τ.comp (ψ : P →* leviSubgroup c' F).ker.subtype)) :=
    Submodule.Quotient.nontrivial_iff.2 <| by
      rwa [hker, coinvariantsKer_comp_subtype_map_subgroupOf σ
        (unitriangularSubgroup_le_blockTriangularGroup c') hle]
  obtain ⟨σ', hσ', h⟩ := SmoothRep.exists_surjective_intertwiningMap_charTwist
    (isOpenQuotientMap_continuousLeviProjection.isQuotientMap.comp e.toHomeomorph.isQuotientMap)
    (φ := ψ) isSmoothCharacter_one (fun _ _ ↦ one_apply _) (.of τ)
  rw [charTwist_one, hψ, ← MonoidHom.comp_assoc] at h
  exact ⟨σ', hσ', h⟩

/-- The case of a monotone ranking of a linearly ordered index type. -/
private theorem isAdmissible_of_monotone [IsAlgClosed k] [Uncountable k] [σ.IsIrreducible]
    [IsSmooth σ] (hq : IsUnit (Nat.card 𝓀[F] : k)) (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1) :
    IsAdmissible σ := by
  have := (inferInstance : σ.IsIrreducible).nontrivial
  obtain ⟨c', hc', hcc', hctop, hmax⟩ := exists_minimal_coinvariantsKer_ne_top hc hN
  have hle := blockTriangularGroup_le_of_lt_imp_lt (R := F) hcc'
  have := compactSpace_quotient_blockTriangularGroup_subgroupOf hle
  let q := Subgroup.subgroupOfEquivOfLe hle
  obtain ⟨σ', hσ', f, hf⟩ := exists_surjective_intertwiningMap_comp_leviProjection hle hctop
  have hl := isOpenQuotientMap_continuousLeviProjection (b := c') (R := F)
  rw [coe_continuousLeviProjection] at hl
  -- The inflation of `σ'` to `P_{c'}` is admissible, since `V = V(N_{c''})` for every
  -- `P_{c''}` strictly contained in `P_{c'}`, and this passes to the quotient.
  have : IsIrreducible (σ'.obj.ρ.comp (leviProjection c' F)) :=
    (MonoidHom.isIrreducible_comp_surjective_iff _ hl.surjective _).2 hσ'
  have : IsSmooth (σ'.obj.ρ.comp (leviProjection c' F)) := IsSmooth.comp hl.continuous
  have : IsAdmissible (σ'.obj.ρ.comp (leviProjection c' F)) := by
    refine isAdmissible_of_forall_coinvariantsKer_eq_top hq hc' (fun u hu ↦ ?_)
      fun c'' hc'' hcc'' hij ↦ ?_
    · rw [MonoidHom.comp_apply, (leviProjection_eq_one_iff u).2 hu, map_one]
    · have hN' := (unitriangularSubgroup_le_blockTriangularGroup (R := F) c'').trans
        (blockTriangularGroup_le_of_lt_imp_lt hcc'')
      have htop := hmax c'' hc'' hcc'' hij
      rw [← coinvariantsKer_comp_subtype_map_subgroupOf σ hN' hle] at htop
      let N' := (unitriangularSubgroup c'' F).subgroupOf (blockTriangularGroup F c')
      have h := (f.res (N'.map q.symm.toMonoidHom).subtype).map_coinvariantsKer_of_surjective
        (by rwa [IntertwiningMap.coe_res])
      rw [htop, Submodule.map_top, IntertwiningMap.toLinearMap_res, LinearMap.range_eq_top.2 hf,
        coinvariantsKer_comp_comp_subtype, Subgroup.map_map] at h
      have hq' : q.toMonoidHom.comp q.symm.toMonoidHom = MonoidHom.id _ :=
        q.toMonoidHom_comp_toMonoidHom_symm
      rw [hq', Subgroup.map_id] at h
      exact h.symm
  have h := (isAdmissible_comp_continuousMulEquiv_iff
    (Subgroup.subgroupOfContinuousMulEquivOfLe hle)).2 this
  rw [Subgroup.subgroupOfContinuousMulEquivOfLe_toMulEquiv, ← MulEquiv.toMonoidHom_eq_coe] at h
  have := hσ'.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : σ'.obj)
  obtain ⟨v, rfl⟩ := hf w
  exact IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero
    (isClosed_blockTriangularGroup.preimage continuous_subtypeVal)
    (f := f) fun h ↦ hw (DFunLike.congr_fun h v)

end Parabolic

/-! ### Irreducible representations of standard Levi subgroups and of `GL_n(F)` -/

/-- **Irreducible smooth representations inflated from a standard Levi subgroup are admissible.**
Let `F` be a nonarchimedean local field and `k` an uncountable algebraically closed field in which
the order of the residue field of `F` is nonzero. Let `c` be a ranking of the indices by a linear
order, with standard parabolic subgroup `P_c = M_c N_c` of `GL_n(F)`. Then every irreducible smooth
representation of `P_c` over `k` that is trivial on `N_c` is admissible. For representations of
`M_c` itself see `Representation.IsIrreducible.isAdmissible_leviSubgroup`. -/
theorem IsIrreducible.isAdmissible_blockTriangularGroup {I α : Type*} [Fintype I] [DecidableEq I]
    [LinearOrder α] {c : I → α} [IsAlgClosed k] [Uncountable k]
    {σ : Representation k (blockTriangularGroup F c) V} [σ.IsIrreducible] [IsSmooth σ]
    (hq : IsUnit (Nat.card 𝓀[F] : k))
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1) :
    IsAdmissible σ :=
  -- Order the indices by their rank, breaking ties arbitrarily.
  let _ : LinearOrder I := refineLinearOrder c
  isAdmissible_of_monotone hq
    (fun _ _ h ↦ not_lt.1 fun h' ↦ (refineLinearOrder_lt_of_lt c h').not_ge h) hN

/-- **Irreducible smooth representations of standard Levi subgroups are admissible.** Let `F` be a
nonarchimedean local field and `k` an uncountable algebraically closed field in which the order of
the residue field of `F` is nonzero. Let `M` be the subgroup of `GL_n(F)` of block diagonal matrices
for a labelling `c` of the indices. Then every irreducible smooth representation of `M` over `k` is
admissible. -/
theorem IsIrreducible.isAdmissible_leviSubgroup {I α : Type*} [Fintype I] [DecidableEq I]
    {c : I → α} [IsAlgClosed k] [Uncountable k] {σ : Representation k (leviSubgroup c F) V}
    [σ.IsIrreducible] [IsSmooth σ] (hq : IsUnit (Nat.card 𝓀[F] : k)) : IsAdmissible σ := by
  -- Order the labels arbitrarily, and inflate `σ` to the standard parabolic subgroup.
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have hl := isOpenQuotientMap_continuousLeviProjection (b := c) (R := F)
  rw [coe_continuousLeviProjection] at hl
  have : IsIrreducible (σ.comp (leviProjection c F)) :=
    (MonoidHom.isIrreducible_comp_surjective_iff _ hl.surjective σ).2 inferInstance
  have : IsSmooth (σ.comp (leviProjection c F)) := IsSmooth.comp hl.continuous
  have : IsAdmissible (σ.comp (leviProjection c F)) :=
    isAdmissible_blockTriangularGroup hq fun u hu ↦ by
      rw [MonoidHom.comp_apply, (leviProjection_eq_one_iff u).2 hu, map_one]
  exact IsAdmissible.of_comp_isCoinducing (φ := leviProjection c F) hl.isQuotientMap.isCoinducing
    NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup

/-- **Irreducible smooth representations of `GL_n(F)` are admissible.** Let `F` be a nonarchimedean
local field and `k` an uncountable algebraically closed field in which the order of the residue
field of `F` is nonzero. Then the space of vectors fixed by a compact open subgroup of `GL_n(F)` in
an irreducible smooth representation over `k` is finite-dimensional. -/
theorem IsIrreducible.isAdmissible_generalLinearGroup {I : Type*} [Fintype I] [DecidableEq I]
    [IsAlgClosed k] [Uncountable k] {ρ : Representation k (GL I F) V} [ρ.IsIrreducible]
    [IsSmooth ρ] (hq : IsUnit (Nat.card 𝓀[F] : k)) : IsAdmissible ρ := by
  have := (inferInstance : ρ.IsIrreducible).nontrivial
  -- The whole group is the standard parabolic subgroup of a constant ranking.
  let P := blockTriangularGroup F fun _ : I ↦ ()
  have hP : P = ⊤ := blockTriangularGroup_const F ()
  have : IsIrreducible (ρ.comp P.subtype) := (MonoidHom.isIrreducible_comp_surjective_iff
    P.subtype (fun g ↦ ⟨⟨g, hP ▸ Subgroup.mem_top g⟩, rfl⟩) ρ).2 inferInstance
  have : IsAdmissible (ρ.comp P.subtype) :=
    IsIrreducible.isAdmissible_blockTriangularGroup hq fun u hu ↦ by
      rw [unitriangularSubgroup_const, Subgroup.mem_bot] at hu
      simp [hu]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero isClosed_blockTriangularGroup
    (f := IntertwiningMap.id (ρ.comp P.subtype)) fun h ↦ hv (DFunLike.congr_fun h v)

end Representation
