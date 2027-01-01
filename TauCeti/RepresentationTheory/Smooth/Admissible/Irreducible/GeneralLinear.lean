/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Levi
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Quotient
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.RepresentationTheory.Smooth.UOperator.Finite
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Nonarchimedean
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Irreducible smooth representations of `GL_n(F)` are admissible

Let `F` be a nonarchimedean local field and `k` an uncountable algebraically closed field, such as
`ℂ`, in which the order of the residue field of `F` is nonzero. This file proves that every
irreducible smooth representation `V` of `GL_n(F)` over `k` is admissible: the vectors fixed by a
compact open subgroup form a finite-dimensional space. Neither a central character nor a
classification of the irreducible representations is assumed.

## The proof

For a monotone ranking `c` of the indices let `P_c = M_c N_c` be the standard parabolic subgroup,
its standard Levi subgroup and its unipotent radical, and let `V(N_c)` be the span of the vectors
`ρ(n) v - v` with `n ∈ N_c`. Choose `c` with `V ≠ V(N_c)` and `N_c` as large as possible. As
`GL_n(F) ⧸ P_c` is compact, `V` is finitely generated over `P_c`, so `V ⧸ V(N_c)` has an irreducible
quotient `σ` over `P_c`. By `Representation.IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero`
it suffices that `σ` is admissible.

Let `C` be the trace on `P_c` of a small principal congruence subgroup, and for a diagonal matrix
`t` with entries `ϖ ^ a i`, where `a` is antitone, let `U_t = e_C ∘ σ(t)` on `σ^C`. These operators
commute, and by the Cartan decomposition of `M_c`
(`TauCeti.exists_eq_map_mul_diagonal_zpow_mul_map_of_mem_leviSubgroup`) together with Schur's lemma
they generate `σ^C`, up to the action of the integral points of `P_c`, from any nonzero vector. So
`σ^C` is finite-dimensional if each `U_t` is locally finite
(`Representation.finite_invariants_of_forall_isLocallyFinite`). If `t` is central in `M_c`, then
`σ(t)` is a scalar. Otherwise `t` contracts `N_{c'} ∩ M_c` for some standard parabolic subgroup
`P_{c'}` strictly contained in `P_c`. The choice of `c` gives `σ = σ(N_{c'} ∩ M_c)`, and `U_t` is
locally nilpotent.

## Main results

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

variable {I F k V : Type*} [Fintype I] [LinearOrder I] [DecidableEq I] [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field k] [AddCommGroup V] [Module k V]

/-! ### Irreducible representations of a standard parabolic trivial on its unipotent radical -/

section Parabolic

variable {c : I → ℤ} {σ : Representation k (blockTriangularGroup F c) V}

omit [LinearOrder I] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A representation of `P_c` trivial on `N_c` factors through the projection to `M_c`. -/
private theorem apply_leviProjection
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (p : blockTriangularGroup F c) :
    σ (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection c F p)) = σ p := by
  have h : (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection c F p))⁻¹ * p ∈
      (leviProjection c F).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, leviProjection_inclusion, inv_mul_cancel]
  rw [ker_leviProjection, Subgroup.mem_subgroupOf] at h
  conv_rhs => rw [← mul_inv_cancel_left (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
    (leviProjection c F p)) p, map_mul, hN _ h, mul_one]

omit [LinearOrder I] in
/-- The block-central torus acts by scalars on an irreducible smooth representation of `P_c`
trivial on `N_c`. -/
private theorem exists_apply_blockCocharacter_eq_smul [IsAlgClosed k] [Uncountable k]
    [σ.IsIrreducible] [IsSmooth σ]
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (ϖ : Fˣ) (s : ℤ → ℤ) {t : blockTriangularGroup F c}
    (ht : (t : GL I F) = blockCocharacter c ϖ s) : ∃ x : k, ∀ v, σ t v = x • v := by
  have : SecondCountableTopology (Matrix I I F) :=
    inferInstanceAs (SecondCountableTopology (I → I → F))
  refine IsIrreducible.exists_forall_apply_eq_smul_of_isSmooth (ρ := σ)
    (fun _ ↦ QuotientGroup.countable_of_isOpen) (σ t) fun g v ↦ ?_
  rw [← apply_leviProjection hN g, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 2
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ht]
  exact (commute_blockCocharacter (leviProjection c F g).property ϖ s).eq

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a monotone ranking `c`, the diagonal matrices of uniformizer powers with decreasing
exponents split the trace on `P_c` of a principal congruence subgroup. -/
private theorem exists_eq_mul_forall_conj_mem [IsDiscreteValuationRing 𝒪[F]]
    (hc : Monotone c) {r : ℕ} (hr : r ≠ 0) {π : 𝒪[F]} {ϖ : Fˣ} (hπ : (π : F) = ϖ)
    {C : Subgroup (blockTriangularGroup F c)}
    (hC : C = ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf (blockTriangularGroup F c))
    {a a' : I → ℤ} (ha : Antitone a) (ha' : Antitone a') {t t' : blockTriangularGroup F c}
    (ht : (t : GL I F) = blockCocharacter id ϖ a) (ht' : (t' : GL I F) = blockCocharacter id ϖ a')
    {g : blockTriangularGroup F c} (hg : g ∈ C) :
    ∃ x y : blockTriangularGroup F c, g = x * y ∧ t * x * t⁻¹ ∈ C ∧
      ∀ j : ℕ, (t' ^ j)⁻¹ * y * t' ^ j ∈ C := by
  have hπ' : algebraMap 𝒪[F] F π = ϖ := (Algebra.algebraMap_ofSubsemiring_apply 𝒪[F] π).trans hπ
  have hJ : 𝓂[F] ^ r ≤ Ring.jacobson 𝒪[F] :=
    (Ideal.pow_le_self hr).trans (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪[F]).ge
  have hK := hasIwahoriFactorization_map_ker_map_quotientMk (L := F) (b := (id : I → I)) hJ
  have hpos := blockCocharacter_mem_positiveSubmonoid (b := (id : I → I)) (J := 𝓂[F] ^ r) hπ'
    (ha.antitoneOn _)
  have hpos' := blockCocharacter_mem_positiveSubmonoid (b := (id : I → I)) (J := 𝓂[F] ^ r) hπ'
    (ha'.antitoneOn _)
  subst hC
  obtain ⟨x, hx, y, hxy, hy⟩ := hK.exists_eq_mul_forall_inv_pow_mul_mul_mem hpos' (fun m hm ↦ by
    have h : (⟨blockCocharacter id ϖ a', blockCocharacter_mem_leviSubgroup ϖ a'⟩ :
        leviSubgroup (id : I → I) F) * m = m * ⟨_, blockCocharacter_mem_leviSubgroup ϖ a'⟩ :=
      Subtype.ext (commute_blockCocharacter m.property ϖ a').eq
    rwa [mul_assoc, ← h, inv_mul_cancel_left]) (Subgroup.mem_subgroupOf.1 hg)
  have hxP : x ∈ blockTriangularGroup F c := mem_blockTriangularGroup_iff.2 fun i j hij ↦
    ((mem_unitriangularSubgroup _).1 hx.2).blockTriangular (hc.reflect_lt hij)
  refine ⟨⟨x, hxP⟩, ⟨x, hxP⟩⁻¹ * g, by group, ?_, fun j ↦ ?_⟩
  · simpa [Subgroup.mem_subgroupOf, ht] using ((Subgroup.mem_positiveSubmonoid_iff.1 hpos).1 x hx).1
  · simpa [Subgroup.mem_subgroupOf, ht', hxy] using hy j

omit [LinearOrder I] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Let `σ` be trivial on `N_c`, and let `c'` refine `c`. If `e` refines `c'` inside the blocks of
`c`, then `σ(N_{c'})` is spanned by the vectors `σ(n) v - v` with `n ∈ N_e ∩ M_c`. -/
private theorem coinvariantsKer_subgroupOf_le {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    {c' : I → β} {e : I → γ} (hcc' : ∀ i j, c i < c j → c' i < c' j)
    (he : ∀ i j, c i = c j → e j ≤ e i → c' j ≤ c' i) :
    Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) ≤
      Coinvariants.ker (σ.comp ((unitriangularSubgroup e F ⊓ leviSubgroup c F).subgroupOf
        (blockTriangularGroup F c)).subtype) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨u, w⟩, rfl⟩
  let m : blockTriangularGroup F c :=
    Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (leviProjection c F u)
  have hm : m ∈ (unitriangularSubgroup e F ⊓ leviSubgroup c F).subgroupOf
      (blockTriangularGroup F c) := by
    refine Subgroup.mem_subgroupOf.2 <| Subgroup.mem_inf.2
      ⟨(mem_unitriangularSubgroup _).2 <| blockUnitriangular_iff_forall_le.2 fun i j h ↦ ?_,
        (leviProjection c F u).property⟩
    have hu := (leviProjection_mem_unitriangularSubgroup_iff hcc' u.val).2
      (Subgroup.mem_subgroupOf.1 u.property)
    rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hu
    by_cases hij : c i = c j
    · exact hu i j (he i j hij h)
    · exact ((mem_leviSubgroup c).1 (leviProjection c F u).property i j hij).trans
        (one_apply_ne (ne_of_apply_ne c hij)).symm
  simpa [m, apply_leviProjection hN] using Coinvariants.sub_mem_ker
    (ρ := σ.comp ((unitriangularSubgroup e F ⊓ leviSubgroup c F).subgroupOf _).subtype) ⟨m, hm⟩ w

/-- The operator `U_t` of a decreasing diagonal matrix `t` of uniformizer powers is locally
nilpotent, hence locally finite, if `t` is not central in `M_c`. -/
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
  have hcc' (i j : I) (h : c i < c j) : 2 * c i + e i < 2 * c j + e j := by
    have : e i ≤ 1 := by simp only [e]; split_ifs <;> omega
    omega
  have htop := hσ (fun i ↦ 2 * c i + e i)
    (fun i j h ↦ by have := hc h; have := he h; dsimp; omega) hcc'
    ⟨i₀, j₀, hij, by simp [e, hij, hlt]⟩
  have hker := htop.ge.trans <|
    coinvariantsKer_subgroupOf_le (e := e) hN hcc' fun i j hij h ↦ by omega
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
  rw [invariantsUOperator_pow _ _ _ fun g hg ↦
    exists_eq_mul_forall_conj_mem hc hr hϖ hC ha ha ht ht hg, coe_invariantsUOperator_apply, hj]
  rfl

/-- The operator `U_t` of a decreasing diagonal matrix of uniformizer powers is locally finite. -/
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
    obtain ⟨s, hs⟩ : ∃ s : ℤ → ℤ, s ∘ c = a := ⟨Function.extend c a 0, funext fun i ↦
      Function.FactorsThrough.extend_apply (fun i j ↦ h i j) 0 i⟩
    obtain ⟨x, hx⟩ := exists_apply_blockCocharacter_eq_smul hN ϖ s (t := t) <| by
      rw [ht, blockCocharacter_def, blockCocharacter_def, ← hs]; rfl
    have hU : σ.invariantsUOperator C hA t = algebraMap k _ x := by
      ext v
      rw [coe_invariantsUOperator_apply, uOperator_apply, hx, map_smul,
        smoothAverage_apply_of_mem_invariants _ hA v.property]
      rfl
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
  obtain ⟨a, ha, x, hx, y, hy, hxy⟩ := exists_eq_map_mul_diagonal_zpow_mul_map_of_mem_leviSubgroup
    hπ hπ' (leviProjection c F g).property
  have hP {h : GL I F} (hh : h ∈ leviSubgroup c F) : h ∈ blockTriangularGroup F c :=
    leviSubgroup_le_blockTriangularGroup hh
  -- Add to `a` a function of `c` that decreases fast enough to make the sum decreasing.
  let B : ℤ := ∑ p : I × I, |a p.2 - a p.1|
  have hB (i j : I) : a j - a i ≤ B := (le_abs_self _).trans <|
    Finset.single_le_sum (f := fun p : I × I ↦ |a p.2 - a p.1|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ (i, j))
  have hB₀ : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let s : ℤ → ℤ := fun m ↦ -(B * m)
  have hs : Antitone (s ∘ c + a) := fun i j hij ↦ by
    simp only [s, Pi.add_apply, Function.comp_apply]
    rcases (hc hij).eq_or_lt with h | h
    · rw [h]; gcongr; exact ha i j h hij
    · nlinarith [hB i j]
  have hdiag : blockCocharacter id ϖ (s ∘ c + a) =
      blockCocharacter c ϖ s * GeneralLinearGroup.diagonal fun i ↦ ϖ ^ a i := by
    rw [blockCocharacter_add, blockCocharacter_def, blockCocharacter_def, blockCocharacter_def]
    rfl
  let z : blockTriangularGroup F c := ⟨_, hP (blockCocharacter_mem_leviSubgroup ϖ s)⟩
  obtain ⟨l, hl⟩ := exists_apply_blockCocharacter_eq_smul hN ϖ (-s) (t := z⁻¹)
    (blockCocharacter_neg ϖ s).symm
  have hx' := map_mem_leviSubgroup (algebraMap 𝒪[F] F) hx
  have hy' := map_mem_leviSubgroup (algebraMap 𝒪[F] F) hy
  refine ⟨⟨_, hP hx'⟩, Subgroup.mem_subgroupOf.2 ⟨x, rfl⟩,
    ⟨_, hP (hdiag ▸ mul_mem (blockCocharacter_mem_leviSubgroup ϖ s) (diagGL_mem_leviSubgroup c _))⟩,
    ϖ.blockCocharacter_mem_positiveCocharacterSubmonoid hs,
    ⟨_, hP hy'⟩, Subgroup.mem_subgroupOf.2 ⟨y, rfl⟩, l, ?_⟩
  rw [← apply_leviProjection hN g]
  ext v
  rw [LinearMap.smul_apply, ← hl, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  refine Subtype.ext ?_
  have hcomm := (commute_blockCocharacter hx' ϖ s).eq
  simp only [z, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, hdiag, hxy]
  rw [← mul_assoc (GeneralLinearGroup.map _ x), ← hcomm]
  group

omit [LinearOrder I] in
/-- The integral points of `P_c` normalize the trace on `P_c` of a principal congruence subgroup,
which has finite index in them. -/
private theorem le_normalizer_and_relIndex_ne_zero (c : I → ℤ) (r : ℕ) :
    (GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range.subgroupOf
        (blockTriangularGroup F c) ≤
      Subgroup.normalizer (((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk
        (𝓂[F] ^ r))).ker.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf
          (blockTriangularGroup F c) : Set (blockTriangularGroup F c)) ∧
    (((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subgroupOf
        (blockTriangularGroup F c)).relIndex
      ((GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range.subgroupOf
        (blockTriangularGroup F c)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · refine le_trans (Subgroup.comap_mono ?_) (Subgroup.le_normalizer_comap _)
    refine le_trans ?_ (Subgroup.le_normalizer_map _)
    rw [Subgroup.normalizer_eq_top, MonoidHom.range_eq_map]
  · have : CompactSpace ((GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range.subgroupOf
        (blockTriangularGroup F c)) := isCompact_iff_compactSpace.1 <|
      isClosed_blockTriangularGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
        (HeckeRing.GLn.isCompact_integralGL_integer F I)
    have := Subgroup.quotient_finite_of_isOpen _ <| Subgroup.subgroupOf_isOpen
      ((GeneralLinearGroup.map (n := I) (algebraMap 𝒪[F] F)).range.subgroupOf _) _ <|
      Subgroup.subgroupOf_isOpen (blockTriangularGroup F c) _ <| isOpen_map_ker_map_quotientMk r
    exact Subgroup.finiteIndex_of_finite_quotient.index_ne_zero

omit [LinearOrder I] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The decreasing diagonal matrices of uniformizer powers form a finitely generated submonoid of
`P_c`. -/
private theorem fg_comap_positiveCocharacterSubmonoid [LinearOrder I] (c : I → ℤ) (ϖ : Fˣ) :
    ((positiveCocharacterSubmonoid (id : I → I) ϖ).comap
      (blockTriangularGroup F c).subtype).FG := by
  refine Submonoid.FG.map_injective _ (Subgroup.subtype_injective _) ?_
  rw [Submonoid.map_comap_eq_self]
  · exact fg_positiveCocharacterSubmonoid _ _
  · intro t ht
    obtain ⟨a, -, rfl⟩ := mem_positiveCocharacterSubmonoid_iff.1 ht
    rw [blockCocharacter_def]
    exact ⟨⟨_, leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup c _)⟩, rfl⟩

/-- Let `σ` be an irreducible smooth representation of `P_c`, trivial on `N_c`, such that
`σ = σ(N_{c'})` for every standard parabolic subgroup `P_{c'}` strictly contained in `P_c`. Then `σ`
is admissible. -/
private theorem isAdmissible_of_forall_coinvariantsKer_eq_top [IsAlgClosed k] [Uncountable k]
    [σ.IsIrreducible] [IsSmooth σ] (hq : IsUnit (Nat.card 𝓀[F] : k)) (hc : Monotone c)
    (hN : ∀ u : blockTriangularGroup F c, (u : GL I F) ∈ unitriangularSubgroup c F → σ u = 1)
    (hσ : ∀ c' : I → ℤ, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
      (∃ i j, c i = c j ∧ c' i < c' j) →
      Coinvariants.ker (σ.comp ((unitriangularSubgroup c' F).subgroupOf
        (blockTriangularGroup F c)).subtype) = ⊤) : IsAdmissible σ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let ϖ : Fˣ := Units.mk0 (π : F) (by simpa using hπ.ne_zero)
  let K (r : ℕ) : OpenSubgroup (GL I F) :=
    ⟨(GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (𝓂[F] ^ r))).ker.map
      (GeneralLinearGroup.map (algebraMap 𝒪[F] F)), isOpen_map_ker_map_quotientMk r⟩
  refine IsAdmissible.of_forall_le (p := fun r ↦ r ≠ 0 ∧ HasUnitProOrder k (K r))
    (U := fun r ↦ (K r : Subgroup (GL I F)).subgroupOf (blockTriangularGroup F c))
    (fun U _ ↦ ?_) fun r ⟨hr, hA⟩ ↦ ?_
  · obtain ⟨W, hW, hWU⟩ := mem_nhds_subtype _ _ _ |>.1 U.mem_nhds_one
    obtain ⟨W', hW'c, hW', hW'W⟩ :=
      (GeneralLinear.hasCofinalUnitProOrder F I hq).exists_openSubgroup_subset hW
    obtain ⟨r, hr, hrW⟩ :=
      (hasBasis_nhds_one_map_ker_map_quotientMk I F).mem_iff.1 W'.mem_nhds_one
    exact ⟨r, ⟨hr, hW'.mono_openSubgroup (H := K r) hW'c hrW⟩,
      fun g hg ↦ hWU (hW'W (hrW (Subgroup.mem_subgroupOf.1 hg)))⟩
  let C : Subgroup (blockTriangularGroup F c) :=
    (K r : Subgroup (GL I F)).subgroupOf (blockTriangularGroup F c)
  have hKc : IsCompact (K r : Set (GL I F)) := isCompact_map_ker_map_quotientMk r
  have : CompactSpace C := isCompact_iff_compactSpace.1
    (OpenSubgroup.isCompact_comap_subtype hKc isClosed_blockTriangularGroup)
  have hC : HasUnitProOrder k C := hA.comap_subtype hKc _
  suffices Module.Finite k (invariants (σ.comp C.subtype)) from inferInstance
  by_cases h₀ : ∀ v ∈ invariants (σ.comp C.subtype), v = 0
  · have := (Submodule.eq_bot_iff _).2 h₀
    rw [this]; infer_instance
  push Not at h₀
  obtain ⟨v, hv, hv₀⟩ := h₀
  obtain ⟨hK₀, hCK₀⟩ := le_normalizer_and_relIndex_ne_zero (F := F) c r
  have hT {t : blockTriangularGroup F c} (ht : t ∈ (positiveCocharacterSubmonoid (id : I → I)
      ϖ).comap (blockTriangularGroup F c).subtype) :
      ∃ a : I → ℤ, Antitone a ∧ (t : GL I F) = blockCocharacter id ϖ a :=
    let ⟨a, ha, h⟩ := mem_positiveCocharacterSubmonoid_iff.1 ht
    ⟨a, ha, h.symm⟩
  refine σ.finite_invariants_of_forall_isLocallyFinite C hC hK₀ hCK₀
    (T := (positiveCocharacterSubmonoid (id : I → I) ϖ).comap (blockTriangularGroup F c).subtype)
    ?_ (fun t ht t' ht' ↦ ?_) (fun t ht t' ht' g hg ↦ ?_) (fun t ht ↦ ?_)
    (exists_apply_eq_smul_apply_mul_mul hc hN hπ (Units.val_mk0 _).symm)
    (Set.finite_singleton v) (Set.singleton_subset_iff.2 hv) ?_
  · exact fg_comap_positiveCocharacterSubmonoid c ϖ
  · exact Subtype.ext (commute_of_mem_positiveCocharacterSubmonoid ht ht').eq
  · obtain ⟨a, ha, hta⟩ := hT ht
    obtain ⟨a', ha', hta'⟩ := hT ht'
    obtain ⟨x, y, hxy, hx, hy⟩ :=
      exists_eq_mul_forall_conj_mem hc hr (Units.val_mk0 _).symm rfl ha ha' hta hta' hg
    exact ⟨x, y, hxy, hx, by simpa using hy 1⟩
  · obtain ⟨a, ha, hta⟩ := hT ht
    exact isLocallyFinite_invariantsUOperator hc hN hσ hr hπ (Units.val_mk0 _).symm hC rfl ha hta
  · simpa using IsIrreducible.span_range_apply_eq_top (ρ := σ) hv₀

end Parabolic

/-! ### Irreducible representations of `GL_n(F)` -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Among the rankings `c` with `V ≠ V(N_c)` there is one that no larger `N_{c'}` satisfies. -/
private theorem exists_monotone_coinvariantsKer_ne_top [Nontrivial V]
    (ρ : Representation k (GL I F) V) :
    ∃ c : I → ℤ, Monotone c ∧ Coinvariants.ker (ρ.comp (unitriangularSubgroup c F).subtype) ≠ ⊤ ∧
      ∀ c' : I → ℤ, Monotone c' → (∀ i j, c i < c j → c' i < c' j) →
        (∃ i j, c i = c j ∧ c' i < c' j) →
        Coinvariants.ker (ρ.comp (unitriangularSubgroup c' F).subtype) = ⊤ := by
  -- Minimize the number of pairs `(i, j)` with `c j ≤ c i`.
  obtain ⟨c, ⟨hc, hctop⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun c : I → ℤ ↦ Monotone c ∧ Coinvariants.ker (ρ.comp (unitriangularSubgroup c F).subtype) ≠ ⊤)
    (fun c ↦ (Finset.univ.filter fun p : I × I ↦ c p.2 ≤ c p.1).card) ⟨0, monotone_const, by
      have h : Coinvariants.ker (ρ.comp (unitriangularSubgroup (0 : I → ℤ) F).subtype) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨⟨u, v⟩, rfl⟩
        have hu : u = 1 := Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦
          (blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 u.property)) i j
            le_rfl
        simp [hu]
      exact h ▸ bot_ne_top⟩
  refine ⟨c, hc, hctop, fun c' hc' hcc' ⟨i, j, hij, hij'⟩ ↦ ?_⟩
  by_contra h
  have hlt : (Finset.univ.filter fun p : I × I ↦ c' p.2 ≤ c' p.1).card <
      (Finset.univ.filter fun p : I × I ↦ c p.2 ≤ c p.1).card := by
    refine Finset.card_lt_card <| Finset.ssubset_iff_of_subset (fun p hp ↦ ?_) |>.2
      ⟨(i, j), by simp [hij], by simpa using hij'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact not_lt.1 fun h ↦ (hcc' _ _ h).not_ge hp
  exact hlt.not_ge (hmin ⟨hc', h⟩ hlt.le)

/-- The case of a linearly ordered index type. -/
private theorem IsIrreducible.isAdmissible_of_linearOrder [IsAlgClosed k] [Uncountable k]
    {ρ : Representation k (GL I F) V} [ρ.IsIrreducible] [IsSmooth ρ]
    (hq : IsUnit (Nat.card 𝓀[F] : k)) : IsAdmissible ρ := by
  have := (inferInstance : ρ.IsIrreducible).nontrivial
  obtain ⟨c, hc, hctop, hmax⟩ := exists_monotone_coinvariantsKer_ne_top ρ
  let P := blockTriangularGroup F c
  let τ : Representation k P V := ρ.comp P.subtype
  -- The `P_c`-stable subspace `V(N_c)` lies in a maximal one, `T`.
  have : Module.Finite (MonoidAlgebra k P) τ.asModule :=
    finite_asModule_comp_subtype_of_compactSpace_quotient (ρ := ρ) P
  have : IsCoatomic (Subrepresentation τ) :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.isCoatomic_iff.2 inferInstance
  let N := (unitriangularSubgroup c F).subgroupOf P
  let W : Subrepresentation τ :=
    { toSubmodule := Coinvariants.ker (τ.comp N.subtype)
      apply_mem_toSubmodule := fun g _ hv ↦ Coinvariants.le_comap_ker τ N g hv }
  have hW : W.toSubmodule ≠ ⊤ := by
    rwa [← coinvariantsKer_comp_subtype_comp_subgroupOf ρ
      (unitriangularSubgroup_le_blockTriangularGroup (lev := c) (R := F))] at hctop
  obtain ⟨T, hT, hWT⟩ := (eq_top_or_exists_le_coatom W).resolve_left fun h ↦
    hW (congrArg Subrepresentation.toSubmodule h)
  have : T.quotient.IsIrreducible := Subrepresentation.isIrreducible_quotient_iff_isCoatom.2 hT
  have : IsAdmissible T.quotient := by
    refine isAdmissible_of_forall_coinvariantsKer_eq_top hq hc (fun u hu ↦ ?_)
      fun c' hc' hcc' hij ↦ ?_
    · refine LinearMap.ext fun w ↦ ?_
      obtain ⟨v, rfl⟩ := T.mkQ_surjective w
      rw [← T.mkQ.isIntertwining, one_apply_eq_self, ← sub_eq_zero, ← map_sub,
        Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hWT <|
        Coinvariants.sub_mem_ker (ρ := τ.comp N.subtype) ⟨u, hu⟩ v
    · -- `N_{c'}` is larger than `N_c`, so `V = V(N_{c'})`, and this passes to the quotient.
      have hle : unitriangularSubgroup c' F ≤ P := fun u hu ↦
        mem_blockTriangularGroup_iff.2 fun i j h ↦
          ((mem_unitriangularSubgroup _).1 hu).blockTriangular (hcc' _ _ h)
      have htop := hmax c' hc' hcc' hij
      rw [← coinvariantsKer_comp_subtype_comp_subgroupOf ρ hle] at htop
      rw [← IntertwiningMap.map_coinvariantsKer_of_surjective
        (T.mkQ.res ((unitriangularSubgroup c' F).subgroupOf P).subtype)
          (by simpa using T.mkQ_surjective), htop, Submodule.map_top]
      exact LinearMap.range_eq_top.2 (by simpa using T.mkQ_surjective)
  refine IsIrreducible.isAdmissible_of_intertwiningMap_ne_zero isClosed_blockTriangularGroup
    (f := T.mkQ) fun h ↦ hT.1 <| eq_top_iff.2 fun v _ ↦ ?_
  have hv := DFunLike.congr_fun h v
  rwa [Subrepresentation.coe_mkQ, Submodule.mkQ_apply, IntertwiningMap.coe_zero, Pi.zero_apply,
    Submodule.Quotient.mk_eq_zero] at hv

/-- **Irreducible smooth representations of `GL_n(F)` are admissible.** Let `F` be a nonarchimedean
local field and `k` an uncountable algebraically closed field in which the order of the residue
field of `F` is nonzero. Then the space of vectors fixed by a compact open subgroup of `GL_n(F)` in
an irreducible smooth representation over `k` is finite-dimensional. -/
theorem IsIrreducible.isAdmissible_generalLinearGroup {I : Type*} [Fintype I] [DecidableEq I]
    [IsAlgClosed k] [Uncountable k] {ρ : Representation k (GL I F) V} [ρ.IsIrreducible]
    [IsSmooth ρ] (hq : IsUnit (Nat.card 𝓀[F] : k)) : IsAdmissible ρ :=
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  IsIrreducible.isAdmissible_of_linearOrder hq

end Representation
