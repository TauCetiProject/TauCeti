/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.Basic
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Polynomial.Module.DegreeLT
import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.RingTheory.Ideal.Operations

/-!
# Digits along a chain of monic polynomials, and exactness

Let `g : ι → R[X]` be a family of polynomials and let `1 = p 0 ∣ p 1 ∣ p 2 ∣ ⋯` be a chain of monic
polynomials that is mutually cofinal with the family: every `g i` divides some `p n`, and every
`p n` divides some `g i` (`TauCeti.IsMonicCofinalChain g p`). For an `R`-module `M`, every element
`x` of the limit `lim_i M[q]/(g i)M[q]` then has a unique expansion `x = ∑ n, p n • c n`
in which the `n`-th block `c n` is a polynomial vector of degree less than
`deg (p (n + 1)) - deg (p n)`. The coefficients of the blocks are the *digits* of `x`, and they form
an `R`-linear equivalence
`lim_i M[q]/(g i)M[q] ≃ ∏ n, M ^ (deg (p (n + 1)) - deg (p n))`,
`TauCeti.PolyFamilyLimitModule.digitsEquiv`. Two consecutive members of the chain of the same
degree give an empty block.

The digits are natural in `M`. Hence, although inverse limits are not exact in general, the functor
`M ↦ lim_i M[q]/(g i)M[q]` is exact: it is a product of copies of the identity functor. No
finiteness or torsion-freeness is assumed.

## Main definitions

* `TauCeti.IsMonicCofinalChain g p`: the `p n` are monic, start at `1`, divide each other
  successively, and are mutually cofinal with the family `g` for divisibility.
* `TauCeti.PolyFamilyLimitModule.digitsEquiv M hp`: the digits along the chain.
* `TauCeti.PolyFamilyLimitModule.digitsSigmaEquiv M hp`: the digits as one family, which identifies
  the limit with a power of `M`.

## Main results

* `TauCeti.PolyFamilyLimitModule.proj_digitsEquiv_symm`: modulo a divisor of `p n`, an element
  is the sum of its first `n` blocks.
* `TauCeti.PolyFamilyLimitModule.hasSum_digitsEquiv`,
  `TauCeti.PolyFamilyLimitModule.hasSum_iff_digitsEquiv_eq`: an element is the sum of its digit
  expansion, and of no other expansion in such blocks.
* `TauCeti.PolyFamilyLimitModule.digitsEquiv_map`: the digits are natural in `M`.
* `TauCeti.PolyFamilyLimitModule.mem_range_map_subtype_iff`: the elements that come from a submodule
  `P` of `M` are those with all digits in `P`.
* `TauCeti.PolyFamilyLimitModule.map_mapLinear_exact`,
  `TauCeti.PolyFamilyLimitModule.map_mapLinear_injective`: exactness. Surjective maps induce
  surjective maps by `TauCeti.PolyFamilyLimitModule.map_surjective`, which needs no monic chain.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.3, and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial PolynomialModule
open scoped Topology

namespace TauCeti

variable {R ι : Type*} [CommRing R]

/-- The sequence `p` is a chain of monic polynomials `1 = p 0 ∣ p 1 ∣ p 2 ∣ ⋯` that is mutually
cofinal with the family `g` for divisibility. -/
structure IsMonicCofinalChain (g : ι → R[X]) (p : ℕ → R[X]) : Prop where
  /-- Every member of the chain is monic. -/
  monic (n : ℕ) : (p n).Monic
  /-- The chain starts at `1`. -/
  apply_zero : p 0 = 1
  /-- Every member of the chain divides the next one. -/
  dvd_succ (n : ℕ) : p n ∣ p (n + 1)
  /-- Every member of the family divides a member of the chain. -/
  exists_dvd_chain (i : ι) : ∃ n, g i ∣ p n
  /-- Every member of the chain divides a member of the family. -/
  exists_chain_dvd (n : ℕ) : ∃ i, p n ∣ g i

namespace IsMonicCofinalChain

variable {g : ι → R[X]} {p : ℕ → R[X]} (hp : IsMonicCofinalChain g p)

include hp

theorem dvd_of_le {m n : ℕ} (hmn : m ≤ n) : p m ∣ p n :=
  Nat.rel_of_forall_rel_succ_of_le (· ∣ ·) hp.dvd_succ hmn

theorem natDegree_le_succ (n : ℕ) : (p n).natDegree ≤ (p (n + 1)).natDegree := by
  nontriviality R
  exact (hp.monic n).natDegree_le_of_dvd (hp.monic (n + 1)).ne_zero (hp.dvd_succ n)

/-- A family with a monic cofinal chain is directed for divisibility. -/
theorem directed : Directed (· ∣ ·) g := fun i j ↦ by
  obtain ⟨m, hm⟩ := hp.exists_dvd_chain i
  obtain ⟨n, hn⟩ := hp.exists_dvd_chain j
  obtain ⟨k, hk⟩ := hp.exists_chain_dvd (max m n)
  exact ⟨k, hm.trans ((hp.dvd_of_le (le_max_left m n)).trans hk),
    hn.trans ((hp.dvd_of_le (le_max_right m n)).trans hk)⟩

/-- A family with a monic cofinal chain has a countable cofinal subfamily. -/
theorem exists_seq_forall_exists_dvd : ∃ u : ℕ → ι, ∀ i, ∃ n, g i ∣ g (u n) := by
  choose u hu using hp.exists_chain_dvd
  exact ⟨u, fun i ↦ (hp.exists_dvd_chain i).imp fun n hn ↦ hn.trans (hu n)⟩

end IsMonicCofinalChain

namespace PolyFamilyLimitModule

variable {g : ι → R[X]} {p : ℕ → R[X]} {M : Type*} [AddCommGroup M] [Module R M]

/-! ### The partial sums of a digit expansion -/

section DigitSum

variable (p M) in
/-- The sum of the first `n` blocks of the digit expansion with digits `c`. -/
private noncomputable def digitSum (n : ℕ) :
    (∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) →ₗ[R]
      PolynomialModule R M where
  toFun c := ∑ j ∈ Finset.range n, p j • ∑ k : Fin _, single R (k : ℕ) (c j k)
  map_add' c d := by simp only [Pi.add_apply, single_add, Finset.sum_add_distrib, smul_add]
  map_smul' r c := by
    simp only [Pi.smul_apply, single_smul, ← Finset.smul_sum, smul_comm _ r, RingHom.id_apply]

private theorem digitSum_apply (n : ℕ)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    digitSum p M n c = ∑ j ∈ Finset.range n, p j • ∑ k : Fin _, single R (k : ℕ) (c j k) :=
  rfl

private theorem digitSum_succ (n : ℕ)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    digitSum p M (n + 1) c =
      digitSum p M n c + p n • ∑ k : Fin _, single R (k : ℕ) (c n k) := by
  rw [digitSum_apply, digitSum_apply, Finset.sum_range_succ]

variable (hp : IsMonicCofinalChain g p)

include hp

/-- The sum of the first `n` blocks has degree less than `deg (p n)`. -/
private theorem digitSum_mem_degreeLT (n : ℕ)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    digitSum p M n c ∈ degreeLT R M (p n).natDegree := by
  induction n with
  | zero => simp [digitSum_apply]
  | succ n ih =>
    have hblock := smul_mem_degreeLT_of_natDegree_le (le_refl (p n).natDegree)
      ((degreeLTEquiv R M _).symm (c n)).property
    rw [coe_degreeLTEquiv_symm_apply, Nat.add_sub_cancel' (hp.natDegree_le_succ n)] at hblock
    rw [digitSum_succ]
    exact add_mem (degreeLT_mono (hp.natDegree_le_succ n) ih) hblock

/-- Modulo a divisor of `p n`, the later blocks do not contribute. -/
private theorem mk_digitSum_eq_of_le {f : R[X]} {m n : ℕ} (hfm : f ∣ p m) (hmn : m ≤ n)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    (Submodule.Quotient.mk (digitSum p M n c) :
      PolynomialModule R M ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] (PolynomialModule R M))) =
      Submodule.Quotient.mk (digitSum p M m c) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [digitSum_succ, Submodule.Quotient.mk_add, ih, add_eq_left, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul
      (Ideal.mem_span_singleton.2 (hfm.trans (hp.dvd_of_le hmn))) Submodule.mem_top

private theorem mk_digitSum_eq {f : R[X]} {m n : ℕ} (hfm : f ∣ p m) (hfn : f ∣ p n)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    (Submodule.Quotient.mk (digitSum p M m c) :
      PolynomialModule R M ⧸ (Ideal.span {f} • ⊤ : Submodule R[X] (PolynomialModule R M))) =
      Submodule.Quotient.mk (digitSum p M n c) := by
  rcases le_total m n with hmn | hnm
  · exact (mk_digitSum_eq_of_le hp hfm hmn c).symm
  · exact mk_digitSum_eq_of_le hp hfn hnm c

end DigitSum

/-! ### The digits -/

section Digits

variable (hp : IsMonicCofinalChain g p)

variable (M) in
/-- The element of the limit with given digits. -/
private noncomputable def ofDigits :
    (∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) →ₗ[R]
      PolyFamilyLimitModule g (PolynomialModule R M) where
  toFun c := ⟨fun i ↦ Submodule.Quotient.mk (digitSum p M (hp.exists_dvd_chain i).choose c),
    mem_polyFamilyModuleCompat.2 fun i j hij ↦ by
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply]
      exact mk_digitSum_eq hp (hij.trans (hp.exists_dvd_chain j).choose_spec)
        (hp.exists_dvd_chain i).choose_spec c⟩
  map_add' c d := ext fun i ↦ by simp only [map_add, proj_mk, Submodule.Quotient.mk_add]
  map_smul' r c := ext fun i ↦ by
    simp only [_root_.map_smul, LinearMap.map_smul_of_tower, proj_mk, Submodule.Quotient.mk_smul,
      RingHom.id_apply]

private theorem proj_ofDigits {i : ι} {n : ℕ} (hin : g i ∣ p n)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    proj i (ofDigits M hp c) = Submodule.Quotient.mk (digitSum p M n c) := by
  rw [← mk_digitSum_eq hp (hp.exists_dvd_chain i).choose_spec hin]
  exact proj_mk i _ _

private theorem ofDigits_injective : Function.Injective (ofDigits M hp) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  -- Each partial sum has degree less than `deg (p n)` and is a multiple of `p n`.
  have hsum (n : ℕ) : digitSum p M n c = 0 := by
    obtain ⟨i, hi⟩ := hp.exists_chain_dvd n
    obtain ⟨m, hm⟩ := hp.exists_dvd_chain i
    have hmem := proj_ofDigits hp hm c
    rw [hc, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at hmem
    refine Submodule.disjoint_def.1 (isCompl_degreeLT_span_smul_top (hp.monic n)).disjoint _
      (digitSum_mem_degreeLT hp n c) ((Submodule.restrictScalars_mem R _ _).2 ?_)
    rw [← Submodule.Quotient.mk_eq_zero, ← mk_digitSum_eq hp (hi.trans hm) dvd_rfl,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤ hmem
  funext n
  have hblock := digitSum_succ n c
  rw [hsum, hsum, zero_add] at hblock
  have hzero := IsSMulRegular.right_eq_zero_of_smul (isSMulRegular_of_monic (hp.monic n))
    hblock.symm
  rw [← coe_degreeLTEquiv_symm_apply, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
    at hzero
  exact hzero

include hp in
/-- An element `x` of the limit has a remainder modulo `p n`, of degree less than `deg (p n)`: it
represents the coordinates of `x` modulo every divisor of `p n` in the family. -/
private theorem exists_mem_degreeLT_mk_eq (x : PolyFamilyLimitModule g (PolynomialModule R M))
    (n : ℕ) : ∃ r ∈ degreeLT R M (p n).natDegree, ∀ i (hi : p n ∣ g i),
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤) (proj i x) =
        Submodule.Quotient.mk r := by
  obtain ⟨j, hj⟩ := hp.exists_chain_dvd n
  refine ⟨_, ((degreeLTEquiv R M _).symm (quotientSMulTopEquivPi M (hp.monic n) (Submodule.factor
    (Submodule.ideal_span_singleton_smul_le_of_dvd hj ⊤) (proj j x)))).property, fun i hi ↦ ?_⟩
  rw [coe_degreeLTEquiv_symm_apply, ← quotientSMulTopEquivPi_symm_apply (hp.monic n),
    LinearEquiv.symm_apply_apply]
  -- The coordinates at `i` and `j` are reductions of a common coordinate at some `k`.
  obtain ⟨a, ha⟩ := hp.exists_dvd_chain i
  obtain ⟨b, hb⟩ := hp.exists_dvd_chain j
  obtain ⟨k, hk⟩ := hp.exists_chain_dvd (max a b)
  rw [← factor_proj ((ha.trans (hp.dvd_of_le (le_max_left a b))).trans hk) x,
    ← factor_proj ((hb.trans (hp.dvd_of_le (le_max_right a b))).trans hk) x,
    Submodule.factor_comp_apply, Submodule.factor_comp_apply]

private theorem ofDigits_surjective : Function.Surjective (ofDigits M hp) := by
  intro x
  choose r hrdeg hr using exists_mem_degreeLT_mk_eq hp x
  -- Consecutive remainders differ by a block.
  have hy (n : ℕ) : ∃ y ∈ degreeLT R M ((p (n + 1)).natDegree - (p n).natDegree),
      p n • y = r (n + 1) - r n := by
    obtain ⟨y, hy⟩ : ∃ y, p n • y = r (n + 1) - r n := by
      obtain ⟨i, hi⟩ := hp.exists_chain_dvd (n + 1)
      rw [← Submodule.mem_span_singleton_smul_top_iff, ← Submodule.Quotient.eq,
        ← hr n i ((hp.dvd_succ n).trans hi)]
      have hsucc := congrArg
        (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd (hp.dvd_succ n) ⊤))
        (hr (n + 1) i hi)
      rwa [Submodule.factor_comp_apply, ← Submodule.mkQ_apply, Submodule.factor_mk,
        eq_comm] at hsucc
    refine ⟨y, mem_degreeLT_of_smul_mem_degreeLT (f := p n)
      (by rw [(hp.monic n).leadingCoeff]; exact .one M) ?_, hy⟩
    rw [hy, Nat.add_sub_cancel' (hp.natDegree_le_succ n)]
    exact sub_mem (hrdeg (n + 1)) (degreeLT_mono (hp.natDegree_le_succ n) (hrdeg n))
  choose y hydeg hy using hy
  let c n := degreeLTEquiv R M _ ⟨y n, hydeg n⟩
  have hsum (n : ℕ) : digitSum p M n c = r n := by
    induction n with
    | zero =>
      have h0 := hrdeg 0
      rw [hp.apply_zero, natDegree_one, degreeLT_zero, Submodule.mem_bot] at h0
      rw [h0, digitSum_apply, Finset.range_zero, Finset.sum_empty]
    | succ n ih =>
      rw [digitSum_succ, ih, ← coe_degreeLTEquiv_symm_apply, LinearEquiv.symm_apply_apply, hy,
        add_sub_cancel]
  refine ⟨c, ext fun i ↦ ?_⟩
  obtain ⟨n, hn⟩ := hp.exists_dvd_chain i
  obtain ⟨j, hj⟩ := hp.exists_chain_dvd n
  rw [proj_ofDigits hp hn, hsum, ← factor_proj (hn.trans hj) x, ← Submodule.mkQ_apply,
    ← Submodule.factor_mk (Submodule.ideal_span_singleton_smul_le_of_dvd hn ⊤),
    Submodule.mkQ_apply, ← hr n j hj, Submodule.factor_comp_apply]

private theorem ofDigits_bijective : Function.Bijective (ofDigits M hp) :=
  ⟨ofDigits_injective hp, ofDigits_surjective hp⟩

variable (M) in
/-- **Digits along a monic chain.** The `n`-th block of digits of an element `x` of
`lim_i M[q]/(g i)M[q]` consists of the coefficients of the polynomial vector `c n` of degree less
than `deg (p (n + 1)) - deg (p n)` in the unique expansion `x = ∑ n, p n • c n`. -/
noncomputable def digitsEquiv :
    PolyFamilyLimitModule g (PolynomialModule R M) ≃ₗ[R]
      ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M :=
  (LinearEquiv.ofBijective (ofDigits M hp) (ofDigits_bijective hp)).symm

variable (M) in
/-- The digits as one family, indexed by the pairs of a block and a position in it. This identifies
the limit with a power of `M`. -/
noncomputable def digitsSigmaEquiv :
    PolyFamilyLimitModule g (PolynomialModule R M) ≃ₗ[R]
      ((Σ n, Fin ((p (n + 1)).natDegree - (p n).natDegree)) → M) :=
  digitsEquiv M hp ≪≫ₗ (LinearEquiv.piCurry R fun _ _ ↦ M).symm

/-- The entry at `⟨n, k⟩` is the `k`-th digit of the `n`-th block. -/
@[simp]
theorem digitsSigmaEquiv_apply (x : PolyFamilyLimitModule g (PolynomialModule R M))
    (i : Σ n, Fin ((p (n + 1)).natDegree - (p n).natDegree)) :
    digitsSigmaEquiv M hp x i = digitsEquiv M hp x i.1 i.2 := by
  simp [digitsSigmaEquiv, Sigma.uncurry]

/-- The element with a given family of digits, in terms of `digitsEquiv`. -/
@[simp]
theorem digitsSigmaEquiv_symm_apply
    (c : (Σ n, Fin ((p (n + 1)).natDegree - (p n).natDegree)) → M) :
    (digitsSigmaEquiv M hp).symm c = (digitsEquiv M hp).symm fun n k ↦ c ⟨n, k⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  rw [digitsSigmaEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Modulo a divisor `g i` of `p n`, the element with digits `c` is the sum of its first `n`
blocks. -/
theorem proj_digitsEquiv_symm {i : ι} {n : ℕ} (hin : g i ∣ p n)
    (c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M) :
    proj i ((digitsEquiv M hp).symm c) =
      Submodule.Quotient.mk
        (∑ j ∈ Finset.range n, p j • ∑ k : Fin _, single R (k : ℕ) (c j k)) := by
  rw [digitsEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply, proj_ofDigits hp hin,
    digitSum_apply]

/-- An element whose digits vanish from the `n`-th block on is the image of the polynomial vector
given by its first `n` blocks. -/
theorem digitsEquiv_symm_of_forall_eq_zero {n : ℕ}
    {c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M}
    (hc : ∀ j, n ≤ j → c j = 0) :
    (digitsEquiv M hp).symm c =
      of g _ (∑ j ∈ Finset.range n, p j • ∑ k : Fin _, single R (k : ℕ) (c j k)) := by
  refine ext fun i ↦ ?_
  obtain ⟨m, hm⟩ := hp.exists_dvd_chain i
  rw [proj_digitsEquiv_symm hp (hm.trans (hp.dvd_of_le (le_max_right n m))), proj_of]
  refine congrArg _ (Finset.sum_subset (Finset.range_mono (le_max_left n m)) fun j _ hj ↦ ?_).symm
  simp [hc j (by simpa using hj)]

/-- **The digit expansion.** An element of the limit is the sum of the blocks given by its
digits. -/
theorem hasSum_digitsEquiv (x : PolyFamilyLimitModule g (PolynomialModule R M)) :
    HasSum (fun n ↦ of g _ (p n • ∑ k : Fin _, single R (k : ℕ) (digitsEquiv M hp x n k))) x := by
  rw [HasSum, SummationFilter.unconditional_filter, nhds_eq_iInf, Filter.tendsto_iInf]
  refine fun i ↦ Filter.tendsto_principal.2 ?_
  obtain ⟨n, hn⟩ := hp.exists_dvd_chain i
  filter_upwards [Filter.eventually_ge_atTop (Finset.range n)] with s hs
  rw [← map_sum, proj_of]
  nth_rw 2 [← (digitsEquiv M hp).symm_apply_apply x]
  rw [proj_digitsEquiv_symm hp hn, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum, map_sum]
  -- The blocks from the `n`-th on are multiples of `g i`.
  refine (Finset.sum_subset hs fun j _ hj ↦ ?_).symm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.2
    (hn.trans (hp.dvd_of_le (by simpa using hj)))) Submodule.mem_top

/-- **Uniqueness of the digit expansion.** The blocks with coefficients `c` sum to `x` exactly when
`c` is the family of digits of `x`. -/
theorem hasSum_iff_digitsEquiv_eq {x : PolyFamilyLimitModule g (PolynomialModule R M)}
    {c : ∀ n, Fin ((p (n + 1)).natDegree - (p n).natDegree) → M} :
    HasSum (fun n ↦ of g _ (p n • ∑ k : Fin _, single R (k : ℕ) (c n k))) x ↔
      digitsEquiv M hp x = c := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hc := hasSum_digitsEquiv hp ((digitsEquiv M hp).symm c)
    rw [LinearEquiv.apply_symm_apply] at hc
    rw [hx.unique hc, LinearEquiv.apply_symm_apply]
  · rintro rfl
    exact hasSum_digitsEquiv hp x

/-- The digits are natural in `M`: a linear map `φ : M → M'` acts on every digit. -/
@[simp]
theorem digitsEquiv_map {M' : Type*} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')
    (x : PolyFamilyLimitModule g (PolynomialModule R M)) (n : ℕ)
    (k : Fin ((p (n + 1)).natDegree - (p n).natDegree)) :
    digitsEquiv M' hp (map g (mapLinear φ) x) n k = φ (digitsEquiv M hp x n k) := by
  obtain ⟨c, rfl⟩ := (digitsEquiv M hp).symm.surjective x
  suffices map g (mapLinear φ) ((digitsEquiv M hp).symm c) =
      (digitsEquiv M' hp).symm fun n k ↦ φ (c n k) by
    rw [this, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine ext fun i ↦ ?_
  obtain ⟨m, hm⟩ := hp.exists_dvd_chain i
  rw [proj_map, proj_digitsEquiv_symm hp hm, proj_digitsEquiv_symm hp hm, Submodule.mapQ_apply]
  simp only [map_sum, _root_.map_smul, mapLinear_apply, map_single]

/-- For a submodule `P` of `M`, an element of the limit comes from the limit of the quotients of
`P[q]` exactly when all its digits lie in `P`. -/
theorem mem_range_map_subtype_iff {P : Submodule R M}
    {x : PolyFamilyLimitModule g (PolynomialModule R M)} :
    x ∈ LinearMap.range (map g (mapLinear P.subtype)) ↔ ∀ n k, digitsEquiv M hp x n k ∈ P := by
  constructor
  · rintro ⟨y, rfl⟩ n k
    rw [digitsEquiv_map, Submodule.subtype_apply]
    exact (digitsEquiv P hp y n k).property
  · intro h
    refine ⟨(digitsEquiv P hp).symm fun n k ↦ ⟨_, h n k⟩, (digitsEquiv M hp).injective ?_⟩
    ext n k
    rw [digitsEquiv_map, LinearEquiv.apply_symm_apply, Submodule.subtype_apply]

end Digits

/-! ### Exactness -/

section Exact

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  (hp : IsMonicCofinalChain g p)

include hp

/-- `digitsEquiv_map` for the whole family of digits. -/
private theorem digitsEquiv_comp_map (φ : M →ₗ[R] M') :
    digitsEquiv M' hp ∘ map g (mapLinear φ) =
      Pi.map (fun _ ↦ Pi.map fun _ ↦ φ) ∘ digitsEquiv M hp :=
  funext fun x ↦ funext₂ fun n k ↦ digitsEquiv_map hp φ x n k

/-- An injective linear map `M → M'` induces an injective map of limits. -/
theorem map_mapLinear_injective {φ : M →ₗ[R] M'} (hφ : Function.Injective φ) :
    Function.Injective (map g (mapLinear φ)) := by
  refine Function.Injective.of_comp (f := digitsEquiv M' hp) ?_
  rw [digitsEquiv_comp_map]
  exact (Function.Injective.piMap fun _ ↦ .piMap fun _ ↦ hφ).comp (digitsEquiv M hp).injective

/-- **Exactness.** An exact sequence `M → M' → M''` of `R`-modules induces an exact sequence of
limits. -/
theorem map_mapLinear_exact {φ : M →ₗ[R] M'} {ψ : M' →ₗ[R] M''} (hφψ : Function.Exact φ ψ) :
    Function.Exact (map g (mapLinear φ)) (map g (mapLinear ψ)) := by
  -- The digits are an isomorphism from the pair of induced maps to products of copies of `φ`, `ψ`.
  refine (Function.Exact.iff_of_ladder_addEquiv (digitsEquiv M hp).toAddEquiv
    (digitsEquiv M' hp).toAddEquiv (digitsEquiv M'' hp).toAddEquiv
    (f₁₂ := (map g (mapLinear φ)).toAddMonoidHom) (f₂₃ := (map g (mapLinear ψ)).toAddMonoidHom)
    (g₁₂ := (LinearMap.piMap fun _ ↦ LinearMap.piMap fun _ ↦ φ).toAddMonoidHom)
    (g₂₃ := (LinearMap.piMap fun _ ↦ LinearMap.piMap fun _ ↦ ψ).toAddMonoidHom)
    (DFunLike.coe_injective (digitsEquiv_comp_map hp φ).symm)
    (DFunLike.coe_injective (digitsEquiv_comp_map hp ψ).symm)).1 ?_
  exact .piMap fun _ ↦ .piMap fun _ ↦ hφψ

end Exact

end PolyFamilyLimitModule

end TauCeti
