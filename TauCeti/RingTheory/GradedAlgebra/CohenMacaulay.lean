/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Logic.Small.List
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Module.GradedModule.Coarsen
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Module.GradedModule.Span
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Depth.Finite
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.Localization.AtPrime.Extension
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Free

/-!
# Macaulay's theorem and graded Cohen–Macaulay modules

Let `k` be a field and `P = k[X_σ]` a polynomial ring in finitely many variables with positive
integer weights `d : σ → ℕ`. Every finite `ℕ`-graded `P`-module `M` that is free after localizing
at the irrelevant ideal `P₊` admits a finite `P`-basis consisting of homogeneous elements lifting a
homogeneous `k`-basis of `M ⧸ P₊ M`. In particular, `M` is a free graded `P`-module of finite rank.

Two classical consequences follow for a nontrivial connected `ℕ`-graded `k`-algebra `S` equipped
with positive-degree homogeneous elements `θ : σ → S` making `S` module-finite over `k[X_σ]`:

1. **Macaulay's theorem.** If the localization `S_{S₊}` at the irrelevant ideal is Cohen–Macaulay
   of dimension at least `|σ|`, then `S` is a finite free graded module over `k[X_σ]`, the elements
   `θ` are algebraically independent over `k` and form a regular sequence on `S`, and `S` is a
   Cohen–Macaulay ring.
2. **Graded retracts.** Any nontrivial connected `ℕ`-graded `k`-algebra `A` finite over `k[X_σ]`
   that is a `k[X_σ]`-linear retract of a module whose localization at `P₊` is free is likewise a
   finite free graded `k[X_σ]`-module, with `θ` algebraically independent and a regular sequence on
   `A`, and `A` is a Cohen–Macaulay ring.

## Main results

* `TauCeti.GradedAlgebra.span_range_eq_top_of_span_range_quotient_mk_eq_top`: graded Nakayama
  for weighted polynomial modules.
* `TauCeti.GradedAlgebra.exists_homogeneous_basis_of_free_localization` and
  `TauCeti.GradedAlgebra.free_of_free_localization`: graded local-to-global freeness over `k[X_σ]`.
* `TauCeti.GradedAlgebra.exists_homogeneous_basis_of_isCohenMacaulay`,
  `TauCeti.GradedAlgebra.free_of_isCohenMacaulay`,
  `TauCeti.GradedAlgebra.algebraicIndependent_of_moduleFinite_of_isCohenMacaulay`,
  `TauCeti.GradedAlgebra.exists_homogeneous_basis_adjoin_of_isCohenMacaulay`,
  `TauCeti.GradedAlgebra.free_adjoin_of_isCohenMacaulay`,
  `TauCeti.GradedAlgebra.isRegular_map_of_moduleFinite_of_isCohenMacaulay`,
  `TauCeti.GradedAlgebra.isRegular_ofFn_of_moduleFinite_of_isCohenMacaulay`, and
  `TauCeti.GradedAlgebra.isCohenMacaulay_of_moduleFinite_of_isCohenMacaulay`: Macaulay's theorem.
* `TauCeti.GradedAlgebra.exists_homogeneous_basis_of_retract`,
  `TauCeti.GradedAlgebra.free_of_retract`,
  `TauCeti.GradedAlgebra.algebraicIndependent_of_retract`,
  `TauCeti.GradedAlgebra.exists_homogeneous_basis_adjoin_of_retract`,
  `TauCeti.GradedAlgebra.free_adjoin_of_retract`,
  `TauCeti.GradedAlgebra.isRegular_map_of_retract`,
  `TauCeti.GradedAlgebra.isRegular_ofFn_of_retract`, and
  `TauCeti.GradedAlgebra.isCohenMacaulay_of_retract`: the retract principle behind the
  Hochster–Eagon theorem.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge University Press (1916).
* W. Bruns, J. Herzog, *Cohen–Macaulay Rings*, Cambridge University Press (1993), §2.1.
* L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters (1995), pp. 219–220.
* M. Hochster, J. A. Eagon, *Cohen–Macaulay rings, invariant theory, and the generic perfection
  of determinantal loci*, Amer. J. Math. **93** (1971), 1020–1058.
-/

public section

open DirectSum IsLocalRing MvPolynomial RingTheory.Sequence TauCeti

namespace TauCeti.GradedAlgebra

section SmallHelpers

/-- Any polynomial ring in finitely many variables over a `w`-small ring is `w`-small. -/
private theorem small_mvPolynomial {R σ : Type*} [CommSemiring R] [Small.{w} R] [Finite σ] :
    Small.{w} (MvPolynomial σ R) := by
  classical
  have : Small.{w} σ := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
    exact small_of_injective e.injective
  have : Small.{w} (σ → ℕ) := inferInstance
  have : Small.{w} (σ →₀ ℕ) := small_of_injective DFunLike.coe_injective
  have : Small.{w} (List ((σ →₀ ℕ) × R)) := inferInstance
  refine small_of_surjective (f := fun l : List ((σ →₀ ℕ) × R) ↦
    (l.map fun x ↦ monomial x.1 x.2).sum) fun p ↦ ?_
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨lp, rfl⟩ := hp
    obtain ⟨lq, rfl⟩ := hq
    exact ⟨lp ++ lq, by simp⟩
  | monomial d a => exact ⟨[(d, a)], by simp⟩

/-- Any localization of a `w`-small ring is `w`-small. -/
private theorem small_localization {R : Type*} [CommRing R] [Small.{w} R] (M : Submonoid R) :
    Small.{w} (Localization M) :=
  small_of_surjective (f := fun x : R × M ↦ IsLocalization.mk' (Localization M) x.1 x.2)
    fun z ↦ ⟨(IsLocalization.mk'_surjective M z).choose,
      (IsLocalization.mk'_surjective M z).choose_spec⟩

end SmallHelpers

section LocalToGlobal

variable {k σ M : Type*} [Field k] [Finite σ] {d : σ → ℕ}
  [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
  [IsScalarTower k (MvPolynomial σ k) M]

omit [Finite σ] in
private theorem mem_idealOfVars_iff {p : MvPolynomial σ k} :
    p ∈ idealOfVars σ k ↔ p.coeff 0 = 0 := by
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]

omit [Finite σ] in
/-- For positive weights, a polynomial in `idealOfVars` has zero weight-zero component. -/
private theorem weightedHomogeneousComponent_zero_of_mem_idealOfVars
    (hd : ∀ i, 0 < d i) {p : MvPolynomial σ k} (hp : p ∈ idealOfVars σ k) :
    weightedHomogeneousComponent d 0 p = 0 := by
  have hmem : weightedHomogeneousComponent d 0 p ∈ weightedHomogeneousSubmodule k d 0 :=
    weightedHomogeneousComponent_mem d p 0
  have hC := (mem_weightedHomogeneousSubmodule ..).1 hmem |>.eq_C_coeff_zero hd
  have hc : (weightedHomogeneousComponent d 0 p).coeff 0 = 0 := by
    simp only [coeff_weightedHomogeneousComponent, map_zero, ↓reduceIte]
    exact mem_idealOfVars_iff.1 hp
  rwa [hc, map_zero] at hC

omit [Finite σ] in
/-- **Graded Nakayama for weighted polynomial modules.** If homogeneous elements `b i ∈ ℳ (e i)`
map to a `k`-spanning family of `M ⧸ P₊ M`, then they span `M` over `P = k[X_σ]`. -/
theorem span_range_eq_top_of_span_range_quotient_mk_eq_top
    (hd : ∀ i, 0 < d i) (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n))
    {ι : Type*} (b : ι → M) (hb : ∀ i, ∃ e, b i ∈ ℳ e)
    (hspan : Submodule.span k (Set.range (fun i ↦
      (Submodule.Quotient.mk (b i) : M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M)))) =
        ⊤) :
    Submodule.span (MvPolynomial σ k) (Set.range b) = ⊤ := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set U := Submodule.span P (Set.range b)
  set I : Submodule P M := P₀ • ⊤
  let 𝒜 : ℤ → Submodule k P := weightedHomogeneousSubmodule k (fun j ↦ (d j : ℤ))
  let := weightedGradedAlgebra k (fun j ↦ (d j : ℤ))
  let G : InternalGrading k M ℤ :=
    InternalGrading.ofDecomposition (coarsenGrading ℳ (Nat.castAddMonoidHom ℤ))
  have hGsmul : SetLike.GradedSMul 𝒜 G.piece := ⟨fun {i j p m} hp hm ↦ by
    rw [InternalGrading.ofDecomposition_piece] at hm ⊢
    rcases lt_or_ge i 0 with hi | hi
    · have hpbot : p ∈ (⊥ : Submodule k P) := by
        dsimp only [𝒜] at hp
        rwa [weightedHomogeneousSubmodule_eq_bot_of_neg (fun j ↦ Int.natCast_nonneg _) hi] at hp
      rw [(Submodule.mem_bot k).1 hpbot, zero_smul]
      exact zero_mem _
    · lift i to ℕ using hi
      have hp' : p ∈ weightedHomogeneousSubmodule k d i := fun e he ↦ by
        have h1 := (mem_weightedHomogeneousSubmodule ..).1 hp he
        simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h1 ⊢
        exact_mod_cast h1
      refine coarsenGrading_induction hm (fun n hn y hy ↦ ?_) (by simp)
        fun y z hy hz ↦ by rw [smul_add]; exact add_mem hy hz
      rw [← hn]
      exact mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ) (hsmul i n p hp' y hy)⟩
  have hhom : SetLike.IsHomogeneous G.piece U :=
    InternalGrading.isHomogeneous_span_of_gradedSMul 𝒜 (Set.range b) fun _ ⟨i, hi⟩ ↦ by
      obtain ⟨e, he⟩ := hb i
      exact ⟨e, by rw [InternalGrading.ofDecomposition_piece]; exact hi ▸
        mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ) he⟩
  have hbelow : ∀ p < (0 : ℤ), G.piece p = ⊥ := fun p hp ↦ by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    rw [InternalGrading.ofDecomposition_piece] at hx
    exact coarsenGrading_induction hx (fun n hn _ _ ↦ False.elim (by
      simp only [Nat.coe_castAddMonoidHom] at hn; omega)) rfl
      fun y z hy hz ↦ by simp [hy, hz]
  -- For positive weights, every polynomial in `P₊` is a sum of positive-degree weighted pieces.
  have hI_le : ∀ x ∈ I, x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) := by
    intro x hx
    refine Submodule.smul_induction_on hx (fun p hp m _ ↦ ?_) fun _ _ hu hv ↦ add_mem hu hv
    rw [← sum_weightedHomogeneousComponent d p,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p), Finset.sum_smul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [weightedHomogeneousComponent_zero_of_mem_idealOfVars hd hp, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem_smul
        (Submodule.mem_iSup_of_mem (j : ℤ) <| Submodule.mem_iSup_of_mem (by omega) fun e he ↦ ?_)
        Submodule.mem_top
      have hmem := weightedHomogeneousComponent_mem d p j he
      simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at hmem ⊢
      exact_mod_cast hmem
  refine InternalGrading.eq_top_of_piece_le_sup_positive_smul_top 𝒜 U hhom 0 hbelow fun p x _ ↦ ?_
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan ▸ Submodule.mem_top (x := (Submodule.Quotient.mk x : M ⧸ I)))
  set q : M := c.sum fun i a ↦ a • b i
  have hqU : q ∈ U := U.sum_mem fun i _ ↦
    Submodule.smul_of_tower_mem U _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsmul_mk (a : k) (m : M) :
      a • (Submodule.Quotient.mk m : M ⧸ I) = Submodule.Quotient.mk (a • m) := by
    rw [← algebraMap_smul P a m, ← Submodule.Quotient.mk_smul, algebraMap_smul]
  have hxq : x - q ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, ← hc]
    change ∑ i ∈ c.support, c i • (Submodule.Quotient.mk (b i) : M ⧸ I) =
      I.mkQ (∑ i ∈ c.support, c i • b i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hsmul_mk (c i) (b i)
  rw [← add_sub_cancel q x]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hqU) (Submodule.mem_sup_right (hI_le _ hxq))

omit [Finite σ] [Module k M] [IsScalarTower k (MvPolynomial σ k) M] in
/-- Clearing denominators from `(P₊ · R₀) • L` down to `P₊ • M`. -/
private theorem exists_smul_mk_mem_of_mem_map_smul
    {y : LocalizedModule (idealOfVars σ k).primeCompl M}
    (hy : y ∈ (idealOfVars σ k).map (algebraMap (MvPolynomial σ k)
      (Localization.AtPrime (idealOfVars σ k))) •
      (⊤ : Submodule (Localization.AtPrime (idealOfVars σ k))
        (LocalizedModule (idealOfVars σ k).primeCompl M))) :
    ∃ (m : M) (t : (idealOfVars σ k).primeCompl),
      m ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M) ∧
        (t : MvPolynomial σ k) • y = LocalizedModule.mk m 1 := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  refine Submodule.smul_induction_on hy (fun r hr z _ ↦ ?_) fun y₁ y₂ hy₁ hy₂ ↦ ?_
  · induction z using LocalizedModule.induction_on with | h x v =>
    rw [Ideal.map] at hr
    induction hr using Submodule.span_induction with
    | zero => exact ⟨0, 1, zero_mem _, by simp⟩
    | mem _ h =>
      obtain ⟨p, hp, rfl⟩ := h
      refine ⟨p • x, v, Submodule.smul_mem_smul hp Submodule.mem_top, ?_⟩
      rw [algebraMap_smul, smul_comm]
      conv_lhs =>
        arg 2
        rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def v x, LocalizedModule.mk_cancel]
      rw [LocalizedModule.smul'_mk]
    | add r₁ r₂ _ _ h₁ h₂ =>
      obtain ⟨m₁, t₁, hm₁, htm₁⟩ := h₁
      obtain ⟨m₂, t₂, hm₂, htm₂⟩ := h₂
      refine ⟨(t₂ : P) • m₁ + (t₁ : P) • m₂, t₁ * t₂,
        add_mem (Submodule.smul_mem _ _ hm₁) (Submodule.smul_mem _ _ hm₂), ?_⟩
      rw [add_smul, smul_add, Submonoid.coe_mul, mul_comm (t₁ : P), mul_smul, htm₁,
        mul_comm (t₂ : P) (t₁ : P), mul_smul, htm₂]
      simp only [LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk, one_smul, one_mul]
    | smul a r _ hr =>
      obtain ⟨m, t, hm, htm⟩ := hr
      obtain ⟨⟨c, u⟩, hcu⟩ := IsLocalization.mk'_surjective P₀.primeCompl a
      refine ⟨c • m, u * t, Submodule.smul_mem _ _ hm, ?_⟩
      have hau : IsLocalization.mk' R₀ c u = a := hcu
      have hu_a : algebraMap P R₀ (u : P) * a = algebraMap P R₀ c := by
        rw [← hau, IsLocalization.mk'_spec']
      rw [smul_eq_mul, mul_smul, Submonoid.coe_mul, mul_smul, smul_comm (t : P) a,
        ← algebraMap_smul R₀ (u : P), ← mul_smul, hu_a, algebraMap_smul R₀ c, htm,
        LocalizedModule.smul'_mk]
  · obtain ⟨m₁, t₁, hm₁, htm₁⟩ := hy₁
    obtain ⟨m₂, t₂, hm₂, htm₂⟩ := hy₂
    refine ⟨(t₂ : P) • m₁ + (t₁ : P) • m₂, t₁ * t₂,
      add_mem (Submodule.smul_mem _ _ hm₁) (Submodule.smul_mem _ _ hm₂), ?_⟩
    rw [smul_add, Submonoid.coe_mul, mul_comm (t₁ : P), mul_smul, htm₁,
      mul_comm (t₂ : P) (t₁ : P), mul_smul, htm₂]
    simp only [LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk, one_smul, one_mul]

omit [Finite σ] in
/-- Elements of `M` whose classes modulo `P₊ M` are `k`-linearly independent remain linearly
independent modulo the maximal ideal after localizing at `P₊`. -/
private theorem linearIndependent_residue_localizedModule
    {ι : Type*} (b : ι → M)
    (hli : LinearIndependent k (fun i ↦
      (Submodule.Quotient.mk (b i) : M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M)))) :
    LinearIndependent
      (Localization.AtPrime (idealOfVars σ k) ⧸
        maximalIdeal (Localization.AtPrime (idealOfVars σ k)))
      (fun i ↦ (Submodule.Quotient.mk (LocalizedModule.mk (b i) 1) :
        LocalizedModule (idealOfVars σ k).primeCompl M ⧸
          maximalIdeal (Localization.AtPrime (idealOfVars σ k)) •
            (⊤ : Submodule (Localization.AtPrime (idealOfVars σ k))
              (LocalizedModule (idealOfVars σ k).primeCompl M)))) := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set L := LocalizedModule P₀.primeCompl M
  set 𝔪 := maximalIdeal R₀
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci0
  choose r hr using fun j ↦ Ideal.Quotient.mk_surjective (c j)
  choose pu hu using fun j ↦ IsLocalization.mk'_surjective P₀.primeCompl (r j)
  let p (j : ι) : P := (pu j).1
  let u (j : ι) : P₀.primeCompl := (pu j).2
  let U : P₀.primeCompl := ∏ j ∈ s, u j
  let p' (j : ι) : P := p j * ∏ l ∈ s.erase j, (u l : P)
  have hmk_eq (j : ι) (hj : j ∈ s) :
      r j = algebraMap P R₀ (p' j) * IsLocalization.mk' R₀ 1 U := by
    have hpu : IsLocalization.mk' R₀ (p j) (u j) = r j := hu j
    rw [← hpu, ← IsLocalization.mk'_one (M := P₀.primeCompl) R₀, ← IsLocalization.mk'_mul,
      mul_one, one_mul]
    refine IsLocalization.mk'_eq_of_eq ?_
    simp only [p', U]
    push_cast
    rw [← Finset.mul_prod_erase s (fun l ↦ (u l : P)) hj]
    ring
  have hsum_mem : (∑ j ∈ s, p' j • LocalizedModule.mk (b j) 1 : L) ∈ 𝔪 • (⊤ : Submodule R₀ L) := by
    have hq0 : (Submodule.Quotient.mk (∑ j ∈ s, r j • LocalizedModule.mk (b j) 1 : L) :
        L ⧸ 𝔪 • (⊤ : Submodule R₀ L)) = 0 := by
      change (𝔪 • (⊤ : Submodule R₀ L)).mkQ (∑ j ∈ s, r j • LocalizedModule.mk (b j) 1) = 0
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc
      rw [(𝔪 • (⊤ : Submodule R₀ L)).mkQ.map_smul, ← hr j]
      rfl
    have heq : (∑ j ∈ s, p' j • LocalizedModule.mk (b j) 1 : L) =
        (U : P) • ∑ j ∈ s, r j • LocalizedModule.mk (b j) 1 := by
      have hU1 : algebraMap P R₀ (U : P) * IsLocalization.mk' R₀ 1 U = 1 := by
        rw [← IsLocalization.mk'_one (M := P₀.primeCompl) R₀, ← IsLocalization.mk'_mul,
          mul_one, one_mul, IsLocalization.mk'_self']
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← algebraMap_smul R₀ (U : P), smul_smul, hmk_eq j hj, mul_left_comm,
        hU1, mul_one, algebraMap_smul]
    rw [heq, ← algebraMap_smul R₀ (U : P)]
    exact Submodule.smul_mem _ _ ((Submodule.Quotient.mk_eq_zero _).1 hq0)
  dsimp only [𝔪] at hsum_mem
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hsum_mem
  obtain ⟨m, t, hm, ht⟩ := exists_smul_mk_mem_of_mem_map_smul hsum_mem
  have hmk_sum : ((t : P) • ∑ j ∈ s, p' j • LocalizedModule.mk (b j) 1 : L) =
      LocalizedModule.mk (∑ j ∈ s, ((t : P) * p' j) • b j) 1 := by
    rw [Finset.smul_sum]
    change ∑ x ∈ s, (t : P) • p' x • LocalizedModule.mkLinearMap P₀.primeCompl M (b x) =
      LocalizedModule.mkLinearMap P₀.primeCompl M (∑ j ∈ s, ((t : P) * p' j) • b j)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul, map_smul, LocalizedModule.mkLinearMap_apply]
  obtain ⟨w, hw⟩ := LocalizedModule.mk_eq.1 (hmk_sum.symm.trans ht)
  -- Project to `M ⧸ P₊ • ⊤`, where each scalar `q : P` acts by its constant term `q.coeff 0`.
  have hmk_smul (q : P) (x : M) :
      (Submodule.Quotient.mk (q • x) : M ⧸ P₀ • (⊤ : Submodule P M)) =
        q.coeff 0 • Submodule.Quotient.mk x := by
    symm
    rw [← algebraMap_smul P (q.coeff 0) (Submodule.Quotient.mk x), ← Submodule.Quotient.mk_smul,
      ← sub_eq_zero, ← Submodule.Quotient.mk_sub, ← sub_smul, Submodule.Quotient.mk_eq_zero]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    dsimp only [P₀]
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub, algebraMap_eq,
      constantCoeff_C, constantCoeff_eq, sub_self]
  have hquot : (∑ j ∈ s, (((w : P) * (t : P) * p' j).coeff 0) •
      (Submodule.Quotient.mk (b j) : M ⧸ P₀ • (⊤ : Submodule P M))) = 0 := by
    have hrhs : (Submodule.Quotient.mk ((w : P) • ∑ j ∈ s, ((t : P) * p' j) • b j) :
        M ⧸ P₀ • (⊤ : Submodule P M)) = 0 := by
      simp only [one_smul, Submonoid.smul_def] at hw
      rw [hw, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ _ hm
    rw [Finset.smul_sum] at hrhs
    change (P₀ • (⊤ : Submodule P M)).mkQ (∑ x ∈ s, (w : P) • ((t : P) * p' x) • b x) = 0 at hrhs
    rw [map_sum] at hrhs
    change ∑ x ∈ s, (Submodule.Quotient.mk ((w : P) • ((t : P) * p' x) • b x) :
        M ⧸ P₀ • (⊤ : Submodule P M)) = 0 at hrhs
    simpa only [← mul_smul, ← mul_assoc, hmk_smul] using hrhs
  have hcoeff0 := (linearIndependent_iff'.1 hli) s _ hquot i hi
  simp only [← constantCoeff_eq, map_mul, mul_eq_zero] at hcoeff0
  have hw0 : (w : P).coeff 0 ≠ 0 := fun h ↦ w.property ((mem_idealOfVars_iff).2 h)
  have ht0 : (t : P).coeff 0 ≠ 0 := fun h ↦ t.property ((mem_idealOfVars_iff).2 h)
  have hpi : p' i ∈ P₀ := (mem_idealOfVars_iff).2 <| by
    rw [← constantCoeff_eq]
    exact hcoeff0.resolve_left (by simp [constantCoeff_eq, hw0, ht0])
  have hmem_pi : p i ∈ P₀ := by
    have hprod_not : (∏ l ∈ s.erase i, (u l : P)) ∉ P₀ :=
      (Ideal.IsPrime.prod_mem_iff (p := P₀)).not.2 fun ⟨l, _, hl⟩ ↦ (u l).property hl
    exact (Ideal.IsPrime.mem_or_mem inferInstance hpi).resolve_right hprod_not
  have hri : r i ∈ 𝔪 := by
    have hpu : IsLocalization.mk' R₀ (p i) (u i) = r i := hu i
    dsimp only [𝔪]
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← hpu, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem_pi)
  exact hci0 (by rw [← hr i, Ideal.Quotient.eq_zero_iff_mem]; exact hri)

/-- Over a local ring, the quotient `L ⧸ 𝔪 • L` of a finite free module has residue-field finrank
equal to `Module.finrank R₀ L`. -/
private theorem finrank_quotient_maximalIdeal_smul_top_eq {R₀ L : Type*}
    [CommRing R₀] [IsLocalRing R₀] [AddCommGroup L] [Module R₀ L] [Module.Free R₀ L]
    [Module.Finite R₀ L] :
    Module.finrank (R₀ ⧸ maximalIdeal R₀) (L ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ L)) =
      Module.finrank R₀ L := by
  let e : ((⊤ : Submodule R₀ L) ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ (⊤ : Submodule R₀ L))) ≃ₗ[
      R₀ ⧸ maximalIdeal R₀] (L ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ L)) :=
    (Submodule.Quotient.equiv _ _ Submodule.topEquiv (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  rw [← e.finrank_eq, ← IsLocalRing.spanFinrank_eq_finrank_quotient _ Module.Finite.fg_top,
    Module.finrank_eq_spanFinrank_of_free]

/-- Elements spanning `M` whose residue classes modulo `P₊ M` are `k`-linearly independent
are `P`-linearly independent whenever the localization `M_{P₊}` is finite free. -/
private theorem linearIndependent_of_free_localization
    {ι : Type*} [Finite ι] (b : ι → M)
    (hspan : Submodule.span (MvPolynomial σ k) (Set.range b) = ⊤)
    (hli : LinearIndependent k (fun i ↦
      (Submodule.Quotient.mk (b i) : M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M))))
    [Module.Finite (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)]
    [Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)] :
    LinearIndependent (MvPolynomial σ k) b := by
  classical
  let := Fintype.ofFinite ι
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set L := LocalizedModule P₀.primeCompl M
  let g : (ι → R₀) →ₗ[R₀] L := Fintype.linearCombination R₀ fun i ↦ LocalizedModule.mk (b i) 1
  have hg_surj : Function.Surjective g := fun y ↦ by
    induction y using LocalizedModule.induction_on with | h m u =>
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (hspan ▸ Submodule.mem_top (x := m))
    refine ⟨fun i ↦ IsLocalization.mk' R₀ (c i) u, ?_⟩
    refine (IsLocalizedModule.smul_inj (LocalizedModule.mkLinearMap P₀.primeCompl M) u _ _).1 ?_
    rw [Submonoid.smul_def]
    conv_rhs =>
      rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def u m,
        LocalizedModule.mk_cancel]
    have hsmul_g : (u : P) • g (fun i ↦ IsLocalization.mk' R₀ (c i) u) =
        ∑ i, c i • LocalizedModule.mk (b i) 1 := by
      simp only [g, Fintype.linearCombination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← algebraMap_smul R₀ (u : P), smul_smul, ← IsLocalization.mk'_one (M := P₀.primeCompl) R₀,
        ← IsLocalization.mk'_mul, one_mul, IsLocalization.mk'_mul_cancel_left, algebraMap_smul]
    rw [hsmul_g]
    change ∑ i, c i • LocalizedModule.mkLinearMap P₀.primeCompl M (b i) =
      LocalizedModule.mkLinearMap P₀.primeCompl M m
    simp_rw [← map_smul, ← map_sum]
    congr 1
    simpa [Finsupp.sum_fintype] using hc
  have hliR := linearIndependent_residue_localizedModule b hli
  have : Module.Finite (R₀ ⧸ maximalIdeal R₀) (L ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ L)) :=
    Module.Finite.of_restrictScalars_finite R₀ _ _
  have hcard : Fintype.card ι ≤ Module.finrank R₀ L := by
    rw [← finrank_quotient_maximalIdeal_smul_top_eq]
    exact hliR.fintype_card_le_finrank
  have : IsNoetherianRing P := inferInstance
  have : IsNoetherianRing R₀ := IsLocalization.isNoetherianRing P₀.primeCompl R₀ inferInstance
  have hg_inj : Function.Injective g :=
    (OrzechProperty.bijective_of_surjective_of_finrank_le g hg_surj
      (by simpa [Module.finrank_pi] using hcard)).1
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc₀ : g (fun j ↦ algebraMap P R₀ (c j)) = 0 := by
    have : g (fun j ↦ algebraMap P R₀ (c j)) = LocalizedModule.mk (∑ j, c j • b j) 1 := by
      change ∑ j, algebraMap P R₀ (c j) • LocalizedModule.mkLinearMap P₀.primeCompl M (b j) = _
      simp_rw [algebraMap_smul, ← map_smul, ← map_sum, LocalizedModule.mkLinearMap_apply]
    rw [this, hc, LocalizedModule.zero_mk]
  have hci0 : algebraMap P R₀ (c i) = 0 := congr_fun (hg_inj (hc₀.trans (map_zero g).symm)) i
  exact IsLocalization.injective (M := P₀.primeCompl) (S := R₀) (fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun hx0 ↦
      Ideal.mem_primeCompl_iff.1 hx (hx0 ▸ Ideal.zero_mem _))
    (hci0.trans (map_zero (algebraMap P R₀)).symm)

/-- **Graded local-to-global freeness over `k[X_σ]`.** Every finite positively `ℕ`-graded module
over `P = k[X_σ]` whose localization at the irrelevant ideal `P₊` is free admits a finite `P`-basis
of homogeneous elements. -/
theorem exists_homogeneous_basis_of_free_localization
    (hd : ∀ i, 0 < d i) (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n))
    [Module.Finite (MvPolynomial σ k) M]
    [Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) M), ∀ i, ∃ e, b i ∈ ℳ e := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set L := LocalizedModule P₀.primeCompl M
  let S : Set (M ⧸ P₀ • (⊤ : Submodule P M)) :=
    {y | ∃ e, ∃ m ∈ ℳ e, (Submodule.Quotient.mk m : M ⧸ P₀ • (⊤ : Submodule P M)) = y}
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent k S
  replace htspan : Submodule.span k t = ⊤ := by
    refine htspan.trans (eq_top_iff.2 fun y _ ↦ ?_)
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← DirectSum.sum_support_decompose ℳ m]
    change (P₀ • (⊤ : Submodule P M)).mkQ (∑ e ∈ (decompose ℳ m).support, (decompose ℳ m e : M)) ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ fun e _ ↦ Submodule.subset_span ⟨e, _, SetLike.coe_mem _, rfl⟩
  choose e b hb hbt using fun y : t ↦ hts y.property
  have hmk : (fun y : t ↦ (Submodule.Quotient.mk (b y) : M ⧸ P₀ • (⊤ : Submodule P M))) =
      Subtype.val := funext hbt
  have hli_k : LinearIndependent k (fun y : t ↦
      (Submodule.Quotient.mk (b y) : M ⧸ P₀ • (⊤ : Submodule P M))) :=
    hmk ▸ htli
  have hspan_k : Submodule.span k (Set.range fun y : t ↦
      (Submodule.Quotient.mk (b y) : M ⧸ P₀ • (⊤ : Submodule P M))) = ⊤ := by
    rwa [hmk, Subtype.range_coe]
  have : Module.Finite (R₀ ⧸ maximalIdeal R₀) (L ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ L)) :=
    Module.Finite.of_restrictScalars_finite R₀ _ _
  have : Finite t := (linearIndependent_residue_localizedModule b hli_k).finite
  have : Fintype t := Fintype.ofFinite t
  have hspan_P := span_range_eq_top_of_span_range_quotient_mk_eq_top hd ℳ hsmul b
    (fun y ↦ ⟨e y, hb y⟩) hspan_k
  have hli_P := linearIndependent_of_free_localization b hspan_P hli_k
  let B : Module.Basis t P M := Module.Basis.mk hli_P hspan_P.ge
  let eqv := Fintype.equivFin t
  refine ⟨Fintype.card t, B.reindex eqv, fun i ↦ ⟨e (eqv.symm i), ?_⟩⟩
  simpa [B] using hb (eqv.symm i)

/-- A finite positively `ℕ`-graded module over `k[X_σ]` that is free after localizing at the
irrelevant ideal is globally free over `k[X_σ]`. -/
theorem free_of_free_localization
    (hd : ∀ i, 0 < d i) (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n))
    [Module.Finite (MvPolynomial σ k) M]
    [Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)] :
    Module.Free (MvPolynomial σ k) M := by
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_free_localization hd ℳ hsmul
  exact Module.Free.of_basis b

end LocalToGlobal

section FreeConsequences

variable {k σ A : Type*} [Field k] [Finite σ] [CommRing A] [Algebra k A]

omit [Finite σ] in
/-- If `A` is a nontrivial free `MvPolynomial σ k`-module via `θ`, then `θ` is algebraically
independent over `k`. -/
private theorem algebraicIndependent_of_basis [Nontrivial A] {θ : σ → A} {n : ℕ}
    [Module (MvPolynomial σ k) A] (b : Module.Basis (Fin n) (MvPolynomial σ k) A)
    (hcompat : ∀ p (a : A), p • a = MvPolynomial.aeval (R := k) θ p * a) :
    AlgebraicIndependent k θ := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have h1 : p • (1 : A) = 0 := by rw [hcompat, hp, zero_mul]
  have hne : b.repr (1 : A) ≠ 0 := by
    intro h0
    exact one_ne_zero (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpi : p * b.repr (1 : A) i = 0 := by
    have hrepr := congrArg (fun f : Fin n →₀ MvPolynomial σ k ↦ f i) (b.repr.map_smul p (1 : A))
    simpa [h1] using hrepr.symm
  exact (mul_eq_zero.1 hpi).resolve_right (Finsupp.mem_support_iff.1 hi)

/-- If `M` has a finite basis `b : Fin n → M` over `R` and `M` is nontrivial, then any `R`-regular
sequence `rs` is also `M`-regular. -/
private theorem isRegular_of_basis_of_nontrivial {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Nontrivial M] {n : ℕ} (b : Module.Basis (Fin n) R M) {rs : List R}
    (hrs : IsRegular R rs) : IsRegular M rs := by
  rw [b.equivFun.isRegular_congr rs]
  let : Nontrivial (Fin n → R) := b.equivFun.symm.surjective.nontrivial
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact @false_of_nontrivial_of_subsingleton _ ‹_› _
  have hmem_pi (I : Ideal R) (x : Fin n → R) :
      x ∈ I • (⊤ : Submodule R (Fin n → R)) ↔ ∀ j, x j ∈ I := by
    refine ⟨fun hx j ↦ ?_, fun hx ↦ ?_⟩
    · refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun u v hu hv ↦ add_mem hu hv)
      simpa using I.mul_mem_right (y j) hr
    · have hsum : x = ∑ j : Fin n, x j • Pi.single j (1 : R) := by
        ext l
        simp [Pi.single_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (hx j) Submodule.mem_top
  refine ⟨⟨fun i hi ↦ ?_⟩, fun htop ↦ hrs.top_ne_smul ?_⟩
  · rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    rw [hmem_pi] at hx ⊢
    intro j
    have hreg := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 (hrs.regular_mod_prev i hi)
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hreg
    exact hreg (x j) (hx j)
  · have h1 : Pi.single (⟨0, hn⟩ : Fin n) (1 : R) ∈
        Ideal.ofList rs • (⊤ : Submodule R (Fin n → R)) := by
      rw [← htop]
      exact Submodule.mem_top
    have hmem1 : (1 : R) ∈ Ideal.ofList rs := by
      simpa using (hmem_pi _ _).1 h1 ⟨0, hn⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact ((Ideal.eq_top_iff_one _).2 hmem1).symm

omit [Finite σ] in
/-- For a finite basis of `A` over `MvPolynomial σ k` compatible with `aeval θ`, any duplicate-free
list `l` of elements of `σ` maps under `θ` to an `A`-regular sequence. -/
private theorem isRegular_map_of_basis [Nontrivial A] {θ : σ → A} {n : ℕ}
    [Module (MvPolynomial σ k) A] (b : Module.Basis (Fin n) (MvPolynomial σ k) A)
    (hcompat : ∀ p (a : A), p • a = MvPolynomial.aeval (R := k) θ p * a)
    {l : List σ} (hl : l.Nodup) :
    IsRegular A (l.map θ) := by
  have hmv : IsRegular (MvPolynomial σ k) (l.map (X (R := k))) :=
    MvPolynomial.isRegular_map_X l hl
  have hA : IsRegular A (l.map (X (R := k))) :=
    isRegular_of_basis_of_nontrivial b hmv
  have hl2 : (l.map (X (R := k))).map (MvPolynomial.aeval (R := k) θ) = l.map θ := by
    simp [List.map_map]
  rw [← hl2]
  refine ((AddEquiv.refl A).isRegular_congr ?_).1 hA
  exact List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun p _ a ↦ by
    change p • a = MvPolynomial.aeval (R := k) θ p • a
    rw [hcompat p a, smul_eq_mul]

/-- If `A` is a nontrivial finite free `MvPolynomial σ k`-algebra via `θ`, then `A` is a
Cohen–Macaulay ring. -/
private theorem isCohenMacaulay_of_finite_of_free [Nontrivial A] {θ : σ → A}
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    (hfree : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
      Module.Free (MvPolynomial σ k) A) :
    TauCeti.Ring.IsCohenMacaulay A := by
  classical
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) A := hfree
  have : Module.Finite (MvPolynomial σ k) A := hfin
  have : Small.{_} k := small_of_injective (algebraMap k A).injective
  have : Small.{_} (MvPolynomial σ k) := small_mvPolynomial (R := k) (σ := σ)
  let e : Shrink (MvPolynomial σ k) ≃+* MvPolynomial σ k :=
    (equivShrink (MvPolynomial σ k)).symm.ringEquiv
  let := ((MvPolynomial.aeval (R := k) θ).toRingHom.comp e.toRingHom).toAlgebra
  have : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ k) := inferInstance
  have : TauCeti.Ring.IsCohenMacaulay (Shrink (MvPolynomial σ k)) := e.symm.isCohenMacaulay
  have : Module.Finite (Shrink (MvPolynomial σ k)) A := by
    rw [Module.finite_def]
    obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite (MvPolynomial σ k) A)
    refine ⟨s, eq_top_iff.2 fun a htop ↦ ?_⟩
    clear htop
    have ha : a ∈ Submodule.span (MvPolynomial σ k) (s : Set A) := hs ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul p x _ hx =>
      simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, e] using
        Submodule.smul_mem _ (e.symm p) hx
  let b := Module.Free.chooseBasis (MvPolynomial σ k) A
  have : Module.Free (Shrink (MvPolynomial σ k)) A :=
    Module.Free.of_basis (b.mapCoeffs e.symm fun c x ↦ by
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, e])
  have : Module.Flat (Shrink (MvPolynomial σ k)) A := Module.Flat.of_free
  exact TauCeti.Ring.IsCohenMacaulay.of_finite_of_flat (R := Shrink (MvPolynomial σ k))

/-- Transport a finite basis over `MvPolynomial σ k` (compatible with `aeval θ`) to a finite basis
over `Algebra.adjoin k (Set.range θ)` when `θ` is algebraically independent. -/
private noncomputable def basisAdjoinOfBasis {θ : σ → A} (hind : AlgebraicIndependent k θ) {n : ℕ}
    [Module (MvPolynomial σ k) A] (b : Module.Basis (Fin n) (MvPolynomial σ k) A)
    (hcompat : ∀ p (a : A), p • a = MvPolynomial.aeval (R := k) θ p * a) :
    Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) A :=
  b.mapCoeffs hind.aevalEquiv.toRingEquiv fun c x ↦ by
    change (hind.aevalEquiv c : Algebra.adjoin k (Set.range θ)) • x = c • x
    rw [hcompat, Subalgebra.smul_def, smul_eq_mul]
    rfl

end FreeConsequences

section Macaulay

variable {k σ S : Type*} [Field k] [Finite σ] [CommRing S] [Algebra k S]
  {d : σ → ℕ} (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

omit [Finite σ] in
/-- Quotienting a finite `MvPolynomial σ k`-module `S` by `Ideal.span (Set.range θ)` gives a
finite-dimensional `k`-vector space. -/
private theorem finite_quotient_span_range {θ : σ → S}
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite) :
    Module.Finite k (S ⧸ Ideal.span (Set.range θ)) := by
  classical
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set I := Ideal.span (Set.range θ)
  obtain ⟨s, hs⟩ := Module.finite_def.1 hfin
  refine Module.finite_def.2 ⟨s.image (Ideal.Quotient.mk I), eq_top_iff.2 fun y hy ↦ ?_⟩
  clear hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ Submodule.span (MvPolynomial σ k) (s : Set S) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (Finset.mem_image_of_mem _ ha)
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul p a _ ha =>
    have hp : p - C (p.coeff 0) ∈ idealOfVars σ k := by simp [mem_idealOfVars_iff]
    have hpa : Ideal.Quotient.mk I (p • a) = p.coeff 0 • Ideal.Quotient.mk I a := by
      change Ideal.Quotient.mk I (p • a) = p.coeff 0 • Ideal.Quotient.mkₐ k I a
      rw [← _root_.map_smul (Ideal.Quotient.mkₐ k I) (p.coeff 0) a, ← sub_eq_zero]
      change Ideal.Quotient.mk I (p • a) - Ideal.Quotient.mk I (p.coeff 0 • a) = 0
      rw [← (Ideal.Quotient.mk I).map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Algebra.smul_def (R := MvPolynomial σ k), Algebra.smul_def (R := k),
        RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ← aeval_C (R := k) θ (p.coeff 0), ← sub_mul, ← map_sub]
      refine Ideal.mul_mem_right a I ?_
      dsimp only [I]
      rw [← MvPolynomial.map_aeval_idealOfVars (R := k) θ]
      exact Ideal.mem_map_of_mem _ hp
    rw [hpa]
    exact Submodule.smul_mem _ _ ha

omit [Finite σ] in
/-- Every prime of `S` lying over `idealOfVars σ k` along a finite map `k[X_σ] → S` sending `X_i`
to positive-degree homogeneous elements must equal the irrelevant ideal `S₊`. -/
private theorem eq_irrelevant_of_liesOver_idealOfVars
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i)) (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    {Q : Ideal S} [Q.IsPrime]
    (hQ : Q.comap (MvPolynomial.aeval (R := k) θ).toRingHom = idealOfVars σ k) :
    Q = (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  classical
  have hS : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsMaximal :=
    isMaximal_toIdeal_irrelevant 𝒜 h𝒜
  have hspan_le : Ideal.span (Set.range θ) ≤ Q := by
    rw [← MvPolynomial.map_aeval_idealOfVars (R := k) θ]
    exact Ideal.map_le_iff_le_comap.mpr hQ.ge
  set I := Ideal.span (Set.range θ)
  have hI_hom : I.IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ (by rintro _ ⟨i, rfl⟩; exact ⟨d i, hθ i⟩)
  have : Module.Finite k (S ⧸ I) := finite_quotient_span_range hfin
  let := gradedAlgebraQuotientPiece 𝒜 I hI_hom
  have hle : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q := by
    intro s hs
    rw [← sum_support_decompose 𝒜 s]
    refine Q.sum_mem fun n _ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (decompose 𝒜 s 0 : S) = 0 := by
        simpa [HomogeneousIdeal.toIdeal_irrelevant] using hs
      simp [this]
    · set x : S := (decompose 𝒜 s n : S)
      have hx_mem : x ∈ 𝒜 n := SetLike.coe_mem _
      by_contra hxQ
      have hne (m : ℕ) : Ideal.Quotient.mk I (x ^ (m + 1)) ≠ 0 := fun h0 ↦ by
        rw [Ideal.Quotient.eq_zero_iff_mem] at h0
        exact hxQ (Ideal.IsPrime.mem_of_pow_mem inferInstance (m + 1) (hspan_le h0))
      have hli : LinearIndependent k fun m : ℕ ↦ Ideal.Quotient.mk I (x ^ (m + 1)) := by
        rw [linearIndependent_iff']
        intro t c hc m hm
        have hm0 : c m • Ideal.Quotient.mk I (x ^ (m + 1)) = 0 := by
          have hd := congrArg (fun z ↦ (decompose (quotientPiece 𝒜 I) z ((m + 1) * n) : S ⧸ I)) hc
          rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
            DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
            AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single m] at hd
          · have hmem : Ideal.Quotient.mk I (x ^ (m + 1)) ∈ quotientPiece 𝒜 I ((m + 1) * n) :=
              mk_mem_quotientPiece 𝒜 I
                (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (m + 1) hx_mem)
            have hsm : (decompose (quotientPiece 𝒜 I) (c m • Ideal.Quotient.mk I (x ^ (m + 1)))
                ((m + 1) * n) : S ⧸ I) = c m • Ideal.Quotient.mk I (x ^ (m + 1)) := by
              rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
                DirectSum.decompose_of_mem_same _ hmem]
            exact hsm.symm.trans hd
          · intro j _ hjm
            have hmem : Ideal.Quotient.mk I (x ^ (j + 1)) ∈ quotientPiece 𝒜 I ((j + 1) * n) :=
              mk_mem_quotientPiece 𝒜 I
                (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (j + 1) hx_mem)
            have hne_deg : (j + 1) * n ≠ (m + 1) * n := fun heq ↦
              hjm (by have := mul_right_cancel₀ hn.ne' heq; omega)
            rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
              DirectSum.decompose_of_mem_ne _ hmem hne_deg]
            simp
          · intro hnm; exact (hnm hm).elim
        exact (smul_eq_zero.1 hm0).resolve_right (hne m)
      exact @not_finite ℕ _ hli.finite
  exact (hS.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm

omit [Finite σ] in
private theorem isGreatest_irrelevant_comap_le
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    IsGreatest
      {J : Ideal S | J.comap (algebraMap (MvPolynomial σ k) S) ≤ idealOfVars σ k}
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set P₀ := idealOfVars σ k
  set S₀ := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  have hS_max : S₀.IsMaximal := isMaximal_toIdeal_irrelevant 𝒜 h𝒜
  have hS_under : S₀.comap (algebraMap (MvPolynomial σ k) S) = P₀ := by
    have hmap : P₀.map (MvPolynomial.aeval (R := k) θ) ≤ S₀ := by
      dsimp only [P₀]
      rw [MvPolynomial.map_aeval_idealOfVars (R := k) θ, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change θ i ∈ HomogeneousIdeal.irrelevant 𝒜
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne 𝒜 (hθ i) (hd i).ne.symm
    exact (MvPolynomial.isMaximal_idealOfVars σ k).eq_of_le
      (Ideal.comap_ne_top _ hS_max.ne_top) (Ideal.map_le_iff_le_comap.mp hmap) |>.symm
  refine ⟨hS_under.le, fun J hJ ↦ ?_⟩
  have : Module.Finite (MvPolynomial σ k) S := hfin
  have : Algebra.IsIntegral (MvPolynomial σ k) S := inferInstance
  obtain ⟨Q, hJQ, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P₀ J hJ
  exact hJQ.trans_eq (eq_irrelevant_of_liesOver_idealOfVars 𝒜 h𝒜 hθ hfin hQP)

/-- **Macaulay's theorem (local freeness at `P₊`).** Let `S` be a nontrivial connected `ℕ`-graded
`k`-algebra finite over `k[X_σ]` via positive-degree homogeneous elements `θ : σ → S`. If `S_{S₊}`
is Cohen–Macaulay of dimension at least `|σ|`, then `S_{P₊}` is a free `k[X_σ]_{P₊}`-module. -/
theorem free_localization_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl S) := by
  classical
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set S₀ := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  set L_ring := Localization (Algebra.algebraMapSubmonoid S P₀.primeCompl)
  have : IsLocalization.AtPrime L_ring S₀ :=
    IsLocalization.isLocalization_atPrime_of_isGreatest_comap_le
      (isGreatest_irrelevant_comap_le 𝒜 h𝒜 hd hθ hfin) L_ring
  have : IsLocalRing L_ring := IsLocalization.AtPrime.isLocalRing L_ring S₀
  let eMod : LocalizedModule P₀.primeCompl S ≃ₗ[R₀] L_ring :=
    (IsLocalizedModule.iso P₀.primeCompl
      (IsScalarTower.toAlgHom P S L_ring).toLinearMap).extendScalarsOfIsLocalization
        P₀.primeCompl R₀
  have : Module.Finite P S := hfin
  have : Module.Finite R₀ L_ring := Module.Finite.equiv eMod
  have : Small.{_} k := small_of_injective (algebraMap k S).injective
  have : Small.{_} P := small_mvPolynomial (R := k) (σ := σ)
  have : Small.{_} R₀ := small_localization P₀.primeCompl
  have : Small.{_} L_ring := small_self L_ring
  have hL_cm : Module.IsCohenMacaulay L_ring L_ring :=
    (IsLocalization.AtPrime.isCohenMacaulay_self_iff S₀ L_ring).2 hcm
  have hL_dim : ringKrullDim L_ring = ringKrullDim (Localization.AtPrime S₀) :=
    ringKrullDim_eq_of_ringEquiv
      (IsLocalization.algEquiv S₀.primeCompl L_ring (Localization.AtPrime S₀)).toRingEquiv
  have hR₀_dim : ringKrullDim R₀ ≤ Nat.card σ := by
    have hP_dim : ringKrullDim P = (Nat.card σ : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add]
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P₀ R₀, ← hP_dim]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  have hdepth : ringKrullDim R₀ ≤ (depth (ModuleCat.of R₀ L_ring) : WithBot ℕ∞) := by
    rw [TauCeti.depth_eq_depth_of_restrictScalars_finite (R := R₀) (S := L_ring) (M := L_ring),
      hL_cm.depth_eq, Module.supportDim_self_eq_ringKrullDim, hL_dim]
    exact hR₀_dim.trans hdim
  have : IsRegularLocalRing R₀ := inferInstance
  have : Module.Free R₀ L_ring :=
    TauCeti.IsRegularLocalRing.free_of_ringKrullDim_le_depth L_ring hdepth
  exact Module.Free.of_equiv eMod.symm

/-- **Macaulay's theorem (graded homogeneous basis).** A nontrivial connected `ℕ`-graded `k`-algebra
`S` finite over `k[X_σ]` via positive-degree homogeneous elements whose localization `S_{S₊}` is
Cohen–Macaulay of dimension at least `|σ|` admits a finite `k[X_σ]`-basis of homogeneous
elements. -/
theorem exists_homogeneous_basis_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) S), ∀ i, ∃ e, b i ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) S :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval (R := k) θ).comp_algebraMap.symm
  have : Module.Finite (MvPolynomial σ k) S := hfin
  have : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl S) :=
    free_localization_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim
  exact exists_homogeneous_basis_of_free_localization hd 𝒜 (fun j n p hp s hs ↦ by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact SetLike.mul_mem_graded (((mem_weightedHomogeneousSubmodule ..).1 hp).aeval_mem hθ) hs)

/-- **Macaulay's theorem (freeness over `k[X_σ]`).** Under the hypotheses of Macaulay's theorem,
`S` is a free `k[X_σ]`-module. -/
theorem free_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (MvPolynomial σ k) S := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim
  exact Module.Free.of_basis b

/-- **Macaulay's theorem (algebraic independence).** Any system of positive-degree homogeneous
parameters on a nontrivial connected `ℕ`-graded Cohen–Macaulay algebra is algebraically
independent. -/
theorem algebraicIndependent_of_moduleFinite_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    AlgebraicIndependent k θ := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim
  exact algebraicIndependent_of_basis b fun p s ↦ rfl

/-- **Macaulay's theorem (basis over `k[θ]`).** Under the hypotheses of Macaulay's theorem, `S`
admits a finite basis of homogeneous elements over `Algebra.adjoin k (Set.range θ)`. -/
theorem exists_homogeneous_basis_adjoin_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) S),
      ∀ i, ∃ e, b i ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨n, b, hb⟩ := exists_homogeneous_basis_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim
  have hind : AlgebraicIndependent k θ := algebraicIndependent_of_basis b fun p s ↦ rfl
  refine ⟨n, basisAdjoinOfBasis hind b fun p s ↦ rfl, fun i ↦ ?_⟩
  simpa [basisAdjoinOfBasis] using hb i

/-- **Macaulay's theorem (freeness over `k[θ]`).** Under the hypotheses of Macaulay's theorem, `S`
is a free module over `Algebra.adjoin k (Set.range θ)`. -/
theorem free_adjoin_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    Module.Free (Algebra.adjoin k (Set.range θ)) S := by
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_adjoin_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim
  exact Module.Free.of_basis b

/-- **Macaulay's theorem (regular sequence).** Any duplicate-free list from a system of
positive-degree homogeneous parameters on a nontrivial connected `ℕ`-graded Cohen–Macaulay algebra
is an `S`-regular sequence. -/
theorem isRegular_map_of_moduleFinite_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    {l : List σ} (hl : l.Nodup) :
    IsRegular S (l.map θ) := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim
  exact isRegular_map_of_basis b (fun p s ↦ rfl) hl

/-- A finite `Fin n`-indexed system of positive-degree homogeneous parameters on a nontrivial
connected `ℕ`-graded Cohen–Macaulay algebra forms an `S`-regular sequence `List.ofFn θ`. -/
theorem isRegular_ofFn_of_moduleFinite_of_isCohenMacaulay {n : ℕ} {d : Fin n → ℕ}
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : Fin n → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (n : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    IsRegular S (List.ofFn θ) := by
  rw [List.ofFn_eq_map]
  exact isRegular_map_of_moduleFinite_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm
    (by simpa using hdim) (List.nodup_finRange n)

/-- **Macaulay's theorem (global Cohen–Macaulay ring).** A nontrivial connected `ℕ`-graded
`k`-algebra finite over `k[X_σ]` via positive-degree homogeneous elements whose localization at
the irrelevant ideal is Cohen–Macaulay of dimension at least `|σ|` is globally a Cohen–Macaulay
ring. -/
theorem isCohenMacaulay_of_moduleFinite_of_isCohenMacaulay
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    TauCeti.Ring.IsCohenMacaulay S :=
  isCohenMacaulay_of_finite_of_free hfin (free_of_isCohenMacaulay 𝒜 h𝒜 hd hθ hfin hcm hdim)

end Macaulay

section Retract

variable {k σ A M : Type*} [Field k] [Finite σ] [CommRing A] [Algebra k A]
  {d : σ → ℕ} (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  [AddCommGroup M]

omit [Finite σ] in
/-- **Hochster–Eagon retract principle (local freeness at `P₊`).** Any `k[X_σ]`-linear retract
of a module `M` whose localization at `P₊` is free also has free localization at `P₊`. -/
theorem free_localization_of_retract
    {θ : σ → A} [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfin : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      Module.Finite (Localization.AtPrime (idealOfVars σ k))
        (LocalizedModule (idealOfVars σ k).primeCompl A))
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl A) := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  have : Module.Free R₀ (LocalizedModule P₀.primeCompl M) := hfree
  have : Module.Finite R₀ (LocalizedModule P₀.primeCompl A) := hfin
  let i' : LocalizedModule P₀.primeCompl A →ₗ[R₀] LocalizedModule P₀.primeCompl M :=
    (IsLocalizedModule.map P₀.primeCompl
      (LocalizedModule.mkLinearMap P₀.primeCompl A)
      (LocalizedModule.mkLinearMap P₀.primeCompl M) i).extendScalarsOfIsLocalization
        P₀.primeCompl R₀
  let r' : LocalizedModule P₀.primeCompl M →ₗ[R₀] LocalizedModule P₀.primeCompl A :=
    (IsLocalizedModule.map P₀.primeCompl
      (LocalizedModule.mkLinearMap P₀.primeCompl M)
      (LocalizedModule.mkLinearMap P₀.primeCompl A) r).extendScalarsOfIsLocalization
        P₀.primeCompl R₀
  have hcomp : r'.comp i' = LinearMap.id := by
    ext x
    induction x using LocalizedModule.induction_on with | h m s =>
    have h1 := IsLocalizedModule.map_mk' P₀.primeCompl
      (LocalizedModule.mkLinearMap P₀.primeCompl A)
      (LocalizedModule.mkLinearMap P₀.primeCompl M) i m s
    have h2 := IsLocalizedModule.map_mk' P₀.primeCompl
      (LocalizedModule.mkLinearMap P₀.primeCompl M)
      (LocalizedModule.mkLinearMap P₀.primeCompl A) r (i m) s
    simp_rw [← IsLocalizedModule.mk_eq_mk'] at h1 h2
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    simp only [i', r', LinearMap.extendScalarsOfIsLocalization_apply']
    rw [h1, h2, hr]
  have : Module.Projective R₀ (LocalizedModule P₀.primeCompl A) := .of_split i' r' hcomp
  exact Module.free_of_flat_of_isLocalRing

/-- **Hochster–Eagon retract principle (graded homogeneous basis).** A connected `ℕ`-graded
`k`-algebra `A` finite over `k[X_σ]` via positive-degree homogeneous elements that is a
`k[X_σ]`-linear retract of a module whose localization at `P₊` is free admits a finite
`k[X_σ]`-basis of homogeneous elements. -/
theorem exists_homogeneous_basis_of_retract
    (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) A), ∀ j, ∃ e, b j ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) A :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval (R := k) θ).comp_algebraMap.symm
  have : Module.Finite (MvPolynomial σ k) A := hfin
  have : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl A) :=
    free_localization_of_retract (M := M) i r hr inferInstance hfree
  exact exists_homogeneous_basis_of_free_localization hd 𝒜 (fun j n p hp a ha ↦ by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    exact SetLike.mul_mem_graded (((mem_weightedHomogeneousSubmodule ..).1 hp).aeval_mem hθ) ha)

/-- **Hochster–Eagon retract principle (freeness over `k[X_σ]`).** Under the hypotheses of the
graded retract principle, `A` is a free `k[X_σ]`-module. -/
theorem free_of_retract
    (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (MvPolynomial σ k) A := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_retract 𝒜 hd hθ hfin i r hr hfree
  exact Module.Free.of_basis b

/-- **Hochster–Eagon retract principle (algebraic independence).** Under the hypotheses of the
graded retract principle with `A` nontrivial, `θ` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    AlgebraicIndependent k θ := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_retract 𝒜 hd hθ hfin i r hr hfree
  exact algebraicIndependent_of_basis b fun p a ↦ rfl

/-- **Hochster–Eagon retract principle (basis over `k[θ]`).** Under the hypotheses of the graded
retract principle with `A` nontrivial, `A` admits a finite basis of homogeneous elements over
`Algebra.adjoin k (Set.range θ)`. -/
theorem exists_homogeneous_basis_adjoin_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) A),
      ∀ j, ∃ e, b j ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨n, b, hb⟩ := exists_homogeneous_basis_of_retract 𝒜 hd hθ hfin i r hr hfree
  have hind : AlgebraicIndependent k θ := algebraicIndependent_of_basis b fun p a ↦ rfl
  refine ⟨n, basisAdjoinOfBasis hind b fun p a ↦ rfl, fun j ↦ ?_⟩
  simpa [basisAdjoinOfBasis] using hb j

/-- **Hochster–Eagon retract principle (freeness over `k[θ]`).** Under the hypotheses of the
graded retract principle with `A` nontrivial, `A` is a free module over
`Algebra.adjoin k (Set.range θ)`. -/
theorem free_adjoin_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    Module.Free (Algebra.adjoin k (Set.range θ)) A := by
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_adjoin_of_retract 𝒜 hd hθ hfin i r hr hfree
  exact Module.Free.of_basis b

/-- **Hochster–Eagon retract principle (regular sequence).** Under the hypotheses of the graded
retract principle with `A` nontrivial, any duplicate-free list from `σ` maps under `θ` to an
`A`-regular sequence. -/
theorem isRegular_map_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M))
    {l : List σ} (hl : l.Nodup) :
    IsRegular A (l.map θ) := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_retract 𝒜 hd hθ hfin i r hr hfree
  exact isRegular_map_of_basis b (fun p a ↦ rfl) hl

/-- Under the hypotheses of the graded retract principle for a `Fin n`-indexed family on a
nontrivial algebra `A`, `List.ofFn θ` is an `A`-regular sequence. -/
theorem isRegular_ofFn_of_retract {n : ℕ} {d : Fin n → ℕ}
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : Fin n → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial (Fin n) k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial (Fin n) k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial (Fin n) k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars (Fin n) k))
      (LocalizedModule (idealOfVars (Fin n) k).primeCompl M)) :
    IsRegular A (List.ofFn θ) := by
  rw [List.ofFn_eq_map]
  exact isRegular_map_of_retract 𝒜 hd hθ hfin i r hr hfree (List.nodup_finRange n)

/-- **Hochster–Eagon retract principle (Cohen–Macaulay ring).** Under the hypotheses of the
graded retract principle with `A` nontrivial, `A` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    TauCeti.Ring.IsCohenMacaulay A :=
  isCohenMacaulay_of_finite_of_free hfin (free_of_retract 𝒜 hd hθ hfin i r hr hfree)

end Retract

end TauCeti.GradedAlgebra

