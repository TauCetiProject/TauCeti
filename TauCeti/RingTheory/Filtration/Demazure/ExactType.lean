/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Filtration.BaseChange
import TauCeti.RingTheory.Filtration.Demazure.BaseChange
import TauCeti.RingTheory.Flat.Reduced.Basic

/-!
# The exact type can be checked after base change

Let `I` be a finitely generated ideal of a commutative ring `A`, contained in the Jacobson radical
and with `A ⧸ I` reduced, and let `M` be a finite `A`-module. Say that `M` has *exact type* `μ` if
its `I`-adic filtration is a Demazure filtration of type `μ` (`Ideal.DemazureFiltration`), that is,
if each `I ^ i M ⧸ I ^ (i + 1) M` is finite projective over `A ⧸ I` of rank `#{j | i < μ j}`, and
`I ^ i M = 0` once `i` bounds every part of `μ`. This file shows that `M` has exact type `μ` as soon
as `A' ⊗[A] M` does, for the ideal `I A'`, for every member `A'` of a family of `A`-algebras such
that

* `A' ⊗[A] I → A' ⊗[A] A` is injective, that is, `Tor₁^A(A', A ⧸ I) = 0`, and
* every prime of `A` containing `I` is the preimage of a prime of some `A'`.

Neither condition makes the family faithfully flat. If the `A'` are discrete valuation rings with
maximal ideal `I A'`, then `A' ⊗[A] M` has exact type `μ` exactly when it is
`∏ j, A' ⧸ (I A') ^ μ j`
(`Ideal.DemazureFiltration.exists_forall_N_eq_maximalIdeal_pow_smul_top_iff`), so a module with this
form at every point of `V(I)` has finite projective `I`-adic graded pieces. In the main application
`A = W(R)` for a perfect ring `R`, `I = (p)`, and the `A'` are the `W(K)` at the perfect field
valued points `R → K` (`TauCeti.RingTheory.WittVector.ExactType`).

The proof is an induction on `i`. If the graded pieces before step `i` are projective, then
`A' ⊗[A] I ^ i M` is a submodule of `A' ⊗[A] M`
(`Ideal.Filtration.lTensor_subtype_N_injective`), namely `(I A') ^ i (A' ⊗[A] M)`. So the `i`-th
graded piece of `M` has fibre dimension `#{j | i < μ j}` at every prime of `A ⧸ I`, and a finite
module of constant fibre dimension over a reduced ring is projective. The filtration reaches zero by
Nakayama's lemma.

## Main results

* `Ideal.DemazureFiltration.exists_forall_N_eq_pow_smul_top_iff_forall_baseChange`: the `I`-adic
  filtration of `M` is a Demazure filtration of type `μ` exactly when the `I A'`-adic filtration
  of `A' ⊗[A] M` is one for every `A'` in the family.
* `Ideal.DemazureFiltration.N_eq_pow_smul_top_of_forall_baseChange`: a step of a given Demazure
  filtration is the `I`-adic one if it is so after base change to every `A'` in the family. This
  does not need `A ⧸ I` reduced.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §7.
-/

public section

open Finset Function Module TensorProduct

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M]

/-- The steps, and so the graded pieces, of the `I`-adic filtration of a finite module are finite
when `I` is finitely generated. -/
private theorem finite_N_of_eq_pow_smul_top [Module.Finite A M] (hfg : I.FG) {F : I.Filtration M}
    (hF : ∀ i, F.N i = I ^ i • ⊤) (i : ℕ) : Module.Finite A (F.N i) :=
  .of_fg (hF i ▸ Submodule.FG.smul hfg.pow Module.Finite.fg_top)

section Point

variable {F : I.Filtration M} (hF : ∀ i, F.N i = I ^ i • ⊤)
  {A' : Type*} [CommRing A'] [Algebra A A']
  (F' : (I.map (algebraMap A A')).DemazureFiltration μ (A' ⊗[A] M))
  (hF' : ∀ i, F'.N i = I.map (algebraMap A A') ^ i • ⊤)
include hF hF'

/-- If `A' ⊗[A] I ^ i M → A' ⊗[A] M` is injective, the `i`-th graded piece of the `I A'`-adic
filtration of `A' ⊗[A] M` is the base change of the `i`-th graded piece of the `I`-adic filtration
of `M`. -/
private theorem nonempty_baseChange_gradedPiece_equiv {i : ℕ}
    (hinj : Injective ((F.N i).subtype.lTensor A')) :
    Nonempty (A' ⊗[A] F.GradedPiece i ≃ₗ[A'] F'.GradedPiece i) := by
  -- The steps of the `I A'`-adic filtration are the spans of those of the `I`-adic one.
  have hN (k : ℕ) : F'.N k = (F.N k).baseChange A' := by
    rw [hF', hF, Submodule.baseChange_pow_smul_top]
  exact ⟨Submodule.baseChangeSubquotientEquiv hinj (.inl (F.mono i)) ≪≫ₗ
    Submodule.subquotientEquivOfEq _ _ _ _ (hN (i + 1)).symm (hN i).symm⟩

/-- The fibre of the `i`-th graded piece of the `I`-adic filtration of `M` at a prime containing `I`
and in the image of `Spec A'` has dimension `#{j | i < μ j}`, if the `I A'`-adic filtration of
`A' ⊗[A] M` is a Demazure filtration of type `μ` and `A' ⊗[A] I ^ i M → A' ⊗[A] M` is injective. -/
private theorem finrank_fiber_gradedPiece [Module.Finite A M] (hfg : I.FG) {i : ℕ}
    (hinj : Injective ((F.N i).subtype.lTensor A')) {p : Ideal A} [hp : p.IsPrime] (hIp : I ≤ p)
    (hpA' : ⟨p, hp⟩ ∈ Set.range (PrimeSpectrum.comap (algebraMap A A'))) :
    finrank p.ResidueField (p.Fiber (F.GradedPiece i)) = #{j | i < μ j} := by
  -- The prime `p` is the image of a prime `q` of `A' ⧸ I A'`.
  obtain ⟨P, hP⟩ := hpA'
  obtain rfl : P.asIdeal.comap (algebraMap A A') = p := congrArg PrimeSpectrum.asIdeal hP
  obtain ⟨q, rfl⟩ : P ∈ Set.range
      (PrimeSpectrum.comap (algebraMap A' (A' ⧸ I.map (algebraMap A A')))) := by
    rw [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker]
    exact Ideal.map_le_iff_le_comap.2 hIp
  obtain ⟨e⟩ := nonempty_baseChange_gradedPiece_equiv hF F' hF' hinj
  have := finite_N_of_eq_pow_smul_top hfg hF i
  have : Module.Finite A' (F'.GradedPiece i) := .equiv e
  let Q := q.asIdeal.comap (algebraMap A' (A' ⧸ I.map (algebraMap A A')))
  calc
    _ = finrank Q.ResidueField (Q.Fiber (A' ⊗[A] F.GradedPiece i)) :=
      (Q.finrank_fiber_baseChange (M := F.GradedPiece i)).symm
    _ = finrank Q.ResidueField (Q.Fiber (F'.GradedPiece i)) :=
      (e.baseChange A' Q.ResidueField).finrank_eq
    _ = finrank q.asIdeal.ResidueField
        (q.asIdeal.Fiber ((A' ⧸ I.map (algebraMap A A')) ⊗[A'] F'.GradedPiece i)) :=
      (q.asIdeal.finrank_fiber_baseChange (M := F'.GradedPiece i)).symm
    _ = _ := (rankAtStalk_eq q).symm.trans (F'.rankAtStalk_gr i q)

end Point

/-- **The exact type can be checked after base change.** Let `I` be a finitely generated ideal of
`A`, contained in the Jacobson radical, with `A ⧸ I` reduced, and let `M` be a finite `A`-module.
Let `A' x` be `A`-algebras with `A' x ⊗[A] I → A' x ⊗[A] A` injective, such that every prime of `A`
containing `I` is the preimage of a prime of some `A' x`. Then the `I`-adic filtration of `M` is a
Demazure filtration of type `μ` exactly when, for every `x`, the `I (A' x)`-adic filtration of
`A' x ⊗[A] M` is a Demazure filtration of type `μ`. -/
theorem exists_forall_N_eq_pow_smul_top_iff_forall_baseChange [IsReduced (A ⧸ I)]
    [Module.Finite A M] (hfg : I.FG) (hjac : I ≤ Ring.jacobson A) {X : Type*} (A' : X → Type*)
    [∀ x, CommRing (A' x)] [∀ x, Algebra A (A' x)] (hI : ∀ x, Injective (I.subtype.lTensor (A' x)))
    (hX : PrimeSpectrum.zeroLocus (I : Set A) ⊆
      ⋃ x, Set.range (PrimeSpectrum.comap (algebraMap A (A' x)))) :
    (∃ F : I.DemazureFiltration μ M, ∀ i, F.N i = I ^ i • ⊤) ↔
      ∀ x, ∃ F' : (I.map (algebraMap A (A' x))).DemazureFiltration μ (A' x ⊗[A] M),
        ∀ i, F'.N i = I.map (algebraMap A (A' x)) ^ i • ⊤ := by
  refine ⟨fun ⟨F, hF⟩ x ↦ ⟨F.baseChange _ (hI x), F.baseChange_N_eq_pow_smul_top (hI x) hF⟩,
    fun h ↦ ?_⟩
  choose F' hF' using h
  obtain ⟨F, hF⟩ : ∃ F : I.Filtration M, ∀ i, F.N i = I ^ i • ⊤ :=
    ⟨I.stableFiltration ⊤, I.stableFiltration_N ⊤⟩
  have h₀ : F.N 0 = ⊤ := by simp [hF]
  have hfin := finite_N_of_eq_pow_smul_top hfg hF
  -- The graded pieces are projective of the right rank, by induction on the step.
  have hgr (i : ℕ) : Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece i) ∧
      ∀ p, rankAtStalk (R := A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece i) p = #{j | i < μ j} := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    have hfib (p : PrimeSpectrum (A ⧸ I)) : finrank p.asIdeal.ResidueField
        (p.asIdeal.Fiber ((A ⧸ I) ⊗[A] F.GradedPiece i)) = #{j | i < μ j} := by
      have hIp : I ≤ p.asIdeal.comap (algebraMap A (A ⧸ I)) := fun a ha ↦ by
        simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
      obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hX (a := p.comap (algebraMap A (A ⧸ I))) hIp)
      rw [p.asIdeal.finrank_fiber_baseChange]
      exact finrank_fiber_gradedPiece hF (F' x) (hF' x) hfg
        (F.lTensor_subtype_N_injective (hI x) h₀ i fun j hj ↦ (ih j hj).1) hIp hx
    have hproj : Module.Projective (A ⧸ I) ((A ⧸ I) ⊗[A] F.GradedPiece i) :=
      projective_of_isLocallyConstant_finrank_fiber _ (by simpa only [hfib] using .const _)
    exact ⟨hproj, fun p ↦ (rankAtStalk_eq p).trans (hfib p)⟩
  refine ⟨{
    toFiltration := F
    N_zero := h₀
    hasFiniteProjectiveGradedPieces := ⟨inferInstance, fun i ↦ (hgr i).1⟩
    rankAtStalk_gr := fun i ↦ (hgr i).2
    N_eq_bot_of_forall_le := fun i hi ↦ ?_ }, hF⟩
  -- Beyond the last part of `μ` the graded piece has rank zero, so `N i = I • N i` vanishes.
  have := (hgr i).1
  have : Subsingleton ((A ⧸ I) ⊗[A] F.GradedPiece i) :=
    rankAtStalk_eq_zero_iff_subsingleton.1 <| funext fun p ↦ by
      rw [(hgr i).2, Pi.zero_apply, card_eq_zero, filter_eq_empty_iff]
      exact fun j _ ↦ (hi j).not_gt
  have : Subsingleton (F.GradedPiece i) :=
    ((Submodule.quotEquivOfEqBot _ (F.smul_top_gr_eq_bot i)).symm ≪≫ₗ
      (quotTensorEquivQuotSMul _ I).symm).toEquiv.subsingleton
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson I _ (Module.Finite.iff_fg.1 (hfin i)) ?_ hjac
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top] at this
  exact this.trans_eq (by rw [hF, hF, pow_succ', Submodule.mul_smul])

/-- **The `I`-adic steps can be detected after base change.** Let `F` be a Demazure filtration of
`M` for the ideal `I`, and let `A' x` be `A`-algebras with `A' x ⊗[A] I → A' x ⊗[A] A` injective,
such that every prime of `A` containing `I` is the preimage of a prime of some `A' x`. If the `i`-th
step `N i` of `F` spans `(I (A' x)) ^ i (A' x ⊗[A] M)` for every `x`, then `N i = I ^ i M`. -/
theorem N_eq_pow_smul_top_of_forall_baseChange (F : I.DemazureFiltration μ M) {X : Type*}
    (A' : X → Type*) [∀ x, CommRing (A' x)] [∀ x, Algebra A (A' x)]
    (hI : ∀ x, Injective (I.subtype.lTensor (A' x)))
    (hX : PrimeSpectrum.zeroLocus (I : Set A) ⊆
      ⋃ x, Set.range (PrimeSpectrum.comap (algebraMap A (A' x)))) {i : ℕ}
    (h : ∀ x, (F.N i).baseChange (A' x) = I.map (algebraMap A (A' x)) ^ i • ⊤) :
    F.N i = I ^ i • ⊤ := by
  refine le_antisymm ?_ (F.pow_smul_top_le i)
  rw [← Submodule.comap_subtype_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← support_eq_empty_iff (R := A), Set.eq_empty_iff_forall_notMem]
  -- The quotient `C` of `N i` by `I ^ i M` is finite and killed by a power of `I`.
  set C := ↥(F.N i) ⧸ (I ^ i • ⊤ : Submodule A M).comap (F.N i).subtype
  have := F.finite_N i
  intro q hq
  have hIq : I ≤ q.asIdeal := by
    refine Ideal.IsPrime.le_of_pow_le (n := univ.sup μ)
      (le_trans (fun a ha ↦ mem_annihilator.2 fun c ↦ ?_) (annihilator_le_of_mem_support hq))
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hy : a • (y : M) ∈ F.N (univ.sup μ + i) :=
      F.pow_smul_le _ i (Submodule.smul_mem_smul ha y.property)
    rw [F.N_eq_bot_of_forall_le _ fun j ↦ (le_sup (mem_univ j)).trans (Nat.le_add_right _ _),
      Submodule.mem_bot] at hy
    rw [← Submodule.Quotient.mk_smul, show a • y = 0 from Subtype.ext hy,
      Submodule.Quotient.mk_zero]
  obtain ⟨x, Q, rfl⟩ := Set.mem_iUnion.1 (hX hIq)
  -- The base change of `C` to `A' x` is zero, since `A' x ⊗ I ^ i M → A' x ⊗ N i` is surjective.
  have hC : Subsingleton (A' x ⊗[A] C) := by
    refine subsingleton_of_forall_eq 0 fun c ↦ ?_
    obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective (A' x) (Submodule.mkQ_surjective _) c
    have ht : (F.N i).subtype.baseChange (A' x) t ∈
        (I ^ i • ⊤ : Submodule A M).baseChange (A' x) := by
      rw [Submodule.baseChange_pow_smul_top, ← h]
      exact ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := ht
    obtain rfl : (Submodule.inclusion (F.pow_smul_top_le i)).lTensor (A' x) w = t :=
      F.lTensor_subtype_N_injective (hI x) i <| by
        rw [← LinearMap.lTensor_comp_apply, Submodule.subtype_comp_inclusion,
          ← LinearMap.baseChange_eq_lTensor, ← LinearMap.baseChange_eq_lTensor]
        exact hw
    have h0 : Submodule.mkQ ((I ^ i • ⊤ : Submodule A M).comap (F.N i).subtype) ∘ₗ
        Submodule.inclusion (F.pow_smul_top_le i) = 0 :=
      LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).2 y.property
    rw [← LinearMap.lTensor_comp_apply, h0, LinearMap.lTensor_zero, LinearMap.zero_apply]
  let q := PrimeSpectrum.comap (algebraMap A (A' x)) Q
  have hfib : finrank q.asIdeal.ResidueField (q.asIdeal.Fiber C) = 0 :=
    (Q.asIdeal.finrank_fiber_baseChange (R := A) (M := C)).symm.trans finrank_zero_of_subsingleton
  exact not_subsingleton_iff_nontrivial.2
    ((mem_support_iff_nontrivial_residueField_tensorProduct q).1 hq) (finrank_zero_iff.1 hfib)

end Ideal.DemazureFiltration
