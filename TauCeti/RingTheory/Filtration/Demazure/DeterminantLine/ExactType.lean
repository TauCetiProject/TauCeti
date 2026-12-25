/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
public import TauCeti.RingTheory.Filtration.DeterminantLine.Wedge

/-!
# Sections of the determinant line of a Demazure filtration and exact type

Let `M = N 0 ⊇ N 1 ⊇ ⋯` be a Demazure filtration of type `μ` for an ideal `I` of `A`. It contains
the `I`-adic filtration, `I ^ i • ⊤ ≤ N i`, and `M` has *exact type* `μ` when the two agree. So
vectors of `I ^ i • ⊤` give wedges in the determinants of the graded pieces `N i ⧸ N (i + 1)`, and
elements of the determinant line `⨂ i, det (N i ⧸ N (i + 1))`. This file shows that the locus of
exact type is the locus where these sections of the line generate it.

If `I = (a)` is principal and the vectors `b j` span `M`, the sections can be taken to be the
finitely many tensor products of the wedges of vectors `a ^ i • b j`
(`Ideal.DemazureFiltration.adicWedge`). They commute with base change
(`Ideal.DemazureFiltration.filtration_detLineBaseChangeEquiv_adicWedge`). If `I` is maximal, they
generate the line exactly when one of them is not zero
(`Ideal.DemazureFiltration.exists_adicWedge_ne_zero_iff`). So a point `A → A'` such that `I A'` is
maximal has exact type exactly when one of the sections does not vanish there.

## Main definitions

* `Ideal.DemazureFiltration.adicWedge`: the tensor product of the wedges of vectors `a ^ i • m i k`,
  for `a ∈ I`, in the determinant line.

## Main results

* `Ideal.DemazureFiltration.span_gradedWedge_eq_top_iff`: the wedges of vectors spanning
  `I ^ i • ⊤` generate the `i`-th factor of the determinant line exactly when
  `N i = I ^ i • ⊤ + N (i + 1)`.
* `Ideal.DemazureFiltration.span_detLineWedge_eq_top_iff`,
  `Ideal.DemazureFiltration.span_adicWedge_eq_top_iff`: the sections generate the determinant line
  exactly when the filtration is the `I`-adic one.
* `Ideal.DemazureFiltration.detLineCongr_adicWedge`,
  `Ideal.DemazureFiltration.filtration_detLineBaseChangeEquiv_adicWedge`: the sections commute with
  isomorphisms and with base change.
* `Ideal.DemazureFiltration.exists_adicWedge_ne_zero_iff`: the criterion at a point.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §8.
-/

public section

open Finset Function Module TauCeti TensorProduct

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] (F : I.DemazureFiltration μ M)

/-- **Exact type and the factors of the determinant line.** Let `S` be a set spanning `I ^ i • ⊤`.
The wedges of vectors from `S` generate the determinant of `N i ⧸ N (i + 1)` exactly when
`N i = I ^ i • ⊤ + N (i + 1)`. -/
theorem span_gradedWedge_eq_top_iff {i : ℕ} {S : Set M}
    (hS : Submodule.span A S = I ^ i • ⊤) :
    Submodule.span (A ⧸ I) (F.gradedWedge i ''
        {y : Fin #{j | i < μ j} → F.N i | ∀ k, (y k : M) ∈ S}) = ⊤ ↔
      F.N i = I ^ i • ⊤ ⊔ F.N (i + 1) := by
  rw [Filtration.span_gradedWedge_eq_top_iff (F.rankAtStalk_gr i)
    (Submodule.span_le.1 (hS.trans_le (F.pow_smul_top_le i))), hS]
  exact ⟨fun h ↦ h.antisymm (sup_le (F.pow_smul_top_le i) (F.mono i)), fun h ↦ h.le⟩

/-- **Exact type and the determinant line.** Let `S i` be sets spanning `I ^ i • ⊤`, for `i` below
the largest part of `μ`. The tensor products of wedges of vectors from the sets `S i` generate the
determinant line exactly when the filtration is the `I`-adic one. -/
theorem span_detLineWedge_eq_top_iff {S : ℕ → Set M}
    (hS : ∀ i < univ.sup μ, Submodule.span A (S i) = I ^ i • ⊤) :
    Submodule.span (A ⧸ I) (F.detLineWedge ''
        {y : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → F.N i |
          ∀ (i : Fin (univ.sup μ)) k, (y i k : M) ∈ S i}) = ⊤ ↔
      ∀ i, F.N i = I ^ i • ⊤ := by
  rw [Filtration.span_detLineWedge_eq_top_iff_forall_N_eq (fun i ↦ F.rankAtStalk_gr i)
    F.N_sup_eq_bot (fun i hi ↦ Submodule.span_le.1 ((hS i hi).trans_le (F.pow_smul_top_le i)))
    fun i hi ↦ by
      rw [hS _ hi, hS i (i.lt_succ_self.trans hi)]
      exact Submodule.smul_mono_left (Ideal.pow_le_pow_right i.le_succ)]
  refine ⟨fun h i ↦ ?_, fun h i hi ↦ (h i).trans (hS i hi).symm⟩
  obtain hi | hi := lt_or_ge i (univ.sup μ)
  · exact (h i hi).trans (hS i hi)
  · exact (((F.antitone hi).trans F.N_sup_eq_bot.le).trans bot_le).antisymm (F.pow_smul_top_le i)

/-! ### The sections of a principal ideal -/

/-- For `a ∈ I` and vectors `m i k` of `M`, the tensor product over `i` of the wedges of the vectors
`a ^ i • m i k ∈ N i`, in the determinant line. -/
noncomputable def adicWedge {a : A} (ha : a ∈ I)
    (m : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → M) : F.detLine :=
  F.detLineWedge fun i k ↦ ⟨a ^ (i : ℕ) • m i k,
    F.pow_smul_top_le i (Submodule.smul_mem_smul (Ideal.pow_mem_pow ha i) Submodule.mem_top)⟩

/-- `Ideal.DemazureFiltration.adicWedge` is `Ideal.Filtration.detLineWedge` for the vectors
`a ^ i • m i k`. -/
theorem adicWedge_def {a : A} (ha : a ∈ I)
    (m : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → M) :
    F.adicWedge ha m = F.detLineWedge fun i k ↦ ⟨a ^ (i : ℕ) • m i k,
      F.pow_smul_top_le i (Submodule.smul_mem_smul (Ideal.pow_mem_pow ha i) Submodule.mem_top)⟩ :=
  (rfl)

/-- Transport along `e : M ≃ M'` sends the section of the vectors `m i k` to that of the vectors
`e (m i k)`. -/
theorem detLineCongr_adicWedge {M' : Type*} [AddCommGroup M'] [Module A M'] (e : M ≃ₗ[A] M')
    {a : A} (ha : a ∈ I) (m : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → M) :
    F.detLineCongr e (F.adicWedge ha m) = (congr rfl e F).adicWedge ha fun i k ↦ e (m i k) := by
  rw [detLineCongr_apply, adicWedge_def, Filtration.detLineCongr_detLineWedge, adicWedge_def]
  exact congrArg _ (funext₂ fun i k ↦ Subtype.ext (map_smul e _ _))

/-- **Exact type for a principal ideal.** Let `I = (a)` and let the vectors `b j` span `M`. The
tensor products of wedges of vectors `a ^ i • b j` generate the determinant line exactly when the
filtration is the `I`-adic one. -/
theorem span_adicWedge_eq_top_iff {a : A} (ha : a ∈ I) (hI : I = Ideal.span {a}) {κ : Type*}
    {b : κ → M} (hb : Submodule.span A (Set.range b) = ⊤) :
    Submodule.span (A ⧸ I) (Set.range fun J : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → κ ↦
        F.adicWedge ha fun i k ↦ b (J i k)) = ⊤ ↔
      ∀ i, F.N i = I ^ i • ⊤ := by
  have hS (i : ℕ) : Submodule.span A (Set.range fun j ↦ a ^ i • b j) = I ^ i • ⊤ := by
    rw [hI, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, ← hb,
      Submodule.smul_span, Set.smul_set_range]
  rw [← F.span_detLineWedge_eq_top_iff fun i _ ↦ hS i]
  refine iff_of_eq (congrArg (Submodule.span (A ⧸ I) · = ⊤) (Set.ext fun w ↦ ⟨?_, ?_⟩))
  · rintro ⟨J, rfl⟩
    exact ⟨_, fun i k ↦ ⟨J i k, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    choose J hJ using hy
    exact ⟨J, congrArg F.detLineWedge (funext₂ fun i k ↦ Subtype.ext (hJ i k))⟩

/-- **Exact type at a point.** Let `I = (a)` be maximal and let the vectors `b j` span `M`. Some
tensor product of wedges of vectors `a ^ i • b j` is nonzero exactly when the filtration is the
`I`-adic one. -/
theorem exists_adicWedge_ne_zero_iff [I.IsMaximal] {a : A} (ha : a ∈ I) (hI : I = Ideal.span {a})
    {κ : Type*} {b : κ → M} (hb : Submodule.span A (Set.range b) = ⊤) :
    (∃ J : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → κ,
        F.adicWedge ha (fun i k ↦ b (J i k)) ≠ 0) ↔
      ∀ i, F.N i = I ^ i • ⊤ := by
  rw [← F.span_adicWedge_eq_top_iff ha hI hb]
  let := Ideal.Quotient.field I
  have h1 : finrank (A ⧸ I) F.detLine = 1 := Module.Invertible.finrank_eq_one _ _
  refine ⟨fun ⟨J, hJ⟩ ↦ top_le_iff.1 ?_, fun h ↦ ?_⟩
  · rw [← (finrank_eq_one_iff_of_ne_zero _ hJ).1 h1]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨J, rfl⟩)
  · by_contra! h0
    have : Nontrivial F.detLine :=
      nontrivial_of_finrank_pos (R := A ⧸ I) (one_pos.trans_eq h1.symm)
    refine top_ne_bot (h.symm.trans (Submodule.span_eq_bot.2 ?_))
    rintro _ ⟨J, rfl⟩
    exact h0 J

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']
  {G : J.DemazureFiltration μ M'} (e : A' ⊗[A] M ≃ₗ[A'] M')

/-- **The sections commute with base change.** Let `e : A' ⊗[A] M ≃ M'`, and let `G` be a Demazure
filtration of `M'` whose steps are the `A'`-spans of those of `F`. Over `A'`, the section of the
vectors `m i k` becomes that of the vectors `e (1 ⊗ m i k)`. For `G = F.baseChange A' hI` this
applies to `Ideal.DemazureFiltration.detLineBaseChangeEquiv`, by
`Ideal.DemazureFiltration.detLineBaseChangeEquiv_apply`. -/
theorem filtration_detLineBaseChangeEquiv_adicWedge
    (hG : ∀ i ≤ univ.sup μ, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < univ.sup μ, Injective ((F.N i).subtype.lTensor A')) {a : A} (ha : a ∈ I)
    (ha' : algebraMap A A' a ∈ J) (m : ∀ i : Fin (univ.sup μ), Fin #{j | i < μ j} → M) :
    Filtration.detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ F.adicWedge ha m) =
      G.adicWedge ha' fun i k ↦ e (1 ⊗ₜ m i k) := by
  rw [adicWedge_def, Filtration.detLineBaseChangeEquiv_detLineWedge, adicWedge_def]
  refine congrArg _ (funext₂ fun i k ↦ Subtype.ext ?_)
  dsimp only
  rw [TensorProduct.tmul_smul, ← algebraMap_smul A' (a ^ (i : ℕ)), map_smul, map_pow]

end BaseChange

end Ideal.DemazureFiltration
