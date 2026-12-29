/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Weight.Array
public import TauCeti.RepresentationTheory.WeilDeligne.Pure
public import TauCeti.RepresentationTheory.WeilDeligne.Subquotient
import TauCeti.RepresentationTheory.WeilDeligne.Special

/-!
# The weight array of a filtered Weil–Deligne parameter

Let `D = (V, r, N)` be a Weil–Deligne parameter with an increasing filtration `Fil` by subspaces
stable under `r` and `N`, such that for every `i` the graded piece `Fil i ⧸ Fil (i - 1)`
(`TauCeti.WeilDeligneParameter.gradedPiece`) is pure of weight `i`. This is the situation at a
missing place `u` of a lisse sheaf with integer weights on an open curve over a finite field: `Fil`
is the weight filtration of the sheaf, and Deligne's theorem on local monodromy says that its graded
pieces are pure at `u`.

For a geometric Frobenius lift `Φ`, the weight array `TauCeti.weightArray` of `r(Φ)` has the
dimensions of the graded pieces as its row margin and, if `Fil` runs from `0` to `V`, the
multiplicities of the Frobenius weights as its column margin. Its rows are symmetric about the
diagonal, so Property A of Ciubotaru and Harris applies: either the monodromy of every graded piece
vanishes, or at the greatest index `i₀` where the two margins differ the graded piece of degree `i₀`
is smaller than the multiplicity of the Frobenius weight `i₀`.

## Main results

* `TauCeti.WeilDeligneParameter.IsPure.isGradedPure_gradedPiece_map`: purity of a graded piece, in
  terms of the maps induced by `r(Φ)` and `N`.
* `TauCeti.WeilDeligneParameter.weightArray_r_add_eq_sub`: the rows of the weight array of a
  geometric Frobenius lift are symmetric about the diagonal.
* `TauCeti.WeilDeligneParameter.forall_gradedPiece_N_eq_zero_iff_forall_finrank_eq`: for a
  filtration running from `0` to `V`, the monodromy of every graded piece vanishes exactly when the
  dimensions of the graded pieces are the multiplicities of the Frobenius weights.
* `TauCeti.WeilDeligneParameter.forall_gradedPiece_N_eq_zero_or_exists_finrank_lt`: the comparison
  of the two margins otherwise.
* `TauCeti.WeilDeligneParameter.HasPureGradedPieces.isGradedPure_of_forall_N_eq_zero`: if the
  monodromy of every graded piece vanishes, a geometric Frobenius lift is pure on the graded pieces.

The file closes with an example showing that the second alternative occurs: the special parameter
`Sp(2)`, which is pure of weight `-1`, with the filtration that jumps from `0` to everything in
degree `-1`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1 (2023), Section 10.2, proof of Theorem 10.3, (10.4)–(10.6), and
  Remark 10.7.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.8.
-/

public section

open Module

namespace TauCeti.WeilDeligneParameter

variable {E W V : Type*} [Field E] [Algebra ℚ E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {D : WeilDeligneParameter E W V deg q}
  {Fil : ℤ → Submodule E V} {hr : ∀ w i, Fil i ≤ (Fil i).comap (D.r w)}
  {hN : ∀ i, Fil i ≤ (Fil i).comap D.N}

/-- If a graded piece of a filtered parameter is pure of weight `w`, the map induced on it by a
geometric Frobenius lift is pure of weight `w` on the graded pieces of the monodromy filtration of
the map induced by `N`. -/
theorem IsPure.isGradedPure_gradedPiece_map {i w : ℤ} (h : (D.gradedPiece Fil hr hN i).IsPure w)
    {Φ : W} (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    IsGradedPure q w (End.monodromyFiltration (GradedPiece.map D.N hN i))
      (GradedPiece.map (D.r Φ) (hr Φ) i) := by
  rw [← gradedPiece_N D Fil hr hN i, ← gradedPiece_r_apply D Fil hr hN i Φ]
  exact h.isGradedPure hΦ

/-- If the graded pieces of a filtered parameter are pure of weight equal to their degree, the rows
of the weight array of a geometric Frobenius lift are symmetric about the diagonal. -/
theorem weightArray_r_add_eq_sub (hFil : Monotone Fil)
    (h : ∀ i, (D.gradedPiece Fil hr hN i).IsPure i) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (i j : ℤ) :
    weightArray q hFil (hr Φ) (i, i + j) = weightArray q hFil (hr Φ) (i, i - j) :=
  weightArray_add_eq_sub hFil (GradedPiece.isNilpotent_map D.isNilpotent_N hN)
    (fun i ↦ (h i).isGradedPure_gradedPiece_map hΦ) i j

/-- **Equal weight patterns force the monodromy to vanish on the graded pieces.** Let the graded
pieces of an increasing filtration of `D` running from `0` to `V` be pure of weight equal to their
degree, and let `Φ` be a geometric Frobenius lift. The monodromy of every graded piece is zero
exactly when, for every `i`, the dimension of the graded piece of degree `i` is the multiplicity of
the weight `i` in `r(Φ)`. -/
theorem forall_gradedPiece_N_eq_zero_iff_forall_finrank_eq (hFil : Monotone Fil) {a b : ℤ}
    (ha : Fil a = ⊥) (hb : Fil b = ⊤) (h : ∀ i, (D.gradedPiece Fil hr hN i).IsPure i) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    (∀ i, (D.gradedPiece Fil hr hN i).N = 0) ↔
      ∀ i, finrank E (GradedPiece Fil i) = (weightMultiset q (D.r Φ)).count i := by
  simp only [gradedPiece_N]
  exact forall_gradedPiece_map_eq_zero_iff_forall_finrank_eq hFil ha hb
    (GradedPiece.isNilpotent_map D.isNilpotent_N hN)
    (fun i ↦ (h i).isGradedPure_gradedPiece_map hΦ)

/-- **Property A for a filtered parameter.** Let the graded pieces of an increasing filtration of
`D` be pure of weight equal to their degree, and let `Φ` be a geometric Frobenius lift. Then either
the monodromy of every graded piece is zero, or there is an index `i₀` at which the dimension of the
graded piece is smaller than the multiplicity of the weight `i₀` in `r(Φ)`, while the two agree at
every index above `i₀`. -/
theorem forall_gradedPiece_N_eq_zero_or_exists_finrank_lt (hFil : Monotone Fil)
    (h : ∀ i, (D.gradedPiece Fil hr hN i).IsPure i) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    (∀ i, (D.gradedPiece Fil hr hN i).N = 0) ∨
      ∃ i₀, finrank E (GradedPiece Fil i₀) < (weightMultiset q (D.r Φ)).count i₀ ∧
        ∀ i, i₀ < i → finrank E (GradedPiece Fil i) = (weightMultiset q (D.r Φ)).count i := by
  simp only [gradedPiece_N]
  exact forall_gradedPiece_map_eq_zero_or_exists_finrank_lt hFil
    (GradedPiece.isNilpotent_map D.isNilpotent_N hN)
    (fun i ↦ (h i).isGradedPure_gradedPiece_map hΦ)

/-- If the monodromy of every graded piece of a filtration with pure graded pieces is zero, then a
geometric Frobenius lift is itself pure of weight `i` on the graded piece of degree `i`. -/
theorem HasPureGradedPieces.isGradedPure_of_forall_N_eq_zero (h : D.HasPureGradedPieces Fil)
    (hN₀ : ∀ i, (D.gradedPiece Fil h.le_comap_r h.le_comap_N i).N = 0) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) : IsGradedPure q 0 Fil (D.r Φ) where
  le_comap := h.le_comap_r Φ
  isPure i := by
    rw [zero_add, ← gradedPiece_r_apply D Fil h.le_comap_r h.le_comap_N i Φ]
    exact (isPure_iff_of_N_eq_zero (hN₀ i)).1 (h.isPure_gradedPiece i) Φ hΦ

/-- The special parameter `Sp(2)`, with the filtration that jumps from `0` to everything in degree
`-1`, satisfies the hypotheses above: its graded pieces are pure of weight equal to their degree.
The monodromy of the graded piece of degree `-1` is nonzero, and at some index the dimension of the
graded piece is smaller than the multiplicity of the weight. -/
example (hdeg : Continuous deg) (hq : (q : E) ≠ 0) (hq₁ : 1 < q) {Φ : W}
    (hΦ : deg Φ = Multiplicative.ofAdd (-1)) :
    ∃ (Fil : ℤ → Submodule E (Fin 2 → E))
      (hr : ∀ w i, Fil i ≤ (Fil i).comap ((special q 2 hdeg hq).r w))
      (hN : ∀ i, Fil i ≤ (Fil i).comap (special q 2 hdeg hq).N),
      Monotone Fil ∧ Fil (-2) = ⊥ ∧ Fil (-1) = ⊤ ∧
      (∀ i, ((special q 2 hdeg hq).gradedPiece Fil hr hN i).IsPure i) ∧
      ((special q 2 hdeg hq).gradedPiece Fil hr hN (-1)).N ≠ 0 ∧
      ∃ i₀, finrank E (GradedPiece Fil i₀) <
        (weightMultiset q ((special q 2 hdeg hq).r Φ)).count i₀ := by
  let D := special q 2 hdeg hq
  let Fil : ℤ → Submodule E (Fin 2 → E) := fun i ↦ if i < -1 then ⊥ else ⊤
  have hFil : Monotone Fil := fun i j hij ↦ by
    by_cases hi : i < -1
    · simp [Fil, hi]
    · simp [Fil, hi, show ¬ j < -1 by omega]
  have hstab (u : End E (Fin 2 → E)) (i : ℤ) : Fil i ≤ (Fil i).comap u := by
    by_cases hi : i < -1 <;> simp [Fil, hi]
  have ha : Fil (-2) = ⊥ := by simp [Fil]
  have hb : Fil (-1) = ⊤ := by simp [Fil]
  let e := D.gradedPieceIsoOfEqBotOfEqTop (fun w ↦ hstab (D.r w)) (hstab D.N) ha hb
  have h (i : ℤ) : (D.gradedPiece Fil (fun w ↦ hstab (D.r w)) (hstab D.N) i).IsPure i := by
    by_cases hi : i = -1
    · subst hi
      exact e.isPure_iff.1 (by simpa using isPure_special hdeg hq hq₁ 2)
    · have := subsingleton_gradedPiece_of_notMem_Ioc hFil ha hb
        (p := i) (by simp only [Finset.mem_Ioc]; omega)
      exact isPure_of_subsingleton _
  have hne : (D.gradedPiece Fil (fun w ↦ hstab (D.r w)) (hstab D.N) (-1)).N ≠ 0 := fun h₀ ↦ by
    refine special_N_ne_zero hdeg hq le_rfl (LinearMap.ext fun v ↦ e.injective ?_)
    exact (e.map_N_apply v).trans (by rw [h₀, LinearMap.zero_apply, LinearMap.zero_apply, map_zero])
  obtain ⟨i₀, hi₀, -⟩ :=
    (forall_gradedPiece_N_eq_zero_or_exists_finrank_lt hFil h hΦ).resolve_left fun h₀ ↦ hne (h₀ _)
  exact ⟨Fil, _, _, hFil, ha, hb, h, hne, i₀, hi₀⟩

end TauCeti.WeilDeligneParameter
