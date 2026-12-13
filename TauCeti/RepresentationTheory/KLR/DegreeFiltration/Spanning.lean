/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Grading
public import TauCeti.RepresentationTheory.KLR.GradedFinite
import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Degree-bounded straightening for quiver Hecke algebras

Reduced-crossing normal forms `ψ_(ω w) y^a e(i)` of degree at most a bound span exactly that
stage of the degree filtration, in two situations:

* when the coloured word spans form a direct-sum decomposition, in particular for homogeneous
  parameters (`degreeFiltration_eq_span_psi_mul_monomial_mul_e`); the exact-degree statement is
  `gradedPiece_eq_span`;
* for filtered parameters, where the word spans need not form a direct sum
  (`degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered`).

The filtered case is a rewriting argument. Every relation used to straighten a word replaces it
by terms of no larger degree: moving a dot past a crossing creates only an idempotent term of the
same degree, and for filtered parameters the quadratic and braid corrections have degree at most
that of the words they replace. To track both the number of crossings and the degree, the
crossings act on families of elements indexed by degree, shifting each target colour summand by
the degree of the crossing on it. These operators satisfy the nilCoxeter relations up to fewer
crossings, so the Coxeter straightening principle
`CoxeterSystem.prod_map_apply_mem_of_not_isReduced` applies.

These descriptions supply the filtration side of the associated-graded comparisons for filtered
quiver Hecke algebras. Independence of normal forms and faithfulness of the polynomial action are
not needed.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2, for the presentation,
  reduced-crossing normal forms and the filtered comparison.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

section Decomposition

variable [DirectSum.Decomposition (gradedPiece P n)]

/-- **Degree straightening when the word spans form a decomposition.** The degree filtration
is spanned by reduced-crossing normal forms of degree at most its bound. -/
theorem degreeFiltration_eq_span_psi_mul_monomial_mul_e
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    degreeFiltration P n d = Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n))
      (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
      ((ω w).map psi).prod * orderedProdEval y (MvPolynomial.monomial a (1 : k)) * e i = z} := by
  let v (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :=
    ((ω x.1).map psi).prod * orderedProdEval y (MvPolynomial.monomial x.2.1 (1 : k)) *
      e (P := P) x.2.2
  let deg (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :=
    A.permutationDegree x.1 x.2.2 +
      Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1
  have hspan (c : ℤ) : gradedPiece P n c = Submodule.span k (v '' {x | deg x = c}) := by
    rw [gradedPiece_eq_span P ω hω hprod]
    congr 1
    ext z
    simp [v, deg]
  have h := congrFun (TauCeti.coarsenGrading_span_image_fiber
    (R := k) (fun c : ℤ => decide (c ≤ d)) v deg) true
  rw [degreeFiltration_eq_iSup_gradedPiece, iSup_subtype'']
  simp only [← hspan, TauCeti.coarsenGrading_apply, decide_eq_true_eq] at h
  simp only [Set.mem_Iic]
  rw [h]
  congr 1
  ext z
  simp [v, deg]

end Decomposition

section Filtered

variable {P n} (hP : P.IsFiltered)

/-! ### Words with bounded crossings and degree -/

variable (P n) in
/-- The span of the words `ψ_τ y^a e(i)` with at most `m` crossings and degree at most `d`. The
crossing word `τ` need not be reduced. -/
private def boundedSpan (m : ℕ) (d : ℤ) : Submodule k (QuiverHeckeAlgebra P n) :=
  Submodule.span k {z | ∃ τ : List (Fin (n - 1)), τ.length ≤ m ∧
    ∃ (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.wordDegree τ i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
        (τ.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i = z}

private theorem mem_boundedSpan {m : ℕ} {d : ℤ} {τ : List (Fin (n - 1))} (hτ : τ.length ≤ m)
    (a : Fin n →₀ ℕ) (i : Fin n → I)
    (hd : A.wordDegree τ i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d) :
    (τ.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i ∈
      boundedSpan P n m d :=
  Submodule.subset_span ⟨τ, hτ, a, i, hd, rfl⟩

private theorem boundedSpan_mono {m m' : ℕ} {d d' : ℤ} (hm : m ≤ m') (hd : d ≤ d') :
    boundedSpan P n m d ≤ boundedSpan P n m' d' :=
  Submodule.span_mono fun _ ⟨τ, hτ, a, i, h, hz⟩ => ⟨τ, hτ.trans hm, a, i, h.trans hd, hz⟩

/-- To multiply a bounded span on the left, it suffices to treat its spanning words. -/
private theorem mul_mem_of_forall_word {m : ℕ} {d : ℤ} {x z : QuiverHeckeAlgebra P n}
    {N : Submodule k (QuiverHeckeAlgebra P n)}
    (h : ∀ τ : List (Fin (n - 1)), τ.length ≤ m → ∀ (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.wordDegree τ i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d →
        x * ((τ.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) ∈ N)
    (hz : z ∈ boundedSpan P n m d) : x * z ∈ N := by
  have hle : boundedSpan P n m d ≤ N.comap (LinearMap.mulLeft k x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, hτ, a, i, hd, rfl⟩
    exact h τ hτ a i hd
  exact hle hz

/-- A sequence idempotent on the left of a word selects its target colours. -/
private theorem e_mul_word (j : Fin n → I) (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) :
    e j * ((τ.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i) =
      if j = i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹ then
        (τ.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i
      else 0 := by
  have hcomm : Commute (e (P := P) (j ∘ ⇑((permCoxeterSystem n).wordProd τ)))
      (orderedProdEval y (monomial a (1 : k))) :=
    commute_orderedProdEval (fun r => (commute_y_e r _).symm) _
  rw [← mul_assoc, ← mul_assoc, e_mul_psi_prod_wordProd,
    mul_assoc _ (e _), hcomm.eq, mul_assoc, mul_assoc, e_mul_e]
  have hiff : j ∘ ⇑((permCoxeterSystem n).wordProd τ) = i ↔
      j = i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹ := by
    constructor
    · rintro rfl
      funext t
      simp
    · rintro rfl
      funext t
      simp
  simp only [hiff]
  split_ifs with h
  · rw [hiff.mpr h, mul_assoc]
  · rw [mul_zero, mul_zero]

/-- A word followed on the left by the idempotent of its target colours is unchanged. -/
private theorem e_mul_word_self (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ) (i : Fin n → I) :
    e (i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹) *
        ((τ.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i) =
      (τ.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i := by
  rw [e_mul_word]
  exact ite_eq_left_iff.mpr fun h => (h rfl).elim

private theorem psi_mul_word (r : Fin (n - 1)) (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) :
    psi r * ((τ.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i) =
      ((r :: τ).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i := by
  simp only [List.map_cons, List.prod_cons, mul_assoc]

/-- A crossing, on the left of an element whose target colours are `j`, adds one crossing and
the coloured degree of the crossing. -/
private theorem psi_mul_e_mul_mem (r : Fin (n - 1)) (j : Fin n → I) {m : ℕ} {d : ℤ}
    {z : QuiverHeckeAlgebra P n} (hz : z ∈ boundedSpan P n m d) :
    psi r * e j * z ∈ boundedSpan P n (m + 1)
      (d + A.crossingDegree (j (BraidGroup.strand r)) (j (BraidGroup.strandSucc r))) := by
  refine mul_mem_of_forall_word (fun τ hτ a i hd => ?_) hz
  rw [mul_assoc, e_mul_word]
  split_ifs with h
  · rw [psi_mul_word]
    refine mem_boundedSpan (by simpa using hτ) a i ?_
    rw [A.wordDegree_cons, h]
    simp only [Function.comp_apply]
    omega
  · simp

variable (P n) in
/-- The elements whose left multiplication keeps the number of crossings and raises the degree
by at most `D`. -/
private def preserving (D : ℤ) : Submodule k (QuiverHeckeAlgebra P n) where
  carrier := {x | ∀ m d, ∀ z ∈ boundedSpan P n m d, x * z ∈ boundedSpan P n m (d + D)}
  add_mem' hx hy m d z hz := by rw [add_mul]; exact add_mem (hx m d z hz) (hy m d z hz)
  zero_mem' m d z _ := by rw [zero_mul]; exact zero_mem _
  smul_mem' c x hx m d z hz := by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hx m d z hz)

private theorem mem_preserving {D : ℤ} {x : QuiverHeckeAlgebra P n} :
    x ∈ preserving P n D ↔
      ∀ m d, ∀ z ∈ boundedSpan P n m d, x * z ∈ boundedSpan P n m (d + D) := Iff.rfl

private theorem preserving_mono : Monotone (preserving P n) :=
  fun _ _ h _ hx m d z hz => boundedSpan_mono le_rfl (by omega) (hx m d z hz)

private instance : SetLike.GradedMonoid (preserving P n) where
  one_mem m d z hz := by simpa using hz
  mul_mem D D' x x' hx hx' m d z hz := by
    rw [mul_assoc]
    have h := hx m _ _ (hx' m d z hz)
    rwa [add_assoc, add_comm D'] at h

private theorem e_mem_preserving (j : Fin n → I) : e (P := P) j ∈ preserving P n 0 := by
  intro m d z hz
  rw [add_zero]
  refine mul_mem_of_forall_word (fun τ hτ a i hd => ?_) hz
  rw [e_mul_word]
  split_ifs
  · exact mem_boundedSpan hτ a i hd
  · exact zero_mem _

/-- A dot followed by a crossing, on an element with target colours `L`. -/
private theorem psi_mul_y_mul_mem (r : Fin (n - 1)) (t : Fin n) {L : Fin n → I} {m : ℕ} {d : ℤ}
    {W : QuiverHeckeAlgebra P n} (hW : e L * W = W)
    (hyW : y t * W ∈ boundedSpan P n m (d + 2 * A.symmetrizer (L t))) :
    psi r * (y t * W) ∈ boundedSpan P n (m + 1) (d + 2 * A.symmetrizer (L t) +
      A.crossingDegree (L (BraidGroup.strand r)) (L (BraidGroup.strandSucc r))) := by
  have h : y t * W = e L * (y t * W) := by
    rw [← mul_assoc, ← (commute_y_e t L).eq, mul_assoc, hW]
  rw [h, ← mul_assoc]
  exact psi_mul_e_mul_mem r L hyW

/-- The equal-colour correction term created by moving a dot on strand `t` past the crossing
`ψᵣ`, on an element with target colours `L`, has the degree of the dot followed by the
crossing. -/
private theorem sameColorIdempotent_mul_mem (r : Fin (n - 1)) {t : Fin n}
    (ht : t = BraidGroup.strand r ∨ t = BraidGroup.strandSucc r) {L : Fin n → I} {m : ℕ}
    {d : ℤ} {W : QuiverHeckeAlgebra P n} (hW : e L * W = W) (hWm : W ∈ boundedSpan P n m d) :
    sameColorIdempotent P r * W ∈ boundedSpan P n (m + 1) (d + 2 * A.symmetrizer (L t) +
      A.crossingDegree (L (BraidGroup.strand r)) (L (BraidGroup.strandSucc r))) := by
  rw [← hW, ← mul_assoc, sameColorIdempotent_mul_e]
  split_ifs with hc
  · have hc' : L (BraidGroup.strand r) = L (BraidGroup.strandSucc r) := by
      simpa only [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] using hc
    have hLt : L t = L (BraidGroup.strand r) := by
      rcases ht with rfl | rfl
      · rfl
      · exact hc'.symm
    rw [hW]
    refine boundedSpan_mono (Nat.le_succ _) (le_of_eq ?_) hWm
    rw [hLt, ← hc', A.crossingDegree_self]
    ring
  · simp

omit [Fintype I] [DecidableEq I] in
/-- The degree bound of a dot on strand `t` to the left of a word starting with the crossing
`ψᵣ`, in terms of the colours `L` arriving at the top of the rest of the word. -/
private theorem wordDegree_cons_add_symmetrizer (r : Fin (n - 1)) (τ : List (Fin (n - 1)))
    (i : Fin n → I) (t : Fin n) (D : ℤ) :
    A.wordDegree (r :: τ) i + D +
        2 * A.symmetrizer (i (((permCoxeterSystem n).wordProd (r :: τ))⁻¹ t)) =
      A.wordDegree τ i + D +
        2 * A.symmetrizer ((i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹)
          (BraidGroup.transposition r t)) +
        A.crossingDegree ((i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹) (BraidGroup.strand r))
          ((i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹) (BraidGroup.strandSucc r)) := by
  rw [A.wordDegree_cons, CoxeterSystem.wordProd_cons, mul_inv_rev, permCoxeterSystem_simple,
    Equiv.Perm.mul_apply]
  simp only [Function.comp_apply, Equiv.Perm.inv_def, BraidGroup.symm_transposition]
  ring

/-- A dot on the left of a word adds twice the symmetrizer of the colour arriving at its strand,
without adding crossings. -/
private theorem y_mul_word_mem (s : Fin n) (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) :
    y s * ((τ.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i) ∈
      boundedSpan P n τ.length (A.wordDegree τ i +
        Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a +
          2 * A.symmetrizer (i (((permCoxeterSystem n).wordProd τ)⁻¹ s))) := by
  induction τ generalizing s with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul, ← mul_assoc, y_mul_orderedProdEval_monomial]
    simpa only [List.map_nil, List.prod_nil, one_mul] using
      mem_boundedSpan (P := P) (τ := []) le_rfl (Finsupp.single s 1 + a) i
        (le_of_eq (by
          rw [map_add, Finsupp.weight_single, one_smul]
          simp only [CoxeterSystem.wordProd_nil, inv_one, Equiv.Perm.coe_one, id_eq,
            A.wordDegree_nil]
          push_cast
          ring))
  | cons r τ ih =>
    set L := i ∘ ⇑((permCoxeterSystem n).wordProd τ)⁻¹
    set W := (τ.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i
      with hWdef
    have hW : e L * W = W := e_mul_word_self τ a i
    have hdeg (t : Fin n) := wordDegree_cons_add_symmetrizer (A := A) r τ i t
      (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a)
    have hWmem : W ∈ boundedSpan P n τ.length
        (A.wordDegree τ i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a) :=
      mem_boundedSpan le_rfl a i le_rfl
    rw [← psi_mul_word, ← hWdef, hdeg, List.length_cons]
    clear_value W
    have hψ (t : Fin n) := psi_mul_y_mul_mem r t hW (ih t)
    have hE (t : Fin n) (ht : t = BraidGroup.strand r ∨ t = BraidGroup.strandSucc r) :=
      sameColorIdempotent_mul_mem r ht hW hWmem
    rcases (by omega : ((s : ℕ) ≠ r ∧ (s : ℕ) ≠ r + 1) ∨ (s : ℕ) = r ∨ (s : ℕ) = r + 1)
      with h | h | h
    · have hs : BraidGroup.transposition r s = s := by
        rw [BraidGroup.transposition_eq_swap]
        exact Equiv.swap_apply_of_ne_of_ne (fun h' => h.1 (by simp [h']))
          (fun h' => h.2 (by simp [h']))
      rw [← mul_assoc, ← (commute_psi_y r s h.1 h.2).eq, mul_assoc, hs]
      exact hψ s
    · have hs : s = BraidGroup.strand r := Fin.ext (by simpa using h)
      subst hs
      have hrel := y_mul_psi_eq_sub (P := P) r
      rw [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] at hrel
      rw [BraidGroup.transposition_apply_strand, ← mul_assoc, hrel, sub_mul, mul_assoc]
      exact sub_mem (hψ _) (hE _ (Or.inr rfl))
    · have hs : s = BraidGroup.strandSucc r := Fin.ext (by simpa using h)
      subst hs
      have hrel := y_succ_mul_psi (P := P) r
      rw [BraidGroup.mk_eq_strand, BraidGroup.mk_eq_strandSucc] at hrel
      rw [BraidGroup.transposition_apply_strandSucc, ← mul_assoc, hrel, add_mul, mul_assoc]
      exact add_mem (hψ _) (hE _ (Or.inl rfl))

private theorem y_mul_e_mem_preserving (s : Fin n) (j : Fin n → I) :
    y (P := P) s * e j ∈ preserving P n (2 * A.symmetrizer (j s)) := by
  intro m d z hz
  refine mul_mem_of_forall_word (fun τ hτ a i hd => ?_) hz
  rw [mul_assoc, e_mul_word]
  split_ifs with h
  · subst h
    refine boundedSpan_mono hτ ?_ (y_mul_word_mem s τ a i)
    simp only [Function.comp_apply]
    omega
  · simp

private theorem one_mem_boundedSpan : (1 : QuiverHeckeAlgebra P n) ∈ boundedSpan P n 0 0 := by
  rw [← sum_e]
  refine Submodule.sum_mem _ fun i _ => ?_
  simpa [monomial_zero', orderedProdEval_C] using
    mem_boundedSpan (P := P) (τ := []) le_rfl 0 i (by simp)

/-- A word in coloured generators lies in the bounded span given by its length and degree. -/
private theorem list_prod_coloredGenerator_mem (l : List (Generator I n × (Fin n → I))) :
    (l.map (coloredGenerator P)).prod ∈
      boundedSpan P n l.length (l.map (generatorDegree A n)).sum := by
  induction l with
  | nil => simpa using one_mem_boundedSpan (P := P) (n := n)
  | cons s l ih =>
    obtain ⟨g, i⟩ := s
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    cases g with
    | idempotent j =>
      rw [coloredGenerator_idempotent, e_mul_e, generatorDegree_idempotent, zero_add]
      split_ifs
      · refine boundedSpan_mono (m := l.length) (by omega) le_rfl ?_
        simpa using e_mem_preserving (P := P) j _ _ _ ih
      · simp
    | dot r =>
      rw [coloredGenerator_dot, generatorDegree_dot]
      exact boundedSpan_mono (by omega) (le_of_eq (by ring))
        (y_mul_e_mem_preserving r i _ _ _ ih)
    | crossing r =>
      rw [coloredGenerator_crossing, generatorDegree_crossing, BraidGroup.mk_eq_strand,
        BraidGroup.mk_eq_strandSucc]
      exact boundedSpan_mono (by omega) (le_of_eq (by ring)) (psi_mul_e_mul_mem r i ih)

/-! ### Crossings acting on families indexed by degree -/

variable (P n) in
/-- Left multiplication by a crossing on families indexed by degree. On the summand of target
colours `j`, it shifts the index by the degree of the crossing on `j`. -/
private def degreeShift (r : Fin (n - 1)) : Module.End k (ℤ → QuiverHeckeAlgebra P n) :=
  LinearMap.pi fun d => ∑ j : Fin n → I, LinearMap.mulLeft k (psi r * e j) ∘ₗ
    LinearMap.proj (d - A.crossingDegree (j (BraidGroup.strand r)) (j (BraidGroup.strandSucc r)))

private theorem degreeShift_apply (r : Fin (n - 1)) (g : ℤ → QuiverHeckeAlgebra P n) (d : ℤ) :
    degreeShift P n r g d = ∑ j : Fin n → I, psi r * e j *
      g (d - A.crossingDegree (j (BraidGroup.strand r)) (j (BraidGroup.strandSucc r))) := by
  simp [degreeShift, mul_assoc]

/-- A sequence idempotent on the left of a crossing word selects its target colours. -/
private theorem e_mul_psi_prod_mul_e (j : Fin n → I) (ω : List (Fin (n - 1))) (i : Fin n → I) :
    e j * ((ω.map (psi (P := P))).prod * e i) =
      if j = i ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹ then (ω.map psi).prod * e i else 0 := by
  simpa [monomial_zero', orderedProdEval_C] using e_mul_word (P := P) j ω 0 i

/-- A word in the degree-shifting crossings acts on each target colour summand by the crossing
word, shifting by its degree. -/
private theorem prod_map_degreeShift_apply (ω : List (Fin (n - 1)))
    (g : ℤ → QuiverHeckeAlgebra P n) (d : ℤ) :
    (ω.map (degreeShift P n)).prod g d =
      ∑ j : Fin n → I, (ω.map psi).prod * e j * g (d - A.wordDegree ω j) := by
  induction ω generalizing d with
  | nil => simp [← Finset.sum_mul, sum_e]
  | cons r ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, degreeShift_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have key (j' : Fin n → I) (x : QuiverHeckeAlgebra P n) :
        psi r * e j' * ((ω.map psi).prod * e j * x) =
          if j' = j ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹ then
            ((r :: ω).map psi).prod * e j * x else 0 := by
      have h : psi r * e j' * ((ω.map psi).prod * e j * x) =
          psi r * (e j' * ((ω.map psi).prod * e j)) * x := by
        simp only [mul_assoc]
      rw [h, e_mul_psi_prod_mul_e]
      split_ifs <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl fun j' _ => key j' _, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, A.wordDegree_cons, Function.comp_apply]
    congr 2
    ring

variable (P n) in
/-- Families whose value in degree `d` lies in the bounded span of `m` crossings and degree `d`. -/
private def familySpan (m : ℕ) : Submodule k (ℤ → QuiverHeckeAlgebra P n) :=
  Submodule.pi Set.univ (boundedSpan P n m)

private theorem mem_familySpan {m : ℕ} {g : ℤ → QuiverHeckeAlgebra P n} :
    g ∈ familySpan P n m ↔ ∀ d, g d ∈ boundedSpan P n m d := by
  simp [familySpan, Submodule.mem_pi]

private theorem degreeShift_mem_familySpan (r : Fin (n - 1)) (m : ℕ)
    (g : ℤ → QuiverHeckeAlgebra P n) (hg : g ∈ familySpan P n m) :
    degreeShift P n r g ∈ familySpan P n (m + 1) := by
  rw [mem_familySpan] at hg ⊢
  intro d
  rw [degreeShift_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := psi_mul_e_mul_mem (P := P) r j
    (hg (d - A.crossingDegree (j (BraidGroup.strand r)) (j (BraidGroup.strandSucc r))))
  rwa [sub_add_cancel] at h

omit [Fintype I] [DecidableEq I] in
private theorem wordDegree_pair_self (r : Fin (n - 1)) (j : Fin n → I) :
    A.wordDegree [r, r] j =
      2 * A.crossingDegree (j (BraidGroup.strand r)) (j (BraidGroup.strandSucc r)) := by
  simp [A.wordDegree_cons, Equiv.Perm.inv_def, A.crossingDegree_comm (j (BraidGroup.strandSucc r))]
  ring

include hP in
/-- The square of a degree-shifting crossing lowers the number of crossings. -/
private theorem degreeShift_degreeShift_mem_familySpan (r : Fin (n - 1)) (m : ℕ)
    (g : ℤ → QuiverHeckeAlgebra P n) (hg : g ∈ familySpan P n m) :
    degreeShift P n r (degreeShift P n r g) ∈ familySpan P n (m + 1) := by
  have hprod : degreeShift P n r (degreeShift P n r g) =
      ([r, r].map (degreeShift P n)).prod g := by
    simp [mul_apply_eq_comp]
  rw [mem_familySpan] at hg
  rw [hprod, mem_familySpan]
  intro d
  rw [prod_map_degreeShift_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [psi_mul_self_mul_e]
  by_cases hab : j ⟨r, by omega⟩ = j ⟨r + 1, by omega⟩
  · rw [hab, P.Q_self, map_zero, zero_mul, zero_mul]
    exact zero_mem _
  · have hQ := orderedProdEval_Q_mul_e_mem (preserving P n) preserving_mono
      (e_mem_preserving j) (fun s => y_mul_e_mem_preserving s j) hP r
    refine boundedSpan_mono (Nat.le_succ m) (le_of_eq ?_)
      (hQ m _ _ (hg (d - A.wordDegree [r, r] j)))
    rw [wordDegree_pair_self, ← BraidGroup.mk_eq_strand r (by omega),
      ← BraidGroup.mk_eq_strandSucc r (by omega),
      crossingDegree_eq_symmetrizer_mul_edgeDegree A hab]
    push_cast
    ring

omit [Fintype I] [DecidableEq I] in
/-- The degree of the length-three braid word on three consecutive strands is the sum of the
crossing degrees of the three pairs of colours. -/
private theorem wordDegree_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) (x : Fin n → I) :
    A.wordDegree [s, r, s] x =
      A.crossingDegree (x ⟨r, by omega⟩) (x ⟨s, by omega⟩) +
        (A.crossingDegree (x ⟨r, by omega⟩) (x ⟨s + 1, by omega⟩) +
          A.crossingDegree (x ⟨s, by omega⟩) (x ⟨s + 1, by omega⟩)) := by
  have h₁ : ((permCoxeterSystem n).wordProd [r, s])⁻¹ (BraidGroup.strand s) =
      ⟨r, by omega⟩ := by
    apply Fin.ext
    simp [mul_inv_rev, Equiv.Perm.inv_def, BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  have h₂ : ((permCoxeterSystem n).wordProd [r, s])⁻¹ (BraidGroup.strandSucc s) =
      ⟨s, by omega⟩ := by
    apply Fin.ext
    simp [mul_inv_rev, Equiv.Perm.inv_def, BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  have h₃ : ((permCoxeterSystem n).wordProd [s])⁻¹ (BraidGroup.strand r) = ⟨r, by omega⟩ := by
    apply Fin.ext
    simp [Equiv.Perm.inv_def, BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  have h₄ : ((permCoxeterSystem n).wordProd [s])⁻¹ (BraidGroup.strandSucc r) =
      ⟨s + 1, by omega⟩ := by
    apply Fin.ext
    simp [Equiv.Perm.inv_def, BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  rw [A.wordDegree_cons, A.wordDegree_cons, A.wordDegree_cons, A.wordDegree_nil, h₁, h₂, h₃, h₄]
  simp only [CoxeterSystem.wordProd_nil, inv_one, Equiv.Perm.coe_one, id_eq,
    ← BraidGroup.mk_eq_strand s (by omega), ← BraidGroup.mk_eq_strandSucc s (by omega)]
  ring

omit [Fintype I] [DecidableEq I] in
/-- The two braid words of a pair of generators have the same degree. -/
private theorem wordDegree_braidWord_comm (i j : Fin (n - 1)) (x : Fin n → I) :
    A.wordDegree (CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j) x =
      A.wordDegree (CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i) x := by
  rw [A.wordDegree_eq_permutationDegree _ ((permCoxeterSystem n).isReduced_braidWord i j),
    A.wordDegree_eq_permutationDegree _ ((permCoxeterSystem n).isReduced_braidWord j i),
    (permCoxeterSystem n).wordProd_braidWord_eq]

include hP in
/-- The braid defect next to `e(x)` keeps the number of crossings below three and is bounded by
the degree of the braid word. -/
private theorem braid_mul_e_mul_mem {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) (x : Fin n → I)
    {m : ℕ} {d : ℤ} {z : QuiverHeckeAlgebra P n} (hz : z ∈ boundedSpan P n m d) :
    (psi s * psi r * psi s - psi r * psi s * psi r) * e x * z ∈
      boundedSpan P n (m + 2) (d + A.wordDegree [s, r, s] x) := by
  rw [psi_braid h]
  split_ifs with hac
  · by_cases hab : x ⟨r, by omega⟩ = x ⟨s, by omega⟩
    · rw [hab, P.braidPolynomial_self, map_zero, zero_mul, zero_mul]
      exact zero_mem _
    by_cases hz0 : A.cartan (x ⟨r, by omega⟩) (x ⟨s, by omega⟩) = 0
    · rw [P.braidPolynomial_of_cartan_eq_zero hab hz0, map_zero, zero_mul, zero_mul]
      exact zero_mem _
    have he := edgeDegree_pos A hab hz0
    have hB := orderedProdEval_braidPolynomial_mul_e_mem (preserving P n) preserving_mono
      (e_mem_preserving x) (fun t => y_mul_e_mem_preserving t x) hP
      ⟨r, by omega⟩ ⟨s + 1, by omega⟩ ⟨s, by omega⟩ hac
    refine boundedSpan_mono (by omega) (le_of_eq ?_) (hB m d z hz)
    rw [wordDegree_braid h, ← hac, A.crossingDegree_self,
      A.crossingDegree_comm (x ⟨s, by omega⟩), crossingDegree_eq_symmetrizer_mul_edgeDegree A hab]
    push_cast [Nat.cast_sub he]
    ring
  · simp

include hP in
/-- The difference of the two braid words of a pair of generators, next to `e(x)`, lowers the
number of crossings and is bounded by the degree of the braid words. -/
private theorem braidWord_sub_mul_e_mul_mem (i j : Fin (n - 1)) (x : Fin n → I) {m : ℕ} {d : ℤ}
    {z : QuiverHeckeAlgebra P n} (hz : z ∈ boundedSpan P n m d) :
    ((((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map psi).prod -
        ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map psi).prod) * e x * z) ∈
      boundedSpan P n (m + CoxeterMatrix.A (n - 1) i j - 1)
        (d + A.wordDegree (CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j) x) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hbw (a b : Fin (n - 1)) (hab : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) :
      CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) a b = [b, a, b] := by
    rw [CoxeterSystem.braidWord, coxeterMatrixA_eq_three hab]
    rfl
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · have hc := wordDegree_braidWord_comm (A := A) i j x
    rw [hbw i j hadj, hbw j i hadj.symm] at hc
    rw [coxeterMatrixA_eq_three hadj, hbw i j hadj, hbw j i hadj.symm]
    rcases hadj with h | h
    · simpa [mul_assoc] using braid_mul_e_mul_mem hP h x hz
    · have hneg := neg_mem (braid_mul_e_mul_mem hP h x hz)
      rw [← neg_mul, ← neg_mul, neg_sub, ← hc] at hneg
      simpa [mul_assoc] using hneg
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [CoxeterSystem.braidWord, coxeterMatrixA_eq_two h2, CoxeterSystem.braidWord,
      coxeterMatrixA_eq_two h2.symm, TauCeti.prod_map_alternatingWord_two,
      TauCeti.prod_map_alternatingWord_two, (commute_psi h2).eq]
    simp

include hP in
private theorem braidWord_sub_mem_familySpan (i j : Fin (n - 1)) (m : ℕ)
    (g : ℤ → QuiverHeckeAlgebra P n) (hg : g ∈ familySpan P n m) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map (degreeShift P n)).prod g -
        ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map (degreeShift P n)).prod g ∈
      familySpan P n (m + CoxeterMatrix.A (n - 1) i j - 1) := by
  rw [mem_familySpan] at hg ⊢
  intro d
  rw [Pi.sub_apply, prod_map_degreeShift_apply, prod_map_degreeShift_apply,
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [← wordDegree_braidWord_comm i j x, ← sub_mul, ← sub_mul]
  have h := braidWord_sub_mul_e_mul_mem hP i j x
    (hg (d - A.wordDegree (CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j) x))
  rwa [sub_add_cancel] at h

/-! ### Reduced crossing words -/

private theorem e_mul_monomial_mul_e (j : Fin n → I) (a : Fin n →₀ ℕ) (i : Fin n → I) :
    e j * (orderedProdEval y (monomial a (1 : k)) * e (P := P) i) =
      if j = i then orderedProdEval y (monomial a (1 : k)) * e i else 0 := by
  have hc : Commute (e (P := P) j) (orderedProdEval y (monomial a (1 : k))) :=
    commute_orderedProdEval (fun r => (commute_y_e r j).symm) _
  rw [← mul_assoc, hc.eq, mul_assoc, e_mul_e]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private theorem single_mem_familySpan (a : Fin n →₀ ℕ) (i : Fin n → I) :
    Pi.single (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a : ℤ)
        (orderedProdEval y (monomial a (1 : k)) * e (P := P) i) ∈ familySpan P n 0 := by
  rw [mem_familySpan]
  intro d
  by_cases hd : d = Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a
  · subst hd
    simpa using mem_boundedSpan (P := P) (τ := []) le_rfl a i (by simp)
  · simp [hd]

/-- Evaluating a word in the degree-shifting crossings on a dot monomial placed in its degree
recovers the crossing word applied to the monomial, in the degree of the product. -/
private theorem prod_map_degreeShift_single (τ : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) :
    (τ.map (degreeShift P n)).prod
        (Pi.single (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a : ℤ)
          (orderedProdEval y (monomial a (1 : k)) * e (P := P) i))
        (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a + A.wordDegree τ i) =
      (τ.map psi).prod * (orderedProdEval y (monomial a (1 : k)) * e i) := by
  rw [prod_map_degreeShift_apply, Finset.sum_eq_single i]
  · rw [add_sub_cancel_right, Pi.single_eq_same, mul_assoc, e_mul_monomial_mul_e,
      ite_eq_left_iff.mpr fun h => (h rfl).elim]
  · intro j _ hji
    rw [mul_assoc]
    by_cases hd : Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a + A.wordDegree τ i -
        A.wordDegree τ j = Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a
    · rw [hd, Pi.single_eq_same, e_mul_monomial_mul_e,
        ite_eq_right_iff.mpr fun h => (hji h).elim, mul_zero]
    · rw [Pi.single_eq_of_ne hd, mul_zero, mul_zero]
  · simp

include hP in
/-- A non-reduced crossing word on a dot monomial lowers the number of crossings without raising
the degree. -/
private theorem psi_prod_mul_mem_of_not_isReduced {τ : List (Fin (n - 1))}
    (hτ : ¬(permCoxeterSystem n).IsReduced τ) (a : Fin n →₀ ℕ) (i : Fin n → I) :
    (τ.map psi).prod * (orderedProdEval y (monomial a (1 : k)) * e (P := P) i) ∈
      boundedSpan P n (τ.length - 1)
        (A.wordDegree τ i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a) := by
  have h := (permCoxeterSystem n).prod_map_apply_mem_of_not_isReduced
    (fun r m g hg => degreeShift_mem_familySpan r m g hg)
    (fun r m g hg => degreeShift_degreeShift_mem_familySpan hP r m g hg)
    (fun r s m g hg => braidWord_sub_mem_familySpan hP r s m g hg) hτ (single_mem_familySpan a i)
  rw [zero_add, mem_familySpan] at h
  have h' := h (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a + A.wordDegree τ i)
  rwa [prod_map_degreeShift_single, add_comm] at h'

include hP in
/-- Two reduced expressions of one permutation agree on a dot monomial up to fewer crossings and
without raising the degree. -/
private theorem psi_prod_mul_sub_mem_of_isReduced {τ τ' : List (Fin (n - 1))}
    (hτ : (permCoxeterSystem n).IsReduced τ) (hτ' : (permCoxeterSystem n).IsReduced τ')
    (hprod : (permCoxeterSystem n).wordProd τ = (permCoxeterSystem n).wordProd τ')
    (a : Fin n →₀ ℕ) (i : Fin n → I) :
    (τ.map psi).prod * (orderedProdEval y (monomial a (1 : k)) * e (P := P) i) -
        (τ'.map psi).prod * (orderedProdEval y (monomial a (1 : k)) * e i) ∈
      boundedSpan P n (τ.length - 1)
        (A.wordDegree τ i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a) := by
  have h := (permCoxeterSystem n).prod_map_apply_sub_prod_map_apply_mem_of_isReduced
    (fun r m g hg => degreeShift_mem_familySpan r m g hg)
    (fun r s m g hg => braidWord_sub_mem_familySpan hP r s m g hg) hτ hτ' hprod
    (single_mem_familySpan a i)
  rw [zero_add, mem_familySpan] at h
  have h' := h (Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a + A.wordDegree τ i)
  have hdeg : A.wordDegree τ i = A.wordDegree τ' i := by
    rw [A.wordDegree_eq_permutationDegree τ hτ, A.wordDegree_eq_permutationDegree τ' hτ', hprod]
  rw [Pi.sub_apply, prod_map_degreeShift_single, hdeg, prod_map_degreeShift_single, ← hdeg,
    add_comm] at h'
  exact h'

include hP in
/-- Every word `ψ_τ y^a e(i)` of degree at most `d` is a combination of the reduced normal forms
of degree at most `d`. -/
private theorem boundedSpan_le_span (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (m : ℕ) (d : ℤ) :
    boundedSpan P n m d ≤ Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n))
      (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
      ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i = z} := by
  induction m generalizing d with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, hτ, a, i, hd, rfl⟩
    have hτ0 : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h1 : ω 1 = [] := by
      have h := hω 1
      rw [CoxeterSystem.IsReduced, hprod, CoxeterSystem.length_one] at h
      exact List.eq_nil_of_length_eq_zero h.symm
    subst hτ0
    exact Submodule.subset_span ⟨1, a, i, by simpa using hd, by rw [h1]⟩
  | succ m ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, hτ, a, i, hd, rfl⟩
    rcases Nat.lt_or_ge τ.length (m + 1) with hlt | hge
    · exact ih d (mem_boundedSpan (by omega) a i hd)
    have hτm : τ.length - 1 = m := by omega
    rw [mul_assoc]
    by_cases hred : (permCoxeterSystem n).IsReduced τ
    · set w := (permCoxeterSystem n).wordProd τ
      have hsub := psi_prod_mul_sub_mem_of_isReduced hP hred (hω w) (hprod w).symm a i
      rw [hτm] at hsub
      rw [← sub_add_cancel ((τ.map psi).prod * _)
        (((ω w).map psi).prod * (orderedProdEval y (monomial a (1 : k)) * e i))]
      refine add_mem (ih d (boundedSpan_mono le_rfl hd hsub))
        (Submodule.subset_span ⟨w, a, i, ?_, by rw [mul_assoc]⟩)
      rwa [← A.wordDegree_eq_permutationDegree τ hred]
    · have hlow := psi_prod_mul_mem_of_not_isReduced hP hred a i
      rw [hτm] at hlow
      exact ih d (boundedSpan_mono le_rfl hd hlow)

variable (P n) in
/-- **Degree straightening for filtered parameters.** For filtered parameters and any choice of
reduced expressions `ω w`, the stage of degree `d` of the degree filtration is spanned by the
reduced normal forms `ψ_(ω w) y^a e(i)` of degree at most `d`. -/
theorem degreeFiltration_eq_span_psi_mul_monomial_mul_e_of_isFiltered (hP : P.IsFiltered)
    (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (d : ℤ) :
    degreeFiltration P n d = Submodule.span k {z | ∃ (w : Equiv.Perm (Fin n))
      (a : Fin n →₀ ℕ) (i : Fin n → I),
      A.permutationDegree w i + Finsupp.weight (fun r => 2 * A.symmetrizer (i r)) a ≤ d ∧
      ((ω w).map psi).prod * orderedProdEval y (MvPolynomial.monomial a (1 : k)) * e i = z} := by
  apply le_antisymm
  · rw [degreeFiltration_le_iff_words]
    intro l hl
    exact boundedSpan_le_span hP ω hω hprod l.length d
      (boundedSpan_mono le_rfl hl (list_prod_coloredGenerator_mem l))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, a, i, hd, rfl⟩
    refine degreeFiltration_mono P n hd (gradedPiece_le_degreeFiltration P n _ ?_)
    have h := psi_prod_mul_monomial_mul_e_mem_gradedPiece P (ω w) a i
    rwa [A.wordDegree_eq_permutationDegree _ (hω w), hprod] at h

end Filtered

end TauCeti.KLR.QuiverHeckeAlgebra
