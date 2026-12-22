/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.GroupTheory.Coxeter.Filtered
public import TauCeti.GroupTheory.Perm.Coxeter
public import Mathlib.RingTheory.FilteredAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Straightening in quiver Hecke algebras

The crossing filtration `QuiverHeckeAlgebra.crossingFiltration P n` of the finite-colour quiver
Hecke algebra has as its `m`-th piece the span of the products of generator words with at most
`m` crossings: sequence idempotents and dots have degree zero and crossings degree one. It is a
ring filtration, and every element lies in some piece.

The main result is straightening. Fix a reduced expression `ω w` for each permutation `w`.
Then the `m`-th piece of the crossing filtration is spanned by the elements
`ψ_(ω w) y^a e(i)` with `ℓ(w) ≤ m`, where `y^a` is the dot monomial with the dots in increasing
strand order (`QuiverHeckeAlgebra.crossingFiltration_eq_span`). In particular these elements span
the whole algebra (`QuiverHeckeAlgebra.span_psi_mul_monomial_mul_e_eq_top`). This is the spanning
half of the quiver Hecke basis theorem, over every commutative ring and for all parameters.
As a consequence, a surjective image of the quiver Hecke algebra is a finite module over the
coefficient ring once the images of the dots generate a module-finite subalgebra
(`QuiverHeckeAlgebra.finite_of_surjective_of_finite_adjoin_y`); since the dots commute, this
holds once the image of each dot is integral (`QuiverHeckeAlgebra.finite_adjoin_range_comp_y`).
For a single colour it recovers the nilHecke spanning theorem
`TauCeti.NilHeckeAlgebra.span_range_dPerm`.

## Implementation notes

The argument works in the associated graded of the filtration by normal-form words, with all
crossings to the left. Moving dots and idempotents to the right of crossings only creates terms
with fewer crossings. In the associated graded the crossings square to zero and satisfy the
braid relations exactly, since the quadratic and braid relations differ from these by terms
with fewer crossings. The Coxeter straightening principle for filtered modules,
`CoxeterSystem.prod_map_apply_mem_of_not_isReduced` and
`CoxeterSystem.prod_map_apply_sub_prod_map_apply_mem_of_isReduced`, then shows that non-reduced
crossing words have lower degree, and that two reduced expressions for the same permutation agree
up to lower degree. No polynomial representation is used.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

section Generator

variable {I : Type*}

/-- The number of crossings in a generator: one for a crossing, zero for an idempotent or a
dot. -/
def Generator.crossingNumber {n : ℕ} : Generator I n → ℕ
  | .idempotent _ => 0
  | .dot _ => 0
  | .crossing _ => 1

@[simp]
theorem Generator.crossingNumber_idempotent {n : ℕ} (i : Fin n → I) :
    (Generator.idempotent i).crossingNumber = 0 := (rfl)

@[simp]
theorem Generator.crossingNumber_dot {n : ℕ} (r : Fin n) :
    (Generator.dot (I := I) r).crossingNumber = 0 := (rfl)

@[simp]
theorem Generator.crossingNumber_crossing {n : ℕ} (r : Fin (n - 1)) :
    (Generator.crossing (I := I) r).crossingNumber = 1 := (rfl)

end Generator

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- The crossing filtration of the quiver Hecke algebra: its `m`-th piece is spanned by the
products of generator words with at most `m` crossings. -/
def crossingFiltration (m : ℕ) : Submodule k (QuiverHeckeAlgebra P n) :=
  Submodule.span k {a | ∃ l : List (Generator I n),
    (l.map Generator.crossingNumber).sum ≤ m ∧
      (l.map fun g => mkAlgHom (P := P) (FreeAlgebra.ι k g)).prod = a}

variable {P n}

/-- Unfolds the crossing filtration to the span of its generator words. -/
theorem crossingFiltration_def (m : ℕ) :
    crossingFiltration P n m = Submodule.span k {a | ∃ l : List (Generator I n),
      (l.map Generator.crossingNumber).sum ≤ m ∧
        (l.map fun g => mkAlgHom (P := P) (FreeAlgebra.ι k g)).prod = a} := (rfl)

/-- A generator word lies in the piece of the crossing filtration given by its number of
crossings. -/
theorem list_prod_mem_crossingFiltration {m : ℕ} (l : List (Generator I n))
    (hl : (l.map Generator.crossingNumber).sum ≤ m) :
    (l.map fun g => mkAlgHom (P := P) (FreeAlgebra.ι k g)).prod ∈ crossingFiltration P n m :=
  Submodule.subset_span ⟨l, hl, rfl⟩

/-- A piece of the crossing filtration lies in a submodule exactly when every generator word with
at most that many crossings does. -/
theorem crossingFiltration_le_iff {m : ℕ} {M : Submodule k (QuiverHeckeAlgebra P n)} :
    crossingFiltration P n m ≤ M ↔ ∀ l : List (Generator I n),
      (l.map Generator.crossingNumber).sum ≤ m →
        (l.map fun g => mkAlgHom (P := P) (FreeAlgebra.ι k g)).prod ∈ M := by
  rw [crossingFiltration_def, Submodule.span_le]
  exact ⟨fun h l hl => h ⟨l, hl, rfl⟩, fun h _ ⟨l, hl, ha⟩ => ha ▸ h l hl⟩

/-- The elements of a piece of the crossing filtration are the finite linear combinations of
generator words with at most that many crossings. -/
theorem mem_crossingFiltration_iff {m : ℕ} {a : QuiverHeckeAlgebra P n} :
    a ∈ crossingFiltration P n m ↔ ∃ (s : Finset (List (Generator I n)))
      (c : List (Generator I n) → k), (∀ l ∈ s, (l.map Generator.crossingNumber).sum ≤ m) ∧
        ∑ l ∈ s, c l • (l.map fun g => mkAlgHom (P := P) (FreeAlgebra.ι k g)).prod = a := by
  constructor
  · intro ha
    classical
    obtain ⟨t, ht, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun k
      (v := fun l : List (Generator I n) =>
        (l.map fun g => mkAlgHom (P := P) (FreeAlgebra.ι k g)).prod)
      (s := {l | (l.map Generator.crossingNumber).sum ≤ m})).mp ha
    refine ⟨t, fun l => if h : l ∈ t then c ⟨l, h⟩ else 0, fun l hl => ht hl, ?_⟩
    rw [← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun l _ => by simp
  · rintro ⟨s, c, hs, rfl⟩
    exact Submodule.sum_mem _ fun l hl =>
      Submodule.smul_mem _ (c l) (list_prod_mem_crossingFiltration l (hs l hl))

/-- The pieces of the crossing filtration increase with the number of crossings. -/
theorem crossingFiltration_mono : Monotone (crossingFiltration P n) :=
  fun _ _ hij => Submodule.span_mono fun _ ⟨l, hl, h⟩ => ⟨l, hl.trans hij, h⟩

/-- The unit, the empty generator word, has no crossings. -/
theorem one_mem_crossingFiltration : (1 : QuiverHeckeAlgebra P n) ∈ crossingFiltration P n 0 := by
  simpa using list_prod_mem_crossingFiltration (P := P) (m := 0) [] (by simp)

/-- The crossing filtration is multiplicative. -/
theorem mul_mem_crossingFiltration {i j : ℕ} {a b : QuiverHeckeAlgebra P n}
    (ha : a ∈ crossingFiltration P n i) (hb : b ∈ crossingFiltration P n j) :
    a * b ∈ crossingFiltration P n (i + j) := by
  rw [crossingFiltration_def] at ha hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨l, hl, rfl⟩ := ha
      obtain ⟨l', hl', rfl⟩ := hb
      rw [← List.prod_append, ← List.map_append]
      exact list_prod_mem_crossingFiltration _
        (by simp only [List.map_append, List.sum_append]; omega)
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
  | zero => simp
  | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The crossing filtration is multiplicative and contains the unit in degree zero. -/
instance : SetLike.GradedMonoid (crossingFiltration P n) where
  one_mem := one_mem_crossingFiltration
  mul_mem _ _ _ _ ha hb := mul_mem_crossingFiltration ha hb

/-- The crossing filtration is a ring filtration. -/
instance : IsRingFiltration (crossingFiltration P n)
    fun m => ⨆ j < m, crossingFiltration P n j where
  mono := crossingFiltration_mono
  is_le h := le_iSup₂_of_le _ h le_rfl
  is_sup _ _ h := iSup₂_le h

/-- Sequence idempotents have no crossings. -/
theorem e_mem_crossingFiltration (i : Fin n → I) : e (P := P) i ∈ crossingFiltration P n 0 := by
  simpa using list_prod_mem_crossingFiltration (P := P) (m := 0) [.idempotent i] (by simp)

/-- Dots have no crossings. -/
theorem y_mem_crossingFiltration (r : Fin n) : y (P := P) r ∈ crossingFiltration P n 0 := by
  simpa using list_prod_mem_crossingFiltration (P := P) (m := 0) [.dot r] (by simp)

/-- A crossing generator has one crossing. -/
theorem psi_mem_crossingFiltration (r : Fin (n - 1)) :
    psi (P := P) r ∈ crossingFiltration P n 1 := by
  simpa using list_prod_mem_crossingFiltration (P := P) (m := 1) [.crossing r] (by simp)

/-- Every element of the quiver Hecke algebra has finite crossing filtration degree. -/
theorem iSup_crossingFiltration : ⨆ m, crossingFiltration P n m = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  have ha : a ∈ Algebra.adjoin k (Set.range (e (P := P) (n := n)) ∪ Set.range y ∪
      Set.range psi) := by
    rw [adjoin_range_e_union_range_y_union_range_psi]
    trivial
  suffices ∃ m, a ∈ crossingFiltration P n m by
    obtain ⟨m, hm⟩ := this
    exact Submodule.mem_iSup_of_mem m hm
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with (⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩
    · exact ⟨0, e_mem_crossingFiltration i⟩
    · exact ⟨0, y_mem_crossingFiltration r⟩
    · exact ⟨1, psi_mem_crossingFiltration r⟩
  | algebraMap c =>
    exact ⟨0, by
      simpa [Algebra.algebraMap_eq_smul_one] using
        Submodule.smul_mem _ c (one_mem_crossingFiltration (P := P) (n := n))⟩
  | add a b _ _ ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact ⟨max i j, add_mem (crossingFiltration_mono (le_max_left i j) hi)
      (crossingFiltration_mono (le_max_right i j) hj)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact ⟨i + j, mul_mem_crossingFiltration hi hj⟩

/-- A crossing word lies in the piece of the crossing filtration given by its length. -/
theorem psi_prod_mem_crossingFiltration (ω : List (Fin (n - 1))) :
    (ω.map (psi (P := P))).prod ∈ crossingFiltration P n ω.length := by
  simpa using SetLike.list_prod_map_mem_graded (A := crossingFiltration P n) ω
    (fun _ => 1) psi fun r _ => psi_mem_crossingFiltration r

/-- Polynomials in the dots have no crossings. -/
theorem orderedProdEval_y_mem_crossingFiltration (p : MvPolynomial (Fin n) k) :
    orderedProdEval (y (P := P)) p ∈ crossingFiltration P n 0 :=
  orderedProdEval_mem_of_weight_le (crossingFiltration P n) crossingFiltration_mono (w := 0)
    (fun r => y_mem_crossingFiltration r) fun d _ => by simp [Finsupp.weight_apply]

/-- A normal-form word `ψ_ω p(y) e(i)` lies in the piece of the crossing filtration given by
the length of `ω`. -/
theorem psi_prod_mul_orderedProdEval_mul_e_mem_crossingFiltration (ω : List (Fin (n - 1)))
    (p : MvPolynomial (Fin n) k) (i : Fin n → I) :
    (ω.map (psi (P := P))).prod * orderedProdEval y p * e i ∈
      crossingFiltration P n ω.length := by
  simpa using mul_mem_crossingFiltration (mul_mem_crossingFiltration
    (psi_prod_mem_crossingFiltration ω) (orderedProdEval_y_mem_crossingFiltration p))
    (e_mem_crossingFiltration i)

/-! ### Normal-form words

`normalSpan P n m` is spanned by the words `ψ_ω y^a e(i)` with at most `m` crossings, with every
crossing to the left of the dots and the idempotent. -/

variable (P n) in
private def normalSpan (m : ℕ) : Submodule k (QuiverHeckeAlgebra P n) :=
  Submodule.span k {z | ∃ ω : List (Fin (n - 1)), ω.length ≤ m ∧
    ∃ (a : Fin n →₀ ℕ) (i : Fin n → I),
      (ω.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i = z}

private theorem mem_normalSpan {m : ℕ} {ω : List (Fin (n - 1))} (hω : ω.length ≤ m)
    (a : Fin n →₀ ℕ) (i : Fin n → I) :
    (ω.map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i ∈
      normalSpan P n m :=
  Submodule.subset_span ⟨ω, hω, a, i, rfl⟩

private theorem normalSpan_mono {i j : ℕ} (hij : i ≤ j) :
    normalSpan P n i ≤ normalSpan P n j :=
  Submodule.span_mono fun _ ⟨ω, hω, h⟩ => ⟨ω, hω.trans hij, h⟩

/-- To multiply a normal-form span on the left, it suffices to treat its spanning words. -/
private theorem mul_mem_of_forall_word {m : ℕ} {a z : QuiverHeckeAlgebra P n}
    {M : Submodule k (QuiverHeckeAlgebra P n)}
    (h : ∀ ω : List (Fin (n - 1)), ω.length ≤ m → ∀ (b : Fin n →₀ ℕ) (i : Fin n → I),
      a * ((ω.map psi).prod * orderedProdEval y (monomial b (1 : k)) * e i) ∈ M)
    (hz : z ∈ normalSpan P n m) : a * z ∈ M := by
  have hle : normalSpan P n m ≤ M.comap (LinearMap.mulLeft k a) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, hω, b, i, rfl⟩
    exact h ω hω b i
  exact hle hz

private theorem psi_mul_mem_normalSpan (r : Fin (n - 1)) {m : ℕ} {z : QuiverHeckeAlgebra P n}
    (hz : z ∈ normalSpan P n m) : psi r * z ∈ normalSpan P n (m + 1) := by
  refine mul_mem_of_forall_word (fun ω hω b i => ?_) hz
  simpa [mul_assoc] using mem_normalSpan (P := P) (ω := r :: ω) (by simp; omega) b i

private theorem one_mem_normalSpan : (1 : QuiverHeckeAlgebra P n) ∈ normalSpan P n 0 := by
  rw [← sum_e]
  refine Submodule.sum_mem _ fun i _ => ?_
  simpa [monomial_zero', orderedProdEval_C] using
    mem_normalSpan (P := P) (ω := []) le_rfl 0 i

/-! ### Elements preserving every normal-form span -/

variable (P n) in
/-- The elements whose left multiplication preserves every normal-form span. -/
private def stabilizer : Subalgebra k (QuiverHeckeAlgebra P n) where
  carrier := {a | ∀ m, ∀ z ∈ normalSpan P n m, a * z ∈ normalSpan P n m}
  mul_mem' ha hb m z hz := by rw [mul_assoc]; exact ha m _ (hb m z hz)
  one_mem' m z hz := by rwa [one_mul]
  add_mem' ha hb m z hz := by rw [add_mul]; exact add_mem (ha m z hz) (hb m z hz)
  zero_mem' m z _ := by rw [zero_mul]; exact zero_mem _
  algebraMap_mem' c m z hz := by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hz

private theorem e_mem_stabilizer (j : Fin n → I) : e (P := P) j ∈ stabilizer P n := by
  intro m z hz
  refine mul_mem_of_forall_word (fun ω hω b i => ?_) hz
  set j' := j ∘ ⇑(ω.map fun r : Fin (n - 1) =>
    Equiv.swap (⟨r, by omega⟩ : Fin n) ⟨r + 1, by omega⟩).prod
  have hcomm : Commute (e (P := P) j') (orderedProdEval y (monomial b (1 : k))) :=
    commute_e_orderedProdEval j' id _
  have h : e (P := P) j * ((ω.map psi).prod * orderedProdEval y (monomial b (1 : k)) * e i) =
      (ω.map psi).prod * orderedProdEval y (monomial b (1 : k)) * (e j' * e i) := by
    rw [← mul_assoc, ← mul_assoc, e_mul_psi_prod, mul_assoc _ (e j'),
      hcomm.eq]
    simp only [mul_assoc]
  rw [h, e_mul_e]
  split_ifs with hji
  · rw [hji]
    exact mem_normalSpan hω b i
  · rw [mul_zero]
    exact zero_mem _

private theorem sameColorIdempotent_mem_stabilizer (r : Fin (n - 1)) :
    sameColorIdempotent P r ∈ stabilizer P n := by
  rw [sameColorIdempotent_def]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  split_ifs
  · exact e_mem_stabilizer i
  · exact Subalgebra.zero_mem _

private theorem y_mul_word_mem (s : Fin n) (ω : List (Fin (n - 1))) (a : Fin n →₀ ℕ)
    (i : Fin n → I) :
    y (P := P) s * ((ω.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) ∈
      normalSpan P n ω.length := by
  induction ω generalizing s with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul, ← mul_assoc, y_mul_orderedProdEval_monomial]
    simpa only [List.map_nil, List.prod_nil, one_mul] using
      mem_normalSpan (P := P) (ω := []) le_rfl (Finsupp.single s 1 + a) i
  | cons r ω ih =>
    have hX : ((r :: ω).map (psi (P := P))).prod * orderedProdEval y (monomial a (1 : k)) * e i =
        psi r * ((ω.map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i) := by
      simp [mul_assoc]
    have hE := sameColorIdempotent_mem_stabilizer (P := P) r ω.length _
      (mem_normalSpan le_rfl a i)
    rw [hX, List.length_cons]
    rcases (by omega : ((s : ℕ) ≠ r ∧ (s : ℕ) ≠ r + 1) ∨ (s : ℕ) = r ∨ (s : ℕ) = r + 1)
      with h | h | h
    · rw [← mul_assoc, ← (commute_psi_y r s h.1 h.2).eq, mul_assoc]
      exact psi_mul_mem_normalSpan r (ih s)
    · have hs : s = ⟨r, by omega⟩ := Fin.ext h
      rw [hs, ← mul_assoc, y_mul_psi_eq_sub, sub_mul, mul_assoc]
      exact sub_mem (psi_mul_mem_normalSpan r (ih _)) (normalSpan_mono (Nat.le_succ _) hE)
    · have hs : s = ⟨r + 1, by omega⟩ := Fin.ext h
      rw [hs, ← mul_assoc, y_succ_mul_psi, add_mul, mul_assoc]
      exact add_mem (psi_mul_mem_normalSpan r (ih _)) (normalSpan_mono (Nat.le_succ _) hE)

private theorem y_mem_stabilizer (s : Fin n) : y (P := P) s ∈ stabilizer P n := by
  intro m z hz
  exact mul_mem_of_forall_word
    (fun ω hω b i => normalSpan_mono hω (y_mul_word_mem s ω b i)) hz

private theorem psi_mul_psi_mem_stabilizer (r : Fin (n - 1)) :
    psi (P := P) r * psi r ∈ stabilizer P n := by
  rw [← mul_one (psi (P := P) (n := n) r * psi r), ← sum_e, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [psi_mul_self_mul_e]
  refine Subalgebra.mul_mem _ ?_ (e_mem_stabilizer i)
  exact Subalgebra.orderedProdEval_mem _ (fun j => by fin_cases j <;> exact y_mem_stabilizer _) _

private theorem braid_sub_mem_stabilizer {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s) :
    psi (P := P) s * psi r * psi s - psi r * psi s * psi r ∈ stabilizer P n := by
  rw [← mul_one (psi (P := P) (n := n) s * psi r * psi s - psi r * psi s * psi r), ← sum_e,
    Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  rw [psi_braid h]
  split_ifs
  · refine Subalgebra.mul_mem _ ?_ (e_mem_stabilizer i)
    exact Subalgebra.orderedProdEval_mem _
      (fun j => by fin_cases j <;> exact y_mem_stabilizer _) _
  · exact Subalgebra.zero_mem _

/-! ### Straightening

Left multiplication by the crossings raises the normal-form degree by one and satisfies the
nilCoxeter relations up to lower degree, so the Coxeter straightening principle
`CoxeterSystem.prod_map_apply_mem_of_not_isReduced` applies. -/

private theorem prod_map_lmul_psi_apply (ω : List (Fin (n - 1))) (x : QuiverHeckeAlgebra P n) :
    (ω.map fun r => LinearMap.mulLeft k (psi (P := P) r)).prod x =
      (ω.map psi).prod * x := by
  have h := LinearMap.congr_fun (map_list_prod (Algebra.lmul k (QuiverHeckeAlgebra P n))
    (ω.map psi)).symm x
  simp only [List.map_map, Algebra.coe_lmul_eq_mul] at h
  exact h

private theorem lmul_psi_lmul_psi_mem_normalSpan (r : Fin (n - 1)) (m : ℕ)
    (x : QuiverHeckeAlgebra P n) (hx : x ∈ normalSpan P n m) :
    LinearMap.mulLeft k (psi (P := P) r)
      (LinearMap.mulLeft k (psi (P := P) r) x) ∈ normalSpan P n (m + 1) := by
  have h := psi_mul_psi_mem_stabilizer (P := P) r m x hx
  rw [mul_assoc] at h
  exact normalSpan_mono (Nat.le_succ m) h

private theorem braidWord_lmul_psi_sub_mem_normalSpan (r s : Fin (n - 1)) (m : ℕ)
    (x : QuiverHeckeAlgebra P n) (hx : x ∈ normalSpan P n m) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) r s).map
          fun t => LinearMap.mulLeft k (psi (P := P) t)).prod x -
        ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) s r).map
          fun t => LinearMap.mulLeft k (psi (P := P) t)).prod x ∈
      normalSpan P n (m + CoxeterMatrix.A (n - 1) r s - 1) := by
  refine TauCeti.prod_map_braidWord_coxeterMatrixA_apply_sub_mem
    (fun {i j} h l z _ => ?_) (fun {i j} h l z hz => ?_) r s m x hx
  · simp only [LinearMap.mulLeft_apply, ← mul_assoc, (commute_psi h).eq, sub_self]
    exact zero_mem _
  · have hmem : psi (P := P) i * psi j * psi i - psi j * psi i * psi j ∈ stabilizer P n := by
      rcases h with h | h
      · simpa using neg_mem (braid_sub_mem_stabilizer (P := P) h)
      · exact braid_sub_mem_stabilizer h
    simpa [sub_mul, mul_assoc] using normalSpan_mono (Nat.le_add_right l 2) (hmem l z hz)

/-- A non-reduced crossing word lowers the normal-form degree. -/
private theorem psi_prod_mul_mem_of_not_isReduced {ω : List (Fin (n - 1))}
    (hω : ¬(permCoxeterSystem n).IsReduced ω) {x : QuiverHeckeAlgebra P n}
    (hx : x ∈ normalSpan P n 0) : (ω.map psi).prod * x ∈ normalSpan P n (ω.length - 1) := by
  simpa [prod_map_lmul_psi_apply] using
    (permCoxeterSystem n).prod_map_apply_mem_of_not_isReduced
      (fun r _ _ hx => psi_mul_mem_normalSpan r hx)
      lmul_psi_lmul_psi_mem_normalSpan braidWord_lmul_psi_sub_mem_normalSpan hω hx

/-- Two reduced expressions for the same permutation agree up to lower normal-form degree. -/
private theorem psi_prod_mul_sub_mem_of_isReduced {ω ω' : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (hω' : (permCoxeterSystem n).IsReduced ω')
    (hprod : (permCoxeterSystem n).wordProd ω = (permCoxeterSystem n).wordProd ω')
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ normalSpan P n 0) :
    (ω.map psi).prod * x - (ω'.map psi).prod * x ∈ normalSpan P n (ω.length - 1) := by
  simpa [prod_map_lmul_psi_apply] using
    (permCoxeterSystem n).prod_map_apply_sub_prod_map_apply_mem_of_isReduced
      (fun r _ _ hx => psi_mul_mem_normalSpan r hx) braidWord_lmul_psi_sub_mem_normalSpan hω hω'
      hprod hx

private theorem normalSpan_le_crossingFiltration (m : ℕ) :
    normalSpan P n m ≤ crossingFiltration P n m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ω, hω, a, i, rfl⟩
  exact crossingFiltration_mono hω
    (psi_prod_mul_orderedProdEval_mul_e_mem_crossingFiltration ω _ i)

/-- A non-reduced word of `m + 1` crossings lies in the `m`-th piece of the crossing
filtration. -/
theorem psi_prod_mem_crossingFiltration_of_not_isReduced {ω : List (Fin (n - 1))}
    (hω : ¬(permCoxeterSystem n).IsReduced ω) {m : ℕ} (hm : ω.length = m + 1) :
    (ω.map (psi (P := P))).prod ∈ crossingFiltration P n m := by
  have h := psi_prod_mul_mem_of_not_isReduced (P := P) hω one_mem_normalSpan
  rw [mul_one, hm, Nat.add_sub_cancel] at h
  exact normalSpan_le_crossingFiltration m h

/-- Two reduced words of `m + 1` crossings for the same permutation agree up to the `m`-th
piece of the crossing filtration. -/
theorem psi_prod_sub_psi_prod_mem_crossingFiltration_of_isReduced {ω ω' : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (hω' : (permCoxeterSystem n).IsReduced ω')
    (hprod : (permCoxeterSystem n).wordProd ω = (permCoxeterSystem n).wordProd ω')
    {m : ℕ} (hm : ω.length = m + 1) :
    (ω.map (psi (P := P))).prod - (ω'.map psi).prod ∈ crossingFiltration P n m := by
  have h := psi_prod_mul_sub_mem_of_isReduced (P := P) hω hω' hprod one_mem_normalSpan
  rw [mul_one, mul_one, hm, Nat.add_sub_cancel] at h
  exact normalSpan_le_crossingFiltration m h

variable (P) in
/-- The span of the words `ψ_(ω w) y^a e(i)` with `ℓ(w) ≤ m`. -/
private def reducedSpan (ω : Equiv.Perm (Fin n) → List (Fin (n - 1))) (m : ℕ) :
    Submodule k (QuiverHeckeAlgebra P n) :=
  Submodule.span k {z | ∃ w : Equiv.Perm (Fin n), (permCoxeterSystem n).length w ≤ m ∧
    ∃ (a : Fin n →₀ ℕ) (i : Fin n → I),
      ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i = z}

private theorem reducedSpan_mono (ω : Equiv.Perm (Fin n) → List (Fin (n - 1))) :
    Monotone (reducedSpan P ω) :=
  fun _ _ hij => Submodule.span_mono fun _ ⟨w, hw, h⟩ => ⟨w, hw.trans hij, h⟩

private theorem normalSpan_le_reducedSpan (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (m : ℕ) :
    normalSpan P n m ≤ reducedSpan P ω m := by
  induction m with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, hτ, a, i, rfl⟩
    have hτ0 : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h1 : ω 1 = [] := by
      have h := hω 1
      rw [CoxeterSystem.IsReduced, hprod, CoxeterSystem.length_one] at h
      exact List.eq_nil_of_length_eq_zero h.symm
    subst hτ0
    exact Submodule.subset_span ⟨1, by simp, a, i, by rw [h1]⟩
  | succ m ih =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, hτ, a, i, rfl⟩
    have hmono := reducedSpan_mono (P := P) ω (Nat.le_succ m)
    rcases Nat.lt_or_ge τ.length (m + 1) with hlt | hge
    · exact hmono (ih (mem_normalSpan (by omega) a i))
    have hτm : τ.length = m + 1 := le_antisymm hτ hge
    have hx : orderedProdEval y (monomial a (1 : k)) * e (P := P) i ∈ normalSpan P n 0 := by
      simpa using mem_normalSpan (P := P) (ω := []) le_rfl a i
    rw [mul_assoc]
    by_cases hred : (permCoxeterSystem n).IsReduced τ
    · set w := (permCoxeterSystem n).wordProd τ
      have hsub := psi_prod_mul_sub_mem_of_isReduced hred (hω w) (hprod w).symm hx
      rw [hτm, Nat.add_sub_cancel] at hsub
      rw [← sub_add_cancel ((τ.map psi).prod * _)
        (((ω w).map psi).prod * (orderedProdEval y (monomial a (1 : k)) * e i))]
      refine add_mem (hmono (ih hsub)) (Submodule.subset_span ⟨w, ?_, a, i, by rw [mul_assoc]⟩)
      rw [← hτm, ← hred]
    · have hlow := psi_prod_mul_mem_of_not_isReduced hred hx
      rw [hτm, Nat.add_sub_cancel] at hlow
      exact hmono (ih hlow)

private theorem crossingFiltration_le_normalSpan (m : ℕ) :
    crossingFiltration P n m ≤ normalSpan P n m := by
  refine crossingFiltration_le_iff.mpr fun l hl => ?_
  refine normalSpan_mono hl ?_
  induction l with
  | nil => simpa using one_mem_normalSpan (P := P) (n := n)
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    cases g with
    | idempotent i =>
      simpa using e_mem_stabilizer i _ _ (ih (by simp at hl ⊢; omega))
    | dot r =>
      simpa using y_mem_stabilizer r _ _ (ih (by simp at hl ⊢; omega))
    | crossing r =>
      simpa [add_comm] using psi_mul_mem_normalSpan r (ih (by simp at hl ⊢; omega))

/-- **Straightening.** For any choice of reduced expressions `ω w`, the `m`-th piece of the
crossing filtration is spanned by the elements `ψ_(ω w) y^a e(i)` with `ℓ(w) ≤ m`. -/
theorem crossingFiltration_eq_span (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) (m : ℕ) :
    crossingFiltration P n m = Submodule.span k {z | ∃ w : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length w ≤ m ∧ ∃ (a : Fin n →₀ ℕ) (i : Fin n → I),
        ((ω w).map psi).prod * orderedProdEval y (monomial a (1 : k)) * e i = z} := by
  refine le_antisymm ((crossingFiltration_le_normalSpan m).trans
    (normalSpan_le_reducedSpan ω hω hprod m)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, hw, a, i, rfl⟩
  refine crossingFiltration_mono ?_ (psi_prod_mul_orderedProdEval_mul_e_mem_crossingFiltration
    (ω w) _ i)
  rw [← hω w, hprod]
  exact hw

/-- **Spanning.** For any choice of reduced expressions `ω w`, the elements
`ψ_(ω w) y^a e(i)` span the quiver Hecke algebra over its coefficient ring. -/
theorem span_psi_mul_monomial_mul_e_eq_top (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w) :
    Submodule.span k (Set.range fun x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) =>
      ((ω x.1).map (psi (P := P))).prod * orderedProdEval y (monomial x.2.1 (1 : k)) *
        e x.2.2) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← iSup_crossingFiltration]
  refine iSup_le fun m => ?_
  rw [crossingFiltration_eq_span ω hω hprod m]
  exact Submodule.span_mono fun _ ⟨w, _, a, i, h⟩ => ⟨(w, a, i), h⟩

/-- The images of the dots under an algebra map out of a quiver Hecke algebra generate a
module-finite subalgebra once each of them is integral over the coefficient ring: the dots
commute. -/
theorem finite_adjoin_range_comp_y {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (hf : ∀ r, IsIntegral k (f (y r))) :
    Module.Finite k (Algebra.adjoin k (Set.range (f ∘ y))) := by
  refine .of_fg ((Set.finite_range _).fg_adjoin_of_pairwise_commute ?_ ?_)
  · rintro _ ⟨r, rfl⟩ _ ⟨t, rfl⟩ -
    exact (commute_y r t).map f
  · rintro _ ⟨r, rfl⟩
    exact hf r

/-- A surjective image of a quiver Hecke algebra on finitely many colours is a finite module
over the coefficient ring once the images of the dots generate a module-finite subalgebra:
reduced-crossing spanning writes it as a finite sum of two-sided translates of that
subalgebra. -/
theorem finite_of_surjective_of_finite_adjoin_y {B : Type*} [Ring B] [Algebra k B]
    (f : QuiverHeckeAlgebra P n →ₐ[k] B) (hf : Function.Surjective f)
    (hy : Module.Finite k (Algebra.adjoin k (Set.range (f ∘ y)))) :
    Module.Finite k B := by
  classical
  choose ω hω hprod using (permCoxeterSystem n).exists_isReduced
  let D := Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (f ∘ y)))
  have hD : D.FG := Module.Finite.iff_fg.mp hy
  have htop : (⊤ : Submodule k B) = ⨆ (w : Equiv.Perm (Fin n)) (i : Fin n → I),
      D.map (LinearMap.mulLeftRight k (f ((ω w).map psi).prod, f (e i))) := by
    refine (eq_top_iff.mpr ?_).symm
    rw [← LinearMap.range_eq_top.mpr (by simpa using hf : Function.Surjective f.toLinearMap),
      ← Submodule.map_top, ← span_psi_mul_monomial_mul_e_eq_top (P := P) ω hω
        (fun w => (hprod w).symm), Submodule.map_span_le]
    rintro _ ⟨⟨w, d, i⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem i
      ⟨f (orderedProdEval y (monomial d (1 : k))), ?_, ?_⟩)
    · rw [AlgHom.map_orderedProdEval]
      exact (Algebra.adjoin k _).orderedProdEval_mem
        (fun r => Algebra.subset_adjoin (Set.mem_range_self (f := f ∘ y) r)) _
    · simp [map_mul]
  refine Module.Finite.of_fg_top ?_
  rw [htop]
  exact Submodule.fg_iSup _ fun w => Submodule.fg_iSup _ fun i => hD.map _

end QuiverHeckeAlgebra

end TauCeti.KLR
