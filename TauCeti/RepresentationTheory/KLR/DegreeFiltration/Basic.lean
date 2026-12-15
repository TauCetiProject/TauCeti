/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
public import TauCeti.RepresentationTheory.KLR.Filtered
public import Mathlib.RingTheory.FilteredAlgebra.Basic

/-!
# The degree filtration of a quiver Hecke algebra

The degree filtration is the smallest increasing multiplicative filtration containing each
sequence idempotent in degree zero, each coloured dot in degree twice its colour's
symmetrizer, and each coloured crossing in degree minus the symmetrized Cartan entry.
It is exhaustive over every commutative coefficient ring. The universal property reduces
preservation of this filtration by an algebra map to bounds on these coloured generators.

The construction makes sense for all parameters. Filtered parameters ensure that the
quadratic and braid correction polynomials obey their prescribed degree bounds; these are
the input to comparison with the algebra for the homogeneous parts of the parameters.
No separatedness or associated-graded identification is asserted here.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3, for the coloured degrees.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- Derivations of degree bounds from the coloured generators and filtration operations. -/
private inductive DegreeBound : ℤ → QuiverHeckeAlgebra P n → Prop
  | one : DegreeBound 0 1
  | zero (d) : DegreeBound d 0
  | idempotent (i) : DegreeBound 0 (e i)
  | dot (r : Fin n) (i) : DegreeBound (2 * A.symmetrizer (i r)) (y r * e i)
  | crossing (r : Fin (n - 1)) (i) :
      DegreeBound (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) (psi r * e i)
  | add {d a b} : DegreeBound d a → DegreeBound d b → DegreeBound d (a + b)
  | smul {d a} (c : k) : DegreeBound d a → DegreeBound d (c • a)
  | mul {d f a b} : DegreeBound d a → DegreeBound f b → DegreeBound (d + f) (a * b)
  | mono {d f a} : d ≤ f → DegreeBound d a → DegreeBound f a

/-- The least multiplicative increasing filtration with the usual coloured KLR degrees.
The index is an integer because equal-colour crossings have negative degree. -/
def degreeFiltration (d : ℤ) : Submodule k (QuiverHeckeAlgebra P n) where
  carrier := {a | DegreeBound P n d a}
  zero_mem' := DegreeBound.zero d
  add_mem' := DegreeBound.add
  smul_mem' c _ h := DegreeBound.smul c h

private theorem mem_degreeFiltration_iff_degreeBound {d : ℤ} {a : QuiverHeckeAlgebra P n} :
    a ∈ degreeFiltration P n d ↔ DegreeBound P n d a := (Iff.rfl)

/-- The degree filtration is increasing. -/
theorem degreeFiltration_mono : Monotone (degreeFiltration P n) :=
  fun _ _ h _ ha => (mem_degreeFiltration_iff_degreeBound P n).mpr
    (DegreeBound.mono h ((mem_degreeFiltration_iff_degreeBound P n).mp ha))

/-- The unit and multiplication respect the degree bounds. -/
instance : SetLike.GradedMonoid (degreeFiltration P n) where
  one_mem := (mem_degreeFiltration_iff_degreeBound P n).mpr .one
  mul_mem := by
    intro d f a b ha hb
    exact (mem_degreeFiltration_iff_degreeBound P n).mpr
      (.mul ((mem_degreeFiltration_iff_degreeBound P n).mp ha)
        ((mem_degreeFiltration_iff_degreeBound P n).mp hb))

/-- The lower stage at integer degree `d` is the stage at `d - 1`. -/
instance : IsRingFiltration (degreeFiltration P n) (fun d => degreeFiltration P n (d - 1)) :=
  IsRingFiltration.mk_int _ (degreeFiltration_mono P n)

/-- The unit has filtration degree at most one, so the Rees parameter of the degree filtration
is defined. -/
theorem one_mem_degreeFiltration_one : (1 : QuiverHeckeAlgebra P n) ∈ degreeFiltration P n 1 :=
  degreeFiltration_mono P n zero_le_one (SetLike.one_mem_graded _)

variable {P n}

/-- Sequence idempotents have filtration degree at most zero. -/
theorem e_mem_degreeFiltration (i : Fin n → I) : e (P := P) i ∈ degreeFiltration P n 0 :=
  (mem_degreeFiltration_iff_degreeBound P n).mpr (.idempotent i)

/-- A coloured dot has filtration degree at most twice its colour's symmetrizer. -/
theorem y_mul_e_mem_degreeFiltration (r : Fin n) (i : Fin n → I) :
    y r * e (P := P) i ∈ degreeFiltration P n (2 * A.symmetrizer (i r)) :=
  (mem_degreeFiltration_iff_degreeBound P n).mpr (.dot r i)

/-- A coloured crossing has filtration degree at most minus the symmetrized Cartan entry. -/
theorem psi_mul_e_mem_degreeFiltration (r : Fin (n - 1)) (i : Fin n → I) :
    psi r * e (P := P) i ∈ degreeFiltration P n
      (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) :=
  (mem_degreeFiltration_iff_degreeBound P n).mpr (.crossing r i)

/-- Adjoining a dot to an element fixed by a sequence idempotent adds its coloured degree bound. -/
theorem y_mul_mem_degreeFiltration {j : Fin n → I} {f : ℤ} {b : QuiverHeckeAlgebra P n}
    (hb : e j * b = b) (hbm : b ∈ degreeFiltration P n f) (r : Fin n) :
    y r * b ∈ degreeFiltration P n (2 * A.symmetrizer (j r) + f) := by
  rw [← hb, ← mul_assoc]
  exact SetLike.mul_mem_graded (y_mul_e_mem_degreeFiltration r j) hbm

/-- Adjoining a crossing to an element fixed by a sequence idempotent adds its coloured degree
bound. -/
theorem psi_mul_mem_degreeFiltration {j : Fin n → I} {f : ℤ} {b : QuiverHeckeAlgebra P n}
    (hb : e j * b = b) (hbm : b ∈ degreeFiltration P n f) (r : Fin (n - 1)) :
    psi r * b ∈ degreeFiltration P n
      (A.crossingDegree (j ⟨r, by omega⟩) (j ⟨r + 1, by omega⟩) + f) := by
  rw [← hb, ← mul_assoc]
  exact SetLike.mul_mem_graded (psi_mul_e_mem_degreeFiltration r j) hbm

section UniversalProperty

variable {B : Type*} [Semiring B] [Algebra k B]
  (F : ℤ → Submodule k B) [SetLike.GradedMonoid F] (hF : Monotone F)
  (f : QuiverHeckeAlgebra P n →ₐ[k] B)

include hF

/-- An algebra map preserves the degree bounds exactly when it does so on the coloured
generators. In particular this characterizes the filtration without unfolding it. -/
theorem map_degreeFiltration_le_iff :
    (∀ d, (degreeFiltration P n d).map f.toLinearMap ≤ F d) ↔
      (∀ i, f (e i) ∈ F 0) ∧
      (∀ r i, f (y r * e i) ∈ F (2 * A.symmetrizer (i r))) ∧
      (∀ (r : Fin (n - 1)) i, f (psi r * e i) ∈ F
        (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩))) := by
  simp only [Submodule.map_le_iff_le_comap]
  constructor
  · intro h
    exact ⟨fun i => h 0 (e_mem_degreeFiltration i),
      fun r i => h _ (y_mul_e_mem_degreeFiltration r i),
      fun r i => h _ (psi_mul_e_mem_degreeFiltration r i)⟩
  · rintro ⟨he, hy, hpsi⟩ d a ha
    rw [mem_degreeFiltration_iff_degreeBound] at ha
    simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    induction ha with
    | one => simpa using (SetLike.one_mem_graded F : (1 : B) ∈ F 0)
    | zero d => simp
    | idempotent i => exact he i
    | dot r i => exact hy r i
    | crossing r i => exact hpsi r i
    | add _ _ ih₁ ih₂ => simpa using (F _).add_mem ih₁ ih₂
    | smul c _ ih => simpa using (F _).smul_mem c ih
    | mul _ _ ih₁ ih₂ => simpa using SetLike.mul_mem_graded ih₁ ih₂
    | mono h _ ih => exact hF h ih

end UniversalProperty

/-- The degree filtration is the least increasing multiplicative filtration satisfying the
bounds on the three kinds of coloured generators. -/
theorem degreeFiltration_le_iff (F : ℤ → Submodule k (QuiverHeckeAlgebra P n))
    [SetLike.GradedMonoid F] (hF : Monotone F) :
    (∀ d, degreeFiltration P n d ≤ F d) ↔
      (∀ i, e (P := P) i ∈ F 0) ∧
      (∀ r i, y r * e (P := P) i ∈ F (2 * A.symmetrizer (i r))) ∧
      (∀ (r : Fin (n - 1)) i, psi r * e (P := P) i ∈ F
        (A.crossingDegree (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩))) := by
  simpa using map_degreeFiltration_le_iff F hF (AlgHom.id k (QuiverHeckeAlgebra P n))

/-- Every element of the quiver Hecke algebra has a finite degree bound. -/
theorem exists_mem_degreeFiltration (a : QuiverHeckeAlgebra P n) :
    ∃ d, a ∈ degreeFiltration P n d := by
  let S : Subalgebra k (QuiverHeckeAlgebra P n) :=
    { carrier := {a | ∃ d, a ∈ degreeFiltration P n d}
      zero_mem' := ⟨0, Submodule.zero_mem _⟩
      one_mem' := ⟨0, SetLike.one_mem_graded _⟩
      add_mem' := by
        rintro a b ⟨d, hd⟩ ⟨f, hf⟩
        exact ⟨max d f, (degreeFiltration P n _).add_mem
          (degreeFiltration_mono P n (le_max_left _ _) hd)
          (degreeFiltration_mono P n (le_max_right _ _) hf)⟩
      mul_mem' := by
        rintro a b ⟨d, hd⟩ ⟨f, hf⟩
        exact ⟨d + f, SetLike.mul_mem_graded hd hf⟩
      algebraMap_mem' c := ⟨0, by simpa [Algebra.smul_def] using
        (degreeFiltration P n 0).smul_mem c (SetLike.one_mem_graded _)⟩ }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_e_union_range_y_union_range_psi (P := P)]
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
    · exact ⟨0, e_mem_degreeFiltration i⟩
    · rw [← mul_one (y r), ← sum_e (P := P), Finset.mul_sum]
      exact sum_mem fun i _ => ⟨_, y_mul_e_mem_degreeFiltration r i⟩
    · rw [← mul_one (psi r), ← sum_e (P := P), Finset.mul_sum]
      exact sum_mem fun i _ => ⟨_, psi_mul_e_mem_degreeFiltration r i⟩
  have : a ∈ S := hS ▸ Algebra.mem_top
  exact this

/-- The degree filtration exhausts the whole algebra. -/
@[simp]
theorem iSup_degreeFiltration : ⨆ d, degreeFiltration P n d = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨d, hd⟩ := exists_mem_degreeFiltration a
  exact Submodule.mem_iSup_of_mem d hd

/-! ### Degree bounds for dot polynomials

The bounds hold in every monotone multiplicative filtration containing the sequence idempotent
`e(i)` in degree zero and the coloured dots `y_r e(i)` in their degrees. -/

section Bounds

variable (F : ℤ → Submodule k (QuiverHeckeAlgebra P n)) [SetLike.GradedMonoid F]
  (hF : Monotone F) {i : Fin n → I} (he : e i ∈ F 0)
  (hy : ∀ r, y r * e i ∈ F (2 * A.symmetrizer (i r)))

include hF he hy

/-- A dot polynomial on a fixed sequence summand has at most its weighted polynomial degree, in
any monotone multiplicative filtration bounding the sequence idempotent and the coloured dots.
Repeated or omitted variables in `σ` are allowed. -/
theorem orderedProdEval_y_mul_e_mem {m D : ℕ} (σ : Fin m → Fin n) {p : MvPolynomial (Fin m) k}
    (hp : p ∈ MvPolynomial.weightFiltration k (fun r => 2 * A.symmetrizer (i (σ r))) D) :
    orderedProdEval (fun r => y (σ r)) p * e (P := P) i ∈ F D := by
  apply orderedProdEval_mul_mem_of_weight_le F hF (isIdempotentElem_e P n i) he
    (fun r => commute_y_e (σ r) i) (fun r => hy (σ r))
  intro a ha
  have h := MvPolynomial.mem_weightFiltration_iff.mp hp a ha
  simp only [Finsupp.weight_eq_sum, nsmul_eq_mul] at h ⊢
  exact_mod_cast h

/-- For filtered parameters, the quadratic correction on a sequence summand obeys its
prescribed degree bound, in any monotone multiplicative filtration bounding the sequence
idempotent and the coloured dots. -/
theorem orderedProdEval_Q_mul_e_mem (hP : P.IsFiltered) (r : Fin (n - 1)) :
    orderedProdEval ![y ⟨r, by omega⟩, y ⟨r + 1, by omega⟩]
      (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * e i ∈ F
        ((2 * A.symmetrizer (i ⟨r, by omega⟩) * edgeDegree A (i ⟨r, by omega⟩)
          (i ⟨r + 1, by omega⟩) : ℕ) : ℤ) := by
  have hw : (fun t : Fin 2 => 2 * A.symmetrizer
      (i (![⟨r, by omega⟩, ⟨r + 1, by omega⟩] t))) =
      ![2 * A.symmetrizer (i ⟨r, by omega⟩),
        2 * A.symmetrizer (i ⟨r + 1, by omega⟩)] := by
    ext t
    fin_cases t <;> rfl
  have hy' : (fun t : Fin 2 => y (P := P) (n := n) (![⟨r, by omega⟩, ⟨r + 1, by omega⟩] t)) =
      ![y ⟨r, by omega⟩, y ⟨r + 1, by omega⟩] := by
    ext t
    fin_cases t <;> rfl
  simpa only [hy'] using
    orderedProdEval_y_mul_e_mem F hF he hy ![⟨r, by omega⟩, ⟨r + 1, by omega⟩] (by
      rw [hw]
      exact hP.Q_mem_weightFiltration (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩))

/-- For filtered parameters, the braid correction obeys its degree bound when the outer
colours agree, in any monotone multiplicative filtration bounding the sequence idempotent and
the coloured dots. The two outer variables may be any strands of that colour. -/
theorem orderedProdEval_braidPolynomial_mul_e_mem (hP : P.IsFiltered) (a b c : Fin n)
    (hab : i a = i b) :
    orderedProdEval ![y a, y b, y c] (P.braidPolynomial (i a) (i c)) * e i ∈
      F ((2 * A.symmetrizer (i a) * (edgeDegree A (i a) (i c) - 1) : ℕ) : ℤ) := by
  have hw : (fun t : Fin 3 => 2 * A.symmetrizer (i (![a, b, c] t))) =
      ![2 * A.symmetrizer (i a), 2 * A.symmetrizer (i a), 2 * A.symmetrizer (i c)] := by
    ext t
    fin_cases t <;> simp [hab]
  have hy' : (fun t : Fin 3 => y (P := P) (n := n) (![a, b, c] t)) = ![y a, y b, y c] := by
    ext t
    fin_cases t <;> rfl
  simpa only [hy'] using
    orderedProdEval_y_mul_e_mem F hF he hy ![a, b, c] (by
      rw [hw]
      exact hP.braidPolynomial_mem_weightFiltration (i a) (i c))

end Bounds

/-- A dot polynomial on a fixed sequence summand has at most its weighted polynomial degree.
Repeated or omitted variables in `σ` are allowed. -/
theorem orderedProdEval_y_mul_e_mem_degreeFiltration {m D : ℕ} (σ : Fin m → Fin n)
    (i : Fin n → I) {p : MvPolynomial (Fin m) k}
    (hp : p ∈ MvPolynomial.weightFiltration k (fun r => 2 * A.symmetrizer (i (σ r))) D) :
    orderedProdEval (fun r => y (σ r)) p * e (P := P) i ∈ degreeFiltration P n D :=
  orderedProdEval_y_mul_e_mem _ (degreeFiltration_mono P n) (e_mem_degreeFiltration i)
    (fun r => y_mul_e_mem_degreeFiltration r i) σ hp

/-- For filtered parameters, the quadratic correction on a sequence summand obeys its
prescribed degree bound. -/
theorem orderedProdEval_Q_mul_e_mem_degreeFiltration (hP : P.IsFiltered)
    (r : Fin (n - 1)) (i : Fin n → I) :
    orderedProdEval ![y ⟨r, by omega⟩, y ⟨r + 1, by omega⟩]
      (P.Q (i ⟨r, by omega⟩) (i ⟨r + 1, by omega⟩)) * e i ∈ degreeFiltration P n
        ((2 * A.symmetrizer (i ⟨r, by omega⟩) * edgeDegree A (i ⟨r, by omega⟩)
          (i ⟨r + 1, by omega⟩) : ℕ) : ℤ) :=
  orderedProdEval_Q_mul_e_mem _ (degreeFiltration_mono P n) (e_mem_degreeFiltration i)
    (fun r => y_mul_e_mem_degreeFiltration r i) hP r

/-- For filtered parameters, the braid correction obeys its degree bound when the outer
colours agree. The two outer variables may be any strands of that colour. -/
theorem orderedProdEval_braidPolynomial_mul_e_mem_degreeFiltration (hP : P.IsFiltered)
    (a b c : Fin n) (i : Fin n → I) (hab : i a = i b) :
    orderedProdEval ![y a, y b, y c] (P.braidPolynomial (i a) (i c)) * e i ∈
      degreeFiltration P n
        ((2 * A.symmetrizer (i a) * (edgeDegree A (i a) (i c) - 1) : ℕ) : ℤ) :=
  orderedProdEval_braidPolynomial_mul_e_mem _ (degreeFiltration_mono P n)
    (e_mem_degreeFiltration i) (fun r => y_mul_e_mem_degreeFiltration r i) hP a b c hab

end TauCeti.KLR.QuiverHeckeAlgebra
