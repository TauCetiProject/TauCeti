/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basic
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration.Closed
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Module.Projective.Complement
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Submodules of shifted filtered free modules

Give coordinate `i` of a finite free left module weight `w i`. In degree `n` the symbol of
that coordinate lives in degree `n - w i` of the graded ring, and vanishes if `n < w i`.
This realizes the graded module inside a product of copies of the graded ring and lets us
work with ordinary submodule spans, even for noncommutative coefficients.

We extend the symbol argument of the noetherian lifting theorem in
`TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Noetherian`
to shifted generators of submodules. Strict generation is needed to iterate free presentations
without losing exactness on passing to associated graded modules.
The theorem `ker_linearCombination_shiftedSymbol` identifies the graded relations in
such a presentation with the initial submodule of the filtered relations.
For a pair of consecutive differentials, `exact_linearCombination_shiftedSymbol_iff`
lifts exactness of the symbol complex and detects strictness of both differentials.
This applies to dual complexes where strictness is not known in advance.

For a projective graded quotient, project onto the initial submodule along a complement.
On each basis vector retain the component of matching weight and lift it into the kernel.
The resulting map restricts to an automorphism of the kernel by completeness, giving an
actual retraction. The complement ensures finite generation even without noetherianity.

## References

* P. Schneider and J. Teitelbaum, *Algebras of p-adic distributions and admissible
  representations*, Proposition 1.1 and Lemma 1.4.
-/

public section

namespace TauCeti.AlgFiltration

section Semiring

variable {A ι : Type*} [Semiring A] (F : AlgFiltration A) (w : ι → ℕ)

/-- The product filtration in which coordinate `i` starts in degree `w i`. -/
def shiftedPi (n : ℕ) : Submodule A (ι → A) :=
  Submodule.pi Set.univ fun i => F.ideal (n - w i)

theorem shiftedPi_def (n : ℕ) :
    F.shiftedPi w n = Submodule.pi Set.univ (fun i => F.ideal (n - w i)) := (rfl)

@[simp]
theorem mem_shiftedPi {n : ℕ} {x : ι → A} :
    x ∈ F.shiftedPi w n ↔ ∀ i, x i ∈ F.ideal (n - w i) := by
  simp [shiftedPi, Submodule.mem_pi]

@[simp]
theorem shiftedPi_zero : F.shiftedPi w 0 = ⊤ := by
  ext
  simp

theorem shiftedPi_antitone : Antitone (F.shiftedPi w) :=
  fun _ _ h _ hx => (F.mem_shiftedPi w).2 fun i =>
    F.antitone (Nat.sub_le_sub_right h _) ((F.mem_shiftedPi w).1 hx i)

variable {F w} {m n : ℕ}

theorem smul_mem_shiftedPi {a : A} {x : ι → A} (ha : a ∈ F.ideal m)
    (hx : x ∈ F.shiftedPi w n) : a • x ∈ F.shiftedPi w (m + n) :=
  (F.mem_shiftedPi w).2 fun i => F.antitone (by omega)
    (F.mul_mem ha ((F.mem_shiftedPi w).1 hx i))

end Semiring

variable {A ι : Type*} [Ring A] (F : AlgFiltration A) (w : ι → ℕ)

/-- Shifting coordinates preserves completeness and separatedness. -/
theorem isCompleteFiltration_shiftedPi (hF : IsCompleteFiltration F.ideal) :
    IsCompleteFiltration (F.shiftedPi w) :=
  IsCompleteFiltration.pi fun i => hF.comp_sub_right (w i)

variable {F w} {m n : ℕ}

variable (F w) in
/-- The degree-`n` principal symbol with the given coordinate weights. -/
noncomputable def shiftedSymbol (n : ℕ) : F.shiftedPi w n →+ (ι → F.AssociatedGraded) :=
  AddMonoidHom.pi fun i =>
    if w i ≤ n then
      let proj : F.shiftedPi w n →ₗ[A] F.ideal (n - w i) :=
        (LinearMap.proj i).restrict fun _ hx => (F.mem_shiftedPi w).1 hx i
      (DirectSum.of F.GradedPiece (n - w i)).comp
        ((QuotientAddGroup.mk' _).comp proj.toAddMonoidHom)
    else 0

theorem shiftedSymbol_apply (x : F.shiftedPi w n) (i : ι) :
    F.shiftedSymbol w n x i = if w i ≤ n then DirectSum.of F.GradedPiece (n - w i)
      ((⟨x.val i, (F.mem_shiftedPi w).1 x.property i⟩ : F.ideal (n - w i)) :
        F.GradedPiece (n - w i)) else 0 := by
  by_cases hi : w i ≤ n <;> simp [shiftedSymbol, hi]
  rfl

@[simp]
theorem shiftedSymbol_eq_zero_iff (x : F.shiftedPi w n) :
    F.shiftedSymbol w n x = 0 ↔ x.val ∈ F.shiftedPi w (n + 1) := by
  rw [funext_iff, mem_shiftedPi]
  refine forall_congr' fun i => ?_
  by_cases hi : w i ≤ n
  · simp [shiftedSymbol_apply, hi, show n + 1 - w i = n - w i + 1 by omega]
  · simp [shiftedSymbol_apply, hi, Nat.sub_eq_zero_of_le (show n + 1 ≤ w i by omega)]

/-- Two symbols agree exactly when their representatives agree modulo the next step. -/
theorem shiftedSymbol_eq_iff (x y : F.shiftedPi w n) :
    F.shiftedSymbol w n x = F.shiftedSymbol w n y ↔ x.val - y.val ∈ F.shiftedPi w (n + 1) := by
  rw [← sub_eq_zero, ← map_sub, shiftedSymbol_eq_zero_iff, Submodule.coe_sub]

/-- Multiplication of a shifted symbol by a scalar symbol adds their degrees. -/
theorem shiftedSymbol_smul (a : F.ideal m) (x : F.shiftedPi w n) :
    F.shiftedSymbol w (m + n) ⟨a.val • x.val, smul_mem_shiftedPi a.property x.property⟩ =
      DirectSum.of F.GradedPiece m (a : F.GradedPiece m) • F.shiftedSymbol w n x := by
  ext i : 1
  rw [Pi.smul_apply, smul_eq_mul, shiftedSymbol_apply, shiftedSymbol_apply]
  by_cases hi : w i ≤ n
  · rw [ite_eq_left hi, ite_eq_left (by omega), of_mk_mul_of_mk]
    exact of_mk_eq_of_mk (by omega) _ _ _
  · rw [ite_eq_right hi, mul_zero]
    split
    · rw [of_mk_eq_zero_iff]
      exact F.antitone (by omega) (F.mul_mem a.property ((F.mem_shiftedPi w).1 x.property i))
    · rfl

/-- Project coordinate `i` of the product onto degree `n - w i`, taking zero if `n < w i`.
For finite `ι` this is the degree-`n` projection of the shifted graded free module. -/
noncomputable def shiftedComponent (F : AlgFiltration A) (w : ι → ℕ) (n : ℕ) :
    (ι → F.AssociatedGraded) →+ (ι → F.AssociatedGraded) :=
  AddMonoidHom.piMap fun i => if w i ≤ n then
    (DirectSum.of F.GradedPiece (n - w i)).comp (DFinsupp.evalAddMonoidHom (n - w i))
  else 0

theorem shiftedComponent_apply (z : ι → F.AssociatedGraded) (i : ι) :
    F.shiftedComponent w n z i =
      if w i ≤ n then DirectSum.of F.GradedPiece (n - w i) (z i (n - w i)) else 0 := by
  by_cases hi : w i ≤ n <;> simp [shiftedComponent, hi]
  rfl

/-- A shifted symbol is concentrated in its defining degree. -/
theorem shiftedComponent_shiftedSymbol (x : F.shiftedPi w m) :
    F.shiftedComponent w n (F.shiftedSymbol w m x) =
      if m = n then F.shiftedSymbol w m x else 0 := by
  ext i : 1
  by_cases h : m = n
  · subst m
    simp [shiftedComponent_apply, shiftedSymbol_apply, apply_ite]
    split <;> simp
  · simp only [shiftedComponent_apply, ite_eq_right h, Pi.zero_apply,
      shiftedSymbol_apply]
    split_ifs with hi hj
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero]
    · simp
    · rfl

@[simp]
theorem shiftedComponent_shiftedSymbol_self (x : F.shiftedPi w n) :
    F.shiftedComponent w n (F.shiftedSymbol w n x) = F.shiftedSymbol w n x := by
  rw [shiftedComponent_shiftedSymbol, ite_eq_left rfl]

variable {κ : Type*} {d : κ → ℕ}

private theorem shiftedSymbol_congr (e : m = n) (v : ι → A)
    (hm : v ∈ F.shiftedPi w m) {hn : v ∈ F.shiftedPi w n} :
    F.shiftedSymbol w m ⟨v, hm⟩ = F.shiftedSymbol w n ⟨v, hn⟩ := by
  subst n
  rfl

/-- One term in the matrix action on symbols, including the case where the
source coordinate has weight above the symbol degree. -/
theorem shiftedSymbol_coord_smul (x : F.shiftedPi d n) (j : κ)
    (y : F.shiftedPi w (d j)) :
    ∃ h : x.val j • y.val ∈ F.shiftedPi w n,
      F.shiftedSymbol w n ⟨x.val j • y.val, h⟩ =
        F.shiftedSymbol d n x j • F.shiftedSymbol w (d j) y := by
  let a : F.ideal (n - d j) := ⟨_, (F.mem_shiftedPi d).1 x.property j⟩
  have h := smul_mem_shiftedPi a.property y.property
  refine ⟨F.shiftedPi_antitone w (by omega) h, ?_⟩
  rw [shiftedSymbol_apply]
  split
  next hj =>
    rw [← shiftedSymbol_congr (Nat.sub_add_cancel hj) _ h]
    exact shiftedSymbol_smul a y
  next hj =>
    rw [zero_smul, shiftedSymbol_eq_zero_iff]
    exact F.shiftedPi_antitone w (by omega) h

section LinearCombinations

/-- Every component of a tuple over the graded ring has a simultaneous lift in the
corresponding step of the shifted filtration. -/
theorem exists_shiftedSymbol_eq_shiftedComponent (w : ι → ℕ) (n : ℕ)
    (z : ι → F.AssociatedGraded) :
    ∃ x : F.shiftedPi w n, F.shiftedSymbol w n x = F.shiftedComponent w n z := by
  choose a ha using fun i => QuotientAddGroup.mk'_surjective _ (z i (n - w i))
  refine ⟨⟨fun i => (a i).val, (F.mem_shiftedPi w).2 fun i => (a i).property⟩, ?_⟩
  ext i : 1
  rw [shiftedSymbol_apply, shiftedComponent_apply, ← ha i, QuotientAddGroup.mk'_apply]

/-- A tuple over the graded ring is a finite sum of its shifted components. -/
theorem exists_sum_shiftedComponent_eq [Finite ι] (w : ι → ℕ) (z : ι → F.AssociatedGraded) :
    ∃ s : Finset ℕ, ∑ n ∈ s, F.shiftedComponent w n z = z := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.biUnion fun i => (z i).support.image (· + w i), ?_⟩
  ext i k
  rw [Finset.sum_apply, DirectSum.sum_apply, Finset.sum_eq_single (k + w i)]
  · rw [shiftedComponent_apply, ite_eq_left (by omega), Nat.add_sub_cancel, DirectSum.of_eq_same]
  · intro n _ hn
    rw [shiftedComponent_apply]
    split
    · exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    · rw [DirectSum.zero_apply]
  · intro h
    have hz : z i k = 0 := by
      by_contra hne
      exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨k, DFinsupp.mem_support_iff.mpr hne, rfl⟩⟩)
    rw [shiftedComponent_apply, ite_eq_left (by omega), Nat.add_sub_cancel,
      DirectSum.of_eq_same, hz]

variable [Fintype κ]

/-- A matrix whose basis images have the prescribed filtration orders acts on symbols
by the matrix of symbols of the basis images. -/
theorem shiftedSymbol_linearCombination {n : ℕ} (g : ∀ j, F.shiftedPi w (d j))
    (x : F.shiftedPi d n) :
    ∃ h : Fintype.linearCombination A (fun j => (g j).val) x.val ∈ F.shiftedPi w n,
      F.shiftedSymbol w n ⟨_, h⟩ =
        Fintype.linearCombination F.AssociatedGraded
          (fun j => F.shiftedSymbol w (d j) (g j)) (F.shiftedSymbol d n x) := by
  choose h e using fun j => shiftedSymbol_coord_smul x j (g j)
  simp only [Fintype.linearCombination_apply]
  refine ⟨Submodule.sum_mem _ fun j _ => h j, ?_⟩
  rw [← Finset.sum_congr rfl (fun j _ => e j), ← map_sum]
  exact congrArg _ (Subtype.ext (by simp))

/-- The matrix of symbols preserves the shifted grading. -/
theorem shiftedComponent_linearCombination (g : ∀ j, F.shiftedPi w (d j)) (n : ℕ)
    (z : κ → F.AssociatedGraded) :
    let L := Fintype.linearCombination F.AssociatedGraded
      fun j => F.shiftedSymbol w (d j) (g j)
    F.shiftedComponent w n (L z) = L (F.shiftedComponent d n z) := by
  intro L
  obtain ⟨s, hs⟩ := exists_sum_shiftedComponent_eq d z
  rw [← hs]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨x, hx⟩ := exists_shiftedSymbol_eq_shiftedComponent d m z
  obtain ⟨h, e⟩ := shiftedSymbol_linearCombination g x
  rw [← hx, shiftedComponent_shiftedSymbol]
  unfold L
  rw [← e, shiftedComponent_shiftedSymbol]
  split <;> simp [e]

end LinearCombinations

private theorem exists_part_of_mem_span [Fintype κ] (n : ℕ) (g : ∀ j, F.shiftedPi w (d j))
    {z : ι → F.AssociatedGraded}
    (hz : z ∈ Submodule.span F.AssociatedGraded
      (Set.range fun j => F.shiftedSymbol w (d j) (g j))) :
    ∃ a ∈ F.shiftedPi d n, ∃ h : (∑ j, a j • (g j).val) ∈ F.shiftedPi w n,
      F.shiftedComponent w n z = F.shiftedSymbol w n ⟨∑ j, a j • (g j).val, h⟩ := by
  rw [← Fintype.range_linearCombination] at hz
  obtain ⟨c, rfl⟩ := hz
  obtain ⟨x, hx⟩ := exists_shiftedSymbol_eq_shiftedComponent d n c
  obtain ⟨h, e⟩ := shiftedSymbol_linearCombination g x
  rw [hx, ← shiftedComponent_linearCombination] at e
  simp only [Fintype.linearCombination_apply] at h e ⊢
  exact ⟨x.val, x.property, h, e.symm⟩

variable (F w) in
/-- The initial submodule of `K`, spanned over the graded ring by all symbols from `K`. -/
def initialSubmodule (K : Submodule A (ι → A)) : Submodule F.AssociatedGraded
    (ι → F.AssociatedGraded) :=
  Submodule.span F.AssociatedGraded {z | ∃ n, ∃ x : F.shiftedPi w n,
    x.val ∈ K ∧ z = F.shiftedSymbol w n x}

theorem initialSubmodule_def (F : AlgFiltration A) (w : ι → ℕ) (K : Submodule A (ι → A)) :
    F.initialSubmodule w K = Submodule.span F.AssociatedGraded
      {z | ∃ n, ∃ x : F.shiftedPi w n, x.val ∈ K ∧ z = F.shiftedSymbol w n x} := (rfl)

variable {K : Submodule A (ι → A)}

theorem shiftedSymbol_mem_initialSubmodule {x : F.shiftedPi w n} (hx : x.val ∈ K) :
    F.shiftedSymbol w n x ∈ F.initialSubmodule w K :=
  Submodule.subset_span ⟨n, x, hx, rfl⟩

/-- To bound the initial submodule it suffices to test symbols in each degree. -/
theorem initialSubmodule_le_iff {P : Submodule F.AssociatedGraded (ι → F.AssociatedGraded)} :
    F.initialSubmodule w K ≤ P ↔
      ∀ n, ∀ x : F.shiftedPi w n, x.val ∈ K → F.shiftedSymbol w n x ∈ P := by
  refine ⟨fun h _ _ hx => h (shiftedSymbol_mem_initialSubmodule hx), fun h => ?_⟩
  apply Submodule.span_le.2
  rintro _ ⟨n, x, hx, rfl⟩
  exact h n x hx

/-- Passing to initial submodules preserves inclusions. -/
theorem initialSubmodule_monotone (F : AlgFiltration A) (w : ι → ℕ) :
    Monotone (F.initialSubmodule w) :=
  fun _ _ h => initialSubmodule_le_iff.mpr fun _ _ hx => shiftedSymbol_mem_initialSubmodule (h hx)

private theorem exists_range_shiftedSymbol {s : Finset (ι → F.AssociatedGraded)}
    (hs : (s : Set (ι → F.AssociatedGraded)) ⊆
      {z | ∃ n, ∃ x : F.shiftedPi w n, x.val ∈ K ∧ z = F.shiftedSymbol w n x}) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (g : ∀ j, F.shiftedPi w (d j)),
      (∀ j, (g j).val ∈ K) ∧ (s : Set (ι → F.AssociatedGraded)) =
        Set.range fun j => F.shiftedSymbol w (d j) (g j) := by
  obtain ⟨k, f, -, hf⟩ := s.finite_toSet.fin_param
  rw [← hf] at hs
  choose d g hg e using fun j => hs (Set.mem_range_self (f := f) j)
  exact ⟨k, d, g, hg, hf.symm.trans (congrArg Set.range (funext e))⟩

/-- A finitely generated initial submodule admits generators that are symbols from `K`.
The degrees are retained for the shifts of the next free module. -/
theorem exists_span_shiftedSymbol (hfg : (F.initialSubmodule w K).FG) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (g : ∀ j, F.shiftedPi w (d j)),
      (∀ j, (g j).val ∈ K) ∧ F.initialSubmodule w K =
        Submodule.span F.AssociatedGraded (Set.range fun j => F.shiftedSymbol w (d j) (g j)) := by
  let S := {z | ∃ n, ∃ x : F.shiftedPi w n, x.val ∈ K ∧ z = F.shiftedSymbol w n x}
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  obtain ⟨k, d, g, hg, ht⟩ := exists_range_shiftedSymbol hs
  exact ⟨k, d, g, hg, he.trans (congrArg _ ht)⟩

/-- Each shifted component of an element of the initial submodule lifts to an element
of `K` in the corresponding filtration step. -/
theorem exists_shiftedSymbol_of_mem_initialSubmodule (n : ℕ)
    {z : ι → F.AssociatedGraded} (hz : z ∈ F.initialSubmodule w K) :
    ∃ y : F.shiftedPi w n, y.val ∈ K ∧ F.shiftedComponent w n z = F.shiftedSymbol w n y := by
  obtain ⟨s, hs, he⟩ := Submodule.mem_span_finite_of_mem_span hz
  obtain ⟨k, _, g, hg, ht⟩ := exists_range_shiftedSymbol hs
  rw [ht] at he
  obtain ⟨a, -, h, ha⟩ := exists_part_of_mem_span n g he
  exact ⟨⟨_, h⟩, K.sum_smul_mem (t := Finset.univ) a (fun j _ => hg j), ha⟩

/-- The symbol criterion for membership in the initial submodule. In each degree every
homogeneous relation already comes from a single element of the filtered submodule. -/
@[simp]
theorem shiftedSymbol_mem_initialSubmodule_iff (x : F.shiftedPi w n) :
    F.shiftedSymbol w n x ∈ F.initialSubmodule w K ↔
      x.val ∈ K ⊔ F.shiftedPi w (n + 1) := by
  constructor
  · intro hx
    obtain ⟨y, hy, ha⟩ := exists_shiftedSymbol_of_mem_initialSubmodule n hx
    rw [shiftedComponent_shiftedSymbol_self] at ha
    have hm := (shiftedSymbol_eq_iff x y).1 ha
    exact Submodule.mem_sup.2 ⟨_, hy, _, hm, add_sub_cancel ..⟩
  · intro hx
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.1 hx
    have hy' : y ∈ F.shiftedPi w n := by
      rw [eq_sub_of_add_eq he]
      exact sub_mem x.property (F.shiftedPi_antitone w n.le_succ hz)
    have h := (shiftedSymbol_eq_iff x ⟨y, hy'⟩).2 (by simpa [← he] using hz)
    rw [h]
    exact shiftedSymbol_mem_initialSubmodule hy

/-- Strict lifting for a complete separated ring filtration. If `g` is a finite family in
`K` whose symbols generate the initial submodule, its linear combinations with coefficients
of the prescribed orders exhaust each filtration step of the closure of `K`. -/
theorem map_linearCombination_eq_inf_iInf_sup [Fintype κ] (hF : IsCompleteFiltration F.ideal)
    (g : ∀ j, F.shiftedPi w (d j)) (hg : ∀ j, (g j).val ∈ K)
    (hs : F.initialSubmodule w K ≤ Submodule.span F.AssociatedGraded
      (Set.range fun j => F.shiftedSymbol w (d j) (g j))) (n : ℕ) :
    (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
      F.shiftedPi w n ⊓ ⨅ k, K ⊔ F.shiftedPi w k := by
  let L := Fintype.linearCombination A fun j => (g j).val
  let C := ⨅ k, K ⊔ F.shiftedPi w k
  have hK : K ≤ C := le_iInf fun _ => le_sup_left
  have hL (k : ℕ) : F.shiftedPi d k ≤ (F.shiftedPi w k ⊓ C).comap L := by
    intro a ha
    rw [Submodule.mem_comap, Submodule.mem_inf, Fintype.linearCombination_apply]
    refine ⟨Submodule.sum_mem _ fun j _ => ?_,
      hK (K.sum_smul_mem a fun j _ => hg j)⟩
    exact F.shiftedPi_antitone w (by omega)
      (smul_mem_shiftedPi ((F.mem_shiftedPi d).1 ha j) (g j).property)
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (hL n)) ?_
  have hsep := F.isCompleteFiltration_shiftedPi w hF
  have hsurj := ((F.isCompleteFiltration_shiftedPi d hF).comp_add_right n).surjOn
    (G := fun i => F.shiftedPi w (i + n) ⊓ C)
    (fun y hy => (hsep.comp_add_right n).eq_zero_of_forall_mem y fun i => (hy i).1)
    L (fun i => hL (i + n)) (by
      intro i z hz
      have hz' := (shiftedSymbol_mem_initialSubmodule_iff (K := K) ⟨z, hz.1⟩).2
        ((Submodule.mem_iInf _).1 hz.2 (i + n + 1))
      obtain ⟨a, ha, h, e⟩ := exists_part_of_mem_span (i + n) g (hs hz')
      rw [shiftedComponent_shiftedSymbol_self] at e
      refine ⟨a, ha, ?_, sub_mem hz.2 (hL _ ha).2⟩
      rw [Nat.succ_add, Fintype.linearCombination_apply]
      exact (shiftedSymbol_eq_iff ⟨z, hz.1⟩ ⟨_, h⟩).1 e)
  rw [zero_add] at hsurj
  exact fun _ hx => hsurj hx

/-- For a complete separated ring filtration, a submodule with finitely generated initial
submodule is closed. -/
theorem iInf_sup_shiftedPi_eq (hF : IsCompleteFiltration F.ideal)
    (hfg : (F.initialSubmodule w K).FG) :
    (⨅ n, K ⊔ F.shiftedPi w n) = K := by
  obtain ⟨_, _, g, hg, hs⟩ := exists_span_shiftedSymbol hfg
  have h := map_linearCombination_eq_inf_iInf_sup hF g hg hs.le 0
  rw [shiftedPi_zero, shiftedPi_zero, top_inf_eq, Submodule.map_top,
    Fintype.range_linearCombination] at h
  exact le_antisymm (h ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hg))
    (le_iInf fun _ => le_sup_left)

/-- For a complete separated ring filtration, finite generation of the initial submodule
gives a single finite family presenting every filtration step of `K` with the prescribed
shifts, whose symbols generate the initial submodule. -/
theorem exists_strict_generators_of_fg (hF : IsCompleteFiltration F.ideal)
    (hfg : (F.initialSubmodule w K).FG) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (g : ∀ j, F.shiftedPi w (d j)),
      F.initialSubmodule w K =
        Submodule.span F.AssociatedGraded (Set.range fun j => F.shiftedSymbol w (d j) (g j)) ∧
      ∀ n, (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
        F.shiftedPi w n ⊓ K := by
  obtain ⟨k, d, g, hg, hs⟩ := exists_span_shiftedSymbol hfg
  refine ⟨k, d, g, hs, fun n => ?_⟩
  rw [map_linearCombination_eq_inf_iInf_sup hF g hg hs.le, iInf_sup_shiftedPi_eq hF hfg]

/-- **Strict generators for a submodule of a finite shifted free module.** For a complete
separated ring filtration with left noetherian graded ring, a single finite
family presents all filtration steps of `K` with the corresponding shifts.
Its symbols generate the initial submodule. -/
theorem exists_strict_generators [Finite ι] [IsNoetherianRing F.AssociatedGraded]
    (hF : IsCompleteFiltration F.ideal) (w : ι → ℕ) (K : Submodule A (ι → A)) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (g : ∀ j, F.shiftedPi w (d j)),
      F.initialSubmodule w K =
        Submodule.span F.AssociatedGraded (Set.range fun j => F.shiftedSymbol w (d j) (g j)) ∧
      ∀ n, (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
        F.shiftedPi w n ⊓ K := by
  exact exists_strict_generators_of_fg hF (IsNoetherian.noetherian _)

/-- Multiplication by a homogeneous scalar shifts the component degree by its degree. -/
theorem shiftedComponent_smul (a : F.GradedPiece m) (z : ι → F.AssociatedGraded) :
    F.shiftedComponent w (m + n) (DirectSum.of F.GradedPiece m a • z) =
      DirectSum.of F.GradedPiece m a • F.shiftedComponent w n z := by
  ext i : 1
  simp only [shiftedComponent_apply, Pi.smul_apply, smul_eq_mul]
  generalize z i = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv =>
    split_ifs at * <;> simp only [mul_add, DirectSum.add_apply, map_add, mul_zero] <;>
      simpa only [mul_zero, add_zero] using congrArg₂ (· + ·) hu hv
  | of k y =>
    rw [DirectSum.of_mul_of]
    by_cases h : w i ≤ n
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      by_cases hk : n - w i = k
      · subst k
        rw [show m + n - w i = m + (n - w i) by omega, DirectSum.of_eq_same,
          DirectSum.of_eq_same, DirectSum.of_mul_of]
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ hk,
          map_zero, map_zero, mul_zero]
    · rw [ite_eq_right h, mul_zero]
      split
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero]
      · rfl

private theorem symbol_coordinate_smul (x : F.shiftedPi w n) (i : ι)
    (y : F.shiftedPi w (w i)) (z : ι → F.AssociatedGraded)
    (hz : F.shiftedComponent w (w i) z = F.shiftedSymbol w (w i) y) :
    ∃ h : x.val i • y.val ∈ F.shiftedPi w n,
      F.shiftedComponent w n (F.shiftedSymbol w n x i • z) =
        F.shiftedSymbol w n ⟨x.val i • y.val, h⟩ := by
  obtain ⟨h, e⟩ := shiftedSymbol_coord_smul x i y
  refine ⟨h, ?_⟩
  rw [e, shiftedSymbol_apply]
  split
  next hi =>
    have he := shiftedComponent_smul (w := w) (n := w i)
      ((⟨_, (F.mem_shiftedPi w).1 x.property i⟩ : F.ideal (n - w i)) : F.GradedPiece (n - w i)) z
    rw [hz, Nat.sub_add_cancel hi] at he
    exact he
  next => simp

private theorem exists_approx_proj [Finite ι]
    (p : Module.End F.AssociatedGraded (ι → F.AssociatedGraded))
    (hp : LinearMap.IsProj (F.initialSubmodule w K) p) :
    ∃ r : (ι → A) →ₗ[A] K, ∀ n, ∀ x : K, x.val ∈ F.shiftedPi w n →
      (r x.val).val - x.val ∈ F.shiftedPi w (n + 1) := by
  classical
  let b (i : ι) := Pi.single (M := fun _ => F.AssociatedGraded) i 1
  let := Fintype.ofFinite ι
  -- Keep the component of the projection matching the weight of each basis vector.
  choose v hv e using fun i => exists_shiftedSymbol_of_mem_initialSubmodule (w i) (hp.map_mem (b i))
  let y (i : ι) : K := ⟨(v i).val, hv i⟩
  refine ⟨Fintype.linearCombination A y, fun n x hx => ?_⟩
  let u : F.shiftedPi w n := ⟨x.val, hx⟩
  choose hy he using fun i => symbol_coordinate_smul u i (v i) (p (b i)) (e i)
  -- On a relation, the degree-n component of its projection is its original symbol.
  have eq := congrArg (F.shiftedComponent w n) (hp.map_id _ (shiftedSymbol_mem_initialSubmodule
    (x := u) x.property))
  rw [shiftedComponent_shiftedSymbol_self] at eq
  rw [congrArg p (pi_eq_sum_univ' (F.shiftedSymbol w n u))] at eq
  simp only [map_sum, map_smul] at eq
  rw [Finset.sum_congr rfl (fun i _ => he i), ← map_sum] at eq
  have hm := (shiftedSymbol_eq_iff (∑ i, ⟨_, hy i⟩ : F.shiftedPi w n) u).1 eq
  simpa only [Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    using hm

/-- **Projectivity lifts from the graded presentation.** For a complete separated ring
filtration and a submodule of a finite shifted free module,
projectivity of the free graded module modulo the initial submodule
implies projectivity of the original quotient. The graded hypothesis concerns ordinary
modules, so no choice of a homogeneous splitting is required. -/
theorem projective_quotient_of_projective_quotient_initialSubmodule [Finite ι]
    (hF : IsCompleteFiltration F.ideal)
    (w : ι → ℕ) (K : Submodule A (ι → A))
    [Module.Projective F.AssociatedGraded ((ι → F.AssociatedGraded) ⧸ F.initialSubmodule w K)] :
    Module.Projective A ((ι → A) ⧸ K) := by
  obtain ⟨Q, hQ⟩ := (F.initialSubmodule w K).isComplemented_of_projective_quotient
  have hfg := Submodule.CoFG.fg_of_isCompl hQ.symm Submodule.CoFG.of_finite
  obtain ⟨r, hr⟩ := exists_approx_proj ((F.initialSubmodule w K).projection Q hQ)
    ⟨Submodule.projection_apply_mem hQ, fun _ => Submodule.projection_apply_of_mem_left hQ⟩
  -- The restriction to the kernel acts as the identity on each graded piece.
  let T := r.comp K.subtype
  have hc := (F.isCompleteFiltration_shiftedPi w hF).comap_subtype
    (iInf_sup_shiftedPi_eq hF hfg)
  have hb : Function.Bijective T := by
    have h := hc.bijOn_of_unit_scalar T (fun _ => 1) fun n x hx => by
      rw [Units.val_one, one_smul]
      exact hr n x hx
    simpa only [shiftedPi_zero, Submodule.comap_top, Submodule.top_coe, Set.bijOn_univ] using h
  let e := LinearEquiv.ofBijective T hb
  exact Module.Projective.quotient_of_isCompl
    (LinearMap.isCompl_of_proj (f := e.symm.toLinearMap.comp r) fun x => e.symm_apply_apply x)

section Relations

variable [Fintype κ]

/-- Taking symbols can create new relations, but preserves all actual relations. -/
theorem initialSubmodule_ker_le_ker_linearCombination_shiftedSymbol
    (g : ∀ j, F.shiftedPi w (d j)) :
    F.initialSubmodule d (LinearMap.ker (Fintype.linearCombination A fun j => (g j).val)) ≤
      LinearMap.ker (Fintype.linearCombination F.AssociatedGraded
        fun j => F.shiftedSymbol w (d j) (g j)) := by
  refine initialSubmodule_le_iff.mpr fun n x hx => ?_
  obtain ⟨h, e⟩ := shiftedSymbol_linearCombination g x
  rw [LinearMap.mem_ker, ← e, shiftedSymbol_eq_zero_iff]
  simp only [LinearMap.mem_ker.mp hx, zero_mem]

/-- For a strict map of shifted free modules, every graded relation on the symbols
of the basis images is generated by symbols of actual relations. -/
theorem ker_linearCombination_shiftedSymbol (g : ∀ j, F.shiftedPi w (d j))
    (hs : ∀ n, (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
      F.shiftedPi w n ⊓ LinearMap.range (Fintype.linearCombination A fun j => (g j).val)) :
    LinearMap.ker (Fintype.linearCombination F.AssociatedGraded
      fun j => F.shiftedSymbol w (d j) (g j)) =
        F.initialSubmodule d (LinearMap.ker (Fintype.linearCombination A fun j => (g j).val)) := by
  let f := Fintype.linearCombination A fun j => (g j).val
  refine le_antisymm ?_ (initialSubmodule_ker_le_ker_linearCombination_shiftedSymbol g)
  · intro z hz
    rw [LinearMap.mem_ker] at hz
    obtain ⟨s, he⟩ := exists_sum_shiftedComponent_eq d z
    rw [← he]
    refine Submodule.sum_mem _ fun n _ => ?_
    obtain ⟨x, hx⟩ := exists_shiftedSymbol_eq_shiftedComponent d n z
    obtain ⟨h, e⟩ := shiftedSymbol_linearCombination g x
    rw [hx, ← shiftedComponent_linearCombination, hz, map_zero] at e
    -- Strictness corrects the lift without changing its symbol.
    have hm : f x.val ∈ (F.shiftedPi d (n + 1)).map f := by
      rw [hs]
      exact ⟨(shiftedSymbol_eq_zero_iff _).mp e, LinearMap.mem_range_self _ _⟩
    rw [← hx, shiftedSymbol_mem_initialSubmodule_iff, sup_comm, ← Submodule.comap_map_eq,
      Submodule.mem_comap]
    exact hm

/-- If all graded relations lift, the map is strict. Raising the order of a preimage
to any prescribed finite order needs no completeness. -/
theorem map_shiftedPi_eq_inf_range_of_ker_le (g : ∀ j, F.shiftedPi w (d j))
    (hk : LinearMap.ker (Fintype.linearCombination F.AssociatedGraded
      fun j => F.shiftedSymbol w (d j) (g j)) ≤
        F.initialSubmodule d (LinearMap.ker (Fintype.linearCombination A fun j => (g j).val)))
    (n : ℕ) :
    (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
      F.shiftedPi w n ⊓ LinearMap.range (Fintype.linearCombination A fun j => (g j).val) := by
  let f := Fintype.linearCombination A fun j => (g j).val
  refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.mpr fun x hx =>
    (shiftedSymbol_linearCombination g ⟨x, hx⟩).choose) LinearMap.map_le_range) ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rintro y ⟨hy, hr⟩
    obtain ⟨x, hx, rfl⟩ := ih ⟨F.shiftedPi_antitone w n.le_succ hy, hr⟩
    obtain ⟨h, e⟩ := shiftedSymbol_linearCombination g (⟨x, hx⟩ : F.shiftedPi d n)
    have hm : F.shiftedSymbol d n ⟨x, hx⟩ ∈ F.initialSubmodule d (LinearMap.ker f) := by
      apply hk
      rw [LinearMap.mem_ker, ← e, shiftedSymbol_eq_zero_iff]
      exact hy
    rw [shiftedSymbol_mem_initialSubmodule_iff, sup_comm, ← Submodule.comap_map_eq,
      Submodule.mem_comap] at hm
    exact hm

/-- The range of the symbol matrix is contained in the initial submodule of the image. -/
theorem range_linearCombination_shiftedSymbol_le (g : ∀ j, F.shiftedPi w (d j)) :
    LinearMap.range (Fintype.linearCombination F.AssociatedGraded
      fun j => F.shiftedSymbol w (d j) (g j)) ≤
      F.initialSubmodule w (LinearMap.range (Fintype.linearCombination A fun j => (g j).val)) := by
  rw [Fintype.range_linearCombination]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j =>
    shiftedSymbol_mem_initialSubmodule
      (Fintype.mem_range_linearCombination A (fun j => (g j).val) j))

/-- A strict map has image generated on the graded side by the symbols of its columns. -/
theorem range_linearCombination_shiftedSymbol (g : ∀ j, F.shiftedPi w (d j))
    (hs : ∀ n, (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
      F.shiftedPi w n ⊓ LinearMap.range (Fintype.linearCombination A fun j => (g j).val)) :
    LinearMap.range (Fintype.linearCombination F.AssociatedGraded
      fun j => F.shiftedSymbol w (d j) (g j)) =
      F.initialSubmodule w (LinearMap.range (Fintype.linearCombination A fun j => (g j).val)) := by
  refine le_antisymm (range_linearCombination_shiftedSymbol_le g)
    (initialSubmodule_le_iff.mpr fun n x hx => ?_)
  obtain ⟨a, ha, he⟩ := (hs n).ge ⟨x.property, hx⟩
  obtain ⟨h, e⟩ := shiftedSymbol_linearCombination g (⟨a, ha⟩ : F.shiftedPi d n)
  exact ⟨_, e.symm.trans (congrArg _ (Subtype.ext he))⟩

variable {τ : Type*} [Fintype τ] {b : τ → ℕ}

/-- A complex of shifted free modules over a complete separated filtered ring is exact
on symbols precisely when it is exact in the middle and both maps are strict.
In particular, to lift vanishing of cohomology from a graded complex one need not assume
strictness of the differentials of the original complex. -/
theorem exact_linearCombination_shiftedSymbol_iff (hF : IsCompleteFiltration F.ideal)
    (f : ∀ i, F.shiftedPi d (b i)) (g : ∀ j, F.shiftedPi w (d j))
    (h : LinearMap.range (Fintype.linearCombination A fun i => (f i).val) ≤
      LinearMap.ker (Fintype.linearCombination A fun j => (g j).val)) :
    Function.Exact
      (Fintype.linearCombination F.AssociatedGraded fun i => F.shiftedSymbol d (b i) (f i))
      (Fintype.linearCombination F.AssociatedGraded fun j => F.shiftedSymbol w (d j) (g j)) ↔
    Function.Exact (Fintype.linearCombination A fun i => (f i).val)
      (Fintype.linearCombination A fun j => (g j).val) ∧
    (∀ n, (F.shiftedPi b n).map (Fintype.linearCombination A fun i => (f i).val) =
      F.shiftedPi d n ⊓ LinearMap.range (Fintype.linearCombination A fun i => (f i).val)) ∧
    (∀ n, (F.shiftedPi d n).map (Fintype.linearCombination A fun j => (g j).val) =
      F.shiftedPi w n ⊓ LinearMap.range (Fintype.linearCombination A fun j => (g j).val)) := by
  rw [LinearMap.exact_iff, LinearMap.exact_iff]
  constructor
  · intro he
    let K := LinearMap.ker (Fintype.linearCombination A fun j => (g j).val)
    have hs := (initialSubmodule_ker_le_ker_linearCombination_shiftedSymbol g).trans he.le
    have hk := he.le.trans ((range_linearCombination_shiftedSymbol_le f).trans
      (F.initialSubmodule_monotone d h))
    rw [Fintype.range_linearCombination] at hs
    have hf : ∀ i, (f i).val ∈ K := fun i =>
      h (Fintype.mem_range_linearCombination A (fun i => (f i).val) i)
    have lift := map_linearCombination_eq_inf_iInf_sup hF f hf hs
    have hK : K ≤ ⨅ n, K ⊔ F.shiftedPi d n := le_iInf fun _ => le_sup_left
    have hr := lift 0
    rw [shiftedPi_zero, shiftedPi_zero, Submodule.map_top, top_inf_eq] at hr
    have eq := le_antisymm (hK.trans hr.ge) h
    refine ⟨eq, fun n => ?_, map_shiftedPi_eq_inf_range_of_ker_le g hk⟩
    rw [lift, hr]
  · rintro ⟨he, hf, hg⟩
    rw [ker_linearCombination_shiftedSymbol g hg, range_linearCombination_shiftedSymbol f hf, he]

end Relations

/-- The initial submodule of the whole finite shifted free module is the whole graded module. -/
@[simp]
theorem initialSubmodule_top [Finite ι] :
    F.initialSubmodule w ⊤ = ⊤ := by
  refine top_unique fun z _ => ?_
  obtain ⟨s, hs⟩ := exists_sum_shiftedComponent_eq w z
  rw [← hs]
  refine Submodule.sum_mem _ fun n _ => ?_
  obtain ⟨x, hx⟩ := exists_shiftedSymbol_eq_shiftedComponent w n z
  rw [← hx]
  exact shiftedSymbol_mem_initialSubmodule Submodule.mem_top

/-- A submodule of a finite shifted free module fills the module exactly when
its initial submodule does, provided the filtration is complete and separated. -/
@[simp]
theorem initialSubmodule_eq_top_iff [Finite ι] (hF : IsCompleteFiltration F.ideal) :
    F.initialSubmodule w K = ⊤ ↔ K = ⊤ := by
  constructor
  · intro h
    have hfg : (F.initialSubmodule w K).FG := h.symm ▸ Module.Finite.fg_top
    rw [← iInf_sup_shiftedPi_eq hF hfg]
    refine top_unique (le_iInf fun n => ?_)
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left fun x hx => ?_)
      rw [← shiftedSymbol_mem_initialSubmodule_iff (⟨x, hx⟩ : F.shiftedPi w n), h]
      exact Submodule.mem_top
  · rintro rfl
    exact initialSubmodule_top

end TauCeti.AlgFiltration
