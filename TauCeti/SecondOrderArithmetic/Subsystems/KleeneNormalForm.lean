/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.SetPrefix
import Mathlib.Algebra.Order.Ring.Canonical
import TauCeti.ModelTheory.Semantics

/-!
# Kleene normal form in models of recursive comprehension

A `Σ⁰₁` property of a set can be witnessed by a finite prefix of its characteristic sequence.
The test on the prefix is bounded and has no access to the original set. Both the test and
the bound on the bits it reads are uniform in the model and in the remaining parameters.

We use `BoundedFormula.boundExN` to give all leading witnesses a common bound. A second bound,
an arithmetic term, controls the queries in the resulting bounded matrix. At a bounded
universal quantifier we substitute the endpoint into this term, using monotonicity to cover
all smaller arguments. This works for nonstandard quantifier bounds as well.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §II.2.7.
-/

public section

universe u v w

open TauCeti.SecondOrderArithmetic
open FirstOrder.Language (Term)
open scoped FirstOrder TauCeti.SecondOrder

namespace TauCeti.SecondOrder.BoundedFormula

variable {α : Type u} {β : Type v} {n s : ℕ}

-- A bound for all queries below a bounded quantifier, independent of its bound variable.
private theorem exists_uniform_bound (t : L2.Term (α ⊕ Fin n)) (u : L2.Term (α ⊕ Fin (n + 1))) :
    ∃ b : L2.Term (α ⊕ Fin n), ∀ {N : Type w} [L2.Structure N] {M : Model N},
      M ⊨ basicAxioms → M ⊨ sigma0kInd 0 → ∀ (v : α → N) (xs : Fin n → N) (x : N),
      L2.le x (t.realize (Sum.elim v xs)) →
      L2.le (u.realize (Sum.elim v (Fin.snoc xs x))) (b.realize (Sum.elim v xs)) := by
  let σ : Fin (n + 1) → L2.Term (α ⊕ Fin n) := Fin.snoc (fun i => &i) t
  refine ⟨u.subst (Sum.elim (Term.var ∘ Sum.inl) σ), ?_⟩
  intro N _ M hB hI v xs x hx
  let := L2.commSemiring hB hI
  let := L2.linearOrder hB hI
  have := L2.canonicallyOrderedAdd hB hI
  let : L2.CompatibleArith N := L2.compatibleArithOfStructure (N := N)
  rw [Term.realize_subst, Term.realize_sumElim_var_inl, L2.le_iff]
  refine u.monotone_realize_l2 ?_
  rintro (a | i)
  · exact le_rfl
  · induction i using Fin.lastCases with
    | last => simpa [σ] using (L2.le_iff _ _).mp hx
    | cast i => simp [σ]

-- The innermost number variable is the code. Move it past the variable introduced
-- by a quantifier, leaving all parameters in place.
private def swapLast (φ : BoundedFormula L2 α β (n + 2) s) :
    BoundedFormula L2 α β (n + 2) s :=
  φ.substBoundN
    (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc)) (&(Fin.last (n + 1))))
      (&(Fin.last n).castSucc))

private theorem realize_swapLast {N : Type w} [L2.Structure N] {M : Model N}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    {x y : N} (φ : BoundedFormula L2 α β (n + 2) s) :
    (swapLast φ).Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs ↔
      φ.Realize M v (Fin.snoc (Fin.snoc xs y) x) V Xs := by
  simp only [swapLast, realize_substBoundN_snoc_snoc, Term.realize_var, Function.comp_apply,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]

-- A variable mapped to none is read from the code. Keeping the other variables
-- explicit allows induction over arbitrary set contexts.
private theorem exists_prefix_test_aux {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma00)
    {r : ℕ} (σ : Fin s → Option (Fin r)) :
    ∃ (u : L2.Term (α ⊕ Fin n)) (ψ : BoundedFormula L2 α β (n + 1) r), ψ.IsSigma00 ∧
      ∀ {N : Type w} [L2.Structure N] {M : Model N}, M ⊨ basicAxioms → M ⊨ sigma0kInd 0 →
      ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M)
        (Ys : Fin r → CodedSet M) (c m : N),
      (∀ i x, L2.lt x m → (x ∈ Xs i ↔ (σ i).elim (L2.SeqAt c x L2.one) (x ∈ Ys ·))) →
      L2.lt (u.realize (Sum.elim v xs)) m →
      (φ.Realize M v xs V Xs ↔ ψ.Realize M v (Fin.snoc xs c) V Ys) := by
  induction hφ with
  | falsum => exact ⟨0, ⊥, .falsum, by intros; simp⟩
  | @equal n _ t t' =>
    exact ⟨0, t.liftAt 1 n =' t'.liftAt 1 n, .equal _ _, by intros; simp⟩
  | @rel n _ _ R ts =>
    exact ⟨0, .rel R (fun i => (ts i).liftAt 1 n), .rel _ _, by intros; simp⟩
  | @mem n _ t X =>
    rcases X with a | i
    · exact ⟨0, .mem (t.liftAt 1 n) (.inl a), .mem _ _, by intros; simp⟩
    cases hi : σ i with
    | none =>
      refine ⟨t, L2.seqAtFormula (&(Fin.last n)) (t.liftAt 1 n) 1, by simp, ?_⟩
      intro N _ M hB hI v xs V Xs Ys c m ha ht
      simpa [hi, L2.realize_seqAtFormula hB hI] using ha i _ ht
    | some j =>
      refine ⟨t, .bdMem (t.liftAt 1 n) j, by simp, ?_⟩
      intro N _ M _ _ v xs V Xs Ys c m ha ht
      simpa [hi] using ha i _ ht
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨u, ψ, hψ, he⟩ := ih₁ σ
    obtain ⟨u', ψ', hψ', he'⟩ := ih₂ σ
    refine ⟨u + u', ψ ⟹ ψ', .imp hψ hψ', ?_⟩
    intro N _ M hB hI v xs V Xs Ys c m ha hu
    rw [L2.realize_add] at hu
    rw [realize_imp, realize_imp]
    exact imp_congr (he hB hI v xs V Xs Ys c m ha
      (L2.lt_of_le_of_lt hB hI (L2.le_add_right hB hI _ _) hu))
      (he' hB hI v xs V Xs Ys c m ha (L2.lt_of_le_of_lt hB hI (L2.le_add_left hB hI _ _) hu))
  | @allLtN n _ t _ _ ih =>
    obtain ⟨u, ψ, hψ, he⟩ := ih σ
    obtain ⟨b, hb⟩ := exists_uniform_bound.{u, w} t u
    refine ⟨b, L2.allLtN (t.liftAt 1 n) (swapLast ψ), .allLtN _ (hψ.substBoundN _), ?_⟩
    intro N _ M hB hI v xs V Xs Ys c m ha hu
    rw [L2.realize_allLtN, L2.realize_allLtN, Term.realize_liftAt_one_snoc]
    refine forall_congr' fun x => imp_congr_right fun hx => ?_
    rw [realize_swapLast]
    exact he hB hI v _ V Xs Ys c m ha
      (L2.lt_of_le_of_lt hB hI (hb hB hI v xs x (L2.le_of_lt hx)) hu)

/-- A bounded formula has a term bounding the indices it reads from its last set argument.
Above that bound, the indicated bits alone suffice to evaluate the formula by a bounded test
with a number argument in place of the set. -/
theorem IsSigma00.exists_prefix_test {φ : BoundedFormula L2 α β n (s + 1)} (hφ : φ.IsSigma00) :
    ∃ (u : L2.Term (α ⊕ Fin n)) (ψ : BoundedFormula L2 α β (n + 1) s), ψ.IsSigma00 ∧
      ∀ {N : Type w} [L2.Structure N] {M : Model N}, M ⊨ basicAxioms → M ⊨ sigma0kInd 0 →
      ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M)
        (X : CodedSet M) (c m : N),
      (∀ i, L2.lt i m → (L2.SeqAt c i L2.one ↔ i ∈ X)) →
      L2.lt (u.realize (Sum.elim v xs)) m →
      (φ.Realize M v xs V (Fin.snoc Xs X) ↔ ψ.Realize M v (Fin.snoc xs c) V Xs) := by
  obtain ⟨u, ψ, hψ, he⟩ := exists_prefix_test_aux.{u, v, w} hφ (Fin.snoc some none)
  refine ⟨u, ψ, hψ, ?_⟩
  intro N _ M hB hI v xs V Xs X c m hbits
  apply he hB hI
  intro i x hx
  induction i using Fin.lastCases with
  | last => simpa using (hbits x hx).symm
  | cast j => simp

-- Check that the sequence has an entry at b + u(b), so the prefix covers the
-- witness bound b as well as every query of the matrix at that bound.
private theorem exists_guarded_test (u : L2.Term (α ⊕ Fin (n + 1)))
    {ψ : BoundedFormula L2 α β (n + 2) s} (hψ : ψ.IsSigma00) :
    ∃ θ : BoundedFormula L2 α β (n + 1) s, θ.IsSigma00 ∧
      ∀ {N : Type w} [L2.Structure N] {M : Model N}, M ⊨ basicAxioms → M ⊨ sigma0kInd 0 →
      ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M)
        (c m : N), L2.IsSeqCode c m →
      (θ.Realize M v (Fin.snoc xs c) V Xs ↔
        ∃ b, L2.lt (L2.add b (u.realize (Sum.elim v (Fin.snoc xs b)))) m ∧
          ψ.Realize M v (Fin.snoc (Fin.snoc xs b) c) V Xs) := by
  let i := (&(Fin.last n) + u)
  let guard : BoundedFormula L2 α β (n + 2) s :=
    L2.exLtN (&(Fin.last (n + 1))) (L2.seqAtFormula (&(Fin.last (n + 1)).castSucc)
      ((i.liftAt 1 (n + 1)).liftAt 1 (n + 2)) (&(Fin.last (n + 2))))
  have hg : guard.IsSigma00 := by simp [guard]
  refine ⟨L2.exLtN (&(Fin.last n)) (swapLast (guard ⊓ ψ)),
    .exLtN _ ((hg.inf hψ).substBoundN _), ?_⟩
  intro N _ M hB hI v xs V Xs c m hc
  simp only [L2.realize_exLtN, realize_swapLast, realize_inf, guard, L2.realize_seqAtFormula hB hI,
    Term.realize_liftAt_one_snoc, i, L2.realize_add, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨b, -, ⟨j, -, hj⟩, h⟩
    exact ⟨b, hc.lt_of_seqAt hB hI hj, h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨j, hj, -⟩ := hc.existsUnique_seqAt hB hI hb
    exact ⟨b, L2.lt_of_le_of_lt hB hI (L2.le_add_right hB hI _ _) (hj.lt_left hB hI),
      ⟨j, hj.lt_right hB hI, hj⟩, h⟩

/-- **Formalized Kleene normal form**, with arbitrary parameters. A `Σ⁰₁` formula holds
exactly when some finite prefix of the last set argument passes a fixed bounded test.
Only basic arithmetic and `Σ⁰₁` induction are needed. -/
theorem IsArithLevel.exists_isSigma00_prefix_iff {φ : BoundedFormula L2 α β n (s + 1)}
    (hφ : φ.IsSigma0 1) :
    ∃ θ : BoundedFormula L2 α β (n + 1) s, θ.IsSigma00 ∧
      ∀ {N : Type w} [L2.Structure N] {M : Model N},
      M ⊨ basicAxioms → M ⊨ sigma0kInd 1 →
      ∀ (v : α → N) (xs : Fin n → N) (V : β → CodedSet M) (Xs : Fin s → CodedSet M)
        (X : CodedSet M),
      (φ.Realize M v xs V (Fin.snoc Xs X) ↔ ∃ m c : N, L2.IsBinarySeqCode c m ∧
        (∀ i, L2.lt i m → (L2.SeqAt c i L2.one ↔ i ∈ X)) ∧ θ.Realize M v (Fin.snoc xs c) V Xs) := by
  obtain ⟨u, ψ, hψ, he⟩ := IsSigma00.exists_prefix_test.{u, v, w} hφ.isSigma00_boundExN
  obtain ⟨θ, hθ, ht⟩ := exists_guarded_test.{u, v, w} u hψ
  refine ⟨θ, hθ, ?_⟩
  intro N _ M hB hI v xs V Xs X
  have hI0 := hI.mono (sigma0kInd_mono zero_le_one)
  rw [realize_iff_exists_boundExN hB hI0]
  constructor
  · rintro ⟨b, hb⟩
    let k := L2.add b (u.realize (Sum.elim v (Fin.snoc xs b)))
    obtain ⟨c, ⟨hc, hbits⟩, -⟩ := X.existsUnique_binaryPrefix hB hI (L2.add k L2.one)
    have hk := L2.lt_add_one hB k
    refine ⟨_, c, hc, hbits, (ht hB hI0 v xs V Xs _ _ hc.isSeqCode).mpr ⟨b, hk, ?_⟩⟩
    exact (he hB hI0 v _ V Xs X _ _ hbits
      (L2.lt_of_le_of_lt hB hI0 (L2.le_add_left hB hI0 _ _) hk)).mp hb
  · rintro ⟨m, c, hc, hbits, htest⟩
    obtain ⟨b, hbound, hb⟩ := (ht hB hI0 v xs V Xs c m hc.isSeqCode).mp htest
    exact ⟨b, (he hB hI0 v _ V Xs X c m hbits
      (L2.lt_of_le_of_lt hB hI0 (L2.le_add_left hB hI0 _ _) hbound)).mpr hb⟩

end TauCeti.SecondOrder.BoundedFormula

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder

/-- **Kleene normal form** (Simpson II.2.7). For each `Σ⁰₁` formula `φ(X)` there is a
`Σ⁰₀` formula `θ(c)` such that `RCA₀` entails `∀ X, φ(X) ↔ ∃ m, θ(X[m])`, universally
closed over all other parameters. The two existential quantifiers bind the prefix code
`c` and its length `m` respectively. -/
theorem kleene_normal_form {n s : ℕ} {φ : BareFormula L2 n (s + 1)} (hφ : φ.IsSigma0 1) :
    ∃ θ : BareFormula L2 (n + 1) s, θ.IsSigma00 ∧
      RCA0.Entails (BoundedFormula.alls (∀ˢ (φ ⇔ ∃ⁿ (∃ⁿ
        (L2.isSetPrefixFormula (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) (.inr (Fin.last s)) ⊓
          θ.liftS.liftN))))) := by
  obtain ⟨θ, hθ, he⟩ := BoundedFormula.IsArithLevel.exists_isSigma00_prefix_iff.{0, 0, 0} hφ
  refine ⟨θ, hθ, Theory.entails_def.mpr ?_⟩
  intro N _ M hM
  obtain ⟨hB, hI, -⟩ := models_RCA0_iff.mp hM
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  rw [Sentence.realize_alls]
  intro xs Xs
  simp only [BareFormula.Realize, BoundedFormula.realize_allS, BoundedFormula.realize_iff,
    BoundedFormula.realize_exN, BoundedFormula.realize_inf, L2.realize_isSetPrefixFormula hB hI0,
    BoundedFormula.realize_liftN, BoundedFormula.realize_liftS, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  intro X
  rw [he hB hI, exists_comm]
  simp only [and_assoc]

end TauCeti.SecondOrderArithmetic
