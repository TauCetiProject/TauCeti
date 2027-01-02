/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec
public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Construction
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Powers of two for fast Cauchy sequences in models of `RCA₀`

The precision at stage `k` of a coded real is measured in units of `1 / 2^k`
[Simpson, §II.4]. The index can be nonstandard, so the exponentiation here is internal
to the model. `IsPowTwo k p` tests for a canonical finite doubling sequence ending in `p`.
Its `Σ⁰₁` formula `isPowTwoFormula` uses no set parameters.
The formula and its realization proof follow `isBinarySeqCodeFormula` and
`realize_isBinarySeqCodeFormula` in `Coding/Sequence/Formula.lean`.

Bounded induction suffices to compare two such sequences, even with an offset in their
indices. In `RCA₀` the relation agrees with the total coded function `powTwo` supplied by
`TauCeti.SecondOrderArithmetic.exists_two_pow`. For a rational bound `a / d` with `d > 0`,
`powTwoShift hM a d` is the least shift `m` such that multiplying an error of size
`2^(-(m+k))` by `a / d` leaves an error at most `2^(-k)`, at every precision `k`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§II.3.4–5 and II.4.3–4.
-/

public section

universe u u' v v' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- The graph of internal exponentiation `p = 2^k`, witnessed by a finite sequence starting
at one and doubling at each step through index `k`. -/
def IsPowTwo (k p : N) : Prop :=
  ∃ s : N, IsSeqCode s (add k one) ∧ SeqAt s zero one ∧
    (∀ i x : N, lt i k → SeqAt s i x → SeqAt s (add i one) (add x x)) ∧ SeqAt s k p

theorem isPowTwo_def (k p : N) :
    IsPowTwo k p ↔ ∃ s : N, IsSeqCode s (add k one) ∧ SeqAt s zero one ∧
      (∀ i x : N, lt i k → SeqAt s i x → SeqAt s (add i one) (add x x)) ∧ SeqAt s k p :=
  (Iff.rfl)

section Formula

variable {α : Type u} {α' : Type u'} {β : Type v} {β' : Type v'} {n s : ℕ}

/-- A `Σ⁰₁` formula for `IsPowTwo k p`. Only the sequence code is unbounded, since each
entry is strictly smaller than the code. -/
def isPowTwoFormula (k p : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  ∃ⁿ (isSeqCodeFormula (&(Fin.last n)) (k.liftAt 1 n + 1) ⊓
    seqAtFormula (&(Fin.last n)) 0 1 ⊓
    allLtN (k.liftAt 1 n)
      (allLtN (&(Fin.last n).castSucc)
        (seqAtFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
            (&(Fin.last (n + 2))) ⟹
          seqAtFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc + 1)
            (&(Fin.last (n + 2)) + &(Fin.last (n + 2))))) ⊓
    seqAtFormula (&(Fin.last n)) (k.liftAt 1 n) (p.liftAt 1 n))

theorem isPowTwoFormula_def (k p : L2.Term (α ⊕ Fin n)) :
    isPowTwoFormula (β := β) (s := s) k p =
      ∃ⁿ (isSeqCodeFormula (&(Fin.last n)) (k.liftAt 1 n + 1) ⊓
        seqAtFormula (&(Fin.last n)) 0 1 ⊓
        allLtN (k.liftAt 1 n)
          (allLtN (&(Fin.last n).castSucc)
            (seqAtFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
                (&(Fin.last (n + 2))) ⟹
              seqAtFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc + 1)
                (&(Fin.last (n + 2)) + &(Fin.last (n + 2))))) ⊓
        seqAtFormula (&(Fin.last n)) (k.liftAt 1 n) (p.liftAt 1 n)) :=
  (rfl)

@[simp] theorem subst_isPowTwoFormula (σ : α → L2.Term α') (k p : L2.Term (α ⊕ Fin n)) :
    (isPowTwoFormula k p : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isPowTwoFormula (k.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (p.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isPowTwoFormula_def, term_zero_def, term_one_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_isPowTwoFormula {m : ℕ} (σ : Fin m → L2.Term (α ⊕ Fin n))
    (k p : L2.Term (α ⊕ Fin m)) :
    (isPowTwoFormula k p : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      isPowTwoFormula (k.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (p.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isPowTwoFormula_def, term_zero_def, term_one_def, term_add_def,
    Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isPowTwoFormula (f : α → α') (g : β → β')
    (k p : L2.Term (α ⊕ Fin n)) :
    (isPowTwoFormula k p : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isPowTwoFormula (k.relabel (Sum.map f id)) (p.relabel (Sum.map f id)) := by
  simp only [isPowTwoFormula_def, SecondOrder.BoundedFormula.relabel_exN,
    SecondOrder.BoundedFormula.relabel_inf, relabel_isSeqCodeFormula, relabel_seqAtFormula,
    relabel_allLtN, SecondOrder.BoundedFormula.relabel_imp, term_zero_def, term_one_def,
    term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂, Term.subst_constants,
    Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst, Term.relabel_liftAt 1 n f k, Term.relabel_liftAt 1 n f p]

@[simp] theorem renameS_isPowTwoFormula {s' : ℕ} (τ : Fin s → Fin s')
    (k p : L2.Term (α ⊕ Fin n)) :
    (isPowTwoFormula k p : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isPowTwoFormula k p := by
  simp [isPowTwoFormula_def]

@[simp] theorem isSigma01_isPowTwoFormula (k p : L2.Term (α ⊕ Fin n)) :
    (isPowTwoFormula (β := β) (s := s) k p).IsSigma0 1 := by
  rw [isPowTwoFormula_def]
  exact .exN (.of_isSigma00 (by simp))

/-- The syntactic test for a power of two agrees with the sequence predicate. -/
@[simp] theorem realize_isPowTwoFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (k p : L2.Term (α ⊕ Fin n)) :
    (isPowTwoFormula k p).Realize M v xs V Xs ↔
      IsPowTwo (k.realize (Sum.elim v xs)) (p.realize (Sum.elim v xs)) := by
  simp only [isPowTwoFormula_def, isPowTwo_def, SecondOrder.BoundedFormula.realize_exN,
    SecondOrder.BoundedFormula.realize_inf, realize_isSeqCodeFormula hB hI, realize_allLtN,
    SecondOrder.BoundedFormula.realize_imp, realize_seqAtFormula hB hI, realize_add,
    realize_zero, realize_one, FirstOrder.Language.Term.realize_var, Function.comp_apply,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Term.realize_liftAt_self (k := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, and_assoc]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ =>
      ⟨fun h i x hi hx => h i hi x (hx.lt_right hB hI) hx, fun h i hi x _ hx => h i x hi hx⟩

end Formula

section Comparison

variable (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
include hB hI

/-- Induction along a doubling sequence for a bounded formula in the index and value.
The induction step is only required below the given exponent. -/
theorem IsPowTwo.induction_on {k p : N} (hp : IsPowTwo k p) {n r : ℕ}
    (φ : BareFormula L2 (n + 2) r) (hφ : φ.IsSigma00)
    (ρ : Fin n → N) (σ : Fin r → CodedSet M) {P : N → N → Prop}
    (hP : ∀ i x, φ.Realize M (Fin.snoc (Fin.snoc ρ i) x) σ ↔ P i x)
    (hzero : P zero one) (hstep : ∀ i x, lt i k → P i x → P (add i one) (add x x)) :
    P k p := by
  obtain ⟨s, hs, hz, hd, hend⟩ := (isPowTwo_def _ _).mp hp
  -- Insert the code before the two arguments of φ and bound the value by the code.
  let ψ : BareFormula L2 (n + 2) r :=
    allLtN (&(Fin.last n).castSucc)
      (seqAtFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
        (&(Fin.last (n + 2))) ⟹ φ.insertN (Fin.last n).castSucc.castSucc)
  have hψ : ψ.IsSigma00 := by simp [ψ, hφ.insertN]
  have hreal : ∀ i, ψ.Realize M (Fin.snoc (Fin.snoc ρ s) i) σ ↔
      ∀ x, lt x s → SeqAt s i x → P i x := by
    intro i
    simp only [ψ, BareFormula.Realize, realize_allLtN, SecondOrder.BoundedFormula.realize_imp,
      realize_seqAtFormula hB hI, SecondOrder.BoundedFormula.realize_insertN,
      Fin.removeNth_castSucc_snoc, Fin.removeNth_last, Fin.init_snoc,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc]
    exact forall_congr' fun x => imp_congr Iff.rfl (imp_congr Iff.rfl (hP i x))
  refine induction_of_models_sigma0kInd hI ψ (.of_isSigma00 hψ) (Fin.snoc ρ s) σ hreal
    ?_ ?_ k p (hend.lt_right hB hI) hend
  · intro x _ hx
    rwa [hs.eq_of_seqAt hB hI hx hz]
  · intro i ih x _ hx
    have hi := (add_one_lt_add_one_iff hB hI).mp (hs.lt_of_seqAt hB hI hx)
    obtain ⟨y, hy, -⟩ := hs.existsUnique_seqAt hB hI (lt_trans hB hI hi (lt_add_one hB k))
    rw [hs.eq_of_seqAt hB hI hx (hd i y hi hy)]
    exact hstep i y hi (ih y (hy.lt_right hB hI) hy)

-- Starting from entry q at offset m, a further k doublings multiply q by p = 2^k.
private theorem IsPowTwo.seqAt_mul {k p m q t l : N} (hp : IsPowTwo k p)
    (hq : SeqAt t m q) (hle : le (add m k) l)
    (hstep : ∀ i x : N, lt i l → SeqAt t i x → SeqAt t (add i one) (add x x)) :
    SeqAt t (add m k) (mul q p) := by
  let φ : BareFormula L2 5 0 := seqAtFormula (&0) (&1 + &3) (&2 * &4)
  refine hp.induction_on hB hI φ (by simp [φ]) ![t, m, q] Fin.elim0
    (P := fun i x => SeqAt t (add m i) (mul q x))
    (fun i x => by simp [φ, realize_seqAtFormula hB hI]) ?_ ?_
  · rwa [add_zero hB, mul_one hB hI]
  · intro i x hi hx
    rw [add_add_one hB, mul_add hB hI]
    exact hstep _ _ (lt_of_lt_of_le hB hI (add_lt_add_right hB hI hi m) hle) hx

-- All traces starting at one agree on their common domain.
private theorem IsPowTwo.seqAt {k p t l : N} (hp : IsPowTwo k p) (hkl : le k l)
    (hz : SeqAt t zero one)
    (hstep : ∀ i x : N, lt i l → SeqAt t i x → SeqAt t (add i one) (add x x)) :
    SeqAt t k p := by
  have h := hp.seqAt_mul hB hI hz (by rwa [zero_add hB hI]) hstep
  rwa [zero_add hB hI, one_mul hB hI] at h

/-- Finite doubling sequences determine a unique value at a given index, already
under bounded induction. -/
theorem IsPowTwo.unique {k p q : N} (hp : IsPowTwo k p) (hq : IsPowTwo k q) : p = q := by
  obtain ⟨t, ht, hz, hd, hend⟩ := (isPowTwo_def _ _).mp hq
  exact ht.eq_of_seqAt hB hI (hp.seqAt hB hI (le_refl k) hz hd) hend

/-- The value at the sum of two indices is the product of their values, whenever
the three finite doubling sequences exist. -/
theorem IsPowTwo.eq_mul {m k q p r : N} (hr : IsPowTwo (add m k) r)
    (hq : IsPowTwo m q) (hp : IsPowTwo k p) : r = mul q p := by
  obtain ⟨t, ht, hz, hd, hend⟩ := (isPowTwo_def _ _).mp hr
  have hm := hq.seqAt hB hI (le_add_right hB hI m k) hz hd
  exact ht.eq_of_seqAt hB hI hend (hp.seqAt_mul hB hI hm (le_refl _) hd)

/-- A power of two strictly exceeds its exponent, even at nonstandard indices. -/
theorem IsPowTwo.lt {k p : N} (hp : IsPowTwo k p) : lt k p := by
  let φ : BareFormula L2 2 0 := ltFormula (&0) (&1)
  refine hp.induction_on hB hI φ (by simp [φ]) ![] Fin.elim0 (P := L2.lt)
    (fun i x => by simp [φ]) (zero_lt_one hB hI) ?_
  intro i x _ hix
  have hx := lt_of_le_of_lt hB hI (zero_le hB hI i) hix
  apply lt_of_le_of_lt hB hI ((add_one_le_iff hB hI).mpr hix)
  simpa only [add_zero hB] using add_lt_add_right hB hI hx x

/-- Every internal power of two is positive (over `basicAxioms` and `Σ⁰₀` induction). -/
theorem IsPowTwo.pos {k p : N} (hp : IsPowTwo k p) : L2.lt zero p :=
  lt_of_le_of_lt hB hI (zero_le hB hI k) (hp.lt hB hI)

end Comparison

section Total

variable (hM : M ⊨ RCA0)

/-- The internal function `k ↦ 2^k` in a model of `RCA₀`. Its graph is characterized
without reference to the choice of function by `isPowTwo_iff`. -/
noncomputable def powTwo : N → N := (exists_two_pow hM).choose

/-- The graph of `powTwo` belongs to the second-order part of the model. -/
theorem isCodedFun_powTwo :
    M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) (powTwo hM) :=
  (exists_two_pow hM).choose_spec.1

@[simp] theorem powTwo_zero : powTwo hM zero = one :=
  (exists_two_pow hM).choose_spec.2.1

theorem powTwo_add_one (k : N) :
    powTwo hM (add k one) = add (powTwo hM k) (powTwo hM k) :=
  (exists_two_pow hM).choose_spec.2.2 k

/-- The coded function from primitive recursion admits a canonical finite doubling
sequence up to every index. -/
@[simp] theorem isPowTwo_powTwo (k : N) : IsPowTwo k (powTwo hM k) := by
  obtain ⟨hB, hI, -⟩ := models_RCA0_iff.mp hM
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  have hf := isCodedFun_powTwo hM
  have hg : ∀ i x, pair i x ∈ hf.graph ↔ x = powTwo hM i :=
    fun i _ => hf.pair_mem_graph_iff hB hI0 (mem_codedUniv hCA i)
  obtain ⟨s, ⟨hs, hat⟩, -⟩ := existsUnique_seqCode hB hI (add k one) hf.graph
    (fun i _ => (existsUnique_congr fun x => (hg i x).symm).mp existsUnique_eq)
  have hx : ∀ i x, le i k → (SeqAt s i x ↔ x = powTwo hM i) :=
    fun i x hi => (hat i x ((lt_add_one_iff hB).mpr hi)).trans (hg i x)
  refine (isPowTwo_def _ _).mpr ⟨s, hs, (hx _ _ (zero_le hB hI0 k)).mpr (powTwo_zero hM).symm,
    ?_, (hx _ _ (le_refl k)).mpr rfl⟩
  intro i x hi hix
  rw [hx _ _ ((add_one_le_iff hB hI0).mpr hi), (hx i x (le_of_lt hi)).mp hix, powTwo_add_one]

/-- Over `RCA₀`, the finite sequence predicate is exactly the graph of `powTwo`. -/
theorem isPowTwo_iff {k p : N} : IsPowTwo k p ↔ p = powTwo hM k :=
  ⟨fun hp => hp.unique (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)
    (isPowTwo_powTwo hM k), fun h => h.symm ▸ isPowTwo_powTwo hM k⟩

/-- Adding a fixed precision shift multiplies the denominator by a fixed power of two. -/
theorem powTwo_add (m k : N) :
    powTwo hM (add m k) = mul (powTwo hM m) (powTwo hM k) :=
  (isPowTwo_powTwo hM _).eq_mul (models_RCA0_iff.mp hM).1
    (models_sigma0kInd_zero_of_models_RCA0 hM) (isPowTwo_powTwo hM m) (isPowTwo_powTwo hM k)

/-- The denominators of the fast Cauchy modulus are cofinal in the model. -/
theorem lt_powTwo (k : N) : lt k (powTwo hM k) :=
  (isPowTwo_powTwo hM k).lt (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)

theorem powTwo_pos (k : N) : lt zero (powTwo hM k) :=
  (isPowTwo_powTwo hM k).pos (models_RCA0_iff.mp hM).1
    (models_sigma0kInd_zero_of_models_RCA0 hM)

/-- Powers of two are strictly increasing for the internal order. -/
theorem powTwo_strictMono :
    letI := linearOrder (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)
    StrictMono (powTwo hM) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  let := commSemiring hB hI
  let := linearOrder hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  intro m k hmk
  obtain ⟨d, -, rfl⟩ := exists_eq_add_of_lt hB hI ((lt_iff _ _).mpr hmk)
  rw [← lt_iff, ← add_add_one hB, powTwo_add hM m]
  have hd := lt_of_le_of_lt hB hI (le_add_left hB hI d one) (lt_powTwo hM (add d one))
  simpa only [mul_one hB hI] using mul_lt_mul_of_pos_left hB hI hd (powTwo_pos hM m)

end Total

section Shift

variable (hM : M ⊨ RCA0)

-- For d ≠ 0 a failure of a ≤ d * 2^k forces 2^k < a. Thus the test only needs
-- queries below a, even when the power itself is very large.
private def shiftBoundFormula : BareFormula L2 3 1 :=
  (&1 =' 0) ⊔ allLtN (&0) (.bdMem (pairTerm (&2) (&3)) 0 ⟹ leFormula (&0) (&1 * &3))

private theorem isSigma00_shiftBoundFormula : shiftBoundFormula.IsSigma00 := by
  simp [shiftBoundFormula]

private theorem realize_shiftBoundFormula (a d k : N) :
    shiftBoundFormula.Realize M (Fin.snoc ![a, d] k) ![(isCodedFun_powTwo hM).graph] ↔
      d = zero ∨ le a (mul d (powTwo hM k)) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  have hg : ∀ x, pair k x ∈ (isCodedFun_powTwo hM).graph ↔ x = powTwo hM k :=
    fun _ => (isCodedFun_powTwo hM).pair_mem_graph_iff hB hI (mem_codedUniv _ k)
  have htest : shiftBoundFormula.Realize M (Fin.snoc ![a, d] k) ![(isCodedFun_powTwo hM).graph] ↔
      d = zero ∨ (lt (powTwo hM k) a → le a (mul d (powTwo hM k))) := by
    simp [shiftBoundFormula, hg]
  rw [htest]
  refine or_congr_right' fun hd => ⟨fun h => ?_, fun h _ => h⟩
  by_cases hx : lt (powTwo hM k) a
  · exact h hx
  · rw [mul_comm hB hI]
    exact le_trans hB hI ((not_lt hB hI).mp hx) (le_mul_of_ne_zero_right hB hI hd)

private theorem exists_least_shift (a d : N) :
    ∃ k : N, (d = zero ∨ le a (mul d (powTwo hM k))) ∧
      ∀ j, lt j k → ¬ (d = zero ∨ le a (mul d (powTwo hM j))) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  refine exists_least_of_models_sigma0kInd hB hI shiftBoundFormula
    (.of_isSigma00 isSigma00_shiftBoundFormula) ![a, d] ![(isCodedFun_powTwo hM).graph]
    (realize_shiftBoundFormula hM a d) ⟨a, or_iff_not_imp_left.mpr fun hd => ?_⟩
  rw [mul_comm hB hI]
  exact le_trans hB hI (le_of_lt (lt_powTwo hM a)) (le_mul_of_ne_zero_right hB hI hd)

/-- The least precision shift `k` with `a / d ≤ 2^k` for a nonnegative rational bound
given by numerator and denominator. A zero denominator returns zero. -/
noncomputable def powTwoShift (a d : N) : N := (exists_least_shift hM a d).choose

/-- Characterization of the least shift, including the zero-denominator convention. -/
theorem powTwoShift_le_iff {a d k : N} :
    le (powTwoShift hM a d) k ↔ d = zero ∨ le a (mul d (powTwo hM k)) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  have hs : (d = zero ∨ le a (mul d (powTwo hM (powTwoShift hM a d)))) ∧
      ∀ j, lt j (powTwoShift hM a d) → ¬ (d = zero ∨ le a (mul d (powTwo hM j))) :=
    (exists_least_shift hM a d).choose_spec
  refine ⟨fun hk => ?_, fun h => (not_lt hB hI).mp fun hlt => hs.2 k hlt h⟩
  rcases (le_def _ _).mp hk with hlt | rfl
  · refine or_iff_not_imp_left.mpr fun hd => le_trans hB hI (hs.1.resolve_left hd) ?_
    exact le_of_lt (mul_lt_mul_of_pos_left hB hI (powTwo_strictMono hM hlt)
      (zero_lt_of_ne_zero hB hI hd))
  · exact hs.1

/-- The shift vanishes precisely for bounds at most one or a zero denominator. -/
@[simp] theorem powTwoShift_eq_zero_iff {a d : N} :
    powTwoShift hM a d = zero ↔ d = zero ∨ le a d := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  have h := powTwoShift_le_iff hM (a := a) (d := d) (k := zero)
  rw [powTwo_zero, mul_one hB hI] at h
  exact Iff.trans ⟨fun e => e ▸ le_refl _, fun hl => le_antisymm hB hI hl (zero_le hB hI _)⟩ h

@[simp] theorem powTwoShift_zero_right (a : N) : powTwoShift hM a zero = zero :=
  (powTwoShift_eq_zero_iff hM).mpr (.inl rfl)

@[simp] theorem powTwoShift_zero_left (d : N) : powTwoShift hM zero d = zero :=
  (powTwoShift_eq_zero_iff hM).mpr (.inr
    (zero_le (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM) d))

/-- A shift `m` absorbs the factor `a / d` in a fast Cauchy estimate at precision `k`
exactly when it is at least `powTwoShift hM a d`. The test is independent of `k`. -/
theorem powTwoShift_le_iff_mul_le_mul {a d m : N} (hd : d ≠ zero) (k : N) :
    le (powTwoShift hM a d) m ↔
      le (mul a (powTwo hM k)) (mul d (powTwo hM (add m k))) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  rw [powTwoShift_le_iff, or_iff_right hd, powTwo_add, ← mul_assoc hB hI]
  simp only [← not_lt hB hI, mul_lt_mul_iff_right hB hI (powTwo_pos hM k)]

/-- In particular the shift suffices at every positive denominator. -/
theorem le_mul_powTwo_powTwoShift (a : N) {d : N} (hd : d ≠ zero) :
    le a (mul d (powTwo hM (powTwoShift hM a d))) :=
  ((powTwoShift_le_iff hM).mp (le_refl _)).resolve_left hd

/-- The least shift is a coded binary function of the numerator and denominator. -/
theorem isCodedFun2_powTwoShift :
    let U := codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)
    M.IsCodedFun2 U U (powTwoShift hM) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  let φ : BareFormula L2 3 1 :=
    shiftBoundFormula ⊓ allLtN (&2) (∼(shiftBoundFormula.insertN (Fin.last 2).castSucc))
  have hφ : φ.IsSigma00 := by
    simp [φ, isSigma00_shiftBoundFormula, isSigma00_shiftBoundFormula.insertN]
  refine Model.isCodedFun2_of_sigma00_graph hB hI (models_sigma0kCA_zero_of_models_RCA0 hM)
    φ hφ ![] ![(isCodedFun_powTwo hM).graph] fun a _ d _ k => ?_
  have hreal := realize_shiftBoundFormula hM a d
  simp only [BareFormula.Realize] at hreal
  simp only [φ, BareFormula.Realize, SecondOrder.BoundedFormula.realize_inf,
    realize_allLtN, SecondOrder.BoundedFormula.realize_not,
    SecondOrder.BoundedFormula.realize_insertN, Fin.removeNth_castSucc_snoc,
    Fin.removeNth_last, Fin.init_snoc, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr]
  let := linearOrder hB hI
  let := commSemiring hB hI
  let : CompatibleArith N := compatibleArithOfStructure
  simp only [Matrix.Fin.snoc_vecEmpty, Matrix.Fin.snoc_vecCons] at hreal ⊢
  simp only [hreal, ← powTwoShift_le_iff hM]
  exact minimal_iff_forall_lt.symm.trans
    (minimal_iff_eq (P := fun i => le (powTwoShift hM a d) i) (le_refl _)
      fun _ hi => (le_iff _ _).mp hi)

end Shift

end TauCeti.SecondOrderArithmetic.L2
