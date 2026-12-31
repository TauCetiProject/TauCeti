/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Function.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.SecondOrderArithmetic.Coding.Function.PrimRec
import TauCeti.SecondOrderArithmetic.Subsystems.BoundedComprehension
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# Coded enumerations in models of RCA₀

An internally infinite coded set has a strictly increasing coded enumeration [S, II.3.6].
The enumeration starts at the least element and repeatedly takes the least larger element.
The growth estimate for this recursion needs induction on the model's own numbers, since
successor steps alone need not compare values at arbitrary indices in a nonstandard model.

For a Σ⁰₁ predicate the set of solutions need not itself be coded. Pairing each solution with
its least witness bound gives a coded set whose projection is one-to-one. This yields the
finite set or injective range dichotomy [S, II.3.7] used to reduce separation of disjoint
Σ⁰₁ predicates to separation of disjoint injective ranges.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §§II.3.6–7.
-/

public section

universe w

open TauCeti.SecondOrder TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : Model N}

namespace TauCeti.SecondOrder.Model.IsCodedFun

/-- A total coded function increasing at each successor grows by at least the increment
of its argument, even for nonstandard increments. -/
theorem add_le_apply_add (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} {p : N → N} (hp : M.IsCodedFun U p) (hU : ∀ x : N, x ∈ U)
    (hs : ∀ i, L2.lt (p i) (p (L2.add i L2.one))) (i k : N) :
    L2.le (L2.add (p i) k) (p (L2.add i k)) := by
  -- Test the lower bound by excluding smaller values from the graph.
  let φ : BareFormula L2 3 1 := ∼(L2.exLtN (&1 + &2)
    (.bdMem (L2.pairTerm (&0 + &2) (&3)) 0))
  refine induction_of_models_sigma0kInd hI φ (.of_isSigma00 (by simp [φ])) ![i, p i]
    ![hp.graph] (P := fun j => L2.le (L2.add (p i) j) (p (L2.add i j))) ?_ ?_ ?_ k
  · intro j
    simp [φ, -not_exists, hp.pair_mem_graph_iff hB hI (hU _), ← L2.not_lt hB hI]
  · rw [L2.add_zero hB, L2.add_zero hB]
    exact L2.le_refl _
  · intro j hj
    rw [L2.add_add_one hB, L2.add_add_one hB, L2.add_one_le_iff hB hI]
    exact L2.lt_of_le_of_lt hB hI hj (hs _)

/-- A total coded function increasing at successors dominates the identity. -/
theorem le_apply_of_lt_succ (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U : CodedSet M} {p : N → N} (hp : M.IsCodedFun U p) (hU : ∀ x : N, x ∈ U)
    (hs : ∀ i, L2.lt (p i) (p (L2.add i L2.one))) (x : N) : L2.le x (p x) := by
  have h := hp.add_le_apply_add hB hI hU hs L2.zero x
  rw [L2.zero_add hB hI] at h
  exact L2.le_trans hB hI (L2.le_add_left hB hI _ _) h

end TauCeti.SecondOrder.Model.IsCodedFun

namespace TauCeti.SecondOrder.CodedSet

/-- Internal infinitude means having elements above every number of the model. A bounded
initial segment of a nonstandard model can still be infinite as an ambient set. -/
protected def Infinite (X : CodedSet M) : Prop :=
  ∀ a : N, ∃ x ∈ X, L2.lt a x

theorem infinite_def (X : CodedSet M) : X.Infinite ↔ ∀ a : N, ∃ x ∈ X, L2.lt a x :=
  (Iff.rfl)

/-- Internal infinitude is the negation of the bound used in finite-set coding. -/
theorem infinite_iff_not_bounded (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (X : CodedSet M) : X.Infinite ↔ ¬ Set.Bounded L2.lt (X : Set N) := by
  rw [infinite_def, Set.not_bounded_iff]
  constructor
  · intro h a
    obtain ⟨x, hx, ha⟩ := h a
    exact ⟨x, hx, L2.lt_asymm hB hI ha⟩
  · intro h a
    obtain ⟨x, hx, ha⟩ := h (L2.add a L2.one)
    exact ⟨x, hx, (L2.add_one_le_iff hB hI).mp ((L2.not_lt hB hI).mp ha)⟩

/-- The least member of an infinite set strictly above a given number, as a recursion step. -/
private theorem Infinite.exists_step (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {X : CodedSet M} (hX : X.Infinite) :
    ∃ g : N → N, M.IsCodedFun2 (codedUniv hCA) (codedUniv hCA) (fun y _ => g y) ∧
      ∀ y, g y ∈ X ∧ L2.lt y (g y) ∧ ∀ x ∈ X, L2.lt y x → L2.le (g y) x := by
  let P := fun y x : N => x ∈ X ∧ L2.lt y x
  have hex : ∀ y, ∃ z, P y z ∧ ∀ x, L2.lt x z → ¬ P y x := by
    intro y
    let θ : BareFormula L2 2 1 := .bdMem (&1) 0 ⊓ L2.ltFormula (&0) (&1)
    exact exists_least_of_models_sigma0kInd hB hI θ (.of_isSigma00 (by simp [θ]))
      ![y] ![X] (fun _ => by simp [θ, P]) (hX y)
  choose g hg using hex
  let := L2.linearOrder hB hI
  have hmin (y : N) : Minimal (P y) (g y) := minimal_iff_forall_lt.mpr (hg y)
  refine ⟨g, ?_, fun y => ⟨(hg y).1.1, (hg y).1.2, fun x hx hy =>
    (L2.not_lt hB hI).mp ((hmin y).not_lt ⟨hx, hy⟩)⟩⟩
  let φ : BareFormula L2 3 1 :=
    (.bdMem (&(Fin.last 2)) 0 ⊓ L2.ltFormula (&0) (&(Fin.last 2))) ⊓
      L2.allLtN (&(Fin.last 2)) (∼(.bdMem (&(Fin.last 3)) 0 ⊓ L2.ltFormula (&0) (&(Fin.last 3))))
  refine Model.isCodedFun2_of_sigma00_graph hB hI hCA φ (by simp [φ]) Fin.elim0 ![X] ?_
  intro y _ _ _ z
  have heq : Minimal (P y) z ↔ z = g y :=
    minimal_iff_eq (hg y).1 fun _ hx => (hmin y).le hx
  rw [← heq, minimal_iff_forall_lt]
  simp only [φ, BareFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_bdMem,
    L2.realize_ltFormula, L2.realize_allLtN, BoundedFormula.realize_not,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
  simp only [Fin.snoc_apply_zero, Fin.snoc_zero, Matrix.cons_val_fin_one, P]
  exact Iff.rfl

/-- A recursion taking successive least elements cannot skip a member of the set. -/
private theorem range_eq_of_least_steps (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U X : CodedSet M} {p : N → N} (hp : M.IsCodedFun U p) (hU : ∀ x : N, x ∈ U)
    (h0 : p L2.zero ∈ X ∧ ∀ x ∈ X, L2.le (p L2.zero) x)
    (hs : ∀ i, p (L2.add i L2.one) ∈ X ∧ L2.lt (p i) (p (L2.add i L2.one)) ∧
      ∀ x ∈ X, L2.lt (p i) x → L2.le (p (L2.add i L2.one)) x) :
    Set.range p = (X : Set N) := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun i => ?_) fun x hx => ?_
  · by_cases hi : i = L2.zero
    · exact hi ▸ h0.1
    obtain ⟨j, -, rfl⟩ := L2.exists_eq_add_one_of_ne_zero hB hI hi
    exact (hs j).1
  -- Find the first index whose value is at least x. The growth estimate bounds it by x.
  have hxle := hp.le_apply_of_lt_succ hB hI hU (fun i => (hs i).2.1) x
  let φ : BareFormula L2 2 1 :=
    ∼(L2.exLtN (&0) (.bdMem (L2.pairTerm (&1) (&2)) 0))
  have hφ (i : N) : φ.Realize M (Fin.snoc ![x] i) ![hp.graph] ↔ L2.le x (p i) := by
    simp [φ, -not_exists, hp.pair_mem_graph_iff hB hI (hU _), ← L2.not_lt hB hI]
  obtain ⟨i, hi, hmin⟩ := exists_least_of_models_sigma0kInd hB hI φ
    (.of_isSigma00 (by simp [φ])) ![x] ![hp.graph] hφ ⟨x, hxle⟩
  refine ⟨i, L2.le_antisymm hB hI ?_ hi⟩
  by_cases hiz : i = L2.zero
  · exact hiz ▸ h0.2 x hx
  obtain ⟨j, hj, rfl⟩ := L2.exists_eq_add_one_of_ne_zero hB hI hiz
  exact (hs j).2.2 x hx (by_contra fun h => hmin j hj ((L2.not_lt hB hI).mp h))

/-- In RCA₀ a coded set is internally infinite exactly when it is the range of a strictly
increasing total coded function [S, II.3.6]. -/
theorem infinite_iff_exists_strictMono (hM : M ⊨ RCA0) (X : CodedSet M) :
    letI := L2.linearOrder (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)
    X.Infinite ↔ ∃ p : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) p ∧
      StrictMono p ∧ Set.range p = (X : Set N) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  let := L2.linearOrder hB hI
  constructor
  · intro hX
    obtain ⟨g, hg, hgmin⟩ := hX.exists_step hB hI hCA
    obtain ⟨x, hx, -⟩ := hX L2.zero
    obtain ⟨a, ha, hmin⟩ := exists_least_of_models_sigma0kInd hB hI
      (.bdMem (&0) 0 : BareFormula L2 1 1) (.of_isSigma00 (by simp)) Fin.elim0 ![X]
      (P := fun x => x ∈ X) (fun _ => by simp [Fin.snoc_zero]) ⟨x, hx⟩
    obtain ⟨p, hp, hp0, hps⟩ := exists_primrec_unary hM _ (mem_codedUniv hCA) a _ hg
    have hs (i : N) : L2.lt (p i) (p (L2.add i L2.one)) := by
      rw [hps]
      exact (hgmin _).2.1
    refine ⟨p, hp, ?_, range_eq_of_least_steps hB hI hp (mem_codedUniv hCA) ?_ ?_⟩
    · intro i j hij
      obtain ⟨k, -, rfl⟩ := L2.exists_eq_add_of_lt hB hI hij
      exact L2.lt_of_le_of_lt hB hI (L2.le_trans hB hI (L2.le_add_right hB hI _ k)
        (hp.add_le_apply_add hB hI (mem_codedUniv hCA) hs i k)) (hs _)
    · rw [hp0]
      exact ⟨ha, fun x hx => (L2.not_lt hB hI).mp fun h => hmin x h hx⟩
    · intro i
      rw [hps]
      exact hgmin _
  · rintro ⟨p, hp, hmono, hr⟩ a
    have hs (i : N) : L2.lt (p i) (p (L2.add i L2.one)) := hmono (L2.lt_add_one hB i)
    have ha := hp.le_apply_of_lt_succ hB hI (mem_codedUniv hCA) hs a
    refine ⟨p (L2.add a L2.one), ?_, L2.lt_of_le_of_lt hB hI ha (hs a)⟩
    rw [← SetLike.mem_coe, ← hr]
    exact Set.mem_range_self _

end TauCeti.SecondOrder.CodedSet

namespace TauCeti.SecondOrderArithmetic

/-- A coded partial function whose domain is the given Σ⁰₁ predicate. Every code in
the graph is a genuine pair, including when the domain is empty. -/
private theorem exists_least_witness_pairs (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    ∃ G : CodedSet M, (∀ p ∈ G, ∃ x u, p = L2.pair x u) ∧
      ∀ x, (φ.Realize M (Fin.snoc xs x) Xs ↔ ∃ u, L2.pair x u ∈ G) ∧
        ∀ u v, L2.pair x u ∈ G → L2.pair x v ∈ G → u = v := by
  let := L2.linearOrder hB hI
  -- Retain only the least bound witnessing each solution, to make projection injective.
  let P := fun x u : N => BareFormula.Realize φ.boundExN M (Fin.snoc (Fin.snoc xs x) u) Xs
  let θ : BareFormula L2 (n + 2) s := φ.boundExN ⊓
    L2.allLtN (&(Fin.last (n + 1))) (∼(φ.boundExN.insertN (Fin.last (n + 1)).castSucc))
  have hθ : θ.IsSigma00 := by
    simp [θ, hφ.isSigma00_boundExN, hφ.isSigma00_boundExN.insertN]
  have hreal (x u : N) :
      θ.Realize M (Fin.snoc (Fin.snoc xs x) u) Xs ↔ Minimal (P x) u := by
    rw [minimal_iff_forall_lt]
    simp only [θ, P, BareFormula.Realize, BoundedFormula.realize_inf, L2.realize_allLtN,
      BoundedFormula.realize_not, BoundedFormula.realize_insertN, Fin.removeNth_castSucc_snoc,
      Fin.removeNth_last, Fin.init_snoc, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
    exact Iff.rfl
  obtain ⟨G, hG⟩ := L2.exists_codedSet_pair_rel hB hI hCA θ hθ xs Xs hreal
  have hpair (x u : N) : L2.pair x u ∈ G ↔ Minimal (P x) u := by
    simp [hG, L2.pair_inj hB hI]
  refine ⟨G, fun p hp => ?_, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨x, u, he, -⟩ := (hG p).mp hp
    exact ⟨x, u, he⟩
  · rw [BareFormula.Realize, BoundedFormula.realize_iff_exists_boundExN hB hI]
    constructor
    · intro hex
      obtain ⟨u, hu, hmin⟩ := exists_least_of_models_sigma0kInd hB hI φ.boundExN
        (.of_isSigma00 hφ.isSigma00_boundExN) (Fin.snoc xs x) Xs
        (P := P x) (fun _ => Iff.rfl) hex
      exact ⟨u, (hpair x u).mpr (minimal_iff_forall_lt.mpr ⟨hu, hmin⟩)⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, ((hpair x u).mp hu).1⟩
  · intro u v hu hv
    rw [hpair] at hu hv
    exact hu.eq_of_ge hv.1 (hv.le hu.1)

/-- Every Σ⁰₁ predicate is the image of a coded set under a coded injection on that set.
The injection never increases its argument, so a bound on the domain bounds the image. -/
theorem exists_codedFun_bijOn_of_isSigma0_one (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    ∃ (G : CodedSet M) (f : N → N), M.IsCodedFun G f ∧
      Set.BijOn f G {x | φ.Realize M (Fin.snoc xs x) Xs} ∧ ∀ p ∈ G, L2.le (f p) p := by
  obtain ⟨G, hpairs, hG⟩ := exists_least_witness_pairs hB hI hCA φ hφ xs Xs
  obtain ⟨f, hf⟩ := L2.exists_apply_pair hB hI (fun x _ => x)
  have hproj (p : N) (hp : p ∈ G) : ∃ u, p = L2.pair (f p) u := by
    obtain ⟨x, u, rfl⟩ := hpairs p hp
    exact ⟨u, by rw [hf]⟩
  refine ⟨G, f, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · let θ : BareFormula L2 2 0 := L2.exLtN (&0 + 1)
      (&0 =' L2.pairTerm (&(Fin.last 1).castSucc) (&(Fin.last 2)))
    refine Model.isCodedFun_of_sigma00_graph hB hI hCA θ (by simp [θ]) Fin.elim0 Fin.elim0 ?_
    intro p hp x
    simp only [θ, BareFormula.Realize, L2.realize_exLtN, BoundedFormula.realize_equal,
      L2.realize_pairTerm, L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_apply_zero,
      Fin.snoc_zero]
    constructor
    · rintro ⟨u, -, rfl⟩
      exact (hf x u).symm
    · rintro rfl
      obtain ⟨u, hu⟩ := hproj p hp
      exact ⟨u, (L2.lt_add_one_iff hB).mpr (hu ▸ L2.right_le_pair hB hI _ _), hu⟩
  · intro p hp
    obtain ⟨u, hu⟩ := hproj p hp
    exact (hG _).1.mpr ⟨u, hu ▸ hp⟩
  · intro p hp q hq he
    obtain ⟨u, hu⟩ := hproj p hp
    obtain ⟨v, hv⟩ := hproj q hq
    rw [he] at hu
    have huv := (hG (f q)).2 u v (hu ▸ hp) (hv ▸ hq)
    exact hu.trans (huv ▸ hv.symm)
  · intro x hx
    obtain ⟨u, hu⟩ := (hG x).1.mp hx
    exact ⟨_, hu, hf x u⟩
  · intro p hp
    obtain ⟨x, u, rfl⟩ := hpairs p hp
    rw [hf]
    exact L2.left_le_pair hB hI _ _

/-- The Σ⁰₁ enumeration dichotomy [S, II.3.7]. With arbitrary number and set parameters,
the solutions form a bounded coded set or are exactly the range of a total coded injection. -/
theorem sigma01_enumeration_dichotomy [hM : M ⊨ RCA0] {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    (∃ X : CodedSet M, Set.Bounded L2.lt (X : Set N) ∧
      ∀ x, x ∈ X ↔ φ.Realize M (Fin.snoc xs x) Xs) ∨
    (∃ f : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) f ∧
      Function.Injective f ∧ Set.range f = {x | φ.Realize M (Fin.snoc xs x) Xs}) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨G, f, hf, hbij, hle⟩ := exists_codedFun_bijOn_of_isSigma0_one hB hI hCA φ hφ xs Xs
  by_cases hb : Set.Bounded L2.lt (G : Set N)
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨X, hX⟩ := exists_bounded_sigma01_set φ hφ xs Xs b
    refine .inl ⟨X, ⟨b, fun x hx => ((hX x).mp hx).1⟩, fun x => (hX x).trans ?_⟩
    refine and_iff_right_of_imp fun hx => ?_
    obtain ⟨p, hp, rfl⟩ := hbij.surjOn hx
    exact L2.lt_of_le_of_lt hB hI (hle p hp) (hb p hp)
  · have hG := (G.infinite_iff_not_bounded hB hI).mpr hb
    let := L2.linearOrder hB hI
    obtain ⟨p, hp, hmono, hr⟩ := (G.infinite_iff_exists_strictMono hM).mp hG
    have hmaps : Set.MapsTo p (codedUniv hCA) G := by
      rw [← hr]
      exact Set.mapsTo_range _ _
    refine .inr ⟨f ∘ p, hp.comp hB hI (models_RCA0_iff.mp hM).2.2 hf hmaps,
      (hbij.injOn.injective_iff _ hr.subset).mpr hmono.injective, ?_⟩
    rw [Set.range_comp, hr, hbij.image_eq]

end TauCeti.SecondOrderArithmetic
