/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Truth

/-!
# The separated quotient of the Boolean-valued universe

Two Boolean-weighted names over a frame `B` are identified when their Boolean equality is `⊤`.
This is an equivalence relation, by reflexivity, symmetry and transitivity of
`TauCeti.Forcing.BName.eqVal`, and Boolean equality and membership respect it. The quotient
`TauCeti.Forcing.SeparatedBName B` is the separated Boolean-valued universe: it carries the
descended Boolean equality and membership, in which Lean equality of two separated names is
exactly Boolean equality `⊤`.

The quotient is still Boolean-valued. Only equality value `⊤` is collapsed: two separated names
can have any Boolean equality value, and the value of a formula is an element of `B`, not a
proposition. The Boolean value of a formula of set theory over a set `S` of separated names,
`TauCeti.Forcing.SeparatedBName.truth`, is the descent of `TauCeti.Forcing.BName.truth`, from
which it inherits its recursive equations: for a set `D` of names whose classes are exactly `S`,
the value of a formula at the classes of an assignment in `D` is its value at that assignment
(`TauCeti.Forcing.SeparatedBName.truth_restrict`). This quotient is distinct from the quotient by
membership of the equality value in an ultrafilter, which is an ordinary two-valued structure.

## Main declarations

* `TauCeti.Forcing.BName.separatedSetoid`: names are equivalent when their Boolean equality is
  `⊤`.
* `TauCeti.Forcing.SeparatedBName B`: the separated quotient, with the class map
  `TauCeti.Forcing.SeparatedBName.mk`.
* `TauCeti.Forcing.SeparatedBName.eqVal`, `TauCeti.Forcing.SeparatedBName.memVal`: the descended
  Boolean equality and membership.
* `TauCeti.Forcing.SeparatedBName.eqVal_eq_top_iff`: Lean equality of separated names is Boolean
  equality `⊤`.
* `TauCeti.Forcing.SeparatedBName.exists_eqVal_eq`: every element of `B` is the Boolean equality
  of two separated names.
* `TauCeti.Forcing.SeparatedBName.truth`: Boolean values of formulas of set theory over a set of
  separated names.
* `TauCeti.Forcing.SeparatedBName.truth_restrict`: the descent of the Boolean values of formulas
  from names to separated names.
* `TauCeti.Forcing.BName.truth_eq_truth_of_eqVal_eq_top`: two sets of names with the same members
  up to Boolean equality `⊤` give formulas the same Boolean values.
* `TauCeti.Forcing.SeparatedBName.inf_truth_le_truth`: extensionality of the Boolean value of a
  formula under Boolean-equal assignments of separated names.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1, on separated Boolean-valued
  models.
* Jesse Michael Han and Floris van Doorn, *A formal proof of the independence of the continuum
  hypothesis*, CPP 2020: the Flypitch project works with Boolean-valued names up to Boolean
  equality in Lean 3.
-/

public section

universe v w

namespace TauCeti.Forcing

open FirstOrder Language BoundedFormula Set

namespace BName

variable {B : Type v} [Order.Frame B] {x x' y y' : BName.{v, w} B}

/-- The equivalence relation on names identifying two names when their Boolean equality is `⊤`.
It is not an instance, so that `≈` on names is not fixed to this relation: names also have
coarser quotients, such as by membership of the equality value in an ultrafilter. -/
def separatedSetoid : Setoid (BName.{v, w} B) where
  r x y := eqVal x y = ⊤
  iseqv :=
    { refl := eqVal_self
      symm := fun {x y} h ↦ (eqVal_comm y x).trans h
      trans := fun {x y z} h₁ h₂ ↦ top_le_iff.1 <| by simpa [h₁, h₂] using eqVal_trans x y z }

/-- Boolean equality is unchanged when both names are replaced by names with Boolean equality `⊤`
to them. -/
theorem eqVal_eq_of_eqVal_eq_top (hx : eqVal x x' = ⊤) (hy : eqVal y y' = ⊤) :
    eqVal x y = eqVal x' y' := by
  have key {x x' y y' : BName.{v, w} B} (hx : eqVal x x' = ⊤) (hy : eqVal y y' = ⊤) :
      eqVal x y ≤ eqVal x' y' := by
    simpa [hx, hy] using eqVal_congr x x' y y'
  exact le_antisymm (key hx hy) (key ((eqVal_comm _ _).trans hx) ((eqVal_comm _ _).trans hy))

/-- Boolean membership is unchanged when both names are replaced by names with Boolean equality
`⊤` to them. -/
theorem memVal_eq_of_eqVal_eq_top (hx : eqVal x x' = ⊤) (hy : eqVal y y' = ⊤) :
    memVal x y = memVal x' y' := by
  have key {x x' y y' : BName.{v, w} B} (hx : eqVal x x' = ⊤) (hy : eqVal y y' = ⊤) :
      memVal x y ≤ memVal x' y' := by
    simpa [hx, hy] using memVal_congr x x' y y'
  exact le_antisymm (key hx hy) (key ((eqVal_comm _ _).trans hx) ((eqVal_comm _ _).trans hy))

/-- **Change of domain.** Let `D` and `D'` be sets of names with the same members up to Boolean
equality `⊤`: each member of either has Boolean equality `⊤` with a member of the other. Then a
formula has the same Boolean value over `D` and over `D'`, at assignments whose corresponding
names have Boolean equality `⊤`. -/
theorem truth_eq_truth_of_eqVal_eq_top {α : Type*} {n : ℕ} {D D' : Set (BName.{v, w} B)}
    (hD : ∀ x ∈ D, ∃ y ∈ D', eqVal x y = ⊤) (hD' : ∀ y ∈ D', ∃ x ∈ D, eqVal x y = ⊤)
    (φ : Language.set.BoundedFormula α n) {v : α → D} {v' : α → D'} {xs : Fin n → D}
    {xs' : Fin n → D'} (hv : ∀ a, eqVal (v a).val (v' a).val = ⊤)
    (hxs : ∀ i, eqVal (xs i).val (xs' i).val = ⊤) :
    truth D φ v xs = truth D' φ v' xs' := by
  have hsum {m : ℕ} {ys : Fin m → D} {ys' : Fin m → D'}
      (hys : ∀ i, eqVal (ys i).val (ys' i).val = ⊤) (x : α ⊕ Fin m) :
      eqVal (Sum.elim v ys x).val (Sum.elim v' ys' x).val = ⊤ := by
    cases x with
    | inl a => exact hv a
    | inr i => exact hys i
  induction φ with
  | falsum => simp only [truth_falsum]
  | equal =>
    rw [truth_equal, truth_equal]
    exact eqVal_eq_of_eqVal_eq_top (hsum hxs _) (hsum hxs _)
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [truth_rel, truth_rel]
    exact memVal_eq_of_eqVal_eq_top (hsum hxs _) (hsum hxs _)
  | imp _ _ ih₁ ih₂ => rw [truth_imp, truth_imp, ih₁ hxs, ih₂ hxs]
  | all φ ih =>
    have hsnoc {d : D} {d' : D'} (h : eqVal d.val d'.val = ⊤) (i : Fin (_ + 1)) :
        eqVal (Fin.snoc (α := fun _ ↦ D) xs d i).val
          (Fin.snoc (α := fun _ ↦ D') xs' d' i).val = ⊤ := by
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using h
      | cast i => simpa only [Fin.snoc_castSucc] using hxs i
    rw [truth_all, truth_all]
    refine le_antisymm (le_iInf fun d' ↦ ?_) (le_iInf fun d ↦ ?_)
    · obtain ⟨d, hd, h⟩ := hD' d'.val d'.property
      exact (iInf_le _ ⟨d, hd⟩).trans_eq (ih (hsnoc h))
    · obtain ⟨d', hd', h⟩ := hD d.val d.property
      exact (iInf_le _ ⟨d', hd'⟩).trans_eq (ih (hsnoc h)).symm

end BName

/-- The separated quotient of the Boolean-valued universe over a frame `B`: Boolean-weighted names
up to Boolean equality `⊤`. Its elements are the separated names. -/
def SeparatedBName (B : Type v) [Order.Frame B] : Type (max v (w + 1)) :=
  Quotient (BName.separatedSetoid : Setoid (BName.{v, w} B))

namespace SeparatedBName

section Frame

variable {B : Type v} [Order.Frame B] {x y : BName.{v, w} B} {a b c : SeparatedBName.{v, w} B}

/-- The separated name of a name: its class up to Boolean equality `⊤`. -/
def mk : BName.{v, w} B → SeparatedBName.{v, w} B :=
  Quotient.mk BName.separatedSetoid

theorem mk_surjective : Function.Surjective (mk : BName.{v, w} B → SeparatedBName.{v, w} B) :=
  Quotient.mk_surjective

/-- Two names have the same separated name exactly when their Boolean equality is `⊤`. -/
@[simp]
theorem mk_eq_mk : mk x = mk y ↔ BName.eqVal x y = ⊤ :=
  Quotient.eq

/-- Induction principle for separated names: it suffices to treat the separated name of a name. -/
@[elab_as_elim]
theorem ind {motive : SeparatedBName.{v, w} B → Prop} (h : ∀ x, motive (mk x))
    (a : SeparatedBName.{v, w} B) : motive a :=
  Quotient.ind h a

/-- A function on names that takes the same value on names with Boolean equality `⊤` descends to
a function on separated names. -/
def lift {γ : Sort*} (f : BName.{v, w} B → γ) (h : ∀ x y, BName.eqVal x y = ⊤ → f x = f y) :
    SeparatedBName.{v, w} B → γ :=
  Quotient.lift f h

@[simp]
theorem lift_mk {γ : Sort*} (f : BName.{v, w} B → γ)
    (h : ∀ x y, BName.eqVal x y = ⊤ → f x = f y) (x : BName.{v, w} B) : lift f h (mk x) = f x :=
  (rfl)

/-- A function of two names that takes the same value on pairs of names with Boolean equality `⊤`
descends to a function of two separated names. -/
def lift₂ {γ : Sort*} (f : BName.{v, w} B → BName.{v, w} B → γ)
    (h : ∀ x₁ y₁ x₂ y₂, BName.eqVal x₁ x₂ = ⊤ → BName.eqVal y₁ y₂ = ⊤ → f x₁ y₁ = f x₂ y₂) :
    SeparatedBName.{v, w} B → SeparatedBName.{v, w} B → γ :=
  Quotient.lift₂ f h

@[simp]
theorem lift₂_mk_mk {γ : Sort*} (f : BName.{v, w} B → BName.{v, w} B → γ)
    (h : ∀ x₁ y₁ x₂ y₂, BName.eqVal x₁ x₂ = ⊤ → BName.eqVal y₁ y₂ = ⊤ → f x₁ y₁ = f x₂ y₂)
    (x y : BName.{v, w} B) : lift₂ f h (mk x) (mk y) = f x y :=
  (rfl)

/-- Boolean equality of separated names, descended from Boolean equality of names. -/
def eqVal : SeparatedBName.{v, w} B → SeparatedBName.{v, w} B → B :=
  Quotient.lift₂ BName.eqVal fun _ _ _ _ ↦ BName.eqVal_eq_of_eqVal_eq_top

/-- Boolean membership of separated names, descended from Boolean membership of names. -/
def memVal : SeparatedBName.{v, w} B → SeparatedBName.{v, w} B → B :=
  Quotient.lift₂ BName.memVal fun _ _ _ _ ↦ BName.memVal_eq_of_eqVal_eq_top

@[simp]
theorem eqVal_mk_mk (x y : BName.{v, w} B) : eqVal (mk x) (mk y) = BName.eqVal x y :=
  (rfl)

@[simp]
theorem memVal_mk_mk (x y : BName.{v, w} B) : memVal (mk x) (mk y) = BName.memVal x y :=
  (rfl)

/-- Lean equality of separated names is Boolean equality `⊤`. -/
@[simp]
theorem eqVal_eq_top_iff : eqVal a b = ⊤ ↔ a = b := by
  induction a using ind
  induction b using ind
  rw [eqVal_mk_mk, mk_eq_mk]

@[simp]
theorem eqVal_self (a : SeparatedBName.{v, w} B) : eqVal a a = ⊤ :=
  eqVal_eq_top_iff.2 rfl

theorem eqVal_comm (a b : SeparatedBName.{v, w} B) : eqVal a b = eqVal b a := by
  induction a using ind
  induction b using ind
  exact BName.eqVal_comm _ _

theorem eqVal_trans (a b c : SeparatedBName.{v, w} B) : eqVal a b ⊓ eqVal b c ≤ eqVal a c := by
  induction a using ind
  induction b using ind
  induction c using ind
  exact BName.eqVal_trans _ _ _

/-- Membership respects equality in its left argument. -/
theorem memVal_congr_left (a b c : SeparatedBName.{v, w} B) :
    eqVal a b ⊓ memVal a c ≤ memVal b c := by
  induction a using ind
  induction b using ind
  induction c using ind
  exact BName.memVal_congr_left _ _ _

/-- Membership respects equality in its right argument. -/
theorem memVal_congr_right (a b c : SeparatedBName.{v, w} B) :
    eqVal b c ⊓ memVal a b ≤ memVal a c := by
  induction a using ind
  induction b using ind
  induction c using ind
  exact BName.memVal_congr_right _ _ _

/-- The separated quotient is still Boolean-valued: every element `b` of `B` is the Boolean
equality of two separated names, namely of the names with the single child the empty name,
weighted `⊤` and `b` respectively. -/
theorem exists_eqVal_eq (b : B) : ∃ a c : SeparatedBName.{v, w} B, eqVal a c = b := by
  let e : BName.{v, w} B := .mk PEmpty PEmpty.elim PEmpty.elim
  refine ⟨mk (.mk PUnit (fun _ ↦ e) fun _ ↦ ⊤), mk (.mk PUnit (fun _ ↦ e) fun _ ↦ b), ?_⟩
  simp [BName.eqVal_mk_mk]

/-! ### Boolean values of formulas -/

variable (S : Set (SeparatedBName.{v, w} B)) {α β : Type*} {n : ℕ}

/-- A name whose separated name is the given member of `S`. -/
private noncomputable def out (a : S) : mk ⁻¹' S :=
  ⟨Quotient.out a.val, (congrArg (· ∈ S) (Quotient.out_eq a.val)).mpr a.property⟩

private theorem mk_out (a : S) : mk (out S a).val = a.val :=
  Quotient.out_eq a.val

/-- The Boolean value of a bounded formula of set theory over separated names, with its free
variables assigned separated names by `v` and its bound variables by `xs`, the quantifiers ranging
over the set `S`. It is the value `TauCeti.Forcing.BName.truth` over the names whose separated
names lie in `S`, at names representing the assignment; it does not depend on the representatives
or on the set of names chosen (`TauCeti.Forcing.SeparatedBName.truth_restrict`). Logical equality
is Boolean equality, membership is Boolean membership, implication is Heyting implication and `∀`
is the infimum over `S`. -/
noncomputable def truth {n : ℕ} (φ : Language.set.BoundedFormula α n) (v : α → S)
    (xs : Fin n → S) : B :=
  BName.truth (mk ⁻¹' S) φ (out S ∘ v) (out S ∘ xs)

variable {S} {v : α → S} {xs : Fin n → S}

/-- **Descent of the Boolean values of formulas.** Let `D` be a set of names whose separated names
are exactly the members of `S`. Then the Boolean value over `S` of a formula at the separated names
of an assignment in `D` is the Boolean value over `D` at that assignment. In particular this holds
for `S` the image of `D`, and for `D` the preimage of `S`. -/
theorem truth_restrict {D : Set (BName.{v, w} B)} (hD : MapsTo mk D S) (hS : SurjOn mk D S)
    (φ : Language.set.BoundedFormula α n) (v : α → D) (xs : Fin n → D) :
    truth S φ (hD.restrict mk D S ∘ v) (hD.restrict mk D S ∘ xs) = BName.truth D φ v xs :=
  BName.truth_eq_truth_of_eqVal_eq_top
    (fun _ hx ↦ (hS hx).imp fun _ ⟨hy, h⟩ ↦ ⟨hy, mk_eq_mk.1 h.symm⟩)
    (fun y hy ↦ ⟨y, hD hy, BName.eqVal_self y⟩) φ (fun _ ↦ mk_eq_mk.1 (mk_out S _))
    fun _ ↦ mk_eq_mk.1 (mk_out S _)

/-- Every assignment of separated names in `S` is the assignment of the separated names of an
assignment of names whose separated names lie in `S`. -/
private theorem exists_restrict_comp_eq {γ : Type*} (v : γ → S) :
    ∃ v₀ : γ → mk ⁻¹' S, (mapsTo_preimage mk S).restrict mk (mk ⁻¹' S) S ∘ v₀ = v :=
  ((mapsTo_preimage mk S).restrict_surjective_iff.2 mk_surjective.surjOn_preimage).comp_left v

private theorem mk_sumElim_out (v : α → S) (xs : Fin n → S) (x : α ⊕ Fin n) :
    mk (Sum.elim (out S ∘ v) (out S ∘ xs) x).val = (Sum.elim v xs x).val := by
  cases x <;> exact mk_out S _

/-! ### Recursive equations -/

@[simp]
theorem truth_falsum : truth S (falsum : Language.set.BoundedFormula α n) v xs = ⊥ :=
  BName.truth_falsum

@[simp]
theorem truth_bot : truth S (⊥ : Language.set.BoundedFormula α n) v xs = ⊥ :=
  truth_falsum

/-- Logical equality is interpreted by Boolean equality. -/
@[simp]
theorem truth_equal (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truth S (equal t₁ t₂) v xs =
      eqVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val := by
  rw [truth, BName.truth_equal, ← eqVal_mk_mk, mk_sumElim_out, mk_sumElim_out]

@[simp]
theorem truth_bdEqual (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truth S (t₁.bdEqual t₂) v xs =
      eqVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val :=
  truth_equal t₁ t₂

/-- The membership symbol is interpreted by Boolean membership. -/
@[simp]
theorem truth_rel (R : Language.set.Relations 2) (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) :
    truth S (rel R ts) v xs =
      memVal (Sum.elim v xs (ts 0).toVar).val (Sum.elim v xs (ts 1).toVar).val := by
  rw [truth, BName.truth_rel, ← memVal_mk_mk, mk_sumElim_out, mk_sumElim_out]

@[simp]
theorem truth_mem_boundedFormula₂ (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) :
    truth S (mem.boundedFormula₂ t₁ t₂) v xs =
      memVal (Sum.elim v xs t₁.toVar).val (Sum.elim v xs t₂.toVar).val :=
  truth_rel _ _

@[simp]
theorem truth_imp (φ ψ : Language.set.BoundedFormula α n) :
    truth S (φ.imp ψ) v xs = truth S φ v xs ⇨ truth S ψ v xs :=
  BName.truth_imp φ ψ

/-- The universal quantifier is interpreted by the infimum over the domain `S`. -/
@[simp]
theorem truth_all (φ : Language.set.BoundedFormula α (n + 1)) :
    truth S φ.all v xs = ⨅ d : S, truth S φ v (Fin.snoc xs d) := by
  obtain ⟨v₀, rfl⟩ := exists_restrict_comp_eq v
  obtain ⟨xs₀, rfl⟩ := exists_restrict_comp_eq xs
  have hS := mk_surjective.surjOn_preimage (t := S)
  rw [truth_restrict _ hS, BName.truth_all]
  simp only [← truth_restrict (mapsTo_preimage mk S) hS, Fin.comp_snoc]
  exact ((mapsTo_preimage mk S).restrict_surjective_iff.2 hS).iInf_comp
    fun d ↦ truth S φ _ (Fin.snoc _ d)

@[simp]
theorem truth_not (φ : Language.set.BoundedFormula α n) :
    truth S φ.not v xs = (truth S φ v xs)ᶜ := by
  simp [BoundedFormula.not]

@[simp]
theorem truth_top : truth S (⊤ : Language.set.BoundedFormula α n) v xs = ⊤ := by
  simp [top_def]

/-! ### Extensionality -/

/-- The Boolean value of a formula over separated names is extensional: if `b` lies below the
Boolean equality of the separated names assigned to each variable by two assignments, then together
with `b` the value under the first assignment lies below the value under the second. -/
theorem inf_truth_le_truth {b : B} (φ : Language.set.BoundedFormula α n) {v v' : α → S}
    {xs xs' : Fin n → S} (hv : ∀ a, b ≤ eqVal (v a).val (v' a).val)
    (hxs : ∀ i, b ≤ eqVal (xs i).val (xs' i).val) :
    b ⊓ truth S φ v xs ≤ truth S φ v' xs' := by
  obtain ⟨v₀, rfl⟩ := exists_restrict_comp_eq v
  obtain ⟨xs₀, rfl⟩ := exists_restrict_comp_eq xs
  obtain ⟨v₀', rfl⟩ := exists_restrict_comp_eq v'
  obtain ⟨xs₀', rfl⟩ := exists_restrict_comp_eq xs'
  have hS := mk_surjective.surjOn_preimage (t := S)
  rw [truth_restrict _ hS, truth_restrict _ hS]
  refine BName.inf_truth_le_truth φ (fun a ↦ ?_) fun i ↦ ?_
  · simpa using hv a
  · simpa using hxs i

/-! ### Syntactic operations on formulas -/

/-- The Boolean value of a relabelled formula. -/
@[simp]
theorem truth_relabel {m : ℕ} (g : α → β ⊕ Fin m) (φ : Language.set.BoundedFormula α n)
    (v : β → S) (xs : Fin (m + n) → S) :
    truth S (φ.relabel g) v xs =
      truth S φ (Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) (xs ∘ Fin.natAdd m) := by
  obtain ⟨v₀, rfl⟩ := exists_restrict_comp_eq v
  obtain ⟨xs₀, rfl⟩ := exists_restrict_comp_eq xs
  have hS := mk_surjective.surjOn_preimage (t := S)
  rw [truth_restrict _ hS, BName.truth_relabel, ← truth_restrict (mapsTo_preimage mk S) hS]
  simp only [← Function.comp_assoc, Sum.comp_elim]

/-- The Boolean value of a formula whose bound variables from `m` on are raised by `n'`. -/
theorem truth_liftAt {n' m : ℕ} (φ : Language.set.BoundedFormula α n) (v : α → S)
    (xs : Fin (n + n') → S) (hmn : m ≤ n) :
    truth S (φ.liftAt n' m) v xs =
      truth S φ v (xs ∘ fun i ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') := by
  obtain ⟨v₀, rfl⟩ := exists_restrict_comp_eq v
  obtain ⟨xs₀, rfl⟩ := exists_restrict_comp_eq xs
  have hS := mk_surjective.surjOn_preimage (t := S)
  rw [truth_restrict _ hS, BName.truth_liftAt _ _ _ hmn,
    ← truth_restrict (mapsTo_preimage mk S) hS, Function.comp_assoc]

/-- Lifting the last bound variable leaves it unused. -/
@[simp]
theorem truth_liftAt_one_self (φ : Language.set.BoundedFormula α n) (v : α → S)
    (xs : Fin (n + 1) → S) :
    truth S (φ.liftAt 1 n) v xs = truth S φ v (xs ∘ Fin.castSucc) := by
  rw [truth_liftAt φ v xs le_rfl]
  congr 1
  funext i
  simp [Fin.castSucc]

/-- The Boolean value of a formula after capture-avoiding substitution of terms for its free
variables. -/
@[simp]
theorem truth_subst (φ : Language.set.BoundedFormula α n) (tf : α → Language.set.Term β)
    (v : β → S) (xs : Fin n → S) :
    truth S (φ.subst tf) v xs = truth S φ (fun a ↦ v (tf a).toVar) xs := by
  obtain ⟨v₀, rfl⟩ := exists_restrict_comp_eq v
  obtain ⟨xs₀, rfl⟩ := exists_restrict_comp_eq xs
  have hS := mk_surjective.surjOn_preimage (t := S)
  rw [truth_restrict _ hS, BName.truth_subst, ← truth_restrict (mapsTo_preimage mk S) hS]
  rfl

end Frame

section CompleteBooleanAlgebra

variable {B : Type v} [CompleteBooleanAlgebra B] {S : Set (SeparatedBName.{v, w} B)}
  {α : Type*} {n : ℕ} {v : α → S} {xs : Fin n → S}

@[simp]
theorem truth_inf (φ ψ : Language.set.BoundedFormula α n) :
    truth S (φ ⊓ ψ) v xs = truth S φ v xs ⊓ truth S ψ v xs := by
  simp [inf_def, himp_eq, inf_comm]

@[simp]
theorem truth_sup (φ ψ : Language.set.BoundedFormula α n) :
    truth S (φ ⊔ ψ) v xs = truth S φ v xs ⊔ truth S ψ v xs := by
  simp [sup_def, himp_eq, sup_comm]

@[simp]
theorem truth_iff (φ ψ : Language.set.BoundedFormula α n) :
    truth S (φ.iff ψ) v xs = bihimp (truth S φ v xs) (truth S ψ v xs) := by
  simp [BoundedFormula.iff, bihimp, inf_comm]

/-- The existential quantifier is interpreted by the supremum over the domain `S`. -/
@[simp]
theorem truth_ex (φ : Language.set.BoundedFormula α (n + 1)) :
    truth S φ.ex v xs = ⨆ d : S, truth S φ v (Fin.snoc xs d) := by
  simp [BoundedFormula.ex, compl_iInf]

end CompleteBooleanAlgebra

end SeparatedBName

end TauCeti.Forcing
