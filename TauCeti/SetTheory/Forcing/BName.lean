/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.SetTheory.Ordinal.Family

/-!
# Boolean-weighted names and their Boolean equality and membership

A Boolean-weighted name over a complete lattice of truth values `B` is a well-founded tree whose
children carry weights in `B`: the name `mk ι child weight` has the children `child i`, and
`weight i` is a lower bound for the truth value of the assertion that `child i` belongs to it.
That truth value can be larger, for instance when the same child also occurs at another index
with a larger weight. These names are the elements of the Boolean-valued universe of set theory
over a complete Boolean algebra `B`. Child indices live in a universe `w` separate from the
universe of `B`, as in Mathlib's pre-sets `PSet`.

Boolean equality and membership are defined by the usual simultaneous recursion: membership in a
name is the weighted join of equality with its children,
`⟦x ∈ y⟧ = ⨆ j, w_y j ⊓ ⟦x = y_j⟧`,
and equality is mutual inclusion,
`⟦x = y⟧ = (⨅ i, wₓ i ⇨ ⟦xᵢ ∈ y⟧) ⊓ (⨅ j, w_y j ⇨ ⟦y_j ∈ x⟧)`.
They satisfy the equality laws of first-order logic with truth values in `B`: equality is
reflexive, symmetric and transitive, and membership respects equality in both arguments. These
are the atomic values from which the Boolean values of formulas of set theory are built.

The constructions and laws only use that `B` is a frame (a complete Heyting algebra), so they are
stated for `Order.Frame B`; this covers every complete Boolean algebra, and also gives the
Heyting-valued universe over a frame.

## Main declarations

* `TauCeti.Forcing.BName B`: Boolean-weighted names with coefficients in `B`, with the accessors
  `TauCeti.Forcing.BName.Index`, `TauCeti.Forcing.BName.child` and
  `TauCeti.Forcing.BName.weight`.
* `TauCeti.Forcing.BName.rank`: the ordinal rank of a name, which strictly decreases from a name
  to its children.
* `TauCeti.Forcing.BName.eqVal`, `TauCeti.Forcing.BName.memVal`: Boolean equality and membership.
* `TauCeti.Forcing.BName.eqVal_eq_iInf_himp_memVal`: equality is mutual inclusion.
* `TauCeti.Forcing.BName.compl_eqVal`: in a complete Boolean algebra, the complement of `⟦x = y⟧`
  is the join of the values `wₓ i \ ⟦xᵢ ∈ y⟧` and `w_y j \ ⟦y_j ∈ x⟧`.
* `TauCeti.Forcing.BName.eqVal_self`, `TauCeti.Forcing.BName.eqVal_comm`,
  `TauCeti.Forcing.BName.eqVal_trans`: reflexivity, symmetry and transitivity of equality.
* `TauCeti.Forcing.BName.memVal_congr_left`, `TauCeti.Forcing.BName.memVal_congr_right`:
  substitution of equals in either argument of membership.
* `TauCeti.Forcing.BName.eqVal_congr`, `TauCeti.Forcing.BName.memVal_congr`: substitution of
  equals in both arguments of equality and of membership.
* `TauCeti.Forcing.BName.le_eqVal_of_refinement`: splitting the weights of the children of a name
  into families with the same suprema preserves the name up to Boolean equality.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapter 14.
* Jesse Michael Han and Floris van Doorn, *A formal proof of the independence of the continuum
  hypothesis*, CPP 2020: the Flypitch project formalizes the same names, equality and membership
  in Lean 3 as `bSet`, `bv_eq` and `mem`.
-/

public section

universe v w

namespace TauCeti.Forcing

/-- Well-founded Boolean-weighted names with coefficients in `B`: a name `mk ι child weight` has
the children `child i` for `i : ι`, and `weight i` is a lower bound for the truth value
`memVal (child i) (mk ι child weight)` of the assertion that `child i` belongs to the name (see
`weight_le_memVal_child`). That value can be larger, for instance when the same child also occurs
at another index with a larger weight. -/
inductive BName (B : Type v) : Type (max v (w + 1))
  | mk (ι : Type w) (child : ι → BName B) (weight : ι → B)

namespace BName

variable {B : Type v}

/-! ### Children, weights and rank -/

-- The three accessors are exposed so that their values on `mk` reduce in downstream statements,
-- such as `child_mk`, whose type mentions `(mk ι c wt).Index`.

/-- The index type of the children of a name. -/
@[expose]
def Index : BName.{v, w} B → Type w
  | mk ι _ _ => ι

/-- The children of a name. -/
@[expose]
def child : (x : BName.{v, w} B) → x.Index → BName.{v, w} B
  | mk _ c _ => c

/-- The weights of the children of a name. -/
@[expose]
def weight : (x : BName.{v, w} B) → x.Index → B
  | mk _ _ wt => wt

@[simp]
theorem index_mk (ι : Type w) (c : ι → BName.{v, w} B) (wt : ι → B) : (mk ι c wt).Index = ι :=
  (rfl)

@[simp]
theorem child_mk (ι : Type w) (c : ι → BName.{v, w} B) (wt : ι → B) : (mk ι c wt).child = c :=
  (rfl)

@[simp]
theorem weight_mk (ι : Type w) (c : ι → BName.{v, w} B) (wt : ι → B) :
    (mk ι c wt).weight = wt :=
  (rfl)

/-- A name is determined by its children and their weights. -/
@[simp]
theorem eta (x : BName.{v, w} B) : mk x.Index x.child x.weight = x := by
  cases x
  rfl

/-- The ordinal rank of a name: the least ordinal strictly above the ranks of its children. -/
noncomputable def rank : BName.{v, w} B → Ordinal.{w}
  | mk _ c _ => ⨆ i, Order.succ (rank (c i))

@[simp]
theorem rank_mk (ι : Type w) (c : ι → BName.{v, w} B) (wt : ι → B) :
    rank (mk ι c wt) = ⨆ i, Order.succ (rank (c i)) := by
  rw [rank]

theorem rank_def (x : BName.{v, w} B) : rank x = ⨆ i, Order.succ (rank (x.child i)) := by
  cases x
  exact rank_mk _ _ _

/-- The rank strictly decreases from a name to each of its children. -/
theorem rank_child_lt (x : BName.{v, w} B) (i : x.Index) : rank (x.child i) < rank x := by
  rw [rank_def x, ← Order.succ_le_iff]
  exact Ordinal.le_iSup (fun i ↦ Order.succ (rank (x.child i))) i

theorem rank_le_iff {x : BName.{v, w} B} {o : Ordinal.{w}} :
    rank x ≤ o ↔ ∀ i, rank (x.child i) < o := by
  rw [rank_def x, Ordinal.iSup_le_iff]
  simp only [Order.succ_le_iff]

theorem lt_rank_iff {x : BName.{v, w} B} {o : Ordinal.{w}} :
    o < rank x ↔ ∃ i, o ≤ rank (x.child i) := by
  simpa only [not_le, not_forall, not_lt] using rank_le_iff.not

/-! ### Boolean equality and membership -/

section Frame

variable [Order.Frame B]

/-- Boolean equality of names, by mutual inclusion:
`⟦x = y⟧ = (⨅ i, wₓ i ⇨ ⨆ j, w_y j ⊓ ⟦xᵢ = y_j⟧) ⊓ (⨅ j, w_y j ⇨ ⨆ i, wₓ i ⊓ ⟦xᵢ = y_j⟧)`.
In terms of membership this is `TauCeti.Forcing.BName.eqVal_eq_iInf_himp_memVal`. -/
def eqVal : BName.{v, w} B → BName.{v, w} B → B
  | mk _ cx wx, mk _ cy wy =>
      (⨅ i, wx i ⇨ ⨆ j, wy j ⊓ eqVal (cx i) (cy j)) ⊓
        (⨅ j, wy j ⇨ ⨆ i, wx i ⊓ eqVal (cx i) (cy j))

/-- Boolean membership of names, the weighted join of equality with the children:
`⟦x ∈ y⟧ = ⨆ j, w_y j ⊓ ⟦x = y_j⟧`. -/
def memVal (x : BName.{v, w} B) : BName.{v, w} B → B
  | mk _ cy wy => ⨆ j, wy j ⊓ eqVal x (cy j)

/-- The recursive equation of Boolean equality. -/
theorem eqVal_mk_mk {ι κ : Type w} (cx : ι → BName.{v, w} B) (wx : ι → B)
    (cy : κ → BName.{v, w} B) (wy : κ → B) :
    eqVal (mk ι cx wx) (mk κ cy wy) =
      (⨅ i, wx i ⇨ ⨆ j, wy j ⊓ eqVal (cx i) (cy j)) ⊓
        (⨅ j, wy j ⇨ ⨆ i, wx i ⊓ eqVal (cx i) (cy j)) := by
  rw [eqVal]

/-- The defining equation of Boolean membership. -/
theorem memVal_mk (x : BName.{v, w} B) {κ : Type w} (cy : κ → BName.{v, w} B) (wy : κ → B) :
    memVal x (mk κ cy wy) = ⨆ j, wy j ⊓ eqVal x (cy j) := by
  rw [memVal]

theorem memVal_def (x y : BName.{v, w} B) :
    memVal x y = ⨆ j, y.weight j ⊓ eqVal x (y.child j) := by
  cases y
  exact memVal_mk _ _ _

/-- Boolean equality is symmetric. -/
theorem eqVal_comm (x y : BName.{v, w} B) : eqVal x y = eqVal y x := by
  induction x generalizing y with
  | mk ι cx wx ih =>
    cases y
    simp only [eqVal_mk_mk, ih]
    exact inf_comm _ _

/-- Boolean equality is mutual inclusion: `⟦x = y⟧` is the meet of the values `wₓ i ⇨ ⟦xᵢ ∈ y⟧`
and `w_y j ⇨ ⟦y_j ∈ x⟧`. -/
theorem eqVal_eq_iInf_himp_memVal (x y : BName.{v, w} B) :
    eqVal x y = (⨅ i, x.weight i ⇨ memVal (x.child i) y) ⊓
      ⨅ j, y.weight j ⇨ memVal (y.child j) x := by
  cases x with
  | mk ι cx wx =>
    cases y with
    | mk κ cy wy =>
      simp only [eqVal_mk_mk, memVal_mk, child_mk, weight_mk]
      refine congrArg _ (iInf_congr fun j ↦ ?_)
      simp only [eqVal_comm (cy j)]

/-- A truth value lies below `⟦x = y⟧` exactly when, together with the weight of a child of
either name, it lies below the membership of that child in the other name. -/
theorem le_eqVal_iff {x y : BName.{v, w} B} {b : B} :
    b ≤ eqVal x y ↔ (∀ i, b ⊓ x.weight i ≤ memVal (x.child i) y) ∧
      ∀ j, b ⊓ y.weight j ≤ memVal (y.child j) x := by
  simp only [eqVal_eq_iInf_himp_memVal, le_inf_iff, le_iInf_iff, le_himp_iff]

theorem eqVal_eq_top_iff {x y : BName.{v, w} B} :
    eqVal x y = ⊤ ↔ (∀ i, x.weight i ≤ memVal (x.child i) y) ∧
      ∀ j, y.weight j ≤ memVal (y.child j) x := by
  simp only [← top_le_iff, le_eqVal_iff, top_inf_eq]

/-- Together with `⟦x = y⟧`, the weight of a child of `x` lies below the membership of that child
in `y`. -/
theorem eqVal_inf_weight_le_memVal (x y : BName.{v, w} B) (i : x.Index) :
    eqVal x y ⊓ x.weight i ≤ memVal (x.child i) y :=
  (le_eqVal_iff.1 le_rfl).1 i

/-- Boolean equality is reflexive. -/
@[simp]
theorem eqVal_self (x : BName.{v, w} B) : eqVal x x = ⊤ := by
  induction x with
  | mk ι c wt ih =>
    have h (i : ι) : wt i ≤ memVal (c i) (mk ι c wt) := by
      rw [memVal_mk]
      exact le_iSup_of_le i (by rw [ih, inf_top_eq])
    exact eqVal_eq_top_iff.2 ⟨h, h⟩

/-- The weight of a child of `x` lies below the membership of that child in `x`. -/
theorem weight_le_memVal_child (x : BName.{v, w} B) (i : x.Index) :
    x.weight i ≤ memVal (x.child i) x := by
  simpa using eqVal_inf_weight_le_memVal x x i

/-- Substitution of equals in the right argument of membership, for a name `u` through which
equality is transitive along the children of `a` and `b`. -/
private theorem eqVal_inf_memVal_le_of_forall {u a b : BName.{v, w} B}
    (h : ∀ j k, eqVal u (a.child j) ⊓ eqVal (a.child j) (b.child k) ≤ eqVal u (b.child k)) :
    eqVal a b ⊓ memVal u a ≤ memVal u b := by
  rw [memVal_def u a, inf_iSup_eq]
  refine iSup_le fun j ↦ ?_
  calc eqVal a b ⊓ (a.weight j ⊓ eqVal u (a.child j))
      _ = (eqVal a b ⊓ a.weight j) ⊓ eqVal u (a.child j) := (inf_assoc _ _ _).symm
      _ ≤ memVal (a.child j) b ⊓ eqVal u (a.child j) :=
        inf_le_inf_right _ (eqVal_inf_weight_le_memVal a b j)
      _ = ⨆ k, b.weight k ⊓ (eqVal u (a.child j) ⊓ eqVal (a.child j) (b.child k)) := by
        rw [memVal_def, iSup_inf_eq]
        simp only [inf_assoc, inf_comm (eqVal (a.child j) _)]
      _ ≤ memVal u b := by
        rw [memVal_def]
        exact iSup_mono fun k ↦ inf_le_inf_left _ (h j k)

/-- Boolean equality is transitive. -/
theorem eqVal_trans (x y z : BName.{v, w} B) : eqVal x y ⊓ eqVal y z ≤ eqVal x z := by
  induction x generalizing y z with
  | mk ι cx wx ih =>
    refine le_eqVal_iff.2 ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · -- A child of `x` with its weight lies in `y`, hence in `z`.
      calc eqVal (mk ι cx wx) y ⊓ eqVal y z ⊓ (mk ι cx wx).weight i
          _ ≤ eqVal y z ⊓ memVal (cx i) y := by
            rw [inf_right_comm, inf_comm]
            exact inf_le_inf_left _ (eqVal_inf_weight_le_memVal _ y i)
          _ ≤ memVal (cx i) z := eqVal_inf_memVal_le_of_forall fun j k ↦ ih i _ _
    · -- A child of `z` with its weight lies in `y`, hence in `x`.
      calc eqVal (mk ι cx wx) y ⊓ eqVal y z ⊓ z.weight k
          _ ≤ eqVal y (mk ι cx wx) ⊓ memVal (z.child k) y := by
            rw [inf_assoc, eqVal_comm y z, eqVal_comm _ y]
            exact inf_le_inf_left _ (eqVal_inf_weight_le_memVal z y k)
          _ ≤ memVal (z.child k) (mk ι cx wx) := eqVal_inf_memVal_le_of_forall fun j i ↦ by
            simp only [child_mk]
            rw [eqVal_comm (z.child k) (y.child j), eqVal_comm (y.child j) (cx i),
              eqVal_comm (z.child k) (cx i), inf_comm]
            exact ih i _ _

/-- Membership respects equality in its left argument: `⟦x = y⟧ ⊓ ⟦x ∈ z⟧ ≤ ⟦y ∈ z⟧`. -/
theorem memVal_congr_left (x y z : BName.{v, w} B) : eqVal x y ⊓ memVal x z ≤ memVal y z := by
  rw [memVal_def, memVal_def, inf_iSup_eq]
  refine iSup_mono fun k ↦ ?_
  rw [inf_left_comm, eqVal_comm x y]
  exact inf_le_inf_left _ (eqVal_trans _ _ _)

/-- Membership respects equality in its right argument: `⟦y = z⟧ ⊓ ⟦x ∈ y⟧ ≤ ⟦x ∈ z⟧`. -/
theorem memVal_congr_right (x y z : BName.{v, w} B) : eqVal y z ⊓ memVal x y ≤ memVal x z :=
  eqVal_inf_memVal_le_of_forall fun _ _ ↦ eqVal_trans _ _ _

/-- Equality respects equality in both arguments:
`⟦x = x'⟧ ⊓ ⟦y = y'⟧ ⊓ ⟦x = y⟧ ≤ ⟦x' = y'⟧`. -/
theorem eqVal_congr (x x' y y' : BName.{v, w} B) :
    eqVal x x' ⊓ eqVal y y' ⊓ eqVal x y ≤ eqVal x' y' :=
  calc eqVal x x' ⊓ eqVal y y' ⊓ eqVal x y
      _ = eqVal x' x ⊓ eqVal x y ⊓ eqVal y y' := by rw [eqVal_comm x x', inf_right_comm]
      _ ≤ eqVal x' y ⊓ eqVal y y' := inf_le_inf_right _ (eqVal_trans _ _ _)
      _ ≤ eqVal x' y' := eqVal_trans _ _ _

/-- Membership respects equality in both arguments:
`⟦x = x'⟧ ⊓ ⟦y = y'⟧ ⊓ ⟦x ∈ y⟧ ≤ ⟦x' ∈ y'⟧`. -/
theorem memVal_congr (x x' y y' : BName.{v, w} B) :
    eqVal x x' ⊓ eqVal y y' ⊓ memVal x y ≤ memVal x' y' :=
  calc eqVal x x' ⊓ eqVal y y' ⊓ memVal x y
      _ = eqVal y y' ⊓ (eqVal x x' ⊓ memVal x y) := by rw [inf_comm (eqVal x x'), inf_assoc]
      _ ≤ eqVal y y' ⊓ memVal x' y := inf_le_inf_left _ (memVal_congr_left _ _ _)
      _ ≤ memVal x' y' := memVal_congr_right _ _ _

/-- Boolean equality is unchanged when both names are replaced by names with Boolean equality `⊤`
to them. -/
theorem eqVal_eq_of_eqVal_eq_top {x x' y y' : BName.{v, w} B} (hx : eqVal x x' = ⊤)
    (hy : eqVal y y' = ⊤) : eqVal x y = eqVal x' y' := by
  have key {x x' y y' : BName.{v, w} B} (hx : eqVal x x' = ⊤) (hy : eqVal y y' = ⊤) :
      eqVal x y ≤ eqVal x' y' := by
    simpa [hx, hy] using eqVal_congr x x' y y'
  exact le_antisymm (key hx hy) (key ((eqVal_comm _ _).trans hx) ((eqVal_comm _ _).trans hy))

/-- Boolean membership is unchanged when both names are replaced by names with Boolean equality
`⊤` to them. -/
theorem memVal_eq_of_eqVal_eq_top {x x' y y' : BName.{v, w} B} (hx : eqVal x x' = ⊤)
    (hy : eqVal y y' = ⊤) : memVal x y = memVal x' y' := by
  have key {x x' y y' : BName.{v, w} B} (hx : eqVal x x' = ⊤) (hy : eqVal y y' = ⊤) :
      memVal x y ≤ memVal x' y' := by
    simpa [hx, hy] using memVal_congr x x' y y'
  exact le_antisymm (key hx hy) (key ((eqVal_comm _ _).trans hx) ((eqVal_comm _ _).trans hy))

/-- **Refinement.** Let `f` send each child of `y` to a child of `x` whose weight is at least its
own, and to which it is Boolean-equal to at least `b`, in such a way that the weight of each child
of `x` is covered by the weights of the children of `y` sent to it. Then `y` and `x` are
Boolean-equal to at least `b`. With `b = ⊤`, a name is Boolean-equal to any name obtained by
splitting the weight of each child into a family of smaller weights with the same supremum. -/
theorem le_eqVal_of_refinement {x y : BName.{v, w} B} {b : B} (f : y.Index → x.Index)
    (hchild : ∀ j, b ≤ eqVal (y.child j) (x.child (f j)))
    (hweight : ∀ j, y.weight j ≤ x.weight (f j))
    (hcover : ∀ i, x.weight i ≤ ⨆ (j) (_ : f j = i), y.weight j) : b ≤ eqVal y x := by
  refine le_eqVal_iff.2 ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [memVal_def, inf_comm]
    exact le_iSup_of_le (f j) (inf_le_inf (hweight j) (hchild j))
  · calc b ⊓ x.weight i
        _ ≤ ⨆ (j) (_ : f j = i), b ⊓ y.weight j := by
          simpa only [inf_iSup_eq] using inf_le_inf_left b (hcover i)
        _ ≤ memVal (x.child i) y := by
          rw [memVal_def]
          refine iSup_mono fun j ↦ iSup_le fun hj ↦ ?_
          rw [inf_comm, eqVal_comm, ← hj]
          exact inf_le_inf_left _ (hchild j)

end Frame

/-- In a complete Boolean algebra, the complement of `⟦x = y⟧` is the join of the values
`wₓ i \ ⟦xᵢ ∈ y⟧` and `w_y j \ ⟦y_j ∈ x⟧`: two names fail to be equal to the extent that a child
of one, with its weight, fails to belong to the other. -/
theorem compl_eqVal [CompleteBooleanAlgebra B] (x y : BName.{v, w} B) :
    (eqVal x y)ᶜ = (⨆ i, x.weight i \ memVal (x.child i) y) ⊔
      ⨆ j, y.weight j \ memVal (y.child j) x := by
  simp only [eqVal_eq_iInf_himp_memVal, compl_inf, compl_iInf, compl_himp]

end BName

end TauCeti.Forcing
