/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Hom
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# The crystal of lists in a Kashiwara crystal

For a crystal `B` over a Cartan datum, the lists of elements of `B` form a crystal. The empty list
`[]` is the element of the trivial crystal, of weight `0` and with `εᵢ = φᵢ = 0`, and the list
`[x₁, …, xₙ]` stands for `x₁ ⊗ (⋯ ⊗ (xₙ ⊗ []))`. The structure is determined by the rule for
`x :: l`, which is the tensor product rule for `x ⊗ l`.

If `B` is seminormal, then the last factor `[]` changes nothing, and the lists of length `n ≥ 1`
form the tensor power `B^⊗n`. In general it does: the element of `T_λ` has `εᵢ = -∞`, but the list
with that one element has `εᵢ = -⟨λ, hᵢ⟩`.

## Main definitions

* `TauCeti.KashiwaraCrystal.trivial`: the one-element crystal of weight `0` with `εᵢ = φᵢ = 0`.
* `TauCeti.KashiwaraCrystal.sigma`: the direct sum of a family of crystals.
* `TauCeti.KashiwaraCrystal.list`: the crystal of lists.

## Main results

* `TauCeti.KashiwaraCrystal.list_e_cons`, `TauCeti.KashiwaraCrystal.list_f_cons`: the root operators
  on `x :: l`.
* `TauCeti.KashiwaraCrystal.IsSeminormal.list_ε_singleton` and the lemmas after it: a list with one
  entry `x` behaves as `x` in a seminormal crystal.
* `TauCeti.KashiwaraCrystal.IsSeminormal.list`: lists in a seminormal crystal form a seminormal
  crystal.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

/-! ### The trivial crystal -/

variable (D) in
/-- The **trivial crystal**: one element of weight `0` with `εᵢ = φᵢ = 0`, killed by all root
operators. It is seminormal, unlike `TauCeti.KashiwaraCrystal.ofWeight D 0`. -/
def trivial : KashiwaraCrystal D Unit where
  wt _ := 0
  e _ _ := none
  f _ _ := none
  ε _ _ := 0
  φ _ _ := 0
  φ_eq_ε_add _ _ := by simp
  f_eq_some_iff := by simp
  wt_of_e_eq_some := by simp
  ε_of_e_eq_some := by simp
  e_eq_none_of_ε_eq_bot := by simp

section Trivial

variable (i : ι) (x : Unit)

@[simp] theorem trivial_wt : (trivial D).wt x = 0 := (rfl)

@[simp] theorem trivial_e : (trivial D).e i x = none := (rfl)

@[simp] theorem trivial_f : (trivial D).f i x = none := (rfl)

@[simp] theorem trivial_ε : (trivial D).ε i x = 0 := (rfl)

@[simp] theorem trivial_φ : (trivial D).φ i x = 0 := (rfl)

/-- The trivial crystal is seminormal. -/
theorem isSeminormal_trivial : (trivial D).IsSeminormal :=
  isSeminormal_iff.2 (by simp)

end Trivial

/-- The transport of a seminormal crystal along a bijection is seminormal. -/
theorem IsSeminormal.transport {B B' : Type*} {c : KashiwaraCrystal D B} (hc : c.IsSeminormal)
    (σ : B ≃ B') : (c.transport σ).IsSeminormal :=
  isSeminormal_iff.2 fun i x => by simpa using isSeminormal_iff.1 hc i (σ.symm x)

/-! ### Direct sums -/

section Sigma

variable {κ : Type*} {B : κ → Type*} (c : ∀ k, KashiwaraCrystal D (B k))

/-- The **direct sum** of a family of crystals: the disjoint union of the underlying types, on which
the root operators act within each summand. -/
def sigma : KashiwaraCrystal D (Σ k, B k) where
  wt x := (c x.1).wt x.2
  e i x := ((c x.1).e i x.2).map (Sigma.mk x.1)
  f i x := ((c x.1).f i x.2).map (Sigma.mk x.1)
  ε i x := (c x.1).ε i x.2
  φ i x := (c x.1).φ i x.2
  φ_eq_ε_add i x := (c x.1).φ_eq_ε_add i x.2
  f_eq_some_iff {i x y} := by
    obtain ⟨k, x⟩ := x
    obtain ⟨l, y⟩ := y
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨z, hz, h⟩
      cases h
      exact ⟨x, (c _).f_eq_some_iff.1 hz, rfl⟩
    · rintro ⟨z, hz, h⟩
      cases h
      exact ⟨y, (c _).f_eq_some_iff.2 hz, rfl⟩
  wt_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (c x.1).wt_of_e_eq_some hz
  ε_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (c x.1).ε_of_e_eq_some hz
  e_eq_none_of_ε_eq_bot h := by simp [(c _).e_eq_none_of_ε_eq_bot h]

variable (i : ι) (x : Σ k, B k)

@[simp] theorem sigma_wt : (sigma c).wt x = (c x.1).wt x.2 := (rfl)

@[simp] theorem sigma_e : (sigma c).e i x = ((c x.1).e i x.2).map (Sigma.mk x.1) := (rfl)

@[simp] theorem sigma_f : (sigma c).f i x = ((c x.1).f i x.2).map (Sigma.mk x.1) := (rfl)

@[simp] theorem sigma_ε : (sigma c).ε i x = (c x.1).ε i x.2 := (rfl)

@[simp] theorem sigma_φ : (sigma c).φ i x = (c x.1).φ i x.2 := (rfl)

variable {c} in
/-- A direct sum of seminormal crystals is seminormal. -/
theorem IsSeminormal.sigma (hc : ∀ k, (c k).IsSeminormal) : (sigma c).IsSeminormal :=
  isSeminormal_iff.2 fun i x => by simpa using isSeminormal_iff.1 (hc x.1) i x.2

end Sigma

/-! ### Lists -/

section List

variable {B : Type*} (c : KashiwaraCrystal D B)

/-- The lists of length `0` are one element. -/
private def nilEquiv (B : Type*) : Unit ≃ {l : List B // l.length = 0} where
  toFun _ := ⟨[], rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv l := Subtype.ext (List.length_eq_zero_iff.1 l.property).symm

/-- A list of length `n + 1` is its head and its tail. -/
private def consEquiv (B : Type*) (n : ℕ) :
    B × {l : List B // l.length = n} ≃ {l : List B // l.length = n + 1} where
  toFun x := ⟨x.1 :: x.2.val, by simp [x.2.property]⟩
  invFun
    | ⟨x :: l, h⟩ => (x, ⟨l, by simpa using h⟩)
  left_inv _ := rfl
  right_inv
    | ⟨_ :: _, _⟩ => rfl

/-- The tensor powers of a crystal with a last factor from the trivial crystal, on the lists of a
given length. -/
private def vector : (n : ℕ) → KashiwaraCrystal D {l : List B // l.length = n}
  | 0 => (trivial D).transport (nilEquiv B)
  | n + 1 => (c.tensor (vector n)).transport (consEquiv B n)

/-- The **crystal of lists** in a crystal `B`: the list `[x₁, …, xₙ]` stands for
`x₁ ⊗ (⋯ ⊗ (xₙ ⊗ []))`, where the empty list `[]` is the element of the trivial crystal. If `B` is
seminormal, then the factor `[]` can be omitted when `n ≥ 1`. -/
def list : KashiwaraCrystal D (List B) :=
  (sigma (vector c)).transport (Equiv.sigmaFiberEquiv List.length)

variable (i : ι) (x : B) (l : List B)

private theorem vector_zero : c.vector 0 = (trivial D).transport (nilEquiv B) := rfl

private theorem vector_succ (n : ℕ) :
    c.vector (n + 1) = (c.tensor (c.vector n)).transport (consEquiv B n) := rfl

private theorem list_wt_eq_vector : c.list.wt l = (c.vector l.length).wt ⟨l, rfl⟩ := by
  rw [list, transport_wt, sigma_wt]
  rfl

private theorem list_ε_eq_vector : c.list.ε i l = (c.vector l.length).ε i ⟨l, rfl⟩ := by
  rw [list, transport_ε, sigma_ε]
  rfl

private theorem list_φ_eq_vector : c.list.φ i l = (c.vector l.length).φ i ⟨l, rfl⟩ := by
  rw [list, transport_φ, sigma_φ]
  rfl

private theorem list_e_eq_vector :
    c.list.e i l = ((c.vector l.length).e i ⟨l, rfl⟩).map Subtype.val := by
  rw [list, transport_e, sigma_e, Option.map_map]
  rfl

private theorem list_f_eq_vector :
    c.list.f i l = ((c.vector l.length).f i ⟨l, rfl⟩).map Subtype.val := by
  rw [list, transport_f, sigma_f, Option.map_map]
  rfl

private theorem consEquiv_symm_cons (h : (x :: l).length = l.length + 1) :
    (consEquiv B l.length).symm ⟨x :: l, h⟩ = (x, ⟨l, rfl⟩) := rfl

@[simp] theorem list_wt_nil : c.list.wt [] = 0 := by
  rw [list_wt_eq_vector]
  change (c.vector 0).wt ⟨[], _⟩ = 0
  rw [vector_zero, transport_wt, trivial_wt]

@[simp] theorem list_ε_nil : c.list.ε i [] = 0 := by
  rw [list_ε_eq_vector]
  change (c.vector 0).ε i ⟨[], _⟩ = 0
  rw [vector_zero, transport_ε, trivial_ε]

@[simp] theorem list_φ_nil : c.list.φ i [] = 0 := by
  rw [list_φ_eq_vector]
  change (c.vector 0).φ i ⟨[], _⟩ = 0
  rw [vector_zero, transport_φ, trivial_φ]

@[simp] theorem list_e_nil : c.list.e i [] = none := by
  rw [list_e_eq_vector]
  change Option.map _ ((c.vector 0).e i ⟨[], _⟩) = none
  rw [vector_zero, transport_e, trivial_e, Option.map_none, Option.map_none]

@[simp] theorem list_f_nil : c.list.f i [] = none := by
  rw [list_f_eq_vector]
  change Option.map _ ((c.vector 0).f i ⟨[], _⟩) = none
  rw [vector_zero, transport_f, trivial_f, Option.map_none, Option.map_none]

@[simp] theorem list_wt_cons : c.list.wt (x :: l) = c.wt x + c.list.wt l := by
  rw [list_wt_eq_vector, list_wt_eq_vector]
  change (c.vector (l.length + 1)).wt ⟨x :: l, _⟩ = _
  rw [vector_succ, transport_wt, consEquiv_symm_cons, tensor_wt]

/-- `εᵢ` of `x :: l` is that of `x ⊗ l`. -/
theorem list_ε_cons : c.list.ε i (x :: l) = (c.tensor c.list).ε i (x, l) := by
  rw [tensor_ε, list_ε_eq_vector, list_ε_eq_vector]
  change (c.vector (l.length + 1)).ε i ⟨x :: l, _⟩ = _
  rw [vector_succ, transport_ε, consEquiv_symm_cons, tensor_ε]

/-- `φᵢ` of `x :: l` is that of `x ⊗ l`. -/
theorem list_φ_cons : c.list.φ i (x :: l) = (c.tensor c.list).φ i (x, l) := by
  rw [tensor_φ, list_φ_eq_vector, list_φ_eq_vector, list_wt_eq_vector]
  change (c.vector (l.length + 1)).φ i ⟨x :: l, _⟩ = _
  rw [vector_succ, transport_φ, consEquiv_symm_cons, tensor_φ]

/-- The raising operators act on `x :: l` as on `x ⊗ l`. -/
theorem list_e_cons :
    c.list.e i (x :: l) = ((c.tensor c.list).e i (x, l)).map fun y => y.1 :: y.2 := by
  rw [tensor_e, list_e_eq_vector, list_e_eq_vector, list_ε_eq_vector]
  change Option.map _ ((c.vector (l.length + 1)).e i ⟨x :: l, _⟩) = _
  rw [vector_succ, transport_e, consEquiv_symm_cons, tensor_e]
  split_ifs <;> simp only [Option.map_map] <;> rfl

/-- The lowering operators act on `x :: l` as on `x ⊗ l`. -/
theorem list_f_cons :
    c.list.f i (x :: l) = ((c.tensor c.list).f i (x, l)).map fun y => y.1 :: y.2 := by
  rw [tensor_f, list_f_eq_vector, list_f_eq_vector, list_ε_eq_vector]
  change Option.map _ ((c.vector (l.length + 1)).f i ⟨x :: l, _⟩) = _
  rw [vector_succ, transport_f, consEquiv_symm_cons, tensor_f]
  split_ifs <;> simp only [Option.map_map] <;> rfl

/-- The weight of a list is the sum of the weights. -/
theorem list_wt : c.list.wt l = (l.map c.wt).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

private theorem isSeminormal_vector {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) (n : ℕ) :
    (c.vector n).IsSeminormal := by
  induction n with
  | zero => exact isSeminormal_trivial.transport _
  | succ n ih => exact (hc.tensor ih).transport _

/-- Lists in a seminormal crystal form a seminormal crystal. -/
theorem IsSeminormal.list {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) :
    c.list.IsSeminormal :=
  (IsSeminormal.sigma (isSeminormal_vector hc)).transport _

section Singleton

variable {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) (i : ι) (x : B)
include hc

/-- In a seminormal crystal, `φᵢ` of a list with one entry is that of the entry. -/
@[simp]
theorem IsSeminormal.list_φ_singleton : c.list.φ i [x] = c.φ i x := by
  rw [list_φ_cons, tensor_φ]
  simpa using hc.zero_le_φ i x

/-- In a seminormal crystal, `εᵢ` of a list with one entry is that of the entry. -/
@[simp]
theorem IsSeminormal.list_ε_singleton : c.list.ε i [x] = c.ε i x := by
  have h := hc.zero_le_φ i x
  rw [c.φ_eq_ε_add] at h
  rw [list_ε_cons, tensor_ε, list_ε_nil, zero_add, max_eq_left_iff]
  dsimp only
  revert h
  induction c.ε i x using WithBot.recBotCoe with
  | bot => simp
  | coe a => norm_cast; omega

/-- In a seminormal crystal, `eᵢ` acts on a list with one entry by its action on the entry. -/
@[simp]
theorem IsSeminormal.list_e_singleton : c.list.e i [x] = (c.e i x).map fun y => [y] := by
  rw [list_e_cons, tensor_e_of_le (by simpa using hc.zero_le_φ i x), Option.map_map]
  rfl

/-- In a seminormal crystal, `fᵢ` acts on a list with one entry by its action on the entry. -/
@[simp]
theorem IsSeminormal.list_f_singleton : c.list.f i [x] = (c.f i x).map fun y => [y] := by
  rcases (hc.zero_le_φ i x).eq_or_lt with h | h
  · rw [list_f_cons, tensor_f_of_le (by simp [← h]), (hc.f_eq_none_iff i x).2 h.symm]
    simp
  · rw [list_f_cons, tensor_f_of_lt (by simpa using h), Option.map_map]
    rfl

end Singleton

end List

end KashiwaraCrystal

end TauCeti
