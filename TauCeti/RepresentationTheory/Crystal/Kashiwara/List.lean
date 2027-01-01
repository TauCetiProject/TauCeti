/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Vector.Basic
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Dual
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Sigma

/-!
# The crystal of lists in a Kashiwara crystal

For a crystal `B` over a Cartan datum, the lists of elements of `B` form a crystal. The empty list
`[]` is the element of the trivial crystal (`TauCeti.KashiwaraCrystal.trivial`), of weight `0` and
with `εᵢ = φᵢ = 0`, and the list `[x₁, …, xₙ]` stands for `x₁ ⊗ (⋯ ⊗ (xₙ ⊗ []))`. The structure is
determined by the rule for `x :: l`, which is the tensor product rule for `x ⊗ l`.

If `B` is seminormal, then the last factor `[]` changes nothing, and the lists of length `n ≥ 1`
form the tensor power `B^⊗n`. In general it does: the element of `T_λ` has `εᵢ = -∞`, but the list
with that one element has `εᵢ = -⟨λ, hᵢ⟩`.

## Main definitions

* `TauCeti.KashiwaraCrystal.list`: the crystal of lists.
* `TauCeti.KashiwaraCrystal.Hom.listCons`: the strict embedding `x ⊗ l ↦ x :: l`.
* `TauCeti.KashiwaraCrystal.StrictIso.dualListOfNonneg`: if the `εᵢ` and `φᵢ` have no negative
  values, reversing lists is a strict isomorphism from the dual of the crystal of lists to the
  crystal of lists in the dual. `TauCeti.KashiwaraCrystal.IsSeminormal.dualList` is the case of a
  seminormal crystal.

## Main results

* `TauCeti.KashiwaraCrystal.list_e_cons`, `TauCeti.KashiwaraCrystal.list_f_cons`: the root operators
  on `x :: l`.
* `TauCeti.KashiwaraCrystal.length_of_list_e_eq_some`,
  `TauCeti.KashiwaraCrystal.length_of_list_f_eq_some`: the root operators preserve the length.
* `TauCeti.KashiwaraCrystal.list_φ_singleton_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_ε_singleton_of_φ_nonneg`: `φᵢ` and `εᵢ` on the list `[x]` are given
  by their values on `x` if `0 ≤ φᵢ x`.
* `TauCeti.KashiwaraCrystal.list_e_singleton_of_ne_none_imp_nonneg`: the same for `eᵢ` if `φᵢ x` is
  nonnegative whenever `eᵢ x` is defined.
* `TauCeti.KashiwaraCrystal.list_f_singleton_of_ne_none_imp_pos`: the same for `fᵢ` if `φᵢ x` is
  positive whenever `fᵢ x` is defined.
* `TauCeti.KashiwaraCrystal.IsSeminormal.list_ε_singleton`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.list_φ_singleton`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.list_e_singleton`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.list_f_singleton`: a list with one entry `x` behaves as `x`
  in a seminormal crystal.
* `TauCeti.KashiwaraCrystal.IsSeminormal.list`: lists in a seminormal crystal form a seminormal
  crystal.

* `TauCeti.KashiwaraCrystal.list_ε_append_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_φ_append_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_e_append_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_f_append_of_nonneg`: a concatenation `l ++ l'` behaves as
  `l ⊗ l'` if `0 ≤ εᵢ l'`; for `eᵢ` it is also assumed that `eᵢ l'` is not defined if `εᵢ l' = 0`.
* `TauCeti.KashiwaraCrystal.list_ε_flatten_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_φ_flatten_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_e_flatten_of_nonneg`,
  `TauCeti.KashiwaraCrystal.list_f_flatten_of_nonneg`: concatenation of a list of lists is strict
  if `εᵢ` has no negative values on the crystal, as in an upper seminormal crystal.
* `TauCeti.KashiwaraCrystal.iterate_list_f_append_of_nonneg`,
  `TauCeti.KashiwaraCrystal.iterate_list_e_append_of_isSome_imp_le`: powers of `fᵢ` act on
  `l ++ l'` as on `l ⊗ l'` if `0 ≤ εᵢ l'`, and powers of `eᵢ` do if `eᵢᵐ l'` is defined only for
  `m ≤ εᵢ l'`.
* `TauCeti.KashiwaraCrystal.dual_list_ε_reverse`, `TauCeti.KashiwaraCrystal.dual_list_φ_reverse`,
  `TauCeti.KashiwaraCrystal.dual_list_e_reverse`, `TauCeti.KashiwaraCrystal.dual_list_f_reverse`:
  the string functions and root operators of the dual crystal on a reversed list, if its entries `x`
  have `0 ≤ εᵢ x` and `0 ≤ φᵢ x`. For `eᵢ` of the dual crystal let also `fᵢ x` be undefined when
  `φᵢ x = 0`, and for `fᵢ` let `eᵢ x` be undefined when `εᵢ x = 0`.
* `TauCeti.KashiwaraCrystal.list_wt_map`, `TauCeti.KashiwaraCrystal.list_ε_map`,
  `TauCeti.KashiwaraCrystal.list_φ_map`: a map that preserves the weights and `εᵢ` of the entries of
  a list preserves the weight, `εᵢ` and `φᵢ` of the list.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

section List

variable {B : Type*} (c : KashiwaraCrystal D B)

/-- The tensor powers of a crystal with a last factor from the trivial crystal, on the lists of a
given length. -/
private def vector : (n : ℕ) → KashiwaraCrystal D {l : List B // l.length = n}
  | 0 => (trivial D).transport (List.nilEquiv B)
  | n + 1 => (c.tensor (vector n)).transport (List.consEquiv B n)

/-- The **crystal of lists** in a crystal `B`: the list `[x₁, …, xₙ]` stands for
`x₁ ⊗ (⋯ ⊗ (xₙ ⊗ []))`, where the empty list `[]` is the element of the trivial crystal. If `B` is
seminormal, then the factor `[]` can be omitted when `n ≥ 1`. -/
def list : KashiwaraCrystal D (List B) :=
  (sigma (vector c)).transport (Equiv.sigmaFiberEquiv List.length)

variable (i : ι) (x : B) (l : List B)

private theorem vector_zero : c.vector 0 = (trivial D).transport (List.nilEquiv B) := rfl

private theorem vector_succ (n : ℕ) :
    c.vector (n + 1) = (c.tensor (c.vector n)).transport (List.consEquiv B n) := rfl

/-! The weight, `εᵢ` and the root operators of `c.list` on a list of length `n`, in terms of
`c.vector n`. The length is a variable `n`, so that the equations for `c.vector 0` and
`c.vector (n + 1)` apply. -/

private theorem list_wt_eq_vector {n : ℕ} (h : l.length = n) :
    c.list.wt l = (c.vector n).wt ⟨l, h⟩ := by
  subst h
  rw [list, transport_wt, sigma_wt]
  rfl

private theorem list_ε_eq_vector {n : ℕ} (h : l.length = n) :
    c.list.ε i l = (c.vector n).ε i ⟨l, h⟩ := by
  subst h
  rw [list, transport_ε, sigma_ε]
  rfl

private theorem list_e_eq_vector {n : ℕ} (h : l.length = n) :
    c.list.e i l = ((c.vector n).e i ⟨l, h⟩).map Subtype.val := by
  subst h
  rw [list, transport_e, sigma_e, Option.map_map]
  rfl

private theorem list_f_eq_vector {n : ℕ} (h : l.length = n) :
    c.list.f i l = ((c.vector n).f i ⟨l, h⟩).map Subtype.val := by
  subst h
  rw [list, transport_f, sigma_f, Option.map_map]
  rfl

variable {c i l} in
/-- The raising operators preserve the length of a list. -/
theorem length_of_list_e_eq_some {l' : List B} (h : c.list.e i l = some l') :
    l'.length = l.length := by
  rw [c.list_e_eq_vector i l rfl, Option.map_eq_some_iff] at h
  obtain ⟨y, -, rfl⟩ := h
  exact y.property

variable {c i l} in
/-- The lowering operators preserve the length of a list. -/
theorem length_of_list_f_eq_some {l' : List B} (h : c.list.f i l = some l') :
    l'.length = l.length := by
  rw [c.list_f_eq_vector i l rfl, Option.map_eq_some_iff] at h
  obtain ⟨y, -, rfl⟩ := h
  exact y.property

@[simp] theorem list_wt_nil : c.list.wt [] = 0 := by
  rw [c.list_wt_eq_vector [] List.length_nil, vector_zero, transport_wt, trivial_wt]

@[simp] theorem list_ε_nil : c.list.ε i [] = 0 := by
  rw [c.list_ε_eq_vector i [] List.length_nil, vector_zero, transport_ε, trivial_ε]

@[simp] theorem list_φ_nil : c.list.φ i [] = 0 := by
  simp [c.list.φ_eq_ε_add]

@[simp] theorem list_e_nil : c.list.e i [] = none := by
  rw [c.list_e_eq_vector i [] List.length_nil, vector_zero, transport_e, trivial_e, Option.map_none,
    Option.map_none]

@[simp] theorem list_f_nil : c.list.f i [] = none := by
  rw [c.list_f_eq_vector i [] List.length_nil, vector_zero, transport_f, trivial_f, Option.map_none,
    Option.map_none]

@[simp] theorem list_wt_cons : c.list.wt (x :: l) = c.wt x + c.list.wt l := by
  rw [c.list_wt_eq_vector (x :: l) List.length_cons, c.list_wt_eq_vector l rfl, vector_succ,
    transport_wt, List.consEquiv_symm_cons, tensor_wt]

/-- `εᵢ` of `x :: l` is that of `x ⊗ l`. -/
@[simp]
theorem list_ε_cons : c.list.ε i (x :: l) = (c.tensor c.list).ε i (x, l) := by
  rw [c.list_ε_eq_vector i (x :: l) List.length_cons, vector_succ, transport_ε,
    List.consEquiv_symm_cons, tensor_ε, tensor_ε, c.list_ε_eq_vector i l rfl]

/-- The raising operators act on `x :: l` as on `x ⊗ l`. -/
theorem list_e_cons :
    c.list.e i (x :: l) = ((c.tensor c.list).e i (x, l)).map fun y => y.1 :: y.2 := by
  rw [c.list_e_eq_vector i (x :: l) List.length_cons, vector_succ, transport_e,
    List.consEquiv_symm_cons, tensor_e, tensor_e, c.list_e_eq_vector i l rfl,
    c.list_ε_eq_vector i l rfl]
  split_ifs <;> simp only [Option.map_map, Function.comp_def, List.consEquiv_apply]

/-- The lowering operators act on `x :: l` as on `x ⊗ l`. -/
theorem list_f_cons :
    c.list.f i (x :: l) = ((c.tensor c.list).f i (x, l)).map fun y => y.1 :: y.2 := by
  rw [c.list_f_eq_vector i (x :: l) List.length_cons, vector_succ, transport_f,
    List.consEquiv_symm_cons, tensor_f, tensor_f, c.list_f_eq_vector i l rfl,
    c.list_ε_eq_vector i l rfl]
  split_ifs <;> simp only [Option.map_map, Function.comp_def, List.consEquiv_apply]

/-- The powers of `eᵢ` act on `x :: l` as on `x ⊗ l`. -/
theorem iterate_list_e_cons (n : ℕ) : Option.iterate (c.list.e i) n (x :: l) =
    (Option.iterate ((c.tensor c.list).e i) n (x, l)).map fun y => y.1 :: y.2 :=
  Option.iterate_apply_eq_map (ψ := fun y : B × List B => y.1 :: y.2)
    (fun y => c.list_e_cons i y.1 y.2) n (x, l)

/-- The powers of `fᵢ` act on `x :: l` as on `x ⊗ l`. -/
theorem iterate_list_f_cons (n : ℕ) : Option.iterate (c.list.f i) n (x :: l) =
    (Option.iterate ((c.tensor c.list).f i) n (x, l)).map fun y => y.1 :: y.2 :=
  Option.iterate_apply_eq_map (ψ := fun y : B × List B => y.1 :: y.2)
    (fun y => c.list_f_cons i y.1 y.2) n (x, l)

/-- The map `x ⊗ l ↦ x :: l`, as a morphism of crystals. It is a strict embedding. -/
def Hom.listCons : Hom (c.tensor c.list) c.list where
  toFun x := some (x.1 :: x.2)
  wt_of_toFun_eq_some h := by rw [← Option.some_injective _ h, list_wt_cons, tensor_wt]
  ε_of_toFun_eq_some h := by rw [← Option.some_injective _ h, list_ε_cons]
  f_of_toFun_eq_some hf h h' := by
    rw [← Option.some_injective _ h, ← Option.some_injective _ h', list_f_cons, hf, Option.map_some]

@[simp]
theorem Hom.listCons_apply (x : B × List B) : Hom.listCons c x = some (x.1 :: x.2) := (rfl)

/-- `φᵢ` of `x :: l` is that of `x ⊗ l`. -/
@[simp]
theorem list_φ_cons : c.list.φ i (x :: l) = (c.tensor c.list).φ i (x, l) :=
  (Hom.listCons c).φ_of_apply_eq_some (Hom.listCons_apply c (x, l))

theorem Hom.isStrict_listCons : (Hom.listCons c).IsStrict where
  map_e i x := by
    obtain ⟨x, l⟩ := x
    rw [funext (listCons_apply c), Option.bind_some, list_e_cons]
    exact Option.map_eq_bind.symm
  map_f i x := by
    obtain ⟨x, l⟩ := x
    rw [funext (listCons_apply c), Option.bind_some, list_f_cons]
    exact Option.map_eq_bind.symm

theorem Hom.isEmbedding_listCons : (Hom.listCons c).IsEmbedding :=
  isEmbedding_iff.2 ⟨fun x => by simp, fun x y h => Prod.ext (by simp_all) (by simp_all)⟩

/-- The weight of a list is the sum of the weights. -/
theorem list_wt : c.list.wt l = (l.map c.wt).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

private theorem isSeminormal_vector {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) (n : ℕ) :
    (c.vector n).IsSeminormal := by
  induction n with
  | zero => exact IsSeminormal.trivial.transport _
  | succ n ih => exact (hc.tensor ih).transport _

/-- Lists in a seminormal crystal form a seminormal crystal. -/
theorem IsSeminormal.list {c : KashiwaraCrystal D B} (hc : c.IsSeminormal) :
    c.list.IsSeminormal :=
  (IsSeminormal.sigma (isSeminormal_vector hc)).transport _

section Append

variable {c : KashiwaraCrystal D B} {i : ι} {l' : List B}

/-- The weight of a concatenation is the sum of the weights. -/
@[simp]
theorem list_wt_append (l l' : List B) : c.list.wt (l ++ l') = c.list.wt l + c.list.wt l' := by
  simp [list_wt]

/-- Repeating every entry of a list `k` times multiplies the weight by `k`. -/
@[simp]
theorem list_wt_flatMap_replicate (c : KashiwaraCrystal D B) (l : List B) (k : ℕ) :
    c.list.wt (l.flatMap (List.replicate k)) = k • c.list.wt l := by
  induction l with
  | nil => simp
  | cons u l ih => simp [ih, list_wt (l := List.replicate k u)]

/-- If `0 ≤ εᵢ l'`, then `εᵢ` of a concatenation `l ++ l'` is that of `l ⊗ l'`. -/
theorem list_ε_append_of_nonneg (h : 0 ≤ c.list.ε i l') (l : List B) :
    c.list.ε i (l ++ l') = (c.list.tensor c.list).ε i (l, l') := by
  induction l with
  | nil => simp [h]
  | cons x l ih =>
    have h := congrArg (fun C => C.ε i ((x, l), l')) (tensor_assoc c c.list c.list)
    simp only [transport_ε, Equiv.symm_symm, Equiv.prodAssoc_apply] at h
    rw [List.cons_append, list_ε_cons, tensor_ε, ih, ← tensor_ε (c := c) (x := (x, l, l')), ← h]
    simp only [tensor_ε, list_ε_cons, list_wt_cons, tensor_wt]

/-- If `0 ≤ εᵢ l'`, then `φᵢ` of a concatenation `l ++ l'` is that of `l ⊗ l'`. -/
theorem list_φ_append_of_nonneg (h : 0 ≤ c.list.ε i l') (l : List B) :
    c.list.φ i (l ++ l') = (c.list.tensor c.list).φ i (l, l') := by
  rw [c.list.φ_eq_ε_add, (c.list.tensor c.list).φ_eq_ε_add, list_ε_append_of_nonneg h,
    list_wt_append, tensor_wt]

/-- If `0 ≤ εᵢ l'`, and `eᵢ l'` is not defined when `εᵢ l' = 0`, then `eᵢ` acts on a concatenation
`l ++ l'` as on `l ⊗ l'`. -/
theorem list_e_append_of_nonneg (h : 0 ≤ c.list.ε i l')
    (he : c.list.ε i l' = 0 → c.list.e i l' = none) (l : List B) :
    c.list.e i (l ++ l') = ((c.list.tensor c.list).e i (l, l')).map fun y => y.1 ++ y.2 := by
  induction l with
  | nil =>
    rcases h.eq_or_lt with h0 | h0
    · rw [tensor_e_of_le (by simpa using h0.ge), List.nil_append, he h0.symm]
      simp
    · rw [tensor_e_of_lt (by simpa using h0), Option.map_map]
      simp [Function.comp_def]
  | cons x l ih =>
    have hx : (c.list.tensor c.list).e i (x :: l, l') =
        (((c.tensor c.list).tensor c.list).e i ((x, l), l')).map fun y =>
          (y.1.1 :: y.1.2, y.2) := by
      rw [tensor_e, tensor_e, list_φ_cons, list_e_cons]
      split_ifs <;> simp [Option.map_map, Function.comp_def]
    rw [hx, tensor_assoc c c.list c.list, List.cons_append, list_e_cons, tensor_e,
      list_ε_append_of_nonneg h, ih]
    simp only [transport_e, Equiv.symm_symm, Equiv.prodAssoc_apply]
    rw [tensor_e (c := c) (d := c.list.tensor c.list)]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- If `0 ≤ εᵢ l'`, then `fᵢ` acts on a concatenation `l ++ l'` as on `l ⊗ l'`. -/
theorem list_f_append_of_nonneg (h : 0 ≤ c.list.ε i l') (l : List B) :
    c.list.f i (l ++ l') = ((c.list.tensor c.list).f i (l, l')).map fun y => y.1 ++ y.2 := by
  induction l with
  | nil =>
    rw [tensor_f_of_le (by simpa using h), Option.map_map]
    simp [Function.comp_def]
  | cons x l ih =>
    have hf : (c.list.tensor c.list).f i (x :: l, l') =
        (((c.tensor c.list).tensor c.list).f i ((x, l), l')).map fun y =>
          (y.1.1 :: y.1.2, y.2) := by
      rw [tensor_f, tensor_f, list_φ_cons, list_f_cons]
      split_ifs <;> simp [Option.map_map, Function.comp_def]
    rw [hf, tensor_assoc c c.list c.list, List.cons_append, list_f_cons, tensor_f,
      list_ε_append_of_nonneg h, ih]
    simp only [transport_f, Equiv.symm_symm, Equiv.prodAssoc_apply]
    rw [tensor_f (c := c) (d := c.list.tensor c.list)]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- The weight of the concatenation of a list of lists. -/
@[simp]
theorem list_wt_flatten (L : List (List B)) : c.list.wt L.flatten = c.list.list.wt L := by
  induction L with
  | nil => simp
  | cons l L ih => rw [List.flatten_cons, list_wt_append, list_wt_cons, ih]

/-- `εᵢ` of a list is at least that of its first entry. -/
theorem ε_le_list_ε_cons (x : B) (l : List B) : c.ε i x ≤ c.list.ε i (x :: l) := by
  rw [list_ε_cons, tensor_ε]
  exact le_max_left _ _

/-- If `εᵢ` is not negative on the first entry of a list, then it is not negative on the list. -/
theorem list_ε_nonneg_of_forall_mem_head? {l : List B} (h : ∀ x ∈ l.head?, 0 ≤ c.ε i x) :
    0 ≤ c.list.ε i l := by
  cases l with
  | nil => simp
  | cons x l => exact (h x rfl).trans (ε_le_list_ε_cons x l)

/-- If `εᵢ` has no negative values on a crystal, then it has none on lists. -/
theorem list_ε_nonneg (h : ∀ x, 0 ≤ c.ε i x) (l : List B) : 0 ≤ c.list.ε i l :=
  list_ε_nonneg_of_forall_mem_head? fun x _ => h x

/-- If `eᵢᵐ l'` is defined only for `m ≤ εᵢ l'`, then `eᵢⁿ` acts on a concatenation `l ++ l'` as on
`l ⊗ l'`. -/
theorem iterate_list_e_append_of_isSome_imp_le
    (h : ∀ m : ℕ, (Option.iterate (c.list.e i) m l').isSome → (m : WithBot ℤ) ≤ c.list.ε i l')
    (l : List B) (n : ℕ) :
    Option.iterate (c.list.e i) n (l ++ l') =
      (Option.iterate ((c.list.tensor c.list).e i) n (l, l')).map fun y => y.1 ++ y.2 := by
  induction n generalizing l l' with
  | zero => simp
  | succ n ih =>
    have he (h0 : c.list.ε i l' = 0) : c.list.e i l' = none := by
      by_contra hl
      have := h 1 (by simpa using Option.isSome_iff_ne_none.2 hl)
      rw [h0] at this
      exact absurd this (by simp)
    rw [Option.iterate_succ, Option.iterate_succ, list_e_append_of_nonneg (by simpa using h 0) he,
      tensor_e]
    split_ifs
    · cases c.list.e i l with
      | none => simp
      | some m => simpa using ih h m
    · cases hl : c.list.e i l' with
      | none => simp
      | some m' =>
        refine ih (fun k hk => ?_) l
        have hk' := h (k + 1) (by rwa [Option.iterate_succ, hl, Option.bind_some])
        rw [← c.list.ε_of_e_eq_some hl, Nat.cast_add, Nat.cast_one] at hk'
        exact WithBot.le_of_add_le_add_right WithBot.one_ne_bot hk'

/-- If `0 ≤ εᵢ l'`, then `fᵢⁿ` acts on a concatenation `l ++ l'` as on `l ⊗ l'`. -/
theorem iterate_list_f_append_of_nonneg (h : 0 ≤ c.list.ε i l') (l : List B) (n : ℕ) :
    Option.iterate (c.list.f i) n (l ++ l') =
      (Option.iterate ((c.list.tensor c.list).f i) n (l, l')).map fun y => y.1 ++ y.2 := by
  induction n generalizing l l' with
  | zero => simp
  | succ n ih =>
    rw [Option.iterate_succ, Option.iterate_succ, list_f_append_of_nonneg h, tensor_f]
    split_ifs
    · cases c.list.f i l with
      | none => simp
      | some m => simpa using ih h m
    · cases hl : c.list.f i l' with
      | none => simp
      | some m' =>
        exact ih (by rw [c.list.ε_of_f_eq_some hl]; exact add_nonneg h zero_le_one) l

/-- If `εᵢ` has no negative values, then concatenation of a list of lists preserves `εᵢ`. -/
theorem list_ε_flatten_of_nonneg (h : ∀ x, 0 ≤ c.ε i x) (L : List (List B)) :
    c.list.ε i L.flatten = c.list.list.ε i L := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons, list_ε_append_of_nonneg (list_ε_nonneg h _), list_ε_cons, tensor_ε,
      tensor_ε, ih]

/-- If `εᵢ` has no negative values, then concatenation of a list of lists preserves `φᵢ`. -/
theorem list_φ_flatten_of_nonneg (h : ∀ x, 0 ≤ c.ε i x) (L : List (List B)) :
    c.list.φ i L.flatten = c.list.list.φ i L := by
  rw [c.list.φ_eq_ε_add, c.list.list.φ_eq_ε_add, list_ε_flatten_of_nonneg h, list_wt_flatten]

/-- **Concatenation is strict** for `eᵢ`: if `εᵢ` has no negative values, then concatenation of a
list of lists commutes with `eᵢ`. -/
theorem list_e_flatten_of_nonneg (h : ∀ x, 0 ≤ c.ε i x) (L : List (List B)) :
    c.list.e i L.flatten = (c.list.list.e i L).map List.flatten := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons, list_e_append_of_nonneg (list_ε_nonneg h _)
      (c.list.e_eq_none_of_ε_eq_zero (list_ε_nonneg h)), list_e_cons, tensor_e, tensor_e,
      list_ε_flatten_of_nonneg h, ih]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- **Concatenation is strict** for `fᵢ`: if `εᵢ` has no negative values, then concatenation of a
list of lists commutes with `fᵢ`. -/
theorem list_f_flatten_of_nonneg (h : ∀ x, 0 ≤ c.ε i x) (L : List (List B)) :
    c.list.f i L.flatten = (c.list.list.f i L).map List.flatten := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.flatten_cons, list_f_append_of_nonneg (list_ε_nonneg h _), list_f_cons, tensor_f,
      tensor_f, list_ε_flatten_of_nonneg h, ih]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

namespace IsSeminormal

variable (hc : c.IsSeminormal) (i : ι) (l l' : List B) (L : List (List B))
include hc

/-- In a seminormal crystal, `εᵢ` of a concatenation `l ++ l'` is that of `l ⊗ l'`. -/
@[simp]
theorem list_ε_append : c.list.ε i (l ++ l') = (c.list.tensor c.list).ε i (l, l') :=
  list_ε_append_of_nonneg (hc.list.zero_le_ε i l') l

/-- In a seminormal crystal, `φᵢ` of a concatenation `l ++ l'` is that of `l ⊗ l'`. -/
@[simp]
theorem list_φ_append : c.list.φ i (l ++ l') = (c.list.tensor c.list).φ i (l, l') :=
  list_φ_append_of_nonneg (hc.list.zero_le_ε i l') l

/-- In a seminormal crystal, `eᵢ` acts on a concatenation `l ++ l'` as on `l ⊗ l'`. -/
theorem list_e_append :
    c.list.e i (l ++ l') = ((c.list.tensor c.list).e i (l, l')).map fun y => y.1 ++ y.2 :=
  list_e_append_of_nonneg (hc.list.zero_le_ε i l') (hc.list.e_eq_none_iff i l').2 l

/-- In a seminormal crystal, `fᵢ` acts on a concatenation `l ++ l'` as on `l ⊗ l'`. -/
theorem list_f_append :
    c.list.f i (l ++ l') = ((c.list.tensor c.list).f i (l, l')).map fun y => y.1 ++ y.2 :=
  list_f_append_of_nonneg (hc.list.zero_le_ε i l') l

/-- In a seminormal crystal, `eᵢⁿ` acts on a concatenation `l ++ l'` as on `l ⊗ l'`. -/
theorem iterate_list_e_append (n : ℕ) : Option.iterate (c.list.e i) n (l ++ l') =
    (Option.iterate ((c.list.tensor c.list).e i) n (l, l')).map fun y => y.1 ++ y.2 :=
  iterate_list_e_append_of_isSome_imp_le (fun m => (hc.list.isSome_iterate_e_iff i m l').1) l n

/-- In a seminormal crystal, `fᵢⁿ` acts on a concatenation `l ++ l'` as on `l ⊗ l'`. -/
theorem iterate_list_f_append (n : ℕ) : Option.iterate (c.list.f i) n (l ++ l') =
    (Option.iterate ((c.list.tensor c.list).f i) n (l, l')).map fun y => y.1 ++ y.2 :=
  iterate_list_f_append_of_nonneg (hc.list.zero_le_ε i l') l n

/-- In a seminormal crystal, concatenation of a list of lists preserves `εᵢ`. -/
@[simp]
theorem list_ε_flatten : c.list.ε i L.flatten = c.list.list.ε i L :=
  list_ε_flatten_of_nonneg (hc.zero_le_ε i) L

/-- In a seminormal crystal, concatenation of a list of lists preserves `φᵢ`. -/
@[simp]
theorem list_φ_flatten : c.list.φ i L.flatten = c.list.list.φ i L :=
  list_φ_flatten_of_nonneg (hc.zero_le_ε i) L

/-- In a seminormal crystal, concatenation of a list of lists commutes with `eᵢ`. -/
theorem list_e_flatten : c.list.e i L.flatten = (c.list.list.e i L).map List.flatten :=
  list_e_flatten_of_nonneg (hc.zero_le_ε i) L

/-- In a seminormal crystal, concatenation of a list of lists commutes with `fᵢ`. -/
theorem list_f_flatten : c.list.f i L.flatten = (c.list.list.f i L).map List.flatten :=
  list_f_flatten_of_nonneg (hc.zero_le_ε i) L

end IsSeminormal

end Append

section Map

variable {B' : Type*} {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'} {i : ι} {ψ : B → B'}
  {l : List B}

/-- A map that preserves the weights of the entries of a list preserves the weight of the list. -/
theorem list_wt_map (hwt : ∀ u ∈ l, d.wt (ψ u) = c.wt u) : d.list.wt (l.map ψ) = c.list.wt l := by
  rw [list_wt, list_wt, List.map_map]
  exact congrArg List.sum (List.map_congr_left hwt)

/-- A map that preserves the weights and the values of `εᵢ` of the entries of a list preserves `εᵢ`
of the list. -/
theorem list_ε_map (hwt : ∀ u ∈ l, d.wt (ψ u) = c.wt u) (hε : ∀ u ∈ l, d.ε i (ψ u) = c.ε i u) :
    d.list.ε i (l.map ψ) = c.list.ε i l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.forall_mem_cons] at hwt hε
    simp [list_ε_cons, ih hwt.2 hε.2, hwt.1, hε.1]

/-- A map that preserves the weights and the values of `εᵢ` of the entries of a list preserves `φᵢ`
of the list. -/
theorem list_φ_map (hwt : ∀ u ∈ l, d.wt (ψ u) = c.wt u) (hε : ∀ u ∈ l, d.ε i (ψ u) = c.ε i u) :
    d.list.φ i (l.map ψ) = c.list.φ i l := by
  rw [d.list.φ_eq_ε_add, c.list.φ_eq_ε_add, list_wt_map hwt, list_ε_map hwt hε]

end Map

section Singleton

variable {c : KashiwaraCrystal D B} {i : ι} {x : B}

/-- If `φᵢ x` is nonnegative, then `φᵢ` of the list `[x]` is `φᵢ x`. -/
theorem list_φ_singleton_of_nonneg (h : 0 ≤ c.φ i x) : c.list.φ i [x] = c.φ i x := by
  rw [list_φ_cons, tensor_φ]
  simpa using h

/-- If `φᵢ x` is nonnegative, then `εᵢ` of the list `[x]` is `εᵢ x`. -/
theorem list_ε_singleton_of_φ_nonneg (h : 0 ≤ c.φ i x) : c.list.ε i [x] = c.ε i x := by
  have h := list_φ_singleton_of_nonneg h
  rw [c.list.φ_eq_ε_add, c.φ_eq_ε_add, list_wt_cons, list_wt_nil, add_zero] at h
  exact WithBot.add_right_cancel WithBot.coe_ne_bot h

/-- If `φᵢ x` is nonnegative whenever `eᵢ x` is defined, then `eᵢ` acts on the list `[x]` by its
action on `x`. -/
theorem list_e_singleton_of_ne_none_imp_nonneg (h : c.e i x ≠ none → 0 ≤ c.φ i x) :
    c.list.e i [x] = (c.e i x).map fun y => [y] := by
  by_cases hx : c.e i x = none
  · rcases lt_or_ge (c.φ i x) (c.list.ε i []) with hφ | hφ
    · simp [list_e_cons, tensor_e_of_lt hφ, hx]
    · simp [list_e_cons, tensor_e_of_le hφ, hx]
  · rw [list_e_cons, tensor_e_of_le (by simpa using h hx), Option.map_map]
    rfl

/-- If `φᵢ x` is positive whenever `fᵢ x` is defined, then `fᵢ` acts on the list `[x]` by its
action on `x`. -/
theorem list_f_singleton_of_ne_none_imp_pos (h : c.f i x ≠ none → 0 < c.φ i x) :
    c.list.f i [x] = (c.f i x).map fun y => [y] := by
  by_cases hx : c.f i x = none
  · rcases lt_or_ge (c.list.ε i []) (c.φ i x) with hφ | hφ
    · simp [list_f_cons, tensor_f_of_lt hφ, hx]
    · simp [list_f_cons, tensor_f_of_le hφ, hx]
  · rw [list_f_cons, tensor_f_of_lt (by simpa using h hx), Option.map_map]
    rfl

variable (hc : c.IsSeminormal) (i : ι) (x : B)
include hc

/-- In a seminormal crystal, `φᵢ` of a list with one entry is that of the entry. -/
theorem IsSeminormal.list_φ_singleton : c.list.φ i [x] = c.φ i x :=
  list_φ_singleton_of_nonneg (hc.zero_le_φ i x)

/-- In a seminormal crystal, `εᵢ` of a list with one entry is that of the entry. -/
theorem IsSeminormal.list_ε_singleton : c.list.ε i [x] = c.ε i x :=
  list_ε_singleton_of_φ_nonneg (hc.zero_le_φ i x)

/-- In a seminormal crystal, `eᵢ` acts on a list with one entry by its action on the entry. -/
@[simp]
theorem IsSeminormal.list_e_singleton : c.list.e i [x] = (c.e i x).map fun y => [y] :=
  list_e_singleton_of_ne_none_imp_nonneg fun _ => hc.zero_le_φ i x

/-- In a seminormal crystal, `fᵢ` acts on a list with one entry by its action on the entry. -/
@[simp]
theorem IsSeminormal.list_f_singleton : c.list.f i [x] = (c.f i x).map fun y => [y] :=
  list_f_singleton_of_ne_none_imp_pos fun hx =>
    (hc.zero_le_φ i x).lt_of_ne fun h => hx ((hc.f_eq_none_iff i x).2 h.symm)

end Singleton

section Dual

/-- Reversing a list does not change its weight. -/
@[simp]
theorem list_wt_reverse (l : List B) : c.list.wt l.reverse = c.list.wt l := by
  rw [list_wt, list_wt, List.map_reverse, List.sum_reverse]

/-- The weight of a list in the dual crystal is the negative of its weight. -/
@[simp]
theorem dual_list_wt (l : List B) : c.dual.list.wt l = -c.list.wt l := by
  rw [list_wt, list_wt, List.sum_neg, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => dual_wt c x)

variable {c i l}

/-- If the entries of `l` have `0 ≤ εᵢ` and `0 ≤ φᵢ`, then `εᵢ` of the reversed list in the dual
crystal is `φᵢ l`. -/
theorem dual_list_ε_reverse (hε : ∀ x ∈ l, 0 ≤ c.ε i x) (hφ : ∀ x ∈ l, 0 ≤ c.φ i x) :
    c.dual.list.ε i l.reverse = c.list.φ i l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at hε hφ
    have hx : c.dual.list.ε i [x] = c.φ i x := by
      rw [list_ε_singleton_of_φ_nonneg (by simpa using hε.1), dual_ε]
    rw [List.reverse_cons, list_ε_append_of_nonneg (hx ▸ hφ.1), tensor_ε, ih hε.2 hφ.2, hx,
      list_φ_cons, tensor_φ, max_comm]
    simp

/-- If the entries of `l` have `0 ≤ εᵢ` and `0 ≤ φᵢ`, then `φᵢ` of the reversed list in the dual
crystal is `εᵢ l`. -/
theorem dual_list_φ_reverse (hε : ∀ x ∈ l, 0 ≤ c.ε i x) (hφ : ∀ x ∈ l, 0 ≤ c.φ i x) :
    c.dual.list.φ i l.reverse = c.list.ε i l := by
  simpa using (dual_list_ε_reverse (c := c.dual) (i := i) (l := l.reverse) (by simpa using hφ)
    (by simpa using hε)).symm

/-- Let the entries `x` of `l` have `0 ≤ εᵢ x` and `0 ≤ φᵢ x`, and let `fᵢ x` be undefined when
`φᵢ x = 0`. Then `eᵢ` acts on the reversed list in the dual crystal as `fᵢ` acts on `l`. -/
theorem dual_list_e_reverse (hε : ∀ x ∈ l, 0 ≤ c.ε i x) (hφ : ∀ x ∈ l, 0 ≤ c.φ i x)
    (hf : ∀ x ∈ l, c.φ i x = 0 → c.f i x = none) :
    c.dual.list.e i l.reverse = (c.list.f i l).map List.reverse := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at hε hφ hf
    have hx : c.dual.list.ε i [x] = c.φ i x := by
      rw [list_ε_singleton_of_φ_nonneg (by simpa using hε.1), dual_ε]
    have he : c.dual.list.e i [x] = (c.f i x).map fun y => [y] := by
      rw [list_e_singleton_of_ne_none_imp_nonneg fun _ => by simpa using hε.1, dual_e]
    rw [List.reverse_cons, list_e_append_of_nonneg (hx ▸ hφ.1)
      (fun h => by rw [he, hf.1 (hx ▸ h), Option.map_none]), list_f_cons, tensor_e, tensor_f,
      ih hε.2 hφ.2 hf.2, dual_list_φ_reverse hε.2 hφ.2, hx, he]
    by_cases h : c.list.ε i l < c.φ i x
    · simp [h, h.not_ge, Option.map_map, Function.comp_def]
    · simp [h, not_lt.1 h, Option.map_map, Function.comp_def]

/-- Let the entries `x` of `l` have `0 ≤ εᵢ x` and `0 ≤ φᵢ x`, and let `eᵢ x` be undefined when
`εᵢ x = 0`. Then `fᵢ` acts on the reversed list in the dual crystal as `eᵢ` acts on `l`. -/
theorem dual_list_f_reverse (hε : ∀ x ∈ l, 0 ≤ c.ε i x) (hφ : ∀ x ∈ l, 0 ≤ c.φ i x)
    (he : ∀ x ∈ l, c.ε i x = 0 → c.e i x = none) :
    c.dual.list.f i l.reverse = (c.list.e i l).map List.reverse := by
  have h := dual_list_e_reverse (c := c.dual) (i := i) (l := l.reverse) (by simpa using hφ)
    (by simpa using hε) (by simpa using he)
  rw [dual_dual, List.reverse_reverse] at h
  simp [h, Option.map_map]

/-- **Duality reverses lists**: if the `εᵢ` and `φᵢ` have no negative values on a crystal `B`, then
the map `[x₁, …, xₙ] ↦ [xₙ, …, x₁]` is a strict isomorphism from the dual of the crystal of lists in
`B` to the crystal of lists in `B^∨`. -/
def StrictIso.dualListOfNonneg (hε : ∀ i x, 0 ≤ c.ε i x) (hφ : ∀ i x, 0 ≤ c.φ i x) :
    StrictIso c.list.dual c.dual.list where
  toEquiv := List.reverse_involutive.toPerm
  wt_toFun l := by simp
  ε_toFun i l := by
    simpa using dual_list_ε_reverse (l := l) (fun x _ => hε i x) fun x _ => hφ i x
  e_toFun i l := by
    simpa using dual_list_e_reverse (l := l) (fun x _ => hε i x) (fun x _ => hφ i x)
      fun x _ hx => by
        simpa using c.dual.e_eq_none_of_ε_eq_zero (i := i) (x := x) (by simpa using hφ i)
          (by simpa using hx)

@[simp]
theorem StrictIso.dualListOfNonneg_apply (hε : ∀ i x, 0 ≤ c.ε i x) (hφ : ∀ i x, 0 ≤ c.φ i x)
    (l : List B) : dualListOfNonneg hε hφ l = l.reverse := (rfl)

@[simp]
theorem StrictIso.dualListOfNonneg_symm_apply (hε : ∀ i x, 0 ≤ c.ε i x) (hφ : ∀ i x, 0 ≤ c.φ i x)
    (l : List B) : (dualListOfNonneg hε hφ).symm l = l.reverse :=
  (dualListOfNonneg hε hφ).injective (by simp)

variable (hc : c.IsSeminormal)

/-- For a seminormal crystal `B`, reversing lists is a strict isomorphism from the dual of the
crystal of lists in `B` to the crystal of lists in `B^∨`. -/
def IsSeminormal.dualList : StrictIso c.list.dual c.dual.list :=
  StrictIso.dualListOfNonneg hc.zero_le_ε hc.zero_le_φ

@[simp]
theorem IsSeminormal.dualList_apply (l : List B) : (hc.dualList) l = l.reverse := (rfl)

@[simp]
theorem IsSeminormal.dualList_symm_apply (l : List B) : (hc.dualList).symm l = l.reverse :=
  (hc.dualList).injective (by simp)

end Dual

end List

end KashiwaraCrystal

end TauCeti
