/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Sigma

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
* `TauCeti.KashiwaraCrystal.list`: the crystal of lists.
* `TauCeti.KashiwaraCrystal.Hom.listCons`: the strict embedding `x ⊗ l ↦ x :: l`.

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

/-! The five structure maps of `c.list` on a list of length `n`, in terms of `c.vector n`. The
length is a variable `n`, so that the equations for `c.vector 0` and `c.vector (n + 1)` apply. -/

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

private theorem list_φ_eq_vector {n : ℕ} (h : l.length = n) :
    c.list.φ i l = (c.vector n).φ i ⟨l, h⟩ := by
  subst h
  rw [list, transport_φ, sigma_φ]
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

private theorem consEquiv_symm_cons {n : ℕ} (h : l.length = n) (h' : (x :: l).length = n + 1) :
    (consEquiv B n).symm ⟨x :: l, h'⟩ = (x, ⟨l, h⟩) := rfl

@[simp] theorem list_wt_nil : c.list.wt [] = 0 := by
  rw [c.list_wt_eq_vector [] List.length_nil, vector_zero, transport_wt, trivial_wt]

@[simp] theorem list_ε_nil : c.list.ε i [] = 0 := by
  rw [c.list_ε_eq_vector i [] List.length_nil, vector_zero, transport_ε, trivial_ε]

@[simp] theorem list_φ_nil : c.list.φ i [] = 0 := by
  rw [c.list_φ_eq_vector i [] List.length_nil, vector_zero, transport_φ, trivial_φ]

@[simp] theorem list_e_nil : c.list.e i [] = none := by
  rw [c.list_e_eq_vector i [] List.length_nil, vector_zero, transport_e, trivial_e, Option.map_none,
    Option.map_none]

@[simp] theorem list_f_nil : c.list.f i [] = none := by
  rw [c.list_f_eq_vector i [] List.length_nil, vector_zero, transport_f, trivial_f, Option.map_none,
    Option.map_none]

@[simp] theorem list_wt_cons : c.list.wt (x :: l) = c.wt x + c.list.wt l := by
  rw [c.list_wt_eq_vector (x :: l) List.length_cons, c.list_wt_eq_vector l rfl, vector_succ,
    transport_wt, consEquiv_symm_cons x l rfl, tensor_wt]

/-- `εᵢ` of `x :: l` is that of `x ⊗ l`. -/
theorem list_ε_cons : c.list.ε i (x :: l) = (c.tensor c.list).ε i (x, l) := by
  rw [c.list_ε_eq_vector i (x :: l) List.length_cons, vector_succ, transport_ε,
    consEquiv_symm_cons x l rfl, tensor_ε, tensor_ε, c.list_ε_eq_vector i l rfl]

/-- `φᵢ` of `x :: l` is that of `x ⊗ l`. -/
theorem list_φ_cons : c.list.φ i (x :: l) = (c.tensor c.list).φ i (x, l) := by
  rw [c.list_φ_eq_vector i (x :: l) List.length_cons, vector_succ, transport_φ,
    consEquiv_symm_cons x l rfl, tensor_φ, tensor_φ, c.list_φ_eq_vector i l rfl,
    c.list_wt_eq_vector l rfl]

/-- The raising operators act on `x :: l` as on `x ⊗ l`. -/
theorem list_e_cons :
    c.list.e i (x :: l) = ((c.tensor c.list).e i (x, l)).map fun y => y.1 :: y.2 := by
  rw [c.list_e_eq_vector i (x :: l) List.length_cons, vector_succ, transport_e,
    consEquiv_symm_cons x l rfl, tensor_e, tensor_e, c.list_e_eq_vector i l rfl,
    c.list_ε_eq_vector i l rfl]
  split_ifs <;> simp only [Option.map_map] <;> rfl

/-- The lowering operators act on `x :: l` as on `x ⊗ l`. -/
theorem list_f_cons :
    c.list.f i (x :: l) = ((c.tensor c.list).f i (x, l)).map fun y => y.1 :: y.2 := by
  rw [c.list_f_eq_vector i (x :: l) List.length_cons, vector_succ, transport_f,
    consEquiv_symm_cons x l rfl, tensor_f, tensor_f, c.list_f_eq_vector i l rfl,
    c.list_ε_eq_vector i l rfl]
  split_ifs <;> simp only [Option.map_map] <;> rfl

/-- The map `x ⊗ l ↦ x :: l`, as a morphism of crystals. It is a strict embedding. -/
def Hom.listCons : Hom (c.tensor c.list) c.list where
  toFun x := some (x.1 :: x.2)
  wt_of_toFun_eq_some h := by rw [← Option.some_injective _ h, list_wt_cons, tensor_wt]
  ε_of_toFun_eq_some h := by rw [← Option.some_injective _ h, list_ε_cons]
  f_of_toFun_eq_some hf h h' := by
    rw [← Option.some_injective _ h, ← Option.some_injective _ h', list_f_cons, hf, Option.map_some]

@[simp]
theorem Hom.listCons_apply (x : B × List B) : Hom.listCons c x = some (x.1 :: x.2) := (rfl)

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
