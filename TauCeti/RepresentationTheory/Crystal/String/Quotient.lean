/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Option.Iterate
public import TauCeti.LinearAlgebra.Basis.Subquotient

/-!
# The quotients of the filtration by string length

Let `V` be a module over a ring `A`, let `G` be a family of vectors of `V` indexed by a set `B`, let
`ε` and `φ` be functions from `B` to `ℕ`, and let `f` be a partial map from `B` to itself that
raises `ε` by one and lowers `φ` by one, as for the strings of one simple root in a crystal. The
number `ε b + φ b` is the length of the string of `b`. The span `W l` of the `G b` with
`ε b + φ b ≥ l` is a step of the filtration of `V` by string length. This file describes
`W l / W (l + 1)`, as the image of `W l` in the quotient of `V` by `W (l + 1)`.

If `G` is a basis of `V`, then the classes of the `G b` with `ε b + φ b = l` are a basis of
`W l / W (l + 1)`.

Let `b` have a string of length `l`, and let `x j` be the class of `G (fʲ b)`, or `0` if `fʲ b` is
not defined. Let `F` and `E` be endomorphisms of `V`, let `e` be a partial map that is inverse to
`f`, and let `c` and `d` be functions from `ℕ` to `A`. Suppose that, for every `b'` with a string of
length `l`, and up to a combination of the `G b''` on strings of length greater than `l`,

* `F (G b')` is `c (ε b') G (fᵏ b')`;
* `E (G b')` is `d (φ b') G (eᵏ b')`.

Then `F (x j) = c (ε b + j) x (j + k)`. If moreover `x (j + k)` is the class of a vector `G b'` of
the string, then `E (x (j + k)) = d (φ b - (j + k)) x j`.

For the `k`-th divided powers of the operators of a simple root on a module with a global basis,
`c m = d m = [m + k choose k]`. By `TauCeti.dividedPower_apply_sub_mem_span` and
`TauCeti.apply_sub_mem_span_stringLength_lt`, the two hypotheses then follow from the formulas for
`k = 1`. If `b` is the upper end of its string, so that `ε b = 0` and `φ b = l`, the results are
`F (x j) = [j + k choose k] x (j + k)` and `E (x (j + k)) = [l - j choose k] x j`. These are the
formulas for the Weyl lattice of highest weight `l` in rank one.

## Main definitions

* `TauCeti.stringLengthQuotientBasis`: the basis of `W l / W (l + 1)`.

## Main results

* `TauCeti.mkQ_apply_iterate`, `TauCeti.mkQ_apply_iterate_eq_zero_of_lt`: the operator `F` on a
  string.
* `TauCeti.mkQ_apply_iterate_add`, `TauCeti.mkQ_apply_iterate_eq_zero_of_eq_none`: the operator `E`
  on a string.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  Lemma 3.2.
-/

public section

open Module Submodule

namespace TauCeti

variable {A V B : Type*} [Ring A] [AddCommGroup V] [Module A V] {ε φ : B → ℕ}

/-! ### The basis -/

section Basis

variable (G : Basis B A V) (ε φ) (l : ℕ)

/-- **The basis of a quotient of the filtration by string length.** The classes of the `G b` with
`ε b + φ b = l` are a basis of the image of the span of the `G b` with `ε b + φ b ≥ l` in the
quotient by the span of those with `ε b + φ b > l`. -/
noncomputable def stringLengthQuotientBasis : Basis {b // ε b + φ b = l} A
    ((span A (G '' {b | l ≤ ε b + φ b})).map (span A (G '' {b | l < ε b + φ b})).mkQ) :=
  (G.subquotientSpanImage {b | l < ε b + φ b} {b | l ≤ ε b + φ b}).reindex <|
    Equiv.subtypeEquivRight fun b => by
      rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; omega

@[simp]
theorem coe_stringLengthQuotientBasis_apply (b : {b // ε b + φ b = l}) :
    (stringLengthQuotientBasis ε φ G l b : V ⧸ span A (G '' {b | l < ε b + φ b})) =
      Submodule.Quotient.mk (G b) := by
  rw [stringLengthQuotientBasis, Basis.reindex_apply, Basis.coe_subquotientSpanImage_apply,
    Equiv.subtypeEquivRight_symm_apply_coe]

/-- The coordinates of the class of `x` are the coordinates of `x` at the `b` with
`ε b + φ b = l`. -/
@[simp]
theorem stringLengthQuotientBasis_repr_mk {x : V}
    (hx : Submodule.Quotient.mk x ∈
      (span A (G '' {b | l ≤ ε b + φ b})).map (span A (G '' {b | l < ε b + φ b})).mkQ)
    (b : {b // ε b + φ b = l}) :
    (stringLengthQuotientBasis ε φ G l).repr ⟨_, hx⟩ b = G.repr x b := by
  rw [stringLengthQuotientBasis, Basis.repr_reindex_apply, Basis.subquotientSpanImage_repr_mk,
    Equiv.subtypeEquivRight_symm_apply_coe]

end Basis

/-! ### The action -/

variable {G : B → V} {f e : B → Option B} {F E : End A V} {c : ℕ → A} {k l : ℕ} {b : B}

/-- `ε` and `φ` at the iterates of `f`. -/
private theorem add_eq_of_iterate_eq_some (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1)
    (hφ : ∀ {b b'}, f b = some b' → φ b = φ b' + 1) {j : ℕ} {b' : B}
    (h : Option.iterate f j b = some b') : ε b' = ε b + j ∧ φ b = φ b' + j :=
  Option.iterate_induction (p := fun j b' => ε b' = ε b + j ∧ φ b = φ b' + j) (by simp)
    (fun n y z hyz hy => by have := hε hyz; have := hφ hyz; omega) h

/-- **The lowering operator on a string.** Let `b` have a string of length `l`, and let `x j` be the
class of `G (fʲ b)` modulo the span of the `G b'` on longer strings, or `0` if `fʲ b` is not
defined. Let `F (G b')` be `c (ε b') • G (fᵏ b')` up to terms on longer strings, for every `b'` with
a string of length `l`. Then `F` maps `x j` to `c (ε b + j) • x (j + k)`. Here `f` raises
`ε` by one and lowers `φ` by one. -/
theorem mkQ_apply_iterate (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1)
    (hφ : ∀ {b b'}, f b = some b' → φ b = φ b' + 1)
    (hF : ∀ b, ε b + φ b = l → F (G b) - c (ε b) • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | l < ε b' + φ b'}))
    (hb : ε b + φ b = l) (j : ℕ) :
    (span A (G '' {b' | l < ε b' + φ b'})).mkQ (F ((Option.iterate f j b).elim 0 G)) =
      c (ε b + j) • (span A (G '' {b' | l < ε b' + φ b'})).mkQ
        ((Option.iterate f (j + k) b).elim 0 G) := by
  rw [Option.iterate_add]
  cases hj : Option.iterate f j b with
  | none => simp
  | some b' =>
    obtain ⟨h1, h2⟩ := add_eq_of_iterate_eq_some hε hφ hj
    rw [Option.elim_some, Option.bind_some, ← map_smul, ← h1, mkQ_apply, mkQ_apply,
      Submodule.Quotient.eq]
    exact hF b' (by omega)

/-- The lowering operator of `mkQ_apply_iterate` maps `x j` to `0` if `φ b < j + k`. -/
theorem mkQ_apply_iterate_eq_zero_of_lt (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1)
    (hφ : ∀ {b b'}, f b = some b' → φ b = φ b' + 1)
    (hF : ∀ b, ε b + φ b = l → F (G b) - c (ε b) • (Option.iterate f k b).elim 0 G ∈
      span A (G '' {b' | l < ε b' + φ b'}))
    (hb : ε b + φ b = l) {j : ℕ} (hj : φ b < j + k) :
    (span A (G '' {b' | l < ε b' + φ b'})).mkQ (F ((Option.iterate f j b).elim 0 G)) = 0 := by
  have h : Option.iterate f (j + k) b = none := Option.eq_none_iff_forall_ne_some.2 fun b' hb' => by
    have := (add_eq_of_iterate_eq_some hε hφ hb').2
    omega
  rw [mkQ_apply_iterate hε hφ hF hb, h, Option.elim_none, map_zero, smul_zero]

/-- **The raising operator on a string.** Let `b` have a string of length `l`, and let `x j` be the
class of `G (fʲ b)` modulo the span of the `G b'` on longer strings, or `0` if `fʲ b` is not
defined. Let `E (G b')` be `c (φ b') • G (eᵏ b')` up to terms on longer strings, for every `b'` with
a string of length `l`. If `f^(j + k) b` is defined, then `E` maps `x (j + k)` to
`c (φ b - (j + k)) • x j`. Here `f` raises `ε` by one and lowers `φ` by one, and `e` goes back along
the steps of `f`. -/
theorem mkQ_apply_iterate_add (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1)
    (hφ : ∀ {b b'}, f b = some b' → φ b = φ b' + 1) (hef : ∀ {b b'}, f b = some b' → e b' = some b)
    (hE : ∀ b, ε b + φ b = l → E (G b) - c (φ b) • (Option.iterate e k b).elim 0 G ∈
      span A (G '' {b' | l < ε b' + φ b'}))
    (hb : ε b + φ b = l) {j : ℕ} (hj : (Option.iterate f (j + k) b).isSome) :
    (span A (G '' {b' | l < ε b' + φ b'})).mkQ (E ((Option.iterate f (j + k) b).elim 0 G)) =
      c (φ b - (j + k)) • (span A (G '' {b' | l < ε b' + φ b'})).mkQ
        ((Option.iterate f j b).elim 0 G) := by
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨h1, h2⟩ := add_eq_of_iterate_eq_some hε hφ hb'
  have h3 := hb'
  rw [Option.iterate_add, Option.bind_eq_some_iff] at h3
  obtain ⟨z, hz, hzb⟩ := h3
  have h4 : Option.iterate e k b' = some z :=
    Option.iterate_eq_some_of_iterate_eq_some (fun _ _ => hef) hzb
  have h5 := hE b' (by omega)
  rw [h4] at h5
  rw [hb', hz, Option.elim_some, ← map_smul, show φ b - (j + k) = φ b' by omega, mkQ_apply,
    mkQ_apply, Submodule.Quotient.eq]
  exact h5

/-- The raising operator of `mkQ_apply_iterate_add` maps `x j` to `0` for `j < k`, if `b` is the
upper end of its string, that is, if `e b` is not defined. -/
theorem mkQ_apply_iterate_eq_zero_of_eq_none (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1)
    (hφ : ∀ {b b'}, f b = some b' → φ b = φ b' + 1) (hef : ∀ {b b'}, f b = some b' → e b' = some b)
    (hE : ∀ b, ε b + φ b = l → E (G b) - c (φ b) • (Option.iterate e k b).elim 0 G ∈
      span A (G '' {b' | l < ε b' + φ b'}))
    (hb : ε b + φ b = l) (he : e b = none) {j : ℕ} (hj : j < k) :
    (span A (G '' {b' | l < ε b' + φ b'})).mkQ (E ((Option.iterate f j b).elim 0 G)) = 0 := by
  cases hb' : Option.iterate f j b with
  | none => simp
  | some b' =>
    obtain ⟨h1, h2⟩ := add_eq_of_iterate_eq_some hε hφ hb'
    have h3 : Option.iterate e j b' = some b :=
      Option.iterate_eq_some_of_iterate_eq_some (fun _ _ => hef) hb'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
    have h4 := hE b' (by omega)
    rw [add_assoc, Option.iterate_add, h3, Option.bind_some, Option.iterate_succ, he,
      Option.bind_none, Option.elim_none, smul_zero, sub_zero] at h4
    rw [Option.elim_some, mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 h4

end TauCeti
