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

Let `V` be a module over a ring `A` with a basis `G` indexed by a set `B`, and let `ε` and `φ` be
functions from `B` to `ℕ`. In a seminormal crystal with the functions `ε` and `φ` of one simple
root, `ε b + φ b` is the length of the string of `b`. For general `ε` and `φ` it need not be, and
"string length" is here only a name for `ε + φ`. The span `W l` of the `G b` with `ε b + φ b ≥ l` is
a step of the filtration of `V` by string length. This file describes the quotient `W l / W (l + 1)`
and the maps that endomorphisms of `V` induce on it.

The classes of the `G b` with `ε b + φ b = l` are a basis of `W l / W (l + 1)`.

Let `F` be an endomorphism of `V` that maps `W l` and `W (l + 1)` into themselves. It induces an
endomorphism of `W l / W (l + 1)`, namely `Submodule.Subquotient.map F`. Let `f` be a partial map
from `B` to itself, and let `F (G b)` be a multiple `a • G (fᵏ b)` up to a combination of the
`G b'` with `ε b' + φ b' > l`, where `ε b + φ b = l`. If `fᵏ b` is defined and also has
`ε (fᵏ b) + φ (fᵏ b) = l`, then the induced endomorphism maps the class of `G b` to `a` times the
class of `G (fᵏ b)`. If `fᵏ b` is not defined, then it maps the class of `G b` to `0`.

Such a formula at the `b` with `ε b + φ b = l` does not imply that `F` maps `W l` and `W (l + 1)`
into themselves, which is a separate hypothesis. Both follow if the formula holds for every `b`, up
to a combination of the `G b'` with `ε b' + φ b' > ε b + φ b`, and `f` does not lower `ε + φ`:
see `TauCeti.apply_mem_span_le_stringLength`, at `l` and at `l + 1`.

Now let `f` raise `ε` by one and lower `φ` by one, and let `e` go back along the steps of `f`. Then
`f` preserves `ε + φ`. Let `ε b₀ + φ b₀ = l`, and let `x j` be the class of `G (fʲ b₀)`, for the `j`
for which `fʲ b₀` is defined. Let `E` be another endomorphism that maps `W l` and `W (l + 1)` into
themselves. This is again a separate hypothesis: `e` can be defined outside the image of `f`, and
can lower `ε + φ` there. If the multiple is `c (ε b) • G (fᵏ b)` for `F`, and `c (φ b) • G (eᵏ b)`
for `E`, then the induced endomorphisms satisfy `F (x j) = c (ε b₀ + j) • x (j + k)` and
`E (x (j + k)) = c (φ b₀ - (j + k)) • x j`.

An example is a module with a lower global basis, where `F` and `E` are the `k`-th divided powers of
the operators of a simple root, and `c m = [m + k choose k]`. The formulas for `k = 1` are not
proved here. The formula for `F k` follows from the one for `F 1` in two steps, for `A` commutative.

* Let `F 1 (G b)` be `[ε b + 1] • G (f b)`, or `0` if `f b` is not defined, up to a combination of
  the `G b'` with `ε b' > ε b + 1`, for every `b`. This bound is on `ε` alone, not on `ε + φ`. If
  `F 1` lowers the weight `φ - ε` by `2`, then for the `b'` that occur it is equivalent to
  `ε b' + φ b' > ε b + φ b`. Let `F 0 = 1` and `F 1 ∘ F j = [j + 1] F (j + 1)` for `j < k`, and let
  `[1], …, [k]` be nonzerodivisors in `A`.
  Then `F k (G b)` is `[ε b + k choose k] • G (fᵏ b)` up to a combination of the `G b'` with
  `ε b' > ε b + k`, by `TauCeti.dividedPower_apply_sub_mem_span`.
* If `F k` lowers the weight `φ - ε` by `2 k`, then these `b'` can be taken to have
  `ε b' + φ b' > ε b + φ b`, by `TauCeti.apply_sub_mem_span_stringLength_lt`.

For `E k` the roles of `ε` and `φ` are exchanged: `e` raises `φ` by one, the bounds are
`φ b' > φ b + 1` for `E 1` and `φ b' > φ b + k` for `E k`, and `E k` raises `φ - ε` by `2 k`. This
does not apply if one of `[1], …, [k]` is a zero divisor, as can happen at a root of unity. If
the crystal is seminormal and `b₀` is the upper end of its string, then `ε b₀ = 0` and `φ b₀ = l`,
and the results are `F (x j) = [j + k choose k] • x (j + k)` and
`E (x (j + k)) = [l - j choose k] • x j`. These are the formulas for the Weyl lattice of highest
weight `l` in rank one.

## Main definitions

* `TauCeti.stringLengthQuotientBasis`: the basis of `W l / W (l + 1)`.

## Main results

* `TauCeti.map_stringLengthQuotientBasis_of_iterate_eq_some`,
  `TauCeti.map_stringLengthQuotientBasis_of_iterate_eq_none`: the induced endomorphism on the basis.
* `TauCeti.map_stringLengthQuotientBasis_lowering`,
  `TauCeti.map_stringLengthQuotientBasis_lowering_eq_zero`: the endomorphism induced by `F` on a
  string.
* `TauCeti.map_stringLengthQuotientBasis_raising`,
  `TauCeti.map_stringLengthQuotientBasis_raising_eq_zero`: the endomorphism induced by `E` on a
  string.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455--485.
* S. Ryom-Hansen, *A q-analogue of Kempf's vanishing theorem*, Mosc. Math. J. 3 (2003), 173--187,
  Lemma 3.2.
-/

public section

open Module Submodule

namespace TauCeti

variable {A V B : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-! ### The basis -/

section Basis

variable (ε φ : B → ℕ) (G : Basis B A V) (l : ℕ)

/-- **The basis of a quotient of the filtration by string length.** The classes of the `G b` with
`ε b + φ b = l` are a basis of the quotient of the span of the `G b` with `ε b + φ b ≥ l` by the
span of those with `ε b + φ b > l`. -/
noncomputable def stringLengthQuotientBasis : Basis {b // ε b + φ b = l} A
    ((span A (G '' {b | l ≤ ε b + φ b})).Subquotient (span A (G '' {b | l < ε b + φ b}))) :=
  (G.subquotientSpanImage {b | l < ε b + φ b} {b | l ≤ ε b + φ b}).reindex <|
    Equiv.subtypeEquivRight fun b => by
      rw [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]; omega

@[simp]
theorem stringLengthQuotientBasis_apply (b : {b // ε b + φ b = l}) :
    stringLengthQuotientBasis ε φ G l b =
      Submodule.Quotient.mk ⟨G b, subset_span (Set.mem_image_of_mem G b.property.ge)⟩ := by
  rw [stringLengthQuotientBasis, Basis.reindex_apply, Basis.subquotientSpanImage_apply]
  simp only [Equiv.subtypeEquivRight_symm_apply_coe]

/-- The coordinates of the class of `x` are the coordinates of `x` at the `b` with
`ε b + φ b = l`. -/
@[simp]
theorem stringLengthQuotientBasis_repr_mk (x : span A (G '' {b | l ≤ ε b + φ b}))
    (b : {b // ε b + φ b = l}) :
    (stringLengthQuotientBasis ε φ G l).repr (Submodule.Quotient.mk x) b = G.repr x b := by
  rw [stringLengthQuotientBasis, Basis.repr_reindex_apply, Basis.subquotientSpanImage_repr_mk,
    Equiv.subtypeEquivRight_symm_apply_coe]

end Basis

/-! ### The induced endomorphisms -/

variable {ε φ : B → ℕ} {G : Basis B A V} {l : ℕ} {f e : B → Option B} {F E : End A V}

section Induced

variable (h₁ : span A (G '' {b | l ≤ ε b + φ b}) ≤ (span A (G '' {b | l ≤ ε b + φ b})).comap F)
  (h₂ : span A (G '' {b | l < ε b + φ b}) ≤ (span A (G '' {b | l < ε b + φ b})).comap F)

/-- Let `F` be an endomorphism that maps the spans of the `G b` with `ε b + φ b ≥ l` and of those
with `ε b + φ b > l` into themselves. Let `fᵏ b = b'`, where `ε + φ` is `l` both at `b` and at `b'`.
If `F (G b)` is `a • G b'` up to a combination of the `G b''` with `ε b'' + φ b'' > l`, then the
induced endomorphism of the quotient maps the basis vector at `b` to `a` times the one at `b'`. -/
theorem map_stringLengthQuotientBasis_of_iterate_eq_some {a : A} {k : ℕ}
    {b b' : {b // ε b + φ b = l}} (hb : Option.iterate f k b = some b'.val)
    (hF : F (G b) - a • (Option.iterate f k b).elim 0 G ∈ span A (G '' {b | l < ε b + φ b})) :
    Subquotient.map F h₁ h₂ (stringLengthQuotientBasis ε φ G l b) =
      a • stringLengthQuotientBasis ε φ G l b' := by
  rw [hb, Option.elim_some] at hF
  rw [stringLengthQuotientBasis_apply, stringLengthQuotientBasis_apply, Subquotient.map_mk,
    ← Submodule.Quotient.mk_smul, Subquotient.mk_eq_mk_iff, Submodule.coe_smul]
  exact hF

/-- Let `F` be an endomorphism that maps the spans of the `G b` with `ε b + φ b ≥ l` and of those
with `ε b + φ b > l` into themselves. Let `ε b + φ b = l`, and let `fᵏ b` be not defined. If
`F (G b)` is a combination of the `G b'` with `ε b' + φ b' > l`, then the induced endomorphism of
the quotient maps the basis vector at `b` to `0`. The hypothesis on `F (G b)` has the same form as
in `TauCeti.map_stringLengthQuotientBasis_of_iterate_eq_some`. -/
theorem map_stringLengthQuotientBasis_of_iterate_eq_none {a : A} {k : ℕ}
    {b : {b // ε b + φ b = l}} (hb : Option.iterate f k b = none)
    (hF : F (G b) - a • (Option.iterate f k b).elim 0 G ∈ span A (G '' {b | l < ε b + φ b})) :
    Subquotient.map F h₁ h₂ (stringLengthQuotientBasis ε φ G l b) = 0 := by
  rw [hb, Option.elim_none, smul_zero, sub_zero] at hF
  rw [stringLengthQuotientBasis_apply, Subquotient.map_mk, Subquotient.mk_eq_zero_iff]
  exact hF

end Induced

section String

variable {c : ℕ → A} {j k : ℕ} {b₀ : B} {b b' : {b // ε b + φ b = l}}

/-- **The lowering operator on a string.** Let `F` be an endomorphism that maps the spans of the
`G b` with `ε b + φ b ≥ l` and of those with `ε b + φ b > l` into themselves. Let `b = fʲ b₀` and
`b' = fᵏ b`, where `ε + φ` is `l` both at `b` and at `b'`, and let `f` raise `ε` by one. If
`F (G b)` is `c (ε b) • G b'` up to a combination of the `G b''` with `ε b'' + φ b'' > l`, then the
induced endomorphism of the quotient maps the basis vector at `b` to `c (ε b₀ + j)` times the one at
`b'`. -/
theorem map_stringLengthQuotientBasis_lowering
    (h₁ : span A (G '' {b | l ≤ ε b + φ b}) ≤ (span A (G '' {b | l ≤ ε b + φ b})).comap F)
    (h₂ : span A (G '' {b | l < ε b + φ b}) ≤ (span A (G '' {b | l < ε b + φ b})).comap F)
    (hF : F (G b) - c (ε b) • (Option.iterate f k b).elim 0 G ∈ span A (G '' {b | l < ε b + φ b}))
    (hε : ∀ {b b'}, f b = some b' → ε b' = ε b + 1)
    (hb : Option.iterate f j b₀ = some b.val) (hb' : Option.iterate f k b = some b'.val) :
    Subquotient.map F h₁ h₂ (stringLengthQuotientBasis ε φ G l b) =
      c (ε b₀ + j) • stringLengthQuotientBasis ε φ G l b' := by
  have h := Option.eq_add_nsmul_of_iterate_eq_some (fun _ _ => hε) hb
  rw [smul_eq_mul, mul_one] at h
  rw [← h]
  exact map_stringLengthQuotientBasis_of_iterate_eq_some h₁ h₂ hb' hF

/-- **The lowering operator beyond the end of a string.** Let `F` be an endomorphism that maps the
spans of the `G b` with `ε b + φ b ≥ l` and of those with `ε b + φ b > l` into themselves. Let
`b = fʲ b₀` with `ε b + φ b = l`, let every step of `f` lower `φ`, and let `φ b₀ < j + k`, so that
`fᵏ b` is not defined. If `F (G b)` is a combination of the `G b'` with `ε b' + φ b' > l`, then the
induced endomorphism of the quotient maps the basis vector at `b` to `0`. The hypothesis on
`F (G b)` has the same form as in `TauCeti.map_stringLengthQuotientBasis_lowering`. -/
theorem map_stringLengthQuotientBasis_lowering_eq_zero
    (h₁ : span A (G '' {b | l ≤ ε b + φ b}) ≤ (span A (G '' {b | l ≤ ε b + φ b})).comap F)
    (h₂ : span A (G '' {b | l < ε b + φ b}) ≤ (span A (G '' {b | l < ε b + φ b})).comap F)
    (hF : F (G b) - c (ε b) • (Option.iterate f k b).elim 0 G ∈ span A (G '' {b | l < ε b + φ b}))
    (hφ : ∀ {b b'}, f b = some b' → φ b' < φ b)
    (hb : Option.iterate f j b₀ = some b.val) (hjk : φ b₀ < j + k) :
    Subquotient.map F h₁ h₂ (stringLengthQuotientBasis ε φ G l b) = 0 := by
  refine map_stringLengthQuotientBasis_of_iterate_eq_none h₁ h₂ ?_ hF
  refine Option.eq_none_iff_forall_ne_some.2 fun b' hb' => ?_
  have h := Option.add_le_of_iterate_eq_some (fun _ _ => hφ) hb
  have h' := Option.add_le_of_iterate_eq_some (fun _ _ => hφ) hb'
  omega

/-- **The raising operator on a string.** Let `E` be an endomorphism that maps the spans of the
`G b` with `ε b + φ b ≥ l` and of those with `ε b + φ b > l` into themselves. Let `b = fʲ b₀` and
`b' = fᵏ b`, where `ε + φ` is `l` both at `b` and at `b'`, let `f` lower `φ` by one, and let `e` go
back along the steps of `f`, so that `eᵏ b' = b`. If `E (G b')` is `c (φ b') • G b` up to a
combination of the `G b''` with `ε b'' + φ b'' > l`, then the induced endomorphism of the quotient
maps the basis vector at `b'` to `c (φ b₀ - (j + k))` times the one at `b`. -/
theorem map_stringLengthQuotientBasis_raising
    (h₁ : span A (G '' {b | l ≤ ε b + φ b}) ≤ (span A (G '' {b | l ≤ ε b + φ b})).comap E)
    (h₂ : span A (G '' {b | l < ε b + φ b}) ≤ (span A (G '' {b | l < ε b + φ b})).comap E)
    (hE : E (G b') - c (φ b') • (Option.iterate e k b').elim 0 G ∈
      span A (G '' {b | l < ε b + φ b}))
    (hφ : ∀ {b b'}, f b = some b' → φ b = φ b' + 1) (hef : ∀ {b b'}, f b = some b' → e b' = some b)
    (hb : Option.iterate f j b₀ = some b.val) (hb' : Option.iterate f k b = some b'.val) :
    Subquotient.map E h₁ h₂ (stringLengthQuotientBasis ε φ G l b') =
      c (φ b₀ - (j + k)) • stringLengthQuotientBasis ε φ G l b := by
  have h := Option.add_nsmul_eq_of_iterate_eq_some (fun _ _ hf => (hφ hf).symm) hb
  have h' := Option.add_nsmul_eq_of_iterate_eq_some (fun _ _ hf => (hφ hf).symm) hb'
  rw [smul_eq_mul, mul_one] at h h'
  rw [show φ b₀ - (j + k) = φ b' by omega]
  exact map_stringLengthQuotientBasis_of_iterate_eq_some h₁ h₂
    (Option.iterate_eq_some_of_iterate_eq_some (fun _ _ => hef) hb') hE

/-- **The raising operator beyond the end of a string.** Let `E` be an endomorphism that maps the
spans of the `G b` with `ε b + φ b ≥ l` and of those with `ε b + φ b > l` into themselves. Let
`b = fʲ b₀` with `ε b + φ b = l`, let `e` go back along the steps of `f`, let `b₀` be the upper end
of its string, that is, `e b₀` is not defined, and let `j < k`, so that `eᵏ b` is not defined. If
`E (G b)` is a combination of the `G b'` with `ε b' + φ b' > l`, then the induced endomorphism of
the quotient maps the basis vector at `b` to `0`. The hypothesis on `E (G b)` has the same form as
in `TauCeti.map_stringLengthQuotientBasis_raising`. -/
theorem map_stringLengthQuotientBasis_raising_eq_zero
    (h₁ : span A (G '' {b | l ≤ ε b + φ b}) ≤ (span A (G '' {b | l ≤ ε b + φ b})).comap E)
    (h₂ : span A (G '' {b | l < ε b + φ b}) ≤ (span A (G '' {b | l < ε b + φ b})).comap E)
    (hE : E (G b) - c (φ b) • (Option.iterate e k b).elim 0 G ∈ span A (G '' {b | l < ε b + φ b}))
    (hef : ∀ {b b'}, f b = some b' → e b' = some b) (he : e b₀ = none)
    (hb : Option.iterate f j b₀ = some b.val) (hjk : j < k) :
    Subquotient.map E h₁ h₂ (stringLengthQuotientBasis ε φ G l b) = 0 := by
  refine map_stringLengthQuotientBasis_of_iterate_eq_none h₁ h₂ ?_ hE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  rw [add_assoc, Option.iterate_add,
    Option.iterate_eq_some_of_iterate_eq_some (fun _ _ => hef) hb, Option.bind_some,
    Option.iterate_succ, he, Option.bind_none]

end String

end TauCeti
