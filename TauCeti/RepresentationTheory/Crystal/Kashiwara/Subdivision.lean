/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.List
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Weyl
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Scaling
import TauCeti.RepresentationTheory.Crystal.Kashiwara.Tensor.String

/-!
# Subdivision of lists of elements at the ends of their strings

Let `B` be a crystal over a Cartan datum, `i` an index and `E` a set of elements of `B` such that
`εᵢ u = 0` or `φᵢ u = 0` for all `u` in `E`. In a seminormal crystal this means that the elements of
`E` are at an end of their `i`-strings. An example is the set of the elements with weight in the
Weyl orbit of `λ`, in a seminormal crystal with all weights in `λ - Q₊`, where `Q₊` is the set of
natural combinations of the simple roots
(`TauCeti.KashiwaraCrystal.IsSeminormal.ε_eq_zero_or_φ_eq_zero`).

This file describes the powers of `fᵢ` between lists with entries in `E`, in the crystal of lists
(`TauCeti.KashiwaraCrystal.list`).

* Let `0 ≤ εᵢ` on `E`, as in a seminormal crystal. If `fᵢⁿ l = l'` for two such lists, then `fᵢⁿ`
  leaves each entry `u` of `l` unchanged or applies `fᵢᵖ` to it, for `p = φᵢ u`. So a map `ψ` that
  preserves weights and `εᵢ` on `E` is compatible with `fᵢⁿ` on such lists, if `fᵢᵖ (ψ u) = ψ v`
  whenever `u` and `v` are in `E`, `φᵢ u = p` and `fᵢᵖ u = v`.
* Let `B` be seminormal and let `E` contain the lower ends of the `i`-strings through its elements.
  Let `l` be a list with entries in `E`, and let `k` be a multiple of the nonzero numbers among the
  `φᵢ u`, for `u` in `l`. Then `fᵢ^(nk)` carries the list `l` with every entry repeated `k` times to
  a list with entries in `E`, when it is defined.

The same is proved for `eᵢ`; in the second statement `E` then contains the upper ends of the
strings, and `εᵢ u` replaces `φᵢ u`. Kashiwara's similarity maps send an element of `B(λ)` to a list
of elements. The second statement is a step in the proof that for a suitable factor all entries of
this list have weight in the Weyl orbit of `λ`. The first is used to compare `B(λ)` with a crystal
of piecewise linear paths.

## Main results

* `TauCeti.KashiwaraCrystal.iterate_list_f_map`, `TauCeti.KashiwaraCrystal.iterate_list_e_map`:
  let `0 ≤ εᵢ` on `E`. A map `ψ` that preserves weights and `εᵢ` on `E`, with `fᵢᵖ (ψ u) = ψ v`
  whenever `u` and `v` are in `E`, `φᵢ u = p` and `fᵢᵖ u = v`, is compatible with powers of the root
  operators between lists with entries in `E`.
* `TauCeti.KashiwaraCrystal.list_ε_replicate`, `TauCeti.KashiwaraCrystal.list_φ_replicate`: `εᵢ` and
  `φᵢ` of `k` copies of `u` are `k` times those of `u`, if `0 ≤ εᵢ u` and `0 ≤ φᵢ u`, and one of
  them is `0`.
* `TauCeti.KashiwaraCrystal.list_ε_flatMap_replicate`,
  `TauCeti.KashiwaraCrystal.list_φ_flatMap_replicate`: repeating every entry `k` times multiplies
  `εᵢ` and `φᵢ` by `k`, if the entries have `0 ≤ εᵢ`, and `εᵢ = 0` or `φᵢ ≤ 0`.
* `TauCeti.KashiwaraCrystal.iterate_list_f_replicate`: if `εᵢ u = 0`, `φᵢ u = p` and `fᵢᵖ u = v`,
  then `fᵢ^(pj)` replaces the first `j` of `k` copies of `u` by `v`, for `j ≤ k`.
* `TauCeti.KashiwaraCrystal.iterate_list_e_replicate`: if `φᵢ v = 0`, `εᵢ v = p` and `eᵢᵖ v = u`,
  then `eᵢ^(pj)` replaces the last `j` of `k` copies of `v` by `u`, for `j ≤ k`.
* `TauCeti.KashiwaraCrystal.list_ε_replicate_append`,
  `TauCeti.KashiwaraCrystal.list_φ_replicate_append`: if `φᵢ u ≤ εᵢ u` and `φᵢ u ≤ εᵢ T`, then for
  `k` copies of `u` followed by the list `T`, `εᵢ` is `εᵢ T - k ⟨wt u, hᵢ⟩` and `φᵢ` is `φᵢ T`.
* `TauCeti.KashiwaraCrystal.IsSeminormal.mem_of_iterate_list_f_flatMap_replicate`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.mem_of_iterate_list_e_flatMap_replicate`: subdivision.
* `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction_of_iterate_list_f`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction_of_iterate_list_e`: subdivision
  for the elements with weight in the Weyl orbit of `λ`, in a seminormal crystal with all weights in
  `λ - Q₊`.

## References

* M. Kashiwara, *Similarity of crystal bases*, in Lie algebras and their representations (Seoul,
  1995), Contemp. Math. 194, Amer. Math. Soc. (1996), 177–186.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B' : Type*} {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'} {i : ι}

/-! ### Maps of lists -/

section Map

variable {ψ : B → B'}

variable {E : Set B} (h0 : ∀ u ∈ E, 0 ≤ c.ε i u) (hE : ∀ u ∈ E, c.ε i u = 0 ∨ c.φ i u = 0)
  (hwt : ∀ u ∈ E, d.wt (ψ u) = c.wt u) (hε : ∀ u ∈ E, d.ε i (ψ u) = c.ε i u)
  (hf : ∀ u ∈ E, ∀ v ∈ E, ∀ p : ℕ, c.φ i u = p → Option.iterate (c.f i) p u = some v →
    Option.iterate (d.f i) p (ψ u) = some (ψ v))
include h0 hE hwt hε hf

/-- **Maps of lists, lowering operators.** Let `E` be a set of elements with
`0 ≤ εᵢ`, and `εᵢ = 0` or `φᵢ = 0`. Let `ψ` preserve weights and `εᵢ` on `E`, and let
`fᵢᵖ (ψ u) = ψ v` whenever `u` and `v` are in `E`, `φᵢ u = p` and `fᵢᵖ u = v`. If `fᵢⁿ l = l'` for
lists `l` and `l'` with entries in `E`, then `fᵢⁿ` carries `ψ l` to `ψ l'`, where `ψ` is applied to
every entry. -/
theorem iterate_list_f_map {n : ℕ} {l l' : List B} (hl : ∀ u ∈ l, u ∈ E) (hl' : ∀ u ∈ l', u ∈ E)
    (h : Option.iterate (c.list.f i) n l = some l') :
    Option.iterate (d.list.f i) n (l.map ψ) = some (l'.map ψ) := by
  have hφ (u : B) (hu : u ∈ E) : d.φ i (ψ u) = c.φ i u := by
    rw [d.φ_eq_ε_add, c.φ_eq_ε_add, hwt u hu, hε u hu]
  induction l generalizing n l' with
  | nil =>
    cases n with
    | zero => simp_all
    | succ n => simp [Option.iterate_succ] at h
  | cons u l ih =>
    rw [iterate_list_f_cons, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, t⟩, h, rfl⟩ := h
    rw [List.forall_mem_cons] at hl hl'
    obtain ⟨a, b, rfl, ha, hb, hac, hbc⟩ := iterate_tensor_f_eq_some_iff.1 h
    have hεl := list_ε_map (i := i) (fun u hu => hwt u (hl.2 u hu)) fun u hu => hε u (hl.2 u hu)
    rw [List.map_cons, iterate_list_f_cons, Option.map_eq_some_iff]
    refine ⟨(ψ v, t.map ψ), iterate_tensor_f_eq_some_iff.2
      ⟨a, b, rfl, ?_, ih hl.2 hl'.2 hb, ?_, ?_⟩, by simp⟩
    · rcases c.eq_zero_or_φ_eq_of_iterate_f_eq_some (h0 u hl.1) (hE v hl'.1) ha with rfl | hp
      · simp_all
      · exact hf u hl.1 v hl'.1 a hp ha
    · rwa [hεl, hφ u hl.1]
    · rwa [hεl, hφ v hl'.1]

/-- **Maps of lists, raising operators.** Let `E` be a set of elements with
`0 ≤ εᵢ`, and `εᵢ = 0` or `φᵢ = 0`. Let `ψ` preserve weights and `εᵢ` on `E`, and let
`fᵢᵖ (ψ u) = ψ v` whenever `u` and `v` are in `E`, `φᵢ u = p` and `fᵢᵖ u = v`. If `eᵢⁿ l = l'` for
lists `l` and `l'` with entries in `E`, then `eᵢⁿ` carries `ψ l` to `ψ l'`, where `ψ` is applied to
every entry. -/
theorem iterate_list_e_map {n : ℕ} {l l' : List B} (hl : ∀ u ∈ l, u ∈ E) (hl' : ∀ u ∈ l', u ∈ E)
    (h : Option.iterate (c.list.e i) n l = some l') :
    Option.iterate (d.list.e i) n (l.map ψ) = some (l'.map ψ) :=
  d.list.iterate_e_eq_some_iff.2
    (iterate_list_f_map h0 hE hwt hε hf hl' hl (c.list.iterate_e_eq_some_iff.1 h))

end Map

/-! ### Repeated entries -/

section Replicate

/-- `εᵢ` of `k` copies of an element with `0 ≤ εᵢ` and `0 ≤ φᵢ`, one of them equal to `0`, is `k`
times that of the element. -/
theorem list_ε_replicate {u : B} (hε : 0 ≤ c.ε i u) (hφ : 0 ≤ c.φ i u)
    (hu : c.ε i u = 0 ∨ c.φ i u = 0) (k : ℕ) :
    c.list.ε i (List.replicate k u) = k • c.ε i u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, list_ε_cons]
    rcases hu with hu | hu
    · rw [tensor_ε_of_le (by rwa [ih, hu, smul_zero]), hu, smul_zero]
    · have hwt : ((-D.pairing (c.wt u) (D.coroot i) : ℤ) : WithBot ℤ) = c.ε i u := by
        simpa [hu] using (c.dual.φ_eq_ε_add i u).symm
      rw [tensor_ε_of_ge (by rw [hu, ih]; exact nsmul_nonneg hε k), ih, hwt, succ_nsmul]

/-- `φᵢ` of `k` copies of an element with `0 ≤ εᵢ` and `0 ≤ φᵢ`, one of them equal to `0`, is `k`
times that of the element. -/
theorem list_φ_replicate {u : B} (hε : 0 ≤ c.ε i u) (hφ : 0 ≤ c.φ i u)
    (hu : c.ε i u = 0 ∨ c.φ i u = 0) (k : ℕ) :
    c.list.φ i (List.replicate k u) = k • c.φ i u :=
  φ_eq_nsmul (by simp [list_wt]) (list_ε_replicate hε hφ hu k)

/-- Let `εᵢ u = 0`, `φᵢ u = p` and `fᵢᵖ u = v`. Then `fᵢ^(pj)` moves the first `j` of `k` copies of
`u` to `v`. -/
theorem iterate_list_f_replicate {u v : B} {p : ℕ} (hu : c.ε i u = 0) (hp : c.φ i u = p)
    (h : Option.iterate (c.f i) p u = some v) {j k : ℕ} (hjk : j ≤ k) :
    Option.iterate (c.list.f i) (p * j) (List.replicate k u) =
      some (List.replicate j v ++ List.replicate (k - j) u) := by
  have hv : c.φ i v = 0 := WithBot.add_right_cancel (WithBot.natCast_ne_bot p) (by
    rw [c.φ_of_iterate_f_eq_some h, hp, zero_add])
  have hε (m : ℕ) : c.list.ε i (List.replicate m u) = 0 := by
    rw [list_ε_replicate hu.ge (by rw [hp]; exact Nat.cast_nonneg' p) (Or.inl hu), hu, smul_zero]
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [List.replicate_succ, iterate_list_f_cons, Option.map_eq_some_iff]
    exact ⟨(v, List.replicate j v ++ List.replicate (k - j) u),
      iterate_tensor_f_eq_some_iff.2 ⟨p, p * j, by ring, h, ih (by omega),
        Or.inr (by rw [hε, zero_add, hp]), Or.inr (by rw [hε, hv])⟩, by simp [List.replicate_succ]⟩

/-- Let `φᵢ v = 0`, `εᵢ v = p` and `eᵢᵖ v = u`. Then `eᵢ^(pj)` moves the last `j` of `k` copies of
`v` to `u`. -/
theorem iterate_list_e_replicate {u v : B} {p : ℕ} (hv : c.φ i v = 0) (hp : c.ε i v = p)
    (h : Option.iterate (c.e i) p v = some u) {j k : ℕ} (hjk : j ≤ k) :
    Option.iterate (c.list.e i) (p * j) (List.replicate k v) =
      some (List.replicate (k - j) v ++ List.replicate j u) := by
  rw [iterate_e_eq_some_iff] at h ⊢
  have hu : c.ε i u = 0 := WithBot.add_right_cancel (WithBot.natCast_ne_bot p) (by
    rw [← c.ε_of_iterate_f_eq_some h, hp, zero_add])
  have hup : c.φ i u = p := by rw [← c.φ_of_iterate_f_eq_some h, hv, zero_add]
  have key := iterate_list_f_replicate hu hup h (le_refl k)
  rwa [Nat.sub_self, List.replicate_zero, List.append_nil,
    show p * k = p * (k - j) + p * j by rw [← mul_add, Nat.sub_add_cancel hjk], Option.iterate_add,
    iterate_list_f_replicate hu hup h (Nat.sub_le k j), Option.bind_some, Nat.sub_sub_self hjk]
    at key

/-- Let `φᵢ u ≤ εᵢ u` and `φᵢ u ≤ εᵢ T`. Then `εᵢ` of `k` copies of `u` followed by the list `T` is
`εᵢ T - k ⟨wt u, hᵢ⟩`. -/
theorem list_ε_replicate_append {u : B} {T : List B} (hu : c.φ i u ≤ c.ε i u)
    (hT : c.φ i u ≤ c.list.ε i T) (k : ℕ) :
    c.list.ε i (List.replicate k u ++ T) =
      c.list.ε i T + k • ((-D.pairing (c.wt u) (D.coroot i) : ℤ) : WithBot ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : c.φ i u ≤ c.list.ε i (List.replicate k u ++ T) := by
      cases k with
      | zero => simpa using hT
      | succ k => exact hu.trans (ε_le_list_ε_cons u (List.replicate k u ++ T))
    rw [List.replicate_succ, List.cons_append, list_ε_cons, tensor_ε_of_ge h, ih, succ_nsmul,
      add_assoc]

/-- Let `φᵢ u ≤ εᵢ u` and `φᵢ u ≤ εᵢ T`. Then `φᵢ` of `k` copies of `u` followed by the list `T` is
`φᵢ T`. -/
theorem list_φ_replicate_append {u : B} {T : List B} (hu : c.φ i u ≤ c.ε i u)
    (hT : c.φ i u ≤ c.list.ε i T) (k : ℕ) :
    c.list.φ i (List.replicate k u ++ T) = c.list.φ i T := by
  rw [c.list.φ_eq_ε_add, c.list.φ_eq_ε_add, list_ε_replicate_append hu hT, list_wt_append,
    add_assoc]
  congr 1
  rw [← WithBot.coe_nsmul, ← WithBot.coe_add, list_wt (l := List.replicate k u)]
  simp

/-- Repeating every entry of a list `k` times multiplies `εᵢ` by `k`, if every entry has `0 ≤ εᵢ`,
and `εᵢ = 0` or `φᵢ ≤ 0`. -/
theorem list_ε_flatMap_replicate {l : List B} (hε : ∀ u ∈ l, 0 ≤ c.ε i u)
    (hl : ∀ u ∈ l, c.ε i u = 0 ∨ c.φ i u ≤ 0) (k : ℕ) :
    c.list.ε i (l.flatMap (List.replicate k)) = k • c.list.ε i l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.forall_mem_cons] at hε hl
    have ih := ih hε.2 hl.2
    have h0 : 0 ≤ c.list.ε i l :=
      list_ε_nonneg_of_forall_mem_head? fun x hx => hε.2 x (List.mem_of_mem_head? hx)
    have hk : 0 ≤ c.list.ε i (l.flatMap (List.replicate k)) := ih ▸ nsmul_nonneg h0 k
    rw [List.flatMap_cons]
    rcases le_total (c.φ i u) 0 with hφ | hφ
    · rw [list_ε_replicate_append (hφ.trans hε.1) (hφ.trans hk), ih, list_ε_cons,
        tensor_ε_of_ge (hφ.trans h0), nsmul_add]
    · rw [list_ε_append_of_nonneg hk, list_ε_cons]
      exact tensor_ε_eq_nsmul (by simp [list_wt])
        (list_ε_replicate hε.1 hφ (hl.1.imp_right fun h => h.antisymm hφ) k) ih

/-- Repeating every entry of a list `k` times multiplies `φᵢ` by `k`, if every entry has `0 ≤ εᵢ`,
and `εᵢ = 0` or `φᵢ ≤ 0`. -/
theorem list_φ_flatMap_replicate {l : List B} (hε : ∀ u ∈ l, 0 ≤ c.ε i u)
    (hl : ∀ u ∈ l, c.ε i u = 0 ∨ c.φ i u ≤ 0) (k : ℕ) :
    c.list.φ i (l.flatMap (List.replicate k)) = k • c.list.φ i l :=
  φ_eq_nsmul (list_wt_flatMap_replicate c l k) (list_ε_flatMap_replicate hε hl k)

end Replicate

/-! ### Subdivision -/

namespace IsSeminormal

variable (hc : c.IsSeminormal)
include hc

section Subdivision

variable {E : Set B} (hE : ∀ u ∈ E, c.ε i u = 0 ∨ c.φ i u = 0)
include hE

/-- Subdivision for a single entry. -/
private theorem mem_of_iterate_list_f_replicate
    (hEf : ∀ u ∈ E, ∀ (v : B) (p : ℕ), c.φ i u = p → Option.iterate (c.f i) p u = some v → v ∈ E)
    {k n : ℕ} {u : B} {l' : List B} (hu : u ∈ E) (hk : ∀ p : ℕ, c.φ i u = p → p ≠ 0 → p ∣ k)
    (h : Option.iterate (c.list.f i) (n * k) (List.replicate k u) = some l') :
    ∀ v ∈ l', v ∈ E := by
  obtain ⟨p, hp⟩ := hc.exists_natCast_eq_φ i u
  obtain ⟨q, hq⟩ := hc.list.exists_natCast_eq_φ i l'
  have hle := c.list.φ_of_iterate_f_eq_some h
  rw [list_φ_replicate (hc.zero_le_ε i u) (hc.zero_le_φ i u) (hE u hu), ← hp, ← hq,
    ← Nat.cast_mul_eq_nsmul] at hle
  have hle : q + n * k = k * p := by exact_mod_cast hle
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain h0 : n * k = 0 := by omega
    rw [h0, Option.iterate_zero, Option.some.injEq] at h
    subst h
    exact fun v hv => List.eq_of_mem_replicate hv ▸ hu
  obtain ⟨r, rfl⟩ := hk p hp.symm hp0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hc.isSome_iterate_f_iff i p u).2 hp.le)
  have hε := (hE u hu).resolve_right fun h0 => hp0 (by
    rw [← hp] at h0
    exact_mod_cast h0)
  have hj : n * r ≤ p * r := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hp0)
    calc p * (n * r) = n * (p * r) := by ring
      _ ≤ p * r * p := by omega
      _ = p * (p * r) := by ring
  rw [show n * (p * r) = p * (n * r) by ring,
    iterate_list_f_replicate hε hp.symm hv hj, Option.some.injEq] at h
  subst h
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact List.eq_of_mem_replicate hx ▸ hEf u hu v p hp.symm hv
  · exact List.eq_of_mem_replicate hx ▸ hu

/-- If `fᵢ^(nk)` acts on `u^k ⊗ t^(k)`, where `t^(k)` is `t` with every entry repeated `k` times, by
`fᵢᵃ` on the left and `fᵢᵇ` on the right, then `k` divides `a`. -/
private theorem dvd_of_iterate_tensor_f {k n a b : ℕ} {u : B} {t v : List B} (hu : u ∈ E)
    (ht : ∀ u ∈ t, u ∈ E) (hab : a + b = n * k)
    (ha : Option.iterate (c.list.f i) a (List.replicate k u) = some v)
    (hac : a = 0 ∨ c.list.ε i (t.flatMap (List.replicate k)) + (a : WithBot ℤ) ≤
      c.list.φ i (List.replicate k u))
    (hbc : b = 0 ∨ c.list.φ i v ≤ c.list.ε i (t.flatMap (List.replicate k))) : k ∣ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · exact dvd_zero k
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · exact ⟨n, by rw [← mul_comm n k, ← hab, add_zero]⟩
  obtain ⟨p, hp⟩ := hc.exists_natCast_eq_φ i u
  obtain ⟨e, he⟩ := hc.list.isUpperSeminormal.exists_natCast_eq_ε i t
  obtain ⟨q, hq⟩ := hc.list.exists_natCast_eq_φ i v
  have h₁ := c.list.φ_of_iterate_f_eq_some ha
  have h₂ := hac.resolve_left ha0.ne'
  have h₃ := hbc.resolve_left hb0.ne'
  rw [list_ε_flatMap_replicate (fun u _ => hc.zero_le_ε i u)
      fun u hu => (hE u (ht u hu)).imp_right le_of_eq,
    ← he, ← Nat.cast_mul_eq_nsmul] at h₂ h₃
  rw [list_φ_replicate (hc.zero_le_ε i u) (hc.zero_le_φ i u) (hE u hu), ← hp,
    ← Nat.cast_mul_eq_nsmul] at h₁ h₂
  rw [← hq] at h₁ h₃
  have h₁ : q + a = k * p := by exact_mod_cast h₁
  have h₂ : k * e + a ≤ k * p := by exact_mod_cast h₂
  have h₃ : q ≤ k * e := by exact_mod_cast h₃
  exact (Nat.dvd_add_right (dvd_mul_right k e)).1
    ((show k * e + a = k * p by omega) ▸ dvd_mul_right k p)

/-- **Subdivision, lowering operators.** Let `B` be a seminormal crystal and `E` a set of elements
with `εᵢ = 0` or `φᵢ = 0`, that is, at an end of their `i`-strings. Let `E` contain the lower
ends of the `i`-strings through its elements.
Let `l` be a list with entries in `E`, and let `k` be a multiple of the nonzero numbers among the
`φᵢ u`, for `u` in `l`. If `fᵢ^(nk)` is defined on the list `l` with every entry repeated `k` times,
then all entries of its value are in `E`. -/
theorem mem_of_iterate_list_f_flatMap_replicate
    (hEf : ∀ u ∈ E, ∀ (v : B) (p : ℕ), c.φ i u = p → Option.iterate (c.f i) p u = some v → v ∈ E)
    {k n : ℕ} {l l' : List B} (hl : ∀ u ∈ l, u ∈ E)
    (hk : ∀ u ∈ l, ∀ p : ℕ, c.φ i u = p → p ≠ 0 → p ∣ k)
    (h : Option.iterate (c.list.f i) (n * k) (l.flatMap (List.replicate k)) = some l') :
    ∀ u ∈ l', u ∈ E := by
  induction l generalizing n l' with
  | nil =>
    have hlen : l' = [] := by
      cases hn : n * k with
      | zero => simpa [hn, eq_comm] using h
      | succ m => simp [hn, Option.iterate_succ] at h
    simp [hlen]
  | cons u t ih =>
    rw [List.forall_mem_cons] at hl hk
    rw [List.flatMap_cons, hc.iterate_list_f_append, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, t'⟩, h, rfl⟩ := h
    obtain ⟨a, b, hab, ha, hb, hac, hbc⟩ := iterate_tensor_f_eq_some_iff.1 h
    obtain ⟨a', rfl⟩ := hc.dvd_of_iterate_tensor_f hE hl.1 hl.2 hab ha hac hbc
    obtain ⟨b', rfl⟩ : k ∣ b :=
      (Nat.dvd_add_right (dvd_mul_right k a')).1 (hab ▸ dvd_mul_left k n)
    rw [mul_comm] at ha hb
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hc.mem_of_iterate_list_f_replicate hE hEf hl.1 hk.1 ha x hx
    · exact ih hl.2 hk.2 hb x hx

/-- **Subdivision, raising operators.** Let `B` be a seminormal crystal and `E` a set of elements
with `εᵢ = 0` or `φᵢ = 0`, that is, at an end of their `i`-strings. Let `E` contain the upper
ends of the `i`-strings through its elements.
Let `l` be a list with entries in `E`, and let `k` be a multiple of the nonzero numbers among the
`εᵢ u`, for `u` in `l`. If `eᵢ^(nk)` is defined on the list `l` with every entry repeated `k` times,
then all entries of its value are in `E`. -/
theorem mem_of_iterate_list_e_flatMap_replicate
    (hEe : ∀ u ∈ E, ∀ (v : B) (p : ℕ), c.ε i u = p → Option.iterate (c.e i) p u = some v → v ∈ E)
    {k n : ℕ} {l l' : List B} (hl : ∀ u ∈ l, u ∈ E)
    (hk : ∀ u ∈ l, ∀ p : ℕ, c.ε i u = p → p ≠ 0 → p ∣ k)
    (h : Option.iterate (c.list.e i) (n * k) (l.flatMap (List.replicate k)) = some l') :
    ∀ u ∈ l', u ∈ E := by
  have h' := hc.dualList.iterate_f_apply i (l.flatMap (List.replicate k)) (n * k)
  rw [dual_f, h, Option.map_some, hc.dualList_apply, hc.dualList_apply, List.reverse_flatMap] at h'
  simp only [Function.comp_def, List.reverse_replicate] at h'
  have key := hc.dual.mem_of_iterate_list_f_flatMap_replicate (i := i)
    (fun u hu => by simpa using (hE u hu).symm) (by simpa using hEe) (l := l.reverse)
    (fun u hu => hl u (List.mem_reverse.1 hu))
    (fun u hu => by simpa using hk u (List.mem_reverse.1 hu)) h'
  exact fun u hu => key u (List.mem_reverse.2 hu)

end Subdivision

/-! ### Elements with weight in a Weyl orbit -/

section Weyl

variable [DecidableEq ι] {lam : X}
  (hle : ∀ y, lam - c.wt y ∈ AddSubmonoid.closure (Set.range D.root))
include hle

/-- **Subdivision in a Weyl orbit, lowering operators.** In a seminormal crystal all of whose
weights lie in `λ - Q₊`, with `Q₊` the natural combinations of the simple roots, let `l` be a list
whose entries have weights in the Weyl orbit of `λ`, and let `k` be a multiple of the nonzero
numbers among the `φᵢ u`, for `u` in `l`. If `fᵢ^(nk)` is defined on the list `l` with every entry
repeated `k` times, then the entries of its value have weights in the Weyl orbit of `λ`. -/
theorem exists_wt_eq_weightAction_of_iterate_list_f {k n : ℕ} {l l' : List B}
    (hl : ∀ u ∈ l, ∃ w : D.weylGroup, c.wt u = D.weightAction w lam)
    (hk : ∀ u ∈ l, ∀ p : ℕ, c.φ i u = p → p ≠ 0 → p ∣ k)
    (h : Option.iterate (c.list.f i) (n * k) (l.flatMap (List.replicate k)) = some l') :
    ∀ u ∈ l', ∃ w : D.weylGroup, c.wt u = D.weightAction w lam :=
  hc.mem_of_iterate_list_f_flatMap_replicate
    (E := {u | ∃ w : D.weylGroup, c.wt u = D.weightAction w lam})
    (fun _ ⟨_, hw⟩ => hc.ε_eq_zero_or_φ_eq_zero hle hw i)
    (fun _ hu _ _ hp hv => hc.exists_wt_eq_weightAction_of_iterate_f_eq_some hle hu hp hv) hl hk h

/-- **Subdivision in a Weyl orbit, raising operators.** In a seminormal crystal all of whose
weights lie in `λ - Q₊`, with `Q₊` the natural combinations of the simple roots, let `l` be a list
whose entries have weights in the Weyl orbit of `λ`, and let `k` be a multiple of the nonzero
numbers among the `εᵢ u`, for `u` in `l`. If `eᵢ^(nk)` is defined on the list `l` with every entry
repeated `k` times, then the entries of its value have weights in the Weyl orbit of `λ`. -/
theorem exists_wt_eq_weightAction_of_iterate_list_e {k n : ℕ} {l l' : List B}
    (hl : ∀ u ∈ l, ∃ w : D.weylGroup, c.wt u = D.weightAction w lam)
    (hk : ∀ u ∈ l, ∀ p : ℕ, c.ε i u = p → p ≠ 0 → p ∣ k)
    (h : Option.iterate (c.list.e i) (n * k) (l.flatMap (List.replicate k)) = some l') :
    ∀ u ∈ l', ∃ w : D.weylGroup, c.wt u = D.weightAction w lam :=
  hc.mem_of_iterate_list_e_flatMap_replicate
    (E := {u | ∃ w : D.weylGroup, c.wt u = D.weightAction w lam})
    (fun _ ⟨_, hw⟩ => hc.ε_eq_zero_or_φ_eq_zero hle hw i)
    (fun _ hu _ _ hp hv => hc.exists_wt_eq_weightAction_of_iterate_e_eq_some hle hu hp hv) hl hk h

end Weyl

end IsSeminormal

end KashiwaraCrystal

end TauCeti
