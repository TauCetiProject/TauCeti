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

Let `B` be a crystal over a Cartan datum, `i` an index and `E` a set of elements of `B` that are at
an end of their `i`-strings: `εᵢ u = 0` or `φᵢ u = 0` for all `u` in `E`. An example is the set of
the elements with weight in the Weyl orbit of `λ`, in a seminormal crystal with all weights in
`λ - Q₊`, where `Q₊` is the set of natural combinations of the simple roots
(`TauCeti.KashiwaraCrystal.IsSeminormal.ε_eq_zero_or_φ_eq_zero`).

This file describes the powers of `fᵢ` between lists with entries in `E`, in the crystal of lists
(`TauCeti.KashiwaraCrystal.list`).

* If `fᵢⁿ l = l'` for two such lists, then `fᵢⁿ` leaves each entry of `l` unchanged or moves it to
  the lower end of its string. So a map that preserves weights, `εᵢ` and lower ends of strings on
  `E` is compatible with `fᵢⁿ` on such lists.
* Let `B` be seminormal and let `E` contain the lower ends of the `i`-strings through its elements.
  If `k` is a multiple of the lengths of the strings through the entries of `l`, then `fᵢ^(nk)`
  carries the list `l` with every entry repeated `k` times to a list with entries in `E`, when it is
  defined.

The same is proved for `eᵢ`. Kashiwara's similarity maps send an element of `B(λ)` to a list of
elements. The second statement is a step in the proof that for a suitable factor all entries of this
list have weight in the Weyl orbit of `λ`. The first is used to compare `B(λ)` with a crystal of
piecewise linear paths.

## Main results

* `TauCeti.KashiwaraCrystal.iterate_list_f_map`, `TauCeti.KashiwaraCrystal.iterate_list_e_map`:
  maps compatible with whole strings are compatible with powers of the root operators on lists.
* `TauCeti.KashiwaraCrystal.list_ε_flatMap_replicate`,
  `TauCeti.KashiwaraCrystal.list_φ_flatMap_replicate`: repeating every entry `k` times multiplies
  `εᵢ` and `φᵢ` by `k`, if the entries are at an end of their `i`-strings and have `0 ≤ εᵢ` and
  `0 ≤ φᵢ`.
* `TauCeti.KashiwaraCrystal.IsSeminormal.mem_of_iterate_list_f_flatMap_replicate`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.mem_of_iterate_list_e_flatMap_replicate`: subdivision.
* `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction_of_iterate_list_f`,
  `TauCeti.KashiwaraCrystal.IsSeminormal.exists_wt_eq_weightAction_of_iterate_list_e`: subdivision
  for the elements with weight in the Weyl orbit of `λ`.

## References

* M. Kashiwara, *Similarity of crystal bases*, in Lie algebras and their representations (Seoul,
  1995), Contemp. Math. 194, Amer. Math. Soc. (1996), 177–186.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {B B' : Type*} {c : KashiwaraCrystal D B} {d : KashiwaraCrystal D B'} {i : ι}

/-- Multiples of a natural number in `ℤ ∪ {−∞}`. -/
private theorem nsmul_natCast (k e : ℕ) : k • (e : WithBot ℤ) = ((k * e : ℕ) : WithBot ℤ) := by
  rw [← nsmul_one e, ← nsmul_one (k * e), mul_comm, mul_nsmul]

/-! ### Maps compatible with whole strings -/

section Map

variable {ψ : B → B'} {l : List B}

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

/-- If `fᵢᵃ u = v`, `0 ≤ εᵢ u` and `v` is at an end of its `i`-string, then `a = 0` or
`φᵢ u = a`. -/
theorem eq_zero_or_φ_eq_of_iterate_f_eq_some {u v : B} {a : ℕ} (hu : 0 ≤ c.ε i u)
    (hv : c.ε i v = 0 ∨ c.φ i v = 0) (h : Option.iterate (c.f i) a u = some v) :
    a = 0 ∨ c.φ i u = a := by
  rcases hv with hv | hv
  · have hle : (a : WithBot ℤ) ≤ 0 := by
      rw [← hv, c.ε_of_iterate_f_eq_some h]
      exact le_add_of_nonneg_left hu
    exact Or.inl (Nat.le_zero.1 (by exact_mod_cast hle))
  · exact Or.inr (by rw [← c.φ_of_iterate_f_eq_some h, hv, zero_add])

variable {E : Set B} (h0 : ∀ u ∈ E, 0 ≤ c.ε i u) (hE : ∀ u ∈ E, c.ε i u = 0 ∨ c.φ i u = 0)
  (hwt : ∀ u ∈ E, d.wt (ψ u) = c.wt u) (hε : ∀ u ∈ E, d.ε i (ψ u) = c.ε i u)
  (hf : ∀ u ∈ E, ∀ v ∈ E, ∀ p : ℕ, c.φ i u = p → Option.iterate (c.f i) p u = some v →
    Option.iterate (d.f i) p (ψ u) = some (ψ v))
include h0 hE hwt hε hf

/-- **Maps compatible with whole strings, lowering operators.** Let `E` be a set of elements with
`0 ≤ εᵢ` that are at an end of their `i`-strings. Let `ψ` preserve weights and `εᵢ` on `E`, and let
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
    · rcases eq_zero_or_φ_eq_of_iterate_f_eq_some (h0 u hl.1) (hE v hl'.1) ha with rfl | hp
      · simp_all
      · exact hf u hl.1 v hl'.1 a hp ha
    · rwa [hεl, hφ u hl.1]
    · rwa [hεl, hφ v hl'.1]

/-- **Maps compatible with whole strings, raising operators.** Let `E` be a set of elements with
`0 ≤ εᵢ` that are at an end of their `i`-strings. Let `ψ` preserve weights and `εᵢ` on `E`, and let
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

/-- `εᵢ` of `k` copies of an element at an end of its `i`-string, with `0 ≤ εᵢ` and `0 ≤ φᵢ`, is `k`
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
        have h := c.φ_eq_ε_add i u
        rw [hu] at h
        revert h
        induction c.ε i u using WithBot.recBotCoe with
        | bot => simp
        | coe e =>
          intro h
          have h : 0 = e + D.pairing (c.wt u) (D.coroot i) := by exact_mod_cast h
          exact congrArg _ (by omega)
      rw [tensor_ε_of_ge (by rw [hu, ih]; exact nsmul_nonneg hε k), ih, hwt, succ_nsmul]

/-- `φᵢ` of `k` copies of an element at an end of its `i`-string, with `0 ≤ εᵢ` and `0 ≤ φᵢ`, is `k`
times that of the element. -/
theorem list_φ_replicate {u : B} (hε : 0 ≤ c.ε i u) (hφ : 0 ≤ c.φ i u)
    (hu : c.ε i u = 0 ∨ c.φ i u = 0) (k : ℕ) :
    c.list.φ i (List.replicate k u) = k • c.φ i u :=
  φ_eq_nsmul (by simp [list_wt]) (list_ε_replicate hε hφ hu k)

/-- Let `u` be the upper end of an `i`-string of length `p`, and `v` the lower end: `εᵢ u = 0`,
`φᵢ u = p` and `fᵢᵖ u = v`. Then `fᵢ^(pj)` moves the first `j` of `k` copies of `u` to `v`. -/
theorem iterate_list_f_replicate {u v : B} {p : ℕ} (hu : c.ε i u = 0) (hp : c.φ i u = p)
    (h : Option.iterate (c.f i) p u = some v) {j k : ℕ} (hjk : j ≤ k) :
    Option.iterate (c.list.f i) (p * j) (List.replicate k u) =
      some (List.replicate j v ++ List.replicate (k - j) u) := by
  have hv : c.φ i v = 0 := by
    have := c.φ_of_iterate_f_eq_some h
    rw [hp] at this
    revert this
    induction c.φ i v using WithBot.recBotCoe with
    | bot => simp
    | coe q =>
      norm_cast
      omega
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

/-- Repeating every entry of a list `k` times multiplies the weight by `k`. -/
theorem list_wt_flatMap_replicate (l : List B) (k : ℕ) :
    c.list.wt (l.flatMap (List.replicate k)) = k • c.list.wt l := by
  induction l with
  | nil => simp
  | cons u l ih => simp [ih, list_wt (l := List.replicate k u)]

/-- Repeating every entry of a list `k` times multiplies `εᵢ` by `k`, if every entry is at an end
of its `i`-string and has `0 ≤ εᵢ` and `0 ≤ φᵢ`. -/
theorem list_ε_flatMap_replicate {l : List B} (hε : ∀ u ∈ l, 0 ≤ c.ε i u)
    (hφ : ∀ u ∈ l, 0 ≤ c.φ i u) (hl : ∀ u ∈ l, c.ε i u = 0 ∨ c.φ i u = 0) (k : ℕ) :
    c.list.ε i (l.flatMap (List.replicate k)) = k • c.list.ε i l := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.forall_mem_cons] at hε hφ hl
    have ih := ih hε.2 hφ.2 hl.2
    have h0 : 0 ≤ c.list.ε i l := by
      cases l with
      | nil => simp
      | cons v l =>
        rw [list_ε_cons, tensor_ε]
        exact (hε.2 v List.mem_cons_self).trans (le_max_left _ _)
    rw [List.flatMap_cons, list_ε_append_of_nonneg (by rw [ih]; exact nsmul_nonneg h0 k),
      list_ε_cons]
    exact tensor_ε_eq_nsmul (by simp [list_wt]) (list_ε_replicate hε.1 hφ.1 hl.1 k) ih

/-- Repeating every entry of a list `k` times multiplies `φᵢ` by `k`, if every entry is at an end
of its `i`-string and has `0 ≤ εᵢ` and `0 ≤ φᵢ`. -/
theorem list_φ_flatMap_replicate {l : List B} (hε : ∀ u ∈ l, 0 ≤ c.ε i u)
    (hφ : ∀ u ∈ l, 0 ≤ c.φ i u) (hl : ∀ u ∈ l, c.ε i u = 0 ∨ c.φ i u = 0) (k : ℕ) :
    c.list.φ i (l.flatMap (List.replicate k)) = k • c.list.φ i l :=
  φ_eq_nsmul (list_wt_flatMap_replicate l k) (list_ε_flatMap_replicate hε hφ hl k)

end Replicate

/-! ### Subdivision -/

namespace IsSeminormal

variable (hc : c.IsSeminormal)
include hc

/-- In a seminormal crystal the values of `φᵢ` are natural numbers. -/
private theorem exists_natCast_eq_φ (i : ι) (u : B) : ∃ p : ℕ, c.φ i u = p := by
  obtain ⟨p, hp⟩ := hc.dual.isUpperSeminormal.exists_natCast_eq_ε i u
  exact ⟨p, by simpa using hp.symm⟩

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
  rw [list_φ_replicate (hc.zero_le_ε i u) (hc.zero_le_φ i u) (hE u hu), hp, hq,
    nsmul_natCast] at hle
  have hle : q + n * k = k * p := by exact_mod_cast hle
  rcases eq_or_ne p 0 with rfl | hp0
  · obtain h0 : n * k = 0 := by omega
    rw [h0, Option.iterate_zero, Option.some.injEq] at h
    subst h
    exact fun v hv => List.eq_of_mem_replicate hv ▸ hu
  obtain ⟨r, rfl⟩ := hk p hp hp0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hc.isSome_iterate_f_iff i p u).2 hp.ge)
  have hε := (hE u hu).resolve_right fun h0 => hp0 (by
    rw [hp] at h0
    exact_mod_cast h0)
  have hj : n * r ≤ p * r := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hp0)
    calc p * (n * r) = n * (p * r) := by ring
      _ ≤ p * r * p := by omega
      _ = p * (p * r) := by ring
  rw [show n * (p * r) = p * (n * r) by ring,
    iterate_list_f_replicate hε hp hv hj, Option.some.injEq] at h
  subst h
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact List.eq_of_mem_replicate hx ▸ hEf u hu v p hp hv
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
  rw [list_ε_flatMap_replicate (fun u _ => hc.zero_le_ε i u) (fun u _ => hc.zero_le_φ i u)
    fun u hu => hE u (ht u hu), ← he, nsmul_natCast] at h₂ h₃
  rw [list_φ_replicate (hc.zero_le_ε i u) (hc.zero_le_φ i u) (hE u hu), hp, nsmul_natCast]
    at h₁ h₂
  rw [hq] at h₁ h₃
  have h₁ : q + a = k * p := by exact_mod_cast h₁
  have h₂ : k * e + a ≤ k * p := by exact_mod_cast h₂
  have h₃ : q ≤ k * e := by exact_mod_cast h₃
  exact (Nat.dvd_add_right (dvd_mul_right k e)).1
    ((show k * e + a = k * p by omega) ▸ dvd_mul_right k p)

/-- **Subdivision, lowering operators.** Let `B` be a seminormal crystal and `E` a set of elements
at an end of their `i`-strings that contains the lower ends of the `i`-strings through its elements.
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
at an end of their `i`-strings that contains the upper ends of the `i`-strings through its elements.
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
