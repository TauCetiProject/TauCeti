/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Option.Iterate
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Hom

/-!
# The string property of Demazure subsets of a crystal

Let `B` be a Kashiwara crystal over a Cartan datum and `u ∈ B`. For a word `w = (i₁, …, iᵣ)` in the
simple roots, the *Demazure subset* of `w` consists of the elements `f_(i₁)^(a₁) ⋯ f_(iᵣ)^(aᵣ) u`.
Suppose that `eᵢ u = 0` for every `i`, and that for every letter `j` of `w` there is a strict
embedding `Ψⱼ : B → B ⊗ Bⱼ` into the tensor product with the elementary crystal `Bⱼ`, with the
properties of Kashiwara's embeddings for the crystal `B(∞)`. Then every `i`-string of `B` meets a
Demazure subset in the whole string, in its highest element alone, or not at all. The word need not
be reduced, and the Cartan datum is arbitrary.

The proof is an induction on the length of the word from its right end: an element is in the
Demazure subset of `(i₁, …, iᵣ)` if and only if the first component of its image under `Ψ_(iᵣ)` is
in that of `(i₁, …, i_(r-1))`.

## Main definitions

* `TauCeti.KashiwaraCrystal.stringClosure`: the elements `fᵢⁿ x` for `x` in a set.
* `TauCeti.KashiwaraCrystal.demazureSubset`: the Demazure subset of a word.
* `TauCeti.KashiwaraCrystal.HasStringProperty`: the string property of a subset, as closure
  conditions.

## Main results

* `TauCeti.KashiwaraCrystal.HasStringProperty.trichotomy`: a string meets a set with the string
  property in the whole string, in its highest element, or not at all.
* `TauCeti.KashiwaraCrystal.hasStringProperty_iff`: the string property is this trichotomy, together
  with the existence of highest elements.
* `TauCeti.KashiwaraCrystal.mem_demazureSubset_append_singleton_iff`: the Demazure subset of a word
  and the embedding for its last letter.
* `TauCeti.KashiwaraCrystal.hasStringProperty_demazureSubset`: Demazure subsets have the string
  property.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke Math.
  J. 71 (1993), 839--858, Theorem 3.3.3.
-/

public section

open Relation

namespace TauCeti.KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y} {B : Type*}
  (c : KashiwaraCrystal D B)

/-! ### Demazure subsets -/

/-- The elements `fᵢⁿ x` with `x ∈ S` and `n ≥ 0`. -/
def stringClosure (i : ι) (S : Set B) : Set B :=
  {y | ∃ x ∈ S, ReflTransGen (fun a b => c.f i a = some b) x y}

/-- The **Demazure subset** of a word `(i₁, …, iᵣ)`: the elements `f_(i₁)^(a₁) ⋯ f_(iᵣ)^(aᵣ) u`. -/
def demazureSubset (u : B) (w : List ι) : Set B :=
  w.foldr c.stringClosure {u}

variable {c} {i : ι} {S : Set B} {u x y : B} {w : List ι}

theorem mem_stringClosure :
    y ∈ c.stringClosure i S ↔ ∃ x ∈ S, ReflTransGen (fun a b => c.f i a = some b) x y :=
  Iff.rfl

theorem mem_stringClosure_iff_exists_iterate :
    y ∈ c.stringClosure i S ↔ ∃ x ∈ S, ∃ n, Option.iterate (c.f i) n x = some y := by
  refine exists_congr fun x => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | refl => exact ⟨0, Option.iterate_zero _ _⟩
    | tail _ hab ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Option.iterate_succ', hn, Option.bind_some, hab]⟩
  · obtain ⟨n, hn⟩ := h
    induction n generalizing y with
    | zero =>
      rw [Option.iterate_zero, Option.some_inj] at hn
      exact hn ▸ .refl
    | succ n ih =>
      rw [Option.iterate_succ'] at hn
      obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hn
      exact (ih hz).tail hzy

theorem subset_stringClosure : S ⊆ c.stringClosure i S := fun x hx => ⟨x, hx, .refl⟩

theorem mem_stringClosure_of_f_eq_some (hx : x ∈ c.stringClosure i S) (h : c.f i x = some y) :
    y ∈ c.stringClosure i S := by
  obtain ⟨z, hz, hzx⟩ := hx
  exact ⟨z, hz, hzx.tail h⟩

variable (c u) in
@[simp]
theorem demazureSubset_nil : c.demazureSubset u [] = {u} := (rfl)

variable (c u i w) in
@[simp]
theorem demazureSubset_cons :
    c.demazureSubset u (i :: w) = c.stringClosure i (c.demazureSubset u w) := (rfl)

/-! ### The string property -/

variable (c) in
/-- The **string property** of a subset `S` of a crystal: for every `i`, the set `S` is stable under
`eᵢ`, it is stable under `fᵢ` at each element where `eᵢ` is not `0`, and every element of `S` lies
in an `i`-string that has a highest element. -/
structure HasStringProperty (S : Set B) : Prop where
  /-- Stability under raising. -/
  mem_of_e_eq_some {i : ι} {x y : B} : x ∈ S → c.e i x = some y → y ∈ S
  /-- Stability under lowering away from the highest element of a string. -/
  mem_of_f_eq_some {i : ι} {x y z : B} : x ∈ S → c.e i x = some y → c.f i x = some z → z ∈ S
  /-- Existence of the highest element. -/
  exists_highest (i : ι) {x : B} : x ∈ S →
    ∃ h, c.e i h = none ∧ ReflTransGen (fun a b => c.f i a = some b) h x

namespace HasStringProperty

/-- With an element of a string, a set with the string property contains all elements above it. -/
theorem mem_of_reflTransGen (hS : c.HasStringProperty S)
    (h : ReflTransGen (fun a b => c.f i a = some b) x y) (hy : y ∈ S) : x ∈ S := by
  induction h with
  | refl => exact hy
  | tail _ hab ih => exact ih (hS.mem_of_e_eq_some hy (c.f_eq_some_iff.1 hab))

/-- **The string property as a trichotomy.** The part `{fᵢⁿ x}` of an `i`-string below an element
`x` is contained in `S`, or meets `S` in `x` alone, or does not meet `S`. If `x` is the highest
element, this part is the whole string. -/
theorem trichotomy (hS : c.HasStringProperty S) (i : ι) (x : B) :
    {y | ReflTransGen (fun a b => c.f i a = some b) x y} ⊆ S ∨
      {y | ReflTransGen (fun a b => c.f i a = some b) x y} ∩ S = {x} ∨
        {y | ReflTransGen (fun a b => c.f i a = some b) x y} ∩ S = ∅ := by
  by_cases hx : x ∈ S
  swap
  · exact .inr (.inr (Set.eq_empty_of_forall_notMem fun y hy =>
      hx (hS.mem_of_reflTransGen hy.1 hy.2)))
  by_cases h : ∃ z ∈ S, c.f i x = some z
  · obtain ⟨z, hz, hxz⟩ := h
    refine .inl fun y hy => ?_
    have key : y = x ∨ y ∈ S ∧ ∃ a, c.e i y = some a := by
      induction hy with
      | refl => exact .inl rfl
      | tail _ hab ih =>
        refine .inr ⟨?_, _, c.f_eq_some_iff.1 hab⟩
        rcases ih with rfl | ⟨h1, a, h2⟩
        · rwa [← Option.some_injective _ (hxz.symm.trans hab)]
        · exact hS.mem_of_f_eq_some h1 h2 hab
    rcases key with rfl | h
    · exact hx
    · exact h.1
  · refine .inr (.inl (Set.eq_singleton_iff_unique_mem.2 ⟨⟨.refl, hx⟩, fun y hy => ?_⟩))
    rcases hy.1.cases_head with rfl | ⟨z, hxz, hzy⟩
    · rfl
    · exact absurd ⟨z, hS.mem_of_reflTransGen hzy hy.2, hxz⟩ h

end HasStringProperty

/-- **Characterization of the string property.** A set `S` has the string property if and only if
every element of `S` lies in an `i`-string with a highest element, for every `i`, and every such
string is contained in `S`, or meets `S` in its highest element alone, or does not meet `S`. -/
theorem hasStringProperty_iff :
    c.HasStringProperty S ↔
      (∀ i, ∀ x ∈ S, ∃ h, c.e i h = none ∧ ReflTransGen (fun a b => c.f i a = some b) h x) ∧
        ∀ i h, c.e i h = none →
          {y | ReflTransGen (fun a b => c.f i a = some b) h y} ⊆ S ∨
            {y | ReflTransGen (fun a b => c.f i a = some b) h y} ∩ S = {h} ∨
              {y | ReflTransGen (fun a b => c.f i a = some b) h y} ∩ S = ∅ := by
  refine ⟨fun hS => ⟨fun i _ hx => hS.exists_highest i hx, fun i h _ => hS.trichotomy i h⟩,
    fun ⟨hhigh, htri⟩ => ?_⟩
  -- the string of an element of `S` that is not the highest one is contained in `S`
  have key {i : ι} {x y : B} (hx : x ∈ S) (hxy : c.e i x = some y) :
      ∃ h, {y | ReflTransGen (fun a b => c.f i a = some b) h y} ⊆ S ∧ c.e i h = none ∧
        ReflTransGen (fun a b => c.f i a = some b) h x := by
    obtain ⟨h, hh, hchain⟩ := hhigh i x hx
    rcases htri i h hh with hsub | heq | hempty
    · exact ⟨h, hsub, hh, hchain⟩
    · have hxh : x ∈ ({h} : Set B) := heq ▸ ⟨hchain, hx⟩
      rw [Set.mem_singleton_iff.1 hxh, hh] at hxy
      cases hxy
    · exact absurd (hempty ▸ ⟨hchain, hx⟩ : x ∈ (∅ : Set B)) (Set.notMem_empty x)
  refine ⟨fun {i x y} hx hxy => ?_, fun {i x y z} hx hxy hxz => ?_, fun i _ hx => hhigh i _ hx⟩
  · obtain ⟨h, hsub, hh, hchain⟩ := key hx hxy
    rcases hchain.cases_tail with rfl | ⟨z, hz, hzx⟩
    · rw [hh] at hxy
      cases hxy
    · rw [c.f_eq_some_iff, hxy, Option.some_inj] at hzx
      exact hsub (hzx ▸ hz)
  · obtain ⟨h, hsub, -, hchain⟩ := key hx hxy
    exact hsub (hchain.tail hxz)

theorem hasStringProperty_singleton (hu : ∀ i, c.e i u = none) : c.HasStringProperty {u} where
  mem_of_e_eq_some {i x y} hx h := by
    rw [Set.mem_singleton_iff.1 hx, hu] at h
    cases h
  mem_of_f_eq_some {i x y z} hx h _ := by
    rw [Set.mem_singleton_iff.1 hx, hu] at h
    cases h
  exists_highest i x hx := ⟨x, by rw [Set.mem_singleton_iff.1 hx, hu], .refl⟩

/-! ### Strict morphisms to the tensor product with an elementary crystal -/

section Embedding

variable [DecidableEq ι] {j : ι} {ψ : Hom c (c.tensor (elementary D j))} {b : B} {m : ℤ}

/-- If `eᵢ x = y`, then the first component of `ψ y` is that of `ψ x`, or `eᵢ` of it, and in the
second case `εᵢ` of the second component is at most `φᵢ` of the first. -/
private theorem apply_of_e_eq_some (hψ : ψ.IsStrict) (hne : ∀ x, ψ x ≠ none)
    (hx : ψ x = some (b, m)) (h : c.e i x = some y) :
    (∃ m', ψ y = some (b, m')) ∨ ∃ b', c.e i b = some b' ∧ ψ y = some (b', m) := by
  have h1 := hψ.map_e i x
  rw [h, hx, Option.bind_some, Option.bind_some, tensor_e] at h1
  split_ifs at h1
  · obtain ⟨b', hb, -⟩ := Option.map_eq_some_iff.1
      (h1.symm.trans (Option.ne_none_iff_exists'.1 (hne y)).choose_spec)
    exact .inr ⟨b', hb, by rw [h1, hb, Option.map_some]⟩
  · obtain ⟨m', hm, -⟩ := Option.map_eq_some_iff.1
      (h1.symm.trans (Option.ne_none_iff_exists'.1 (hne y)).choose_spec)
    exact .inl ⟨m', by rw [h1, hm, Option.map_some]⟩

/-- If `fᵢ x = y`, then the first component of `ψ y` is that of `ψ x`, or `fᵢ` of it. In the second
case `eᵢ` acts on the first component of `ψ x`. -/
private theorem apply_of_f_eq_some (hψ : ψ.IsStrict) (hne : ∀ x, ψ x ≠ none)
    (hx : ψ x = some (b, m)) (h : c.f i x = some y) :
    (∃ m', ψ y = some (b, m')) ∨ ∃ b', c.f i b = some b' ∧ ψ y = some (b', m) ∧
      (elementary D j).ε i m ≤ c.φ i b := by
  have h1 := hψ.map_f i x
  rw [h, hx, Option.bind_some, Option.bind_some, tensor_f] at h1
  split_ifs at h1 with hlt
  · obtain ⟨b', hb, -⟩ := Option.map_eq_some_iff.1
      (h1.symm.trans (Option.ne_none_iff_exists'.1 (hne y)).choose_spec)
    exact .inr ⟨b', hb, by rw [h1, hb, Option.map_some], hlt.le⟩
  · obtain ⟨m', hm, -⟩ := Option.map_eq_some_iff.1
      (h1.symm.trans (Option.ne_none_iff_exists'.1 (hne y)).choose_spec)
    exact .inl ⟨m', by rw [h1, hm, Option.map_some]⟩

/-- If `eᵢ` acts on the second component of `ψ x`, it raises it by one. -/
private theorem exists_e_eq_some_of_lt (hψ : ψ.IsStrict) (hx : ψ x = some (b, m))
    (h : c.φ i b < (elementary D j).ε i m) : ∃ y, c.e i x = some y ∧ ψ y = some (b, m + 1) := by
  rcases eq_or_ne i j with rfl | hij
  · have h1 := hψ.map_e i x
    rw [hx, Option.bind_some, tensor_e_of_lt h, elementary_e_self] at h1
    exact Option.bind_eq_some_iff.1 h1
  · rw [elementary_ε_of_ne D hij] at h
    exact absurd h not_lt_bot

/-- If `eᵢ` acts on the first component `b` of `ψ x` and `eᵢ b = b'`, then `ψ (eᵢ x)` has first
component `b'`. -/
private theorem exists_e_eq_some_of_le (hψ : ψ.IsStrict) (hx : ψ x = some (b, m))
    (h : (elementary D j).ε i m ≤ c.φ i b) {b' : B} (hb : c.e i b = some b') :
    ∃ y, c.e i x = some y ∧ ψ y = some (b', m) := by
  have h1 := hψ.map_e i x
  rw [hx, Option.bind_some, tensor_e_of_le h, hb] at h1
  exact Option.bind_eq_some_iff.1 h1

/-- A chain of `fᵢ` that ends at the first component of `ψ x` lifts to a chain that ends at `x`. -/
private theorem exists_reflTransGen_of_reflTransGen (hψ : ψ.IsStrict)
    (hle : ∀ x b m, ψ x = some (b, m) → m ≤ 0) {h : B}
    (hchain : ReflTransGen (fun a b => c.f i a = some b) h b) (hx : ψ x = some (b, m)) :
    ∃ z m', ψ z = some (h, m') ∧ ReflTransGen (fun a b => c.f i a = some b) z x := by
  induction hchain generalizing x m with
  | refl => exact ⟨x, m, hx, .refl⟩
  | tail _ hab ih =>
    induction hn : (-m).toNat using Nat.strong_induction_on generalizing x m with
    | _ n ihn =>
    rcases le_or_gt ((elementary D j).ε i m) (c.φ i _) with hle' | hlt
    · obtain ⟨y, hxy, hy⟩ := exists_e_eq_some_of_le hψ hx hle' (c.f_eq_some_iff.1 hab)
      obtain ⟨z, m', hz, hzy⟩ := ih hy
      exact ⟨z, m', hz, hzy.tail (c.f_eq_some_iff.2 hxy)⟩
    · obtain ⟨y, hxy, hy⟩ := exists_e_eq_some_of_lt hψ hx hlt
      have := hle _ _ _ hy
      obtain ⟨z, m', hz, hzy⟩ := ihn _ (by omega) hy rfl
      exact ⟨z, m', hz, hzy.tail (c.f_eq_some_iff.2 hxy)⟩

/-- If `eᵢ` is `0` on the first component of `ψ x`, then the string of `x` has a highest element. -/
private theorem exists_highest_of_e_eq_none (hψ : ψ.IsStrict) (hne : ∀ x, ψ x ≠ none)
    (hle : ∀ x b m, ψ x = some (b, m) → m ≤ 0) (hb : c.e i b = none) (hx : ψ x = some (b, m)) :
    ∃ z, c.e i z = none ∧ ReflTransGen (fun a b => c.f i a = some b) z x := by
  induction hn : (-m).toNat using Nat.strong_induction_on generalizing x m with
  | _ n ihn =>
  rcases le_or_gt ((elementary D j).ε i m) (c.φ i b) with hle' | hlt
  · refine ⟨x, Option.eq_none_iff_forall_ne_some.2 fun y hy => hne y ?_, .refl⟩
    have h1 := hψ.map_e i x
    rwa [hy, hx, Option.bind_some, Option.bind_some, tensor_e_of_le hle', hb] at h1
  · obtain ⟨y, hxy, hy⟩ := exists_e_eq_some_of_lt hψ hx hlt
    have := hle _ _ _ hy
    obtain ⟨z, hz, hzy⟩ := ihn _ (by omega) hy rfl
    exact ⟨z, hz, hzy.tail (c.f_eq_some_iff.2 hxy)⟩

/-- If `T` is the set of the `x` such that the first component of `ψ x` is in a set `T'` with the
string property, then `T` has the string property. -/
private theorem HasStringProperty.of_embedding {T T' : Set B} (hT' : c.HasStringProperty T')
    (hψ : ψ.IsStrict) (hne : ∀ x, ψ x ≠ none) (hle : ∀ x b m, ψ x = some (b, m) → m ≤ 0)
    (hT : ∀ x b m, ψ x = some (b, m) → (x ∈ T ↔ b ∈ T')) : c.HasStringProperty T where
  mem_of_e_eq_some {i x y} hx h := by
    obtain ⟨⟨b, m⟩, hb⟩ := Option.ne_none_iff_exists'.1 (hne x)
    have hbT := (hT x b m hb).1 hx
    rcases apply_of_e_eq_some hψ hne hb h with ⟨m', hy⟩ | ⟨b', he, hy⟩
    · exact (hT _ _ _ hy).2 hbT
    · exact (hT _ _ _ hy).2 (hT'.mem_of_e_eq_some hbT he)
  mem_of_f_eq_some {i x y z} hx he h := by
    obtain ⟨⟨b, m⟩, hb⟩ := Option.ne_none_iff_exists'.1 (hne x)
    have hbT := (hT x b m hb).1 hx
    rcases apply_of_f_eq_some hψ hne hb h with ⟨m', hz⟩ | ⟨b', hf, hz, hlt⟩
    · exact (hT _ _ _ hz).2 hbT
    · obtain ⟨a, ha⟩ : ∃ a, c.e i b = some a := by
        refine Option.ne_none_iff_exists'.1 fun hn => hne y ?_
        have h1 := hψ.map_e i x
        rwa [he, hb, Option.bind_some, Option.bind_some, tensor_e_of_le hlt, hn] at h1
      exact (hT _ _ _ hz).2 (hT'.mem_of_f_eq_some hbT ha hf)
  exists_highest i x hx := by
    obtain ⟨⟨b, m⟩, hb⟩ := Option.ne_none_iff_exists'.1 (hne x)
    obtain ⟨h, hh, hchain⟩ := hT'.exists_highest i ((hT x b m hb).1 hx)
    obtain ⟨z, m', hz, hzx⟩ := exists_reflTransGen_of_reflTransGen hψ hle hchain hb
    obtain ⟨t, ht, htz⟩ := exists_highest_of_e_eq_none hψ hne hle hh hz
    exact ⟨t, ht, htz.trans hzx⟩

/-- The Demazure subset of a word with one letter `j`. -/
private theorem mem_stringClosure_singleton_iff (hψ : ψ.IsStrict) (hemb : ψ.IsEmbedding)
    (hle : ∀ x b m, ψ x = some (b, m) → m ≤ 0)
    (hu : ψ u = some (u, 0)) (hφ : c.φ j u = 0) (hx : ψ x = some (b, m)) :
    x ∈ c.stringClosure j {u} ↔ b = u := by
  have hinj := (Hom.isEmbedding_iff.1 hemb).2
  -- `f_j` acts on the second component of `(u, m)` for `m ≤ 0`
  have hf {y : B} {m : ℤ} (hy : ψ y = some (u, m)) :
      (c.f j y).bind ψ = some (u, m - 1) := by
    have hm := hle _ _ _ hy
    rw [hψ.map_f, hy, Option.bind_some, tensor_f_of_le, elementary_f_self, Option.map_some]
    rw [hφ, elementary_ε_self]
    exact_mod_cast neg_nonneg.2 hm
  constructor
  · rintro ⟨y, hy, hchain⟩
    rw [Set.mem_singleton_iff.1 hy] at hchain
    suffices h : ∃ m', ψ x = some (u, m') by
      obtain ⟨m', hm'⟩ := h
      exact congrArg Prod.fst (Option.some_injective _ (hx.symm.trans hm'))
    clear hx
    induction hchain with
    | refl => exact ⟨0, hu⟩
    | tail _ hab ih =>
      obtain ⟨m', hm'⟩ := ih
      have h := hf hm'
      rw [hab, Option.bind_some] at h
      exact ⟨_, h⟩
  · intro hb
    subst hb
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -n := ⟨(-m).toNat, by have := hle _ _ _ hx; omega⟩
    -- `f_jⁿ u` has the image `(u, -n)`
    have key (n : ℕ) : ∃ y ∈ c.stringClosure j {b}, ψ y = some (b, -(n : ℤ)) := by
      induction n with
      | zero => exact ⟨_, subset_stringClosure rfl, by simpa using hu⟩
      | succ n ih =>
        obtain ⟨y, hyS, hy⟩ := ih
        obtain ⟨z, hz, hz'⟩ := Option.bind_eq_some_iff.1 (hf hy)
        exact ⟨z, mem_stringClosure_of_f_eq_some hyS hz, by rw [hz']; congr 2; push_cast; ring⟩
    obtain ⟨y, hyS, hy⟩ := key n
    exact hinj (hy.trans hx.symm) ▸ hyS

/-- The induction step for `mem_demazureSubset_append_singleton_iff`. -/
private theorem mem_stringClosure_iff_of_embedding {T T' : Set B}
    (hψ : ψ.IsStrict) (hne : ∀ x, ψ x ≠ none) (hle : ∀ x b m, ψ x = some (b, m) → m ≤ 0)
    (hT : ∀ x b m, ψ x = some (b, m) → (x ∈ T ↔ b ∈ T')) (hx : ψ x = some (b, m)) :
    x ∈ c.stringClosure i T ↔ b ∈ c.stringClosure i T' := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    induction hyx generalizing b m with
    | refl => exact subset_stringClosure ((hT _ _ _ hx).1 hy)
    | @tail y₁ y₂ _ hab ih =>
      obtain ⟨⟨b₁, m₁⟩, hb₁⟩ := Option.ne_none_iff_exists'.1 (hne y₁)
      rcases apply_of_f_eq_some hψ hne hb₁ hab with ⟨m', hy'⟩ | ⟨b', hf, hy', -⟩
      · obtain rfl : b = _ := congrArg Prod.fst (Option.some_injective _ (hx.symm.trans hy'))
        exact ih hb₁
      · obtain rfl : b = _ := congrArg Prod.fst (Option.some_injective _ (hx.symm.trans hy'))
        exact mem_stringClosure_of_f_eq_some (ih hb₁) hf
  · rintro ⟨h, hh, hchain⟩
    obtain ⟨z, m', hz, hzx⟩ := exists_reflTransGen_of_reflTransGen hψ hle hchain hx
    exact ⟨z, (hT _ _ _ hz).2 hh, hzx⟩

end Embedding

/-! ### Demazure subsets have the string property -/

section Main

variable [DecidableEq ι] {ψ : ∀ j, Hom c (c.tensor (elementary D j))}

/-- **Demazure subsets and embeddings.** For a word `w` and a letter `j`, an element `x` is in the
Demazure subset of `w` followed by `j` if and only if the first component of `Ψⱼ x` is in that of
`w`. -/
theorem mem_demazureSubset_append_singleton_iff {j : ι} {ψ : Hom c (c.tensor (elementary D j))}
    (hψ : ψ.IsStrict) (hemb : ψ.IsEmbedding) (hle : ∀ x b m, ψ x = some (b, m) → m ≤ 0)
    (hu : ψ u = some (u, 0)) (hφ : c.φ j u = 0) {b : B} {m : ℤ} (hx : ψ x = some (b, m)) :
    x ∈ c.demazureSubset u (w ++ [j]) ↔ b ∈ c.demazureSubset u w := by
  induction w generalizing x b m with
  | nil => simpa using mem_stringClosure_singleton_iff hψ hemb hle hu hφ hx
  | cons i w ih =>
    exact mem_stringClosure_iff_of_embedding hψ (Hom.isEmbedding_iff.1 hemb).1 hle
      (fun _ _ _ h => ih h) hx

/-- **The string property of Demazure subsets** (an abstract form of Kashiwara 1993, Theorem 3.3.3).
Suppose that every `eᵢ` is `0` on `u`, and that for every letter `j` of the word `w` there is a
strict embedding `Ψⱼ : B → B ⊗ Bⱼ` with `Ψⱼ u = u ⊗ bⱼ(0)` and `φⱼ u = 0`, such that the second
components of its image are among the `bⱼ(m)` with `m ≤ 0`. Then the Demazure subset of `w` has the
string property. -/
theorem hasStringProperty_demazureSubset (he : ∀ i, c.e i u = none) (w : List ι)
    (hψ : ∀ j ∈ w, (ψ j).IsStrict) (hemb : ∀ j ∈ w, (ψ j).IsEmbedding)
    (hle : ∀ j ∈ w, ∀ x b m, ψ j x = some (b, m) → m ≤ 0) (hu : ∀ j ∈ w, ψ j u = some (u, 0))
    (hφ : ∀ j ∈ w, c.φ j u = 0) : c.HasStringProperty (c.demazureSubset u w) := by
  induction w using List.reverseRecOn with
  | nil => exact hasStringProperty_singleton he
  | append_singleton w j ih =>
    have hj : j ∈ w ++ [j] := List.mem_append_right w (List.mem_singleton_self j)
    have hw {k : ι} (hk : k ∈ w) : k ∈ w ++ [j] := List.mem_append_left [j] hk
    exact (ih (fun k hk => hψ k (hw hk)) (fun k hk => hemb k (hw hk)) (fun k hk => hle k (hw hk))
      (fun k hk => hu k (hw hk)) (fun k hk => hφ k (hw hk))).of_embedding (hψ j hj)
        (Hom.isEmbedding_iff.1 (hemb j hj)).1 (hle j hj) fun _ _ _ hx =>
          mem_demazureSubset_append_singleton_iff (hψ j hj) (hemb j hj) (hle j hj) (hu j hj)
            (hφ j hj) hx

end Main

end TauCeti.KashiwaraCrystal
