/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.AlgebraModification

/-!
# Hochster's modification criterion

Let `R` be a commutative ring, `xs = [x₁, …, x_d]` a list of elements of `R`, `I` an ideal of `R`
and `T` a commutative `R`-algebra. If `T` maps to an `R`-algebra `B` on which `xs` is weakly
regular and `I B ≠ B`, then `I T' ≠ T'` for every sequence `T → T'` of algebra modifications of
`T` with respect to `xs` (`TauCeti.IsModificationSequence.map_ne_top`). This file proves the
converse: if no sequence of algebra modifications of `T` is bad in this sense, then `T` maps to an
`R`-algebra `B` on which `xs` is weakly regular with `I B ≠ B`.

Over a Noetherian local ring `(R, 𝔪)` with a system of parameters `xs` and `I = 𝔪`, this is
Hochster's criterion: `T` maps to an `R`-algebra on which `xs` is a regular sequence, a big
Cohen–Macaulay algebra, if and only if no sequence of algebra modifications of `T` with respect to
`xs` is bad. In particular `R` has a big Cohen–Macaulay algebra as soon as no sequence of algebra
modifications of `R` itself is bad.

## The construction

The algebra `B` is the direct limit of the tower `T = B₀ → B₁ → ⋯` in which `B_{n+1}` is the
simultaneous algebra modification of `B_n` for all relations `x_{k+1} u ∈ (x₁, …, x_k) B_n`. We
realise it as one quotient of a polynomial ring over `T`. The variables adjoined at stage `n` are
indexed by triples `(u, k, j)`, where `u` is a polynomial in the variables of the earlier stages;
at stage `n` the relation `u = ∑_{j < k} x_{j+1} X_{(u, k, j)}` is imposed for every `u` that
satisfies `x_{k+1} u ∈ (x₁, …, x_k)` modulo the relations of the earlier stages. Any relation in
the quotient involves finitely many variables and relations, so it holds at a finite stage and is
solved at the next one: `xs` is weakly regular on `B`. Conversely, finitely many relations of the
first `n` stages are realised by a finite sequence of algebra modifications of `T`, by induction
on `n`; this is where the stratification by stages is used, because the variables adjoined at
stage `n` do not occur in the relations of the earlier stages. Hence `1 ∈ I B` would produce a
bad sequence.

## Main results

* `TauCeti.exists_algHom_isWeaklyRegular_and_exists_isModificationSequence`: `T` maps to an
  `R`-algebra `B` on which `xs` is weakly regular and in which every finite system of polynomial
  equations over `T` with a solution comes from a solution in some sequence of algebra
  modifications `T → T'`.
* `TauCeti.exists_algHom_isWeaklyRegular_iff`: `T` maps to an `R`-algebra on which `xs` is weakly
  regular and `I B ≠ B` if and only if `I T' ≠ T'` for every sequence of algebra modifications
  `T → T'` with respect to `xs`.
* `TauCeti.IsSystemOfParameters.exists_algHom_isRegular_iff`: over a Noetherian local ring, with
  `xs` a system of parameters, `T` maps to an `R`-algebra on which `xs` is a regular sequence if
  and only if no sequence of algebra modifications of `T` is bad.
* `TauCeti.IsSystemOfParameters.exists_isBigCohenMacaulay`: if no sequence of algebra
  modifications of `R` itself is bad, then `R` has a big Cohen–Macaulay algebra.

## References

* M. Hochster, *Big Cohen–Macaulay algebras in dimension three via Heitmann's theorem*,
  J. Algebra 254 (2002), 395–408, §3.
* R. Heitmann, L. Ma, *Big Cohen–Macaulay algebras and the vanishing conjecture for maps of Tor in
  mixed characteristic*, Algebra Number Theory 12 (2018), Theorem 1.6.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, §8.5.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

universe u v

namespace ModificationCriterion

section Variables

variable (T : Type v) [CommRing T]

/-- The variables adjoined at the first `n` stages. Stage `n` adjoins a variable for every
polynomial `u` in the variables of the earlier stages and every pair of indices `(k, j)`. -/
private def Var : ℕ → Type v
  | 0 => PEmpty
  | n + 1 => Var n ⊕ (MvPolynomial (Var n) T × ℕ × ℕ)

variable {T} in
/-- A variable of the first `n` stages as one of the first `n + 1` stages. -/
private def Var.up {n : ℕ} (v : Var T n) : Var T (n + 1) :=
  Sum.inl v

variable {T} in
/-- The variable adjoined at stage `n` for the triple `w = (u, k, j)`. -/
private def Var.new {n : ℕ} (w : MvPolynomial (Var T n) T × ℕ × ℕ) : Var T (n + 1) :=
  Sum.inr w

/-- All variables, each tagged with the stage that adjoins it. -/
private abbrev Name : Type v :=
  Σ n : ℕ, MvPolynomial (Var T n) T × ℕ × ℕ

/-- The variables of the first `n` stages among all variables. -/
private def emb : (n : ℕ) → Var T n → Name T
  | 0, v => PEmpty.elim v
  | n + 1, .inl v => emb n v
  | n + 1, .inr w => ⟨n, w⟩

private theorem emb_comp_up (n : ℕ) : emb T (n + 1) ∘ Var.up = emb T n :=
  rfl

private theorem emb_new (n : ℕ) (w : MvPolynomial (Var T n) T × ℕ × ℕ) :
    emb T (n + 1) (Var.new w) = ⟨n, w⟩ :=
  rfl

/-- The variables of the first `n` stages are tagged with stages below `n`. -/
private theorem emb_fst_lt : ∀ (n : ℕ) (v : Var T n), (emb T n v).1 < n
  | 0, v => PEmpty.elim v
  | n + 1, .inl v => (emb_fst_lt n v).trans (Nat.lt_succ_self n)
  | n + 1, .inr _ => Nat.lt_succ_self n

/-- A polynomial in the variables of the first `m` stages is one in the variables of the first
`n` stages for `m ≤ n`. -/
private theorem exists_rename_emb_eq {m n : ℕ} (hmn : m ≤ n) (q : MvPolynomial (Var T m) T) :
    ∃ q' : MvPolynomial (Var T n) T, rename (emb T n) q' = rename (emb T m) q := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨q, rfl⟩
  | succ n _ ih =>
    obtain ⟨q', hq'⟩ := ih
    refine ⟨rename Var.up q', ?_⟩
    rw [rename_rename, emb_comp_up, hq']

/-- Every polynomial involves the variables of finitely many stages only. -/
private theorem exists_rename_emb (p : MvPolynomial (Name T) T) :
    ∃ (n : ℕ) (q : MvPolynomial (Var T n) T), rename (emb T n) q = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, rename_C _ _⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨n₁, q₁, rfl⟩ := h₁
    obtain ⟨n₂, q₂, rfl⟩ := h₂
    obtain ⟨q₁', hq₁'⟩ := exists_rename_emb_eq T (le_max_left n₁ n₂) q₁
    obtain ⟨q₂', hq₂'⟩ := exists_rename_emb_eq T (le_max_right n₁ n₂) q₂
    exact ⟨max n₁ n₂, q₁' + q₂', by rw [map_add, hq₁', hq₂']⟩
  | mul_X p v h =>
    obtain ⟨n, q, rfl⟩ := h
    obtain ⟨q', hq'⟩ := exists_rename_emb_eq T (le_max_left n (v.1 + 1)) q
    obtain ⟨r', hr'⟩ := exists_rename_emb_eq T (le_max_right n (v.1 + 1)) (X (Var.new v.2))
    refine ⟨max n (v.1 + 1), q' * r', ?_⟩
    rw [map_mul, hq', hr', rename_X, emb_new]

variable {T} {R : Type u} [CommRing R] [Algebra R T] {D : Type*} [CommRing D] [Algebra R D]

/-- Two algebra maps out of the polynomial ring that agree on the coefficients and on the
variables of the first `n` stages agree on polynomials in these variables. -/
private theorem apply_rename_emb_eq {n : ℕ} {ψ₁ ψ₂ : MvPolynomial (Name T) T →ₐ[R] D}
    (hC : ∀ t, ψ₁ (C t) = ψ₂ (C t)) (hX : ∀ v : Name T, v.1 < n → ψ₁ (X v) = ψ₂ (X v))
    (q : MvPolynomial (Var T n) T) : ψ₁ (rename (emb T n) q) = ψ₂ (rename (emb T n) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [rename_C] using hC a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, rename_X, hX _ (emb_fst_lt T n v)]

end Variables

variable {R : Type u} [CommRing R] (xs : List R) (T : Type v) [CommRing T] [Algebra R T]

/-- The relation `u = ∑_{j < k} x_{j+1} X_{(u, k, j)}` imposed at stage `n` for the polynomial `u`
in the variables of the earlier stages; the variable index `j < k` is paired with `x_{j+1}`. -/
private def gen (n : ℕ) (u : MvPolynomial (Var T n) T) (k : ℕ) : MvPolynomial (Name T) T :=
  rename (emb T n) u -
    ∑ j : Fin (xs.take k).length,
      algebraMap R (MvPolynomial (Name T) T) (xs.take k)[j] * X ⟨n, (u, k, j)⟩

/-- The relations imposed at the first `n` stages. Stage `n` imposes `gen n u k` whenever
`x_{k+1} u ∈ (x₁, …, x_k)` modulo the relations of the earlier stages. -/
private def gens : ℕ → Set (MvPolynomial (Name T) T)
  | 0 => ∅
  | n + 1 => gens n ∪ {g | ∃ (u : MvPolynomial (Var T n) T) (k : ℕ) (hk : k < xs.length),
      algebraMap R _ xs[k] * rename (emb T n) u ∈
        (Ideal.ofList (xs.take k)).map (algebraMap R _) ⊔ Ideal.span (gens n) ∧
      g = gen xs T n u k}

variable {xs T} {D : Type*} [CommRing D] [Algebra R D]

private theorem gens_mono : Monotone (gens xs T) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private theorem gen_mem_gens {n : ℕ} {u : MvPolynomial (Var T n) T} {k : ℕ} (hk : k < xs.length)
    (hu : algebraMap R _ xs[k] * rename (emb T n) u ∈
      (Ideal.ofList (xs.take k)).map (algebraMap R _) ⊔ Ideal.span (gens xs T n)) :
    gen xs T n u k ∈ gens xs T (n + 1) :=
  Or.inr ⟨u, k, hk, hu, rfl⟩

/-- The relations of the first `n` stages only involve the variables of these stages. -/
private theorem exists_rename_emb_eq_of_mem_gens :
    ∀ {n : ℕ} {g : MvPolynomial (Name T) T}, g ∈ gens xs T n →
      ∃ q : MvPolynomial (Var T n) T, rename (emb T n) q = g
  | n + 1, _, Or.inl hg => by
    obtain ⟨q, rfl⟩ := exists_rename_emb_eq_of_mem_gens hg
    exact exists_rename_emb_eq T n.le_succ q
  | n + 1, _, Or.inr ⟨u, k, _, _, rfl⟩ =>
    ⟨rename Var.up u - ∑ j : Fin (xs.take k).length,
        algebraMap R _ (xs.take k)[j] * X (Var.new (u, k, (j : ℕ))), by
      simp only [gen, map_sub, map_sum, map_mul, rename_rename, rename_X, emb_new,
        MvPolynomial.algebraMap_apply, rename_C, emb_comp_up]⟩

variable (xs T) in
/-- The ideal of all relations: the polynomial ring modulo it is the direct limit of the tower of
simultaneous algebra modifications. -/
private def ideal : Ideal (MvPolynomial (Name T) T) :=
  ⨆ n, Ideal.span (gens xs T n)

private theorem exists_mem_sup_span_gens {A : Ideal (MvPolynomial (Name T) T)}
    {p : MvPolynomial (Name T) T} (hp : p ∈ A ⊔ ideal xs T) :
    ∃ n, p ∈ A ⊔ Ideal.span (gens xs T n) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h ↦ Ideal.span_mono (gens_mono h))).1 hb
  exact ⟨n, Submodule.add_mem_sup ha hn⟩

private theorem span_gens_le_ideal (n : ℕ) : Ideal.span (gens xs T n) ≤ ideal xs T :=
  le_iSup (fun n ↦ Ideal.span (gens xs T n)) n

/-- An `R`-algebra map carries the extension of an ideal of `R` to the extension of that ideal. -/
private theorem map_map_algebraMap {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (J : Ideal R) :
    (J.map (algebraMap R A)).map (φ : A →+* B) = J.map (algebraMap R B) := by
  rw [Ideal.map_map, AlgHom.comp_algebraMap]

/-- An `R`-algebra map that kills every element of `s` carries `J A + (s)` to `J B`. -/
private theorem map_sup_span_eq {A B : Type*} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (φ : A →ₐ[R] B) (J : Ideal R) {s : Set A} (hs : ∀ q ∈ s, φ q = 0) :
    (J.map (algebraMap R A) ⊔ Ideal.span s).map (φ : A →+* B) = J.map (algebraMap R B) := by
  rw [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker (φ : A →+* B)).2
    (Ideal.span_le.2 fun q hq ↦ RingHom.mem_ker.2 (hs q hq)), sup_bot_eq, map_map_algebraMap]

variable (xs T) in
/-- A finite sequence of algebra modifications `f : T → T'` with an extension `φ` of `f` to the
polynomial ring that kills every polynomial of `s`. -/
private def Realizes (s : Set (MvPolynomial (Name T) T)) : Prop :=
  ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T')
    (φ : MvPolynomial (Name T) T →ₐ[R] T'), IsModificationSequence xs f ∧
    (∀ t, φ (C t) = f t) ∧ ∀ q ∈ s, φ q = 0

private theorem apply_gen (ψ : MvPolynomial (Name T) T →ₐ[R] D) (n : ℕ)
    (u : MvPolynomial (Var T n) T) (k : ℕ) :
    ψ (gen xs T n u k) = ψ (rename (emb T n) u) -
      ∑ j : Fin (xs.take k).length, algebraMap R D (xs.take k)[j] * ψ (X ⟨n, (u, k, j)⟩) := by
  simp only [gen, map_sub, map_sum, map_mul, AlgHom.commutes]

/-- **One algebra modification at stage `n`.** If `φ` extends a sequence of algebra modifications
`T → T₁` and the image of `u` satisfies `x_{k+1} φ(u) ∈ (x₁, …, x_k) T₁`, then the algebra
modification of `T₁` for this relation carries an extension of `φ` that kills `gen n u k` and only
changes the values of the variables `X_{(u, k, j)}`. -/
private theorem exists_extend_one {T₁ : Type v} [CommRing T₁] [Algebra R T₁] {f₁ : T →ₐ[R] T₁}
    (hf₁ : IsModificationSequence xs f₁) (φ₁ : MvPolynomial (Name T) T →ₐ[R] T₁)
    (hφ₁ : ∀ t, φ₁ (C t) = f₁ t) {n : ℕ} (u : MvPolynomial (Var T n) T) {k : ℕ}
    (hk : k < xs.length)
    (hu : algebraMap R T₁ xs[k] * φ₁ (rename (emb T n) u) ∈
      (Ideal.ofList (xs.take k)).map (algebraMap R T₁)) :
    ∃ (T₂ : Type v) (_ : CommRing T₂) (_ : Algebra R T₂) (f₂ : T →ₐ[R] T₂)
      (φ₂ : MvPolynomial (Name T) T →ₐ[R] T₂) (ι : T₁ →ₐ[R] T₂),
      IsModificationSequence xs f₂ ∧ (∀ t, φ₂ (C t) = f₂ t) ∧
      (∀ t, φ₂ (C t) = ι (φ₁ (C t))) ∧
      (∀ v : Name T, (∀ j : ℕ, v ≠ ⟨n, (u, k, j)⟩) → φ₂ (X v) = ι (φ₁ (X v))) ∧
      φ₂ (gen xs T n u k) = 0 := by
  classical
  set a := φ₁ (rename (emb T n) u)
  let T₂ := AlgebraModification.ofList xs k a
  let ι := IsScalarTower.toAlgHom R T₁ T₂
  -- The new variables `X_{(u, k, j)}` go to the variables of the modification, all others to
  -- their old values.
  let y : Name T → T₂ := fun v ↦
    if h : (⟨v.1, (v.2.1, v.2.2.1)⟩ : Σ m, MvPolynomial (Var T m) T × ℕ) = ⟨n, (u, k)⟩ ∧
        v.2.2.2 < (xs.take k).length then
      AlgebraModification.var _ a ⟨v.2.2.2, h.2⟩
    else ι (φ₁ (X v))
  let φ₂ : MvPolynomial (Name T) T →ₐ[R] T₂ :=
    aevalTower (ι.comp (φ₁.comp (IsScalarTower.toAlgHom R T _))) y
  have hC : ∀ t, φ₂ (C t) = ι (φ₁ (C t)) := fun t ↦ by
    simp [φ₂, aevalTower_C]
  have hX : ∀ v : Name T, (∀ j : ℕ, v ≠ ⟨n, (u, k, j)⟩) → φ₂ (X v) = ι (φ₁ (X v)) :=
    fun v hv ↦ by
      simp only [φ₂, aevalTower_X, y]
      split_ifs with h
      · obtain ⟨m, u', k', j⟩ := v
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h.1
        have h'' := eq_of_heq h'
        simp only [Prod.mk.injEq] at h''
        obtain ⟨rfl, rfl⟩ := h''
        exact (hv j rfl).elim
      · rfl
  have hvar : ∀ j : Fin (xs.take k).length,
      φ₂ (X ⟨n, (u, k, j)⟩) = AlgebraModification.var _ a j := fun j ↦ by
    simp only [φ₂, aevalTower_X, y]
    split_ifs with h
    · rfl
    · exact (h ⟨trivial, j.isLt⟩).elim
  have hlow : φ₂ (rename (emb T n) u) = ι a :=
    apply_rename_emb_eq (ψ₂ := ι.comp φ₁) hC (fun v hv ↦ hX v fun j h ↦ by simp [h] at hv) u
  refine ⟨T₂, inferInstance, inferInstance, ι.comp f₁, φ₂, ι, hf₁.step k hk a hu,
    fun t ↦ by rw [hC, hφ₁, AlgHom.comp_apply], hC, hX, ?_⟩
  rw [apply_gen, hlow]
  simp only [hvar]
  rw [sub_eq_zero]
  refine (AlgebraModification.algebraMap_eq_sum _ a).trans ?_
  simp only [T₂, ← IsScalarTower.algebraMap_apply]

/-- **Finitely many algebra modifications at stage `n`.** If `φ` extends a sequence of algebra
modifications `T → T₁` and every relation of the list `L` maps to a relation in `T₁`, then a
longer sequence carries an extension of `φ` that kills `gen n u k` for every `(u, k)` in `L` and
agrees with `φ` on the variables of the first `n` stages. -/
private theorem exists_extend {n : ℕ} :
    ∀ (L : List (MvPolynomial (Var T n) T × ℕ)) {T₁ : Type v} [CommRing T₁] [Algebra R T₁]
      {f₁ : T →ₐ[R] T₁} (_ : IsModificationSequence xs f₁)
      (φ₁ : MvPolynomial (Name T) T →ₐ[R] T₁) (_ : ∀ t, φ₁ (C t) = f₁ t)
      (_ : ∀ r ∈ L, ∃ hk : r.2 < xs.length, algebraMap R T₁ xs[r.2] *
        φ₁ (rename (emb T n) r.1) ∈ (Ideal.ofList (xs.take r.2)).map (algebraMap R T₁)),
      ∃ (T₂ : Type v) (_ : CommRing T₂) (_ : Algebra R T₂) (f₂ : T →ₐ[R] T₂)
        (φ₂ : MvPolynomial (Name T) T →ₐ[R] T₂) (g : T₁ →ₐ[R] T₂),
        IsModificationSequence xs f₂ ∧ (∀ t, φ₂ (C t) = f₂ t) ∧
        (∀ q : MvPolynomial (Var T n) T,
          φ₂ (rename (emb T n) q) = g (φ₁ (rename (emb T n) q))) ∧
        ∀ r ∈ L, φ₂ (gen xs T n r.1 r.2) = 0
  | [], T₁, _, _, f₁, hf₁, φ₁, hφ₁, _ =>
    ⟨T₁, inferInstance, inferInstance, f₁, φ₁, AlgHom.id R T₁, hf₁, hφ₁, fun _ ↦ rfl,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  | (u, k) :: L, T₁, _, _, f₁, hf₁, φ₁, hφ₁, hL => by
    obtain ⟨T₂, _, _, f₂, φ₂, g, hf₂, hφ₂, hφ₂₁, hL₂⟩ :=
      exists_extend L hf₁ φ₁ hφ₁ fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
    obtain ⟨hk, hu⟩ := hL (u, k) List.mem_cons_self
    have hu₂ : algebraMap R T₂ xs[k] * φ₂ (rename (emb T n) u) ∈
        (Ideal.ofList (xs.take k)).map (algebraMap R T₂) := by
      have := Ideal.mem_map_of_mem (g : T₁ →+* T₂) hu
      rwa [map_map_algebraMap, RingHom.coe_coe, map_mul, AlgHom.commutes, ← hφ₂₁] at this
    obtain ⟨T₃, _, _, f₃, φ₃, ι, hf₃, hφ₃, hC₃, hX₃, hgen⟩ := exists_extend_one hf₂ φ₂ hφ₂ u hk hu₂
    have hlow : ∀ q : MvPolynomial (Var T n) T,
        φ₃ (rename (emb T n) q) = ι (φ₂ (rename (emb T n) q)) := by
      refine apply_rename_emb_eq (ψ₂ := ι.comp φ₂) hC₃ (fun v hv ↦ hX₃ v fun j h ↦ ?_)
      simp [h] at hv
    refine ⟨T₃, inferInstance, inferInstance, f₃, φ₃, ι.comp g, hf₃, hφ₃,
      fun q ↦ by rw [hlow, hφ₂₁, AlgHom.comp_apply], ?_⟩
    rintro ⟨u', k'⟩ hr
    by_cases h : (u', k') = (u, k)
    · rw [h]
      exact hgen
    · have hr' : (u', k') ∈ L := (List.mem_cons.1 hr).resolve_left h
      rw [apply_gen, hlow]
      have hvar : ∀ j : Fin (xs.take k').length,
          φ₃ (X ⟨n, (u', k', j)⟩) = ι (φ₂ (X ⟨n, (u', k', j)⟩)) := fun j ↦
        hX₃ _ fun j' hj' ↦ h <| by
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at hj'
          rw [hj'.1, hj'.2.1]
      simp only [hvar, ← AlgHom.commutes ι, ← map_mul, ← map_sum, ← map_sub]
      rw [← apply_gen, hL₂ _ hr', map_zero]

/-- A finite set of relations of the first `n + 1` stages consists of relations of the first `n`
stages and of relations `gen n u k` for finitely many pairs `(u, k)`, each valid modulo finitely
many relations of the first `n` stages. -/
private theorem exists_finset_of_subset_gens_succ {n : ℕ} (s : Finset (MvPolynomial (Name T) T))
    (hs : ↑s ⊆ gens xs T (n + 1)) :
    ∃ (s₀ : Finset (MvPolynomial (Name T) T)) (L : List (MvPolynomial (Var T n) T × ℕ)),
      ↑s₀ ⊆ gens xs T n ∧
      (∀ r ∈ L, ∃ hk : r.2 < xs.length, algebraMap R _ xs[r.2] * rename (emb T n) r.1 ∈
        (Ideal.ofList (xs.take r.2)).map (algebraMap R _) ⊔ Ideal.span ↑s₀) ∧
      ∀ q ∈ s, q ∈ s₀ ∨ ∃ r ∈ L, q = gen xs T n r.1 r.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, [], by simp, by simp, by simp⟩
  | @insert q s _ ih =>
    obtain ⟨s₀, L, hs₀, hL, hsL⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert _ _)).trans hs)
    have hmono : ∀ {s₁ : Finset (MvPolynomial (Name T) T)}, s₀ ⊆ s₁ →
        ∀ r ∈ L, ∃ hk : r.2 < xs.length, algebraMap R _ xs[r.2] * rename (emb T n) r.1 ∈
          (Ideal.ofList (xs.take r.2)).map (algebraMap R _) ⊔ Ideal.span ↑s₁ :=
      fun h r hr ↦ (hL r hr).imp fun _ hr' ↦
        sup_le_sup_left (Ideal.span_mono (Finset.coe_subset.2 h)) _ hr'
    rcases hs (Finset.mem_insert_self q s) with hq | ⟨u, k, hk, hu, rfl⟩
    · refine ⟨insert q s₀, L, ?_, hmono (Finset.subset_insert _ _), ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hq hs₀
      · simp only [Finset.mem_insert, forall_eq_or_imp, true_or, true_and]
        exact fun q' hq' ↦ (hsL q' hq').imp_left Or.inr
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hu
      obtain ⟨w, hw, hbw⟩ := Submodule.mem_span_finite_of_mem_span hb
      refine ⟨s₀ ∪ w, (u, k) :: L, ?_, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hs₀ hw
      · simp only [List.mem_cons, forall_eq_or_imp]
        have hle : Ideal.span (↑w : Set (MvPolynomial (Name T) T)) ≤ Ideal.span ↑(s₀ ∪ w) :=
          Ideal.span_mono (Finset.coe_subset.2 Finset.subset_union_right)
        exact ⟨⟨hk, hab ▸ Submodule.add_mem_sup ha (hle hbw)⟩,
          hmono Finset.subset_union_left⟩
      · simp only [Finset.mem_insert, forall_eq_or_imp, List.mem_cons, exists_eq_or_imp]
        exact ⟨by simp, fun q' hq' ↦ (hsL q' hq').imp
          (fun h ↦ Finset.mem_union_left _ h) Or.inr⟩

/-- **Finitely many relations of the first `n` stages are realised by a finite sequence of
algebra modifications of `T`.** -/
private theorem realizes_of_subset_gens :
    ∀ (n : ℕ) (s : Finset (MvPolynomial (Name T) T)), ↑s ⊆ gens xs T n → Realizes xs T ↑s
  | 0, s, hs => ⟨T, inferInstance, inferInstance, AlgHom.id R T,
      aevalTower (AlgHom.id R T) 0, .refl, fun t ↦ aevalTower_C _ _ _,
      fun q hq ↦ ((hs hq : q ∈ (∅ : Set _))).elim⟩
  | n + 1, s, hs => by
    obtain ⟨s₀, L, hs₀, hL, hsL⟩ := exists_finset_of_subset_gens_succ s hs
    obtain ⟨T₁, _, _, f₁, φ₁, hf₁, hφ₁, hs₀φ⟩ := realizes_of_subset_gens n s₀ hs₀
    obtain ⟨T₂, _, _, f₂, φ₂, g, hf₂, hφ₂, hφ₂₁, hgen⟩ := exists_extend L hf₁ φ₁ hφ₁
      fun r hr ↦ (hL r hr).imp fun _ hr' ↦ by
        have := Ideal.mem_map_of_mem (φ₁ : _ →+* T₁) hr'
        rwa [map_sup_span_eq φ₁ _ hs₀φ, RingHom.coe_coe, map_mul, AlgHom.commutes] at this
    refine ⟨T₂, inferInstance, inferInstance, f₂, φ₂, hf₂, hφ₂, fun q hq ↦ ?_⟩
    rcases hsL q hq with hq₀ | ⟨r, hr, rfl⟩
    · obtain ⟨q', rfl⟩ := exists_rename_emb_eq_of_mem_gens (hs₀ hq₀)
      rw [hφ₂₁, hs₀φ _ hq₀, map_zero]
    · exact hgen r hr

variable (xs T) in
/-- The polynomial ring modulo all relations. -/
private abbrev Limit : Type v :=
  MvPolynomial (Name T) T ⧸ ideal xs T

private theorem isWeaklyRegular_limit : RingTheory.Sequence.IsWeaklyRegular (Limit xs T) xs := by
  refine ⟨fun k hk ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun b hb ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  set A := (Ideal.ofList (xs.take k)).map (algebraMap R (MvPolynomial (Name T) T))
  have hmap : (Ideal.ofList (xs.take k)).map (algebraMap R (Limit xs T)) =
      A.map (Ideal.Quotient.mk (ideal xs T)) := by
    rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Name T) T) (Limit xs T), ← Ideal.map_map,
      Ideal.Quotient.algebraMap_eq]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hmap] at hb ⊢
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.mem_quotient_iff_mem_sup, Algebra.smul_def] at hb
  rw [Ideal.mem_quotient_iff_mem_sup]
  -- The relation holds at a finite stage `N`, where `p` is a polynomial `u` in the variables of
  -- the first `N` stages; stage `N + 1` solves it.
  obtain ⟨N₀, hN₀⟩ := exists_mem_sup_span_gens hb
  obtain ⟨N₁, q, rfl⟩ := exists_rename_emb T p
  obtain ⟨u, hu⟩ := exists_rename_emb_eq T (le_max_right N₀ N₁) q
  rw [← hu] at hN₀ ⊢
  have hgen := gen_mem_gens (n := max N₀ N₁) (u := u) hk <|
    sup_le_sup_left (Ideal.span_mono (gens_mono (le_max_left N₀ N₁))) _ hN₀
  have hsum : rename (emb T (max N₀ N₁)) u - gen xs T (max N₀ N₁) u k ∈ A := by
    rw [gen, sub_sub_cancel]
    refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact Ideal.subset_span (List.getElem_mem _)
  rw [← sub_add_cancel (rename (emb T (max N₀ N₁)) u) (gen xs T (max N₀ N₁) u k)]
  exact Submodule.add_mem_sup hsum (span_gens_le_ideal _ (Ideal.subset_span hgen))

/-- **Finite systems of equations in the limit are solved at a finite stage.** If elements of the
limit satisfy finitely many polynomial equations over `T`, then these equations have a solution in
the target of a finite sequence of algebra modifications of `T`. -/
private theorem exists_solution_limit (E : Finset (MvPolynomial (Limit xs T) T))
    (hE : ∀ e ∈ E, eval₂ ((Ideal.Quotient.mkₐ R (ideal xs T)).comp
      (IsScalarTower.toAlgHom R T _) : T →+* Limit xs T) id e = 0) :
    ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T') (c : Limit xs T → T'),
      IsModificationSequence xs f ∧ ∀ e ∈ E, eval₂ (f : T →+* T') c e = 0 := by
  classical
  -- Lifted to polynomials, the equations become finitely many elements of the ideal, which lie
  -- in the span of finitely many relations of a finite stage `N`.
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := ideal xs T))
  have hs : ∀ e ∈ E, eval₂ C s e ∈ ideal xs T := fun e he ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, eval₂_comp_left, ← hE e he]
    congr 1
    funext b
    exact Function.surjInv_eq _ b
  choose! n hn using fun e (he : e ∈ E) ↦ exists_mem_sup_span_gens (A := ⊥) (by
    rw [bot_sup_eq]; exact hs e he)
  have hN : ∀ e ∈ E, eval₂ C s e ∈ Ideal.span (gens xs T (E.sup n)) := fun e he ↦
    Ideal.span_mono (gens_mono (Finset.le_sup he)) (by simpa using hn e he)
  choose! w hw hwe using fun e (he : e ∈ E) ↦ Submodule.mem_span_finite_of_mem_span (hN e he)
  have hW : ↑(E.biUnion w) ⊆ gens xs T (E.sup n) := by
    rw [Finset.coe_biUnion]
    exact Set.iUnion₂_subset hw
  obtain ⟨T', _, _, f, φ, hf, hφC, hφ⟩ := realizes_of_subset_gens _ _ hW
  refine ⟨T', inferInstance, inferInstance, f, φ ∘ s, hf, fun e he ↦ ?_⟩
  have hker : Ideal.span ↑(E.biUnion w) ≤ RingHom.ker (φ : _ →+* T') :=
    Ideal.span_le.2 fun q hq ↦ RingHom.mem_ker.2 (hφ q hq)
  have hφf : (φ : MvPolynomial (Name T) T →+* T').comp C = (f : T →+* T') :=
    RingHom.ext hφC
  rw [← hφf]
  refine (eval₂_comp_left (φ : MvPolynomial (Name T) T →+* T') C s e).symm.trans ?_
  exact RingHom.mem_ker.1 (hker (Ideal.span_mono (Finset.coe_subset.2
    (Finset.subset_biUnion_of_mem w he)) (hwe e he)))

/-- If every finite system of polynomial equations over `T` that is satisfied in `B` has a
solution in the target of a sequence of algebra modifications of `T`, and no such sequence is bad
for `I`, then `I B ≠ B`. -/
private theorem map_ne_top_of_solutions {B : Type*} [CommRing B] [Algebra R B] {α : T →ₐ[R] B}
    {I : Ideal R}
    (hB : ∀ E : Finset (MvPolynomial B T), (∀ e ∈ E, eval₂ (α : T →+* B) id e = 0) →
      ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T') (c : B → T'),
        IsModificationSequence xs f ∧ ∀ e ∈ E, eval₂ (f : T →+* T') c e = 0)
    (h : ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'),
      IsModificationSequence xs f → I.map (algebraMap R T') ≠ ⊤) :
    I.map (algebraMap R B) ≠ ⊤ := by
  intro htop
  -- Write `1 = ∑ aᵢ rᵢ` with `rᵢ ∈ I` and solve this equation at a finite stage.
  obtain ⟨m, a, g, hag⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 htop)
  choose r hr hrg using fun i ↦ (g i).property
  let e : MvPolynomial B T := ∑ i, X (a i) * C (algebraMap R T (r i)) - 1
  obtain ⟨T', _, _, f, c, hf, hc⟩ := hB {e} fun e' he' ↦ by
    rw [Finset.mem_singleton.1 he']
    simp only [e, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, eval₂_C, eval₂_one, id, RingHom.coe_coe,
      AlgHom.commutes, hrg, smul_eq_mul] at hag ⊢
    rw [hag, sub_self]
  refine h T' f hf ((Ideal.eq_top_iff_one _).2 ?_)
  have he := hc e (Finset.mem_singleton_self e)
  simp only [e, eval₂_sub, eval₂_sum, eval₂_mul, eval₂_X, eval₂_C, eval₂_one, RingHom.coe_coe,
    AlgHom.commutes, sub_eq_zero] at he
  rw [← he]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hr i))

end ModificationCriterion

open ModificationCriterion in
/-- **The limit of all algebra modifications.** Every `R`-algebra `T` maps to an `R`-algebra `B`,
in the universe of `T`, on which `xs` is weakly regular and which is approximated by finite
sequences of algebra modifications of `T`: a finite system of polynomial equations over `T` that
is satisfied by elements of `B` has a solution in `T'` for some sequence of algebra modifications
`T → T'` with respect to `xs`. So every relation in `B`, and every witness of `1 ∈ I B`, already
occurs at a finite stage. -/
theorem exists_algHom_isWeaklyRegular_and_exists_isModificationSequence {R : Type u} [CommRing R]
    (xs : List R) (T : Type v) [CommRing T] [Algebra R T] :
    ∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (α : T →ₐ[R] B),
      RingTheory.Sequence.IsWeaklyRegular B xs ∧
      ∀ E : Finset (MvPolynomial B T), (∀ e ∈ E, eval₂ (α : T →+* B) id e = 0) →
        ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T') (c : B → T'),
          IsModificationSequence xs f ∧ ∀ e ∈ E, eval₂ (f : T →+* T') c e = 0 :=
  ⟨Limit xs T, inferInstance, inferInstance, _, isWeaklyRegular_limit, exists_solution_limit⟩

open ModificationCriterion in
/-- **Hochster's modification criterion.** Let `xs` be a list of elements of `R` and `I` an ideal
of `R`. An `R`-algebra `T` maps to an `R`-algebra `B` on which `xs` is weakly regular and
`I B ≠ B` if and only if `I T' ≠ T'` for every sequence of algebra modifications `T → T'` of `T`
with respect to `xs`. The algebra `B` can be taken in the universe of `T`. -/
theorem exists_algHom_isWeaklyRegular_iff {R : Type u} [CommRing R] {xs : List R} {T : Type v}
    [CommRing T] [Algebra R T] {I : Ideal R} :
    (∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (_ : T →ₐ[R] B),
      RingTheory.Sequence.IsWeaklyRegular B xs ∧ I.map (algebraMap R B) ≠ ⊤) ↔
    ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'),
      IsModificationSequence xs f → I.map (algebraMap R T') ≠ ⊤ := by
  refine ⟨fun ⟨B, _, _, α, hB, hI⟩ T' _ _ f hf ↦ hf.map_ne_top hB α hI, fun h ↦ ?_⟩
  obtain ⟨B, _, _, α, hB, hsol⟩ :=
    exists_algHom_isWeaklyRegular_and_exists_isModificationSequence xs T
  exact ⟨B, inferInstance, inferInstance, α, hB, map_ne_top_of_solutions hsol h⟩

namespace IsSystemOfParameters

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {xs : List R}

/-- **Hochster's criterion for big Cohen–Macaulay algebras.** Let `xs` be a system of parameters
of a Noetherian local ring `(R, 𝔪)`. An `R`-algebra `T` maps to an `R`-algebra on which `xs` is a
regular sequence if and only if no sequence of algebra modifications `T → T'` of `T` with respect
to `xs` is bad, that is, `𝔪 T' ≠ T'` for each of them. -/
theorem exists_algHom_isRegular_iff (hxs : IsSystemOfParameters R xs) {T : Type v} [CommRing T]
    [Algebra R T] :
    (∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (_ : T →ₐ[R] B),
      RingTheory.Sequence.IsRegular B xs) ↔
    ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'),
      IsModificationSequence xs f → (maximalIdeal R).map (algebraMap R T') ≠ ⊤ := by
  have key : ∀ (B : Type v) [CommRing B] [Algebra R B], RingTheory.Sequence.IsRegular B xs ↔
      RingTheory.Sequence.IsWeaklyRegular B xs ∧ (maximalIdeal R).map (algebraMap R B) ≠ ⊤ :=
    fun B _ _ ↦ by
      rw [hxs.isRegular_iff, Ideal.smul_top_eq_map, ne_comm, Ne,
        Submodule.restrictScalars_eq_top_iff]
  simp only [key]
  exact exists_algHom_isWeaklyRegular_iff

/-- **Existence of big Cohen–Macaulay algebras from Hochster's criterion.** If `xs` is a system of
parameters of a Noetherian local ring `(R, 𝔪)` and no sequence of algebra modifications `R → T'`
of `R` with respect to `xs` is bad, then `R` has a big Cohen–Macaulay algebra. -/
theorem exists_isBigCohenMacaulay (hxs : IsSystemOfParameters R xs)
    (h : ∀ (T' : Type u) [CommRing T'] [Algebra R T'] (f : R →ₐ[R] T'),
      IsModificationSequence xs f → (maximalIdeal R).map (algebraMap R T') ≠ ⊤) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Module.IsBigCohenMacaulay R B := by
  obtain ⟨B, _, _, -, hB⟩ := (hxs.exists_algHom_isRegular_iff (T := R)).2 h
  exact ⟨B, inferInstance, inferInstance, .of_isRegular hxs hB⟩

end IsSystemOfParameters

end TauCeti
