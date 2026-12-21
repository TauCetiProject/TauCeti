/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.AlgebraModification
import TauCeti.RingTheory.Ideal.Maps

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

The same holds for *double sequences* over an `R`-algebra `S` with a list `ys` of elements of `S`:
a sequence `T → T'` of algebra modifications with respect to `xs` followed by a sequence
`S ⊗[R] T' → U` with respect to `ys`. If `J U ≠ U` for an ideal `J` of `S` and every double
sequence, then `T` maps to an `R`-algebra `B` on which `xs` is weakly regular and `B` maps
compatibly with `R → S` to an `S`-algebra `C` on which `ys` is weakly regular with `J C ≠ C`. Over a
local homomorphism of Noetherian local rings with systems of parameters `xs` and `ys`, this is
Hochster's weakly functorial criterion: it produces a commutative square `R → B → C`, `R → S → C`
of big Cohen–Macaulay algebras exactly when no double sequence is bad.

## The construction

Instead of the direct limit of the tower `T = B₀ → B₁ → ⋯` in which `B_{n+1}` is the
simultaneous algebra modification of `B_n` for all relations `x_{k+1} u ∈ (x₁, …, x_k) B_n`, we
use one quotient of a polynomial ring over `T` that plays the same role. The variables adjoined at
stage `n` are indexed by triples `(u, k, j)`, where `u` is a polynomial in the variables of the
earlier stages; at stage `n` the relation `u = ∑_{j < k} x_{j+1} X_{(u, k, j)}` is imposed for
every `u` that satisfies `x_{k+1} u ∈ (x₁, …, x_k)` modulo the relations of the earlier stages.
This quotient is not the direct limit itself: the variables `X_{(u, k, j)}` with `j ≥ k`, or whose
`u` does not satisfy the hypothesis, are left free, and distinct polynomials `u` with the same
image get separate variables. Only two properties of the quotient are used. Any relation in
the quotient involves finitely many variables and relations, so it holds at a finite stage and is
solved at the next one: `xs` is weakly regular on `B`. Conversely, finitely many relations of the
first `n` stages are realised by a finite sequence of algebra modifications of `T`, by induction
on `n`; this is where the stratification by stages is used, because the variables adjoined at
stage `n` do not occur in the relations of the earlier stages. Hence `1 ∈ I B` would produce a
bad sequence.

The construction may also impose a set `G₀` of elements of `T` from the start, and may realise
finitely many relations by maps out of `T` of any class closed under algebra modifications, not
only by sequences of algebra modifications. Both are used for double sequences. The second
construction is run over `S ⊗[R] P`, where `P` is the polynomial ring of the first construction
for `T` and `xs`, with `ys`, and imposes from the start the relations of the first construction.
Then `B = P ⧸ (relations)` maps to the result `C`, and `S ⊗[R] B → C` is the required map. A
finite computation in `C` involves finitely many relations of the first construction, which are
killed by a map `P → T'` for a sequence of algebra modifications `T → T'`. So it is realised by a
sequence of algebra modifications of `S ⊗[R] T'`, and `1 ∈ J C` would produce a bad double
sequence. No direct limit, and no comparison of `S ⊗[R] B` with `S ⊗[R] T'`, is needed.

## Main results

* `TauCeti.exists_algHom_isWeaklyRegular_and_exists_isModificationSequence`: `T` maps to an
  `R`-algebra `B` on which `xs` is weakly regular and such that every finite system of polynomial
  equations over `T` that has a solution in `B` also has a solution in the target of some sequence
  of algebra modifications `T → T'`.
* `TauCeti.exists_algHom_isWeaklyRegular_iff`: `T` maps to an `R`-algebra on which `xs` is weakly
  regular and `I B ≠ B` if and only if `I T' ≠ T'` for every sequence of algebra modifications
  `T → T'` with respect to `xs`.
* `TauCeti.IsSystemOfParameters.exists_algHom_isRegular_iff`: over a Noetherian local ring, with
  `xs` a system of parameters, `T` maps to an `R`-algebra on which `xs` is a regular sequence if
  and only if no sequence of algebra modifications of `T` is bad.
* `TauCeti.IsSystemOfParameters.exists_isBigCohenMacaulay`: if no sequence of algebra
  modifications of `R` itself is bad, then `R` has a big Cohen–Macaulay algebra.
* `TauCeti.exists_algHom_isWeaklyRegular_tensorProduct_iff`: the criterion for double sequences
  over an `R`-algebra `S`.
* `TauCeti.IsSystemOfParameters.exists_algHom_isRegular_tensorProduct_iff`: over a local
  homomorphism `R → S` of Noetherian local rings, `T` maps to an `R`-algebra `B` on which `xs` is a
  regular sequence, with a compatible map to an `S`-algebra on which `ys` is a regular sequence, if
  and only if no double sequence of algebra modifications is bad.

## References

* M. Hochster, *Big Cohen–Macaulay algebras in dimension three via Heitmann's theorem*,
  J. Algebra 254 (2002), 395–408, §3.
* R. Heitmann, L. Ma, *Big Cohen–Macaulay algebras and the vanishing conjecture for maps of Tor in
  mixed characteristic*, Algebra Number Theory 12 (2018), Theorem 1.6.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, §8.5.
-/

public section

noncomputable section

open MvPolynomial TensorProduct

namespace TauCeti

universe u v w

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

section Construction

variable {R : Type u} [CommRing R] (xs : List R) (T : Type v) [CommRing T] [Algebra R T]

/-- The relation `u = ∑_{j < k} x_{j+1} X_{(u, k, j)}` imposed at stage `n` for the polynomial `u`
in the variables of the earlier stages; the variable index `j < k` is paired with `x_{j+1}`. -/
private def gen (n : ℕ) (u : MvPolynomial (Var T n) T) (k : ℕ) : MvPolynomial (Name T) T :=
  rename (emb T n) u -
    ∑ j : Fin (xs.take k).length,
      algebraMap R (MvPolynomial (Name T) T) (xs.take k)[j] * X ⟨n, (u, k, j)⟩

variable {T} (G₀ : Set T)

/-- The relations imposed at the first `n` stages. The elements of `G₀` are imposed from the start;
stage `n` imposes `gen n u k` whenever `x_{k+1} u ∈ (x₁, …, x_k)` modulo the relations of the
earlier stages. -/
private def gens : ℕ → Set (MvPolynomial (Name T) T)
  | 0 => C '' G₀
  | n + 1 => gens n ∪ {g | ∃ (u : MvPolynomial (Var T n) T) (k : ℕ) (hk : k < xs.length),
      algebraMap R _ xs[k] * rename (emb T n) u ∈
        (Ideal.ofList (xs.take k)).map (algebraMap R _) ⊔ Ideal.span (gens n) ∧
      g = gen xs T n u k}

variable {xs G₀} {D : Type*} [CommRing D] [Algebra R D]

private theorem gens_zero : gens xs G₀ 0 = C '' G₀ :=
  rfl

private theorem gens_mono : Monotone (gens xs G₀) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private theorem gen_mem_gens {n : ℕ} {u : MvPolynomial (Var T n) T} {k : ℕ} (hk : k < xs.length)
    (hu : algebraMap R _ xs[k] * rename (emb T n) u ∈
      (Ideal.ofList (xs.take k)).map (algebraMap R _) ⊔ Ideal.span (gens xs G₀ n)) :
    gen xs T n u k ∈ gens xs G₀ (n + 1) :=
  Or.inr ⟨u, k, hk, hu, rfl⟩

/-- The relations of the first `n` stages only involve the variables of these stages. -/
private theorem exists_rename_emb_eq_of_mem_gens :
    ∀ {n : ℕ} {g : MvPolynomial (Name T) T}, g ∈ gens xs G₀ n →
      ∃ q : MvPolynomial (Var T n) T, rename (emb T n) q = g
  | 0, _, ⟨t, _, rfl⟩ => ⟨C t, rename_C _ _⟩
  | n + 1, _, Or.inl hg => by
    obtain ⟨q, rfl⟩ := exists_rename_emb_eq_of_mem_gens hg
    exact exists_rename_emb_eq T n.le_succ q
  | n + 1, _, Or.inr ⟨u, k, _, _, rfl⟩ =>
    ⟨rename Var.up u - ∑ j : Fin (xs.take k).length,
        algebraMap R _ (xs.take k)[j] * X (Var.new (u, k, (j : ℕ))), by
      simp only [gen, map_sub, map_sum, map_mul, rename_rename, rename_X, emb_new,
        MvPolynomial.algebraMap_apply, rename_C, emb_comp_up]⟩

variable (xs G₀) in
/-- The ideal generated by the relations imposed at all stages. The polynomial ring modulo it plays
the role of the direct limit of the tower of simultaneous algebra modifications of `T ⧸ (G₀)`, but
it is not that limit: it also has free variables, those not constrained by any relation. -/
private def ideal : Ideal (MvPolynomial (Name T) T) :=
  ⨆ n, Ideal.span (gens xs G₀ n)

private theorem exists_mem_sup_span_gens {A : Ideal (MvPolynomial (Name T) T)}
    {p : MvPolynomial (Name T) T} (hp : p ∈ A ⊔ ideal xs G₀) :
    ∃ n, p ∈ A ⊔ Ideal.span (gens xs G₀ n) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h ↦ Ideal.span_mono (gens_mono h))).1 hb
  exact ⟨n, Submodule.add_mem_sup ha hn⟩

private theorem span_gens_le_ideal (n : ℕ) : Ideal.span (gens xs G₀ n) ≤ ideal xs G₀ :=
  le_iSup (fun n ↦ Ideal.span (gens xs G₀ n)) n

variable (xs T) in
/-- A class `𝒢` of `R`-algebra maps out of `T` is closed under algebra modifications with respect
to `xs` if following a member of `𝒢` by one more algebra modification gives a member of `𝒢`. -/
private def StepClosed (𝒢 : ∀ (T' : Type v) [CommRing T'] [Algebra R T'], (T →ₐ[R] T') → Prop) :
    Prop :=
  ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'), 𝒢 T' f →
    ∀ (k : ℕ) (hk : k < xs.length) (u : T'),
      algebraMap R T' xs[k] * u ∈ (Ideal.ofList (xs.take k)).map (algebraMap R T') →
      𝒢 _ ((IsScalarTower.toAlgHom R T' (AlgebraModification.ofList xs k u)).comp f)

/-- A map `f : T → T'` of the class `𝒢` with an extension `φ` of `f` to the polynomial ring that
kills every polynomial of `s`. -/
private def Realizes (𝒢 : ∀ (T' : Type v) [CommRing T'] [Algebra R T'], (T →ₐ[R] T') → Prop)
    (s : Set (MvPolynomial (Name T) T)) : Prop :=
  ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T')
    (φ : MvPolynomial (Name T) T →ₐ[R] T'), 𝒢 T' f ∧
    (∀ t, φ (C t) = f t) ∧ ∀ q ∈ s, φ q = 0

/-- Every finite subset of `G₀` is killed by some map of the class `𝒢`. -/
private def KillsFinite (𝒢 : ∀ (T' : Type v) [CommRing T'] [Algebra R T'], (T →ₐ[R] T') → Prop)
    (G₀ : Set T) : Prop :=
  ∀ s : Finset T, ↑s ⊆ G₀ → ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T')
    (f : T →ₐ[R] T'), 𝒢 T' f ∧ ∀ t ∈ s, f t = 0

private theorem apply_gen (ψ : MvPolynomial (Name T) T →ₐ[R] D) (n : ℕ)
    (u : MvPolynomial (Var T n) T) (k : ℕ) :
    ψ (gen xs T n u k) = ψ (rename (emb T n) u) -
      ∑ j : Fin (xs.take k).length, algebraMap R D (xs.take k)[j] * ψ (X ⟨n, (u, k, j)⟩) := by
  simp only [gen, map_sub, map_sum, map_mul, AlgHom.commutes]

variable {𝒢 : ∀ (T' : Type v) [CommRing T'] [Algebra R T'], (T →ₐ[R] T') → Prop}

/-- **One algebra modification at stage `n`.** If `φ` extends a map `T → T₁` of a class `𝒢` closed
under algebra modifications and the image of `u` satisfies `x_{k+1} φ(u) ∈ (x₁, …, x_k) T₁`, then
the algebra modification of `T₁` for this relation carries an extension of `φ` that kills
`gen n u k` and only changes the values of the variables `X_{(u, k, j)}`. -/
private theorem exists_extend_one (h𝒢 : StepClosed xs T 𝒢) {T₁ : Type v} [CommRing T₁]
    [Algebra R T₁] {f₁ : T →ₐ[R] T₁} (hf₁ : 𝒢 T₁ f₁) (φ₁ : MvPolynomial (Name T) T →ₐ[R] T₁)
    (hφ₁ : ∀ t, φ₁ (C t) = f₁ t) {n : ℕ} (u : MvPolynomial (Var T n) T) {k : ℕ}
    (hk : k < xs.length)
    (hu : algebraMap R T₁ xs[k] * φ₁ (rename (emb T n) u) ∈
      (Ideal.ofList (xs.take k)).map (algebraMap R T₁)) :
    ∃ (T₂ : Type v) (_ : CommRing T₂) (_ : Algebra R T₂) (f₂ : T →ₐ[R] T₂)
      (φ₂ : MvPolynomial (Name T) T →ₐ[R] T₂) (ι : T₁ →ₐ[R] T₂),
      𝒢 T₂ f₂ ∧ (∀ t, φ₂ (C t) = f₂ t) ∧
      (∀ q : MvPolynomial (Var T n) T, φ₂ (rename (emb T n) q) = ι (φ₁ (rename (emb T n) q))) ∧
      (∀ v : Name T, (∀ j : ℕ, v ≠ ⟨n, (u, k, j)⟩) → φ₂ (X v) = ι (φ₁ (X v))) ∧
      φ₂ (gen xs T n u k) = 0 := by
  classical
  set a := φ₁ (rename (emb T n) u)
  let T₂ := AlgebraModification.ofList xs k a
  let ι := IsScalarTower.toAlgHom R T₁ T₂
  -- The new variables `X_{(u, k, j)}` go to the variables of the modification, all others to
  -- their old values.
  let y : Name T → T₂ := fun v ↦
    if h : v = ⟨n, (u, k, v.2.2.2)⟩ ∧ v.2.2.2 < (xs.take k).length then
      AlgebraModification.var _ a ⟨v.2.2.2, h.2⟩
    else ι (φ₁ (X v))
  let φ₂ : MvPolynomial (Name T) T →ₐ[R] T₂ :=
    aevalTower (ι.comp (φ₁.comp (IsScalarTower.toAlgHom R T _))) y
  have hC : ∀ t, φ₂ (C t) = ι (φ₁ (C t)) := fun t ↦ by
    simp [φ₂, aevalTower_C]
  have hX : ∀ v : Name T, (∀ j : ℕ, v ≠ ⟨n, (u, k, j)⟩) → φ₂ (X v) = ι (φ₁ (X v)) :=
    fun v hv ↦ by
      simp only [φ₂, aevalTower_X, y]
      exact dite_eq_right fun h ↦ hv _ h.1
  have hvar : ∀ j : Fin (xs.take k).length,
      φ₂ (X ⟨n, (u, k, j)⟩) = AlgebraModification.var _ a j := fun j ↦ by
    rw [aevalTower_X]
    exact dite_eq_left ⟨rfl, j.isLt⟩
  have hlow : ∀ q : MvPolynomial (Var T n) T,
      φ₂ (rename (emb T n) q) = ι (φ₁ (rename (emb T n) q)) :=
    apply_rename_emb_eq (ψ₂ := ι.comp φ₁) hC fun v hv ↦ hX v fun j h ↦ by simp [h] at hv
  refine ⟨T₂, inferInstance, inferInstance, ι.comp f₁, φ₂, ι, h𝒢 T₁ f₁ hf₁ k hk a hu,
    fun t ↦ by rw [hC, hφ₁, AlgHom.comp_apply], hlow, hX, ?_⟩
  rw [apply_gen, hlow]
  simp only [hvar]
  rw [sub_eq_zero]
  refine (AlgebraModification.algebraMap_eq_sum _ a).trans ?_
  simp only [T₂, ← IsScalarTower.algebraMap_apply]

/-- **Finitely many algebra modifications at stage `n`.** If `φ` extends a map `T → T₁` of a class
`𝒢` closed under algebra modifications and every relation of the list `L` maps to a relation in
`T₁`, then a map of `𝒢` through finitely many more algebra modifications carries an extension of
`φ` that kills `gen n u k` for every `(u, k)` in `L` and agrees with `φ` on the variables of the
first `n` stages. -/
private theorem exists_extend (h𝒢 : StepClosed xs T 𝒢) {n : ℕ} :
    ∀ (L : List (MvPolynomial (Var T n) T × ℕ)) {T₁ : Type v} [CommRing T₁] [Algebra R T₁]
      {f₁ : T →ₐ[R] T₁} (_ : 𝒢 T₁ f₁)
      (φ₁ : MvPolynomial (Name T) T →ₐ[R] T₁) (_ : ∀ t, φ₁ (C t) = f₁ t)
      (_ : ∀ r ∈ L, ∃ hk : r.2 < xs.length, algebraMap R T₁ xs[r.2] *
        φ₁ (rename (emb T n) r.1) ∈ (Ideal.ofList (xs.take r.2)).map (algebraMap R T₁)),
      ∃ (T₂ : Type v) (_ : CommRing T₂) (_ : Algebra R T₂) (f₂ : T →ₐ[R] T₂)
        (φ₂ : MvPolynomial (Name T) T →ₐ[R] T₂) (g : T₁ →ₐ[R] T₂),
        𝒢 T₂ f₂ ∧ (∀ t, φ₂ (C t) = f₂ t) ∧
        (∀ q : MvPolynomial (Var T n) T,
          φ₂ (rename (emb T n) q) = g (φ₁ (rename (emb T n) q))) ∧
        ∀ r ∈ L, φ₂ (gen xs T n r.1 r.2) = 0
  | [], T₁, _, _, f₁, hf₁, φ₁, hφ₁, _ =>
    ⟨T₁, inferInstance, inferInstance, f₁, φ₁, AlgHom.id R T₁, hf₁, hφ₁, fun _ ↦ rfl,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  | (u, k) :: L, T₁, _, _, f₁, hf₁, φ₁, hφ₁, hL => by
    obtain ⟨T₂, _, _, f₂, φ₂, g, hf₂, hφ₂, hφ₂₁, hL₂⟩ :=
      exists_extend h𝒢 L hf₁ φ₁ hφ₁ fun r hr ↦ hL r (List.mem_cons_of_mem _ hr)
    obtain ⟨hk, hu⟩ := hL (u, k) List.mem_cons_self
    have hu₂ : algebraMap R T₂ xs[k] * φ₂ (rename (emb T n) u) ∈
        (Ideal.ofList (xs.take k)).map (algebraMap R T₂) := by
      have := Ideal.algebraMap_mul_mem_map_of_mem g hu
      rwa [Ideal.map_map_algebraMap, ← hφ₂₁] at this
    obtain ⟨T₃, _, _, f₃, φ₃, ι, hf₃, hφ₃, hlow, hX₃, hgen⟩ :=
      exists_extend_one h𝒢 hf₂ φ₂ hφ₂ u hk hu₂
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
        hX₃ _ fun j' hj' ↦ h <| congrArg (fun w ↦ (w.1, w.2.1)) (sigma_mk_injective hj')
      simp only [hvar, ← AlgHom.commutes ι, ← map_mul, ← map_sum, ← map_sub]
      rw [← apply_gen, hL₂ _ hr', map_zero]

/-- A finite set of relations of the first `n + 1` stages consists of relations of the first `n`
stages and of relations `gen n u k` for finitely many pairs `(u, k)`, each valid modulo finitely
many relations of the first `n` stages. -/
private theorem exists_finset_of_subset_gens_succ {n : ℕ} (s : Finset (MvPolynomial (Name T) T))
    (hs : ↑s ⊆ gens xs G₀ (n + 1)) :
    ∃ (s₀ : Finset (MvPolynomial (Name T) T)) (L : List (MvPolynomial (Var T n) T × ℕ)),
      ↑s₀ ⊆ gens xs G₀ n ∧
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

/-- **Finitely many relations of the first `n` stages are realised by a map of `𝒢`**, provided
`𝒢` is closed under algebra modifications and finitely many elements of `G₀` are killed by a map
of `𝒢`. -/
private theorem realizes_of_subset_gens (h𝒢 : StepClosed xs T 𝒢)
    (h₀ : KillsFinite 𝒢 G₀) :
    ∀ (n : ℕ) (s : Finset (MvPolynomial (Name T) T)), ↑s ⊆ gens xs G₀ n → Realizes 𝒢 ↑s
  | 0, s, hs => by
    classical
    obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
    obtain ⟨T', _, _, f, hf, hfs⟩ := h₀ s' hs'
    refine ⟨T', inferInstance, inferInstance, f, aevalTower f 0, hf,
      fun t ↦ aevalTower_C _ _ _, fun q hq ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    rw [aevalTower_C]
    exact hfs t ht
  | n + 1, s, hs => by
    obtain ⟨s₀, L, hs₀, hL, hsL⟩ := exists_finset_of_subset_gens_succ s hs
    obtain ⟨T₁, _, _, f₁, φ₁, hf₁, hφ₁, hs₀φ⟩ := realizes_of_subset_gens h𝒢 h₀ n s₀ hs₀
    obtain ⟨T₂, _, _, f₂, φ₂, g, hf₂, hφ₂, hφ₂₁, hgen⟩ := exists_extend h𝒢 L hf₁ φ₁ hφ₁
      fun r hr ↦ (hL r hr).imp fun _ hr' ↦ by
        have := Ideal.algebraMap_mul_mem_map_of_mem φ₁ hr'
        rwa [Ideal.map_sup_span_of_forall_eq_zero (φ₁ : MvPolynomial (Name T) T →+* T₁) _ hs₀φ,
          Ideal.map_map_algebraMap] at this
    refine ⟨T₂, inferInstance, inferInstance, f₂, φ₂, hf₂, hφ₂, fun q hq ↦ ?_⟩
    rcases hsL q hq with hq₀ | ⟨r, hr, rfl⟩
    · obtain ⟨q', rfl⟩ := exists_rename_emb_eq_of_mem_gens (hs₀ hq₀)
      rw [hφ₂₁, hs₀φ _ hq₀, map_zero]
    · exact hgen r hr

/-- **Finitely many elements of the ideal of all relations are killed by an extension of a map of
`𝒢`.** -/
private theorem realizes_of_subset_ideal (h𝒢 : StepClosed xs T 𝒢)
    (h₀ : KillsFinite 𝒢 G₀)
    (s : Finset (MvPolynomial (Name T) T))
    (hs : (s : Set (MvPolynomial (Name T) T)) ⊆ ideal xs G₀) :
    Realizes 𝒢 ↑s := by
  classical
  -- The elements of `s` lie in the span of finitely many relations of a finite stage `N`.
  choose! n hn using fun q (hq : q ∈ s) ↦ exists_mem_sup_span_gens (A := ⊥) (by
    rw [bot_sup_eq]; exact hs hq)
  have hN : ∀ q ∈ s, q ∈ Ideal.span (gens xs G₀ (s.sup n)) := fun q hq ↦
    Ideal.span_mono (gens_mono (Finset.le_sup hq)) (by simpa using hn q hq)
  choose! w hw hwq using fun q (hq : q ∈ s) ↦ Submodule.mem_span_finite_of_mem_span (hN q hq)
  have hW : ↑(s.biUnion w) ⊆ gens xs G₀ (s.sup n) := by
    rw [Finset.coe_biUnion]
    exact Set.iUnion₂_subset hw
  obtain ⟨T', _, _, f, φ, hf, hφC, hφ⟩ := realizes_of_subset_gens h𝒢 h₀ _ _ hW
  refine ⟨T', inferInstance, inferInstance, f, φ, hf, hφC, fun q hq ↦ ?_⟩
  have hker : Ideal.span ↑(s.biUnion w) ≤ RingHom.ker (φ : _ →+* T') :=
    Ideal.span_le.2 fun q hq ↦ RingHom.mem_ker.2 (hφ q hq)
  exact hker (Ideal.span_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem w hq))
    (hwq q hq))

variable (xs G₀) in
/-- The polynomial ring modulo all relations. -/
private abbrev Limit : Type v :=
  MvPolynomial (Name T) T ⧸ ideal xs G₀

private theorem isWeaklyRegular_limit :
    RingTheory.Sequence.IsWeaklyRegular (Limit xs G₀) xs := by
  refine ⟨fun k hk ↦ (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun b hb ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  set A := (Ideal.ofList (xs.take k)).map (algebraMap R (MvPolynomial (Name T) T))
  have hmap : (Ideal.ofList (xs.take k)).map (algebraMap R (Limit xs G₀)) =
      A.map (Ideal.Quotient.mk (ideal xs G₀)) := by
    rw [IsScalarTower.algebraMap_eq R (MvPolynomial (Name T) T) (Limit xs G₀), ← Ideal.map_map,
      Ideal.Quotient.algebraMap_eq]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hmap] at hb ⊢
  have hsmul : xs[k] • Ideal.Quotient.mk (ideal xs G₀) p =
      Ideal.Quotient.mk (ideal xs G₀) (algebraMap R _ xs[k] * p) := by
    rw [map_mul, Ideal.Quotient.mk_algebraMap]
    exact Algebra.smul_def (A := Limit xs G₀) _ _
  rw [hsmul, Ideal.mem_quotient_iff_mem_sup] at hb
  rw [Ideal.mem_quotient_iff_mem_sup]
  -- The relation holds at a finite stage `N`, where `p` is a polynomial `u` in the variables of
  -- the first `N` stages; stage `N + 1` solves it.
  obtain ⟨N₀, hN₀⟩ := exists_mem_sup_span_gens hb
  obtain ⟨N₁, q, rfl⟩ := exists_rename_emb T p
  obtain ⟨u, hu⟩ := exists_rename_emb_eq T (le_max_right N₀ N₁) q
  rw [← hu] at hN₀ ⊢
  have hgen := gen_mem_gens (G₀ := G₀) (n := max N₀ N₁) (u := u) hk <|
    sup_le_sup_left (Ideal.span_mono (gens_mono (le_max_left N₀ N₁))) _ hN₀
  have hsum : rename (emb T (max N₀ N₁)) u - gen xs T (max N₀ N₁) u k ∈ A := by
    rw [gen, sub_sub_cancel]
    refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    exact Ideal.subset_span (List.getElem_mem _)
  rw [← sub_add_cancel (rename (emb T (max N₀ N₁)) u) (gen xs T (max N₀ N₁) u k)]
  exact Submodule.add_mem_sup hsum (span_gens_le_ideal _ (Ideal.subset_span hgen))

/-- **Finite systems of equations in the limit are solved by a map of `𝒢`.** If elements of the
limit satisfy finitely many polynomial equations over `T`, then these equations have a solution in
the target of a map of `𝒢`. -/
private theorem exists_solution_limit (h𝒢 : StepClosed xs T 𝒢)
    (h₀ : KillsFinite 𝒢 G₀)
    (E : Finset (MvPolynomial (Limit xs G₀) T))
    (hE : ∀ e ∈ E, eval₂ ((Ideal.Quotient.mkₐ R (ideal xs G₀)).comp
      (IsScalarTower.toAlgHom R T _) : T →+* Limit xs G₀) id e = 0) :
    ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T') (c : Limit xs G₀ → T'),
      𝒢 T' f ∧ ∀ e ∈ E, eval₂ (f : T →+* T') c e = 0 := by
  classical
  -- Lifted to polynomials, the equations become finitely many elements of the ideal.
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := ideal xs G₀))
  have hs : ∀ e ∈ E, eval₂ C s e ∈ ideal xs G₀ := fun e he ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, eval₂_comp_left, ← hE e he]
    congr 1
    funext b
    exact Function.surjInv_eq _ b
  obtain ⟨T', _, _, f, φ, hf, hφC, hφ⟩ := realizes_of_subset_ideal h𝒢 h₀ (E.image (eval₂ C s))
    fun q hq ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hq
      exact hs e he
  refine ⟨T', inferInstance, inferInstance, f, φ ∘ s, hf, fun e he ↦ ?_⟩
  have hφf : (φ : MvPolynomial (Name T) T →+* T').comp C = (f : T →+* T') :=
    RingHom.ext hφC
  rw [← hφf]
  exact (eval₂_comp_left (φ : MvPolynomial (Name T) T →+* T') C s e).symm.trans
    (hφ _ (Finset.mem_image_of_mem _ he))

/-- If every finite system of polynomial equations over `T` that is satisfied in `B` has a
solution in the target of a map of `𝒢`, and `I T' ≠ T'` for every map `T → T'` of `𝒢`, then
`I B ≠ B`. -/
private theorem map_ne_top_of_solutions {B : Type*} [CommRing B] [Algebra R B] {α : T →ₐ[R] B}
    {I : Ideal R}
    (hB : ∀ E : Finset (MvPolynomial B T), (∀ e ∈ E, eval₂ (α : T →+* B) id e = 0) →
      ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T') (c : B → T'),
        𝒢 T' f ∧ ∀ e ∈ E, eval₂ (f : T →+* T') c e = 0)
    (h : ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'),
      𝒢 T' f → I.map (algebraMap R T') ≠ ⊤) :
    I.map (algebraMap R B) ≠ ⊤ := by
  intro htop
  -- Write `1 = ∑ aᵢ rᵢ` with `rᵢ ∈ I` and solve this equation in the target of a map of `𝒢`.
  obtain ⟨m, a, g, hag⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 htop)
  choose r hr hrg using fun i ↦ (g i).property
  let e : MvPolynomial B T := ∑ i, X (a i) * C (algebraMap R T (r i)) - 1
  obtain ⟨T', _, _, f, c, hf, hc⟩ := hB {e} fun e' he' ↦ by
    rw [Finset.mem_singleton.1 he']
    simpa [e, hrg, sub_eq_zero] using hag
  refine h T' f hf ((Ideal.eq_top_iff_one _).2 ?_)
  have he : ∑ i, c (a i) * algebraMap R T' (r i) = 1 := by
    simpa [e, sub_eq_zero] using hc e (Finset.mem_singleton_self e)
  rw [← he]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hr i))

variable (xs T) in
/-- Sequences of algebra modifications form a class closed under algebra modifications. -/
private theorem stepClosed_isModificationSequence :
    StepClosed xs T fun _ _ _ f ↦ IsModificationSequence xs f :=
  fun _ _ _ _ hf k hk u hu ↦ hf.step k hk u hu

variable (xs T) in
/-- With no relations imposed from the start, there is nothing to kill. -/
private theorem killsFinite_empty :
    KillsFinite (fun _ _ _ f ↦ IsModificationSequence xs f) (∅ : Set T) :=
  fun _ hs ↦ ⟨T, inferInstance, inferInstance, AlgHom.id R T, .refl, fun _ ht ↦ (hs ht).elim⟩

end Construction

section DoubleSequence

/-! For a double sequence over an `R`-algebra `S`, the second construction is run over
`S ⊗[R] P`, where `P` is the polynomial ring of the first construction, starting from the relations
of the first construction. Finitely many of them are killed by a sequence of algebra modifications
`T → T'`, so a finite computation in the second construction descends to `S ⊗[R] T'`. -/

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S] [Algebra R S] (xs : List R)
  (ys : List S) (T : Type v) [CommRing T] [Algebra R T]

/-- The relations of the first construction, as elements of `S ⊗[R] P`. -/
private def rels₂ : Set (S ⊗[R] MvPolynomial (Name T) T) :=
  Algebra.TensorProduct.includeRight '' (ideal xs (∅ : Set T) : Set (MvPolynomial (Name T) T))

/-- The maps out of `S ⊗[R] P` whose target is the target of a double sequence of algebra
modifications: a sequence `T → T'` with respect to `xs` followed by a sequence `S ⊗[R] T' → V` with
respect to `ys`. -/
private def Good₂ (V : Type (max w v)) [CommRing V] [Algebra S V]
    (_ : S ⊗[R] MvPolynomial (Name T) T →ₐ[S] V) : Prop :=
  ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T')
    (g : S ⊗[R] T' →ₐ[S] V), IsModificationSequence xs f ∧ IsModificationSequence ys g

private theorem stepClosed_good₂ : StepClosed ys _ (Good₂ (S := S) xs ys T) :=
  fun _ _ _ _ ⟨T', _, _, f, g, hf, hg⟩ k hk u hu ↦
    ⟨T', inferInstance, inferInstance, f, (IsScalarTower.toAlgHom S _ _).comp g, hf,
      hg.step k hk u hu⟩

/-- Finitely many relations of the first construction are killed in `S ⊗[R] T'` for a sequence
of algebra modifications `T → T'`. -/
private theorem killsFinite_good₂ : KillsFinite (Good₂ (S := S) xs ys T) (rels₂ xs T) := by
  classical
  intro s hs
  obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
  obtain ⟨T', _, _, f, φ, hf, -, hφ⟩ := realizes_of_subset_ideal
    (stepClosed_isModificationSequence xs T) (killsFinite_empty xs T) s' hs'
  refine ⟨S ⊗[R] T', inferInstance, inferInstance, Algebra.TensorProduct.map (AlgHom.id S S) φ,
    ⟨T', inferInstance, inferInstance, f, AlgHom.id S _, hf, .refl⟩, fun a ha ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, hφ q hq,
    tmul_zero]

/-- The constant map of the second construction. -/
private def const₂ :
    S ⊗[R] MvPolynomial (Name T) T →ₐ[S] Limit ys (rels₂ (S := S) xs T) :=
  (Ideal.Quotient.mkₐ S _).comp (IsScalarTower.toAlgHom S _ _)

private theorem const₂_eq_zero {a : S ⊗[R] MvPolynomial (Name T) T} (ha : a ∈ rels₂ xs T) :
    const₂ xs ys T a = 0 := by
  rw [const₂, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    IsScalarTower.coe_toAlgHom', MvPolynomial.algebraMap_eq]
  exact span_gens_le_ideal 0 (Ideal.subset_span (by rw [gens_zero]; exact ⟨a, ha, rfl⟩))

/-- The map from `S ⊗[R] B`, for the result `B` of the first construction, to the result of the
second construction. -/
private def toLimit₂ :
    S ⊗[R] Limit xs (∅ : Set T) →ₐ[S] Limit ys (rels₂ (S := S) xs T) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    (Ideal.Quotient.liftₐ _ (((const₂ xs ys T).restrictScalars R).comp
      Algebra.TensorProduct.includeRight) fun q hq ↦ const₂_eq_zero xs ys T ⟨q, hq, rfl⟩)
    fun _ _ ↦ .all _ _

end DoubleSequence

end ModificationCriterion

open ModificationCriterion in
/-- **An algebra approximated by algebra modifications.** Every `R`-algebra `T` maps to an
`R`-algebra `B`, in the universe of `T`, on which `xs` is weakly regular and which is approximated
by finite sequences of algebra modifications of `T`: a finite system of polynomial equations over
`T` that is satisfied by elements of `B` has a solution in `T'` for some sequence of algebra
modifications `T → T'` with respect to `xs`. In particular, if `1 ∈ I B` then `1 ∈ I T'` for
some sequence of algebra modifications `T → T'`. -/
theorem exists_algHom_isWeaklyRegular_and_exists_isModificationSequence {R : Type u} [CommRing R]
    (xs : List R) (T : Type v) [CommRing T] [Algebra R T] :
    ∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (α : T →ₐ[R] B),
      RingTheory.Sequence.IsWeaklyRegular B xs ∧
      ∀ E : Finset (MvPolynomial B T), (∀ e ∈ E, eval₂ (α : T →+* B) id e = 0) →
        ∃ (T' : Type v) (_ : CommRing T') (_ : Algebra R T') (f : T →ₐ[R] T') (c : B → T'),
          IsModificationSequence xs f ∧ ∀ e ∈ E, eval₂ (f : T →+* T') c e = 0 :=
  ⟨Limit xs (∅ : Set T), inferInstance, inferInstance, _, isWeaklyRegular_limit,
    exists_solution_limit (stepClosed_isModificationSequence xs T) (killsFinite_empty xs T)⟩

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

open ModificationCriterion in
/-- **Hochster's modification criterion for double sequences.** Let `S` be an `R`-algebra, `xs` a
list of elements of `R`, `ys` one of `S` and `J` an ideal of `S`. An `R`-algebra `T` maps to an
`R`-algebra `B` on which `xs` is weakly regular, together with an `S`-algebra map
`S ⊗[R] B → C` to an `S`-algebra `C` on which `ys` is weakly regular and `J C ≠ C`, if and only if
`J U ≠ U` for every double sequence of algebra modifications: a sequence `T → T'` with respect to
`xs` followed by a sequence `S ⊗[R] T' → U` with respect to `ys`. The algebras `B` and `C` can be
taken in the universes of `T` and of `S ⊗[R] T`. -/
theorem exists_algHom_isWeaklyRegular_tensorProduct_iff {R : Type u} [CommRing R] {S : Type w}
    [CommRing S] [Algebra R S] {xs : List R} {ys : List S} {T : Type v} [CommRing T]
    [Algebra R T] {J : Ideal S} :
    (∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (_ : T →ₐ[R] B) (C : Type (max w v))
      (_ : CommRing C) (_ : Algebra S C) (_ : S ⊗[R] B →ₐ[S] C),
      RingTheory.Sequence.IsWeaklyRegular B xs ∧ RingTheory.Sequence.IsWeaklyRegular C ys ∧
        J.map (algebraMap S C) ≠ ⊤) ↔
    ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'), IsModificationSequence xs f →
      ∀ (U : Type (max w v)) [CommRing U] [Algebra S U] (g : S ⊗[R] T' →ₐ[S] U),
        IsModificationSequence ys g → J.map (algebraMap S U) ≠ ⊤ := by
  refine ⟨fun ⟨B, _, _, α, C, _, _, γ, hB, hC, hJ⟩ T' _ _ f hf U _ _ g hg ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨β, -⟩ := hf.exists_comp_eq hB α
    exact hg.map_ne_top hC (γ.comp (Algebra.TensorProduct.map (AlgHom.id S S) β)) hJ
  -- `B` is the first construction over `T`, and `C` the second one over `S ⊗[R] P`.
  · exact ⟨Limit xs (∅ : Set T), inferInstance, inferInstance,
      (Ideal.Quotient.mkₐ R _).comp (IsScalarTower.toAlgHom R T _), _, inferInstance,
      inferInstance, toLimit₂ xs ys T, isWeaklyRegular_limit, isWeaklyRegular_limit,
      map_ne_top_of_solutions
        (exists_solution_limit (stepClosed_good₂ xs ys T) (killsFinite_good₂ xs ys T))
        fun V _ _ _ ⟨T', _, _, f, g, hf, hg⟩ ↦ h T' f hf V g hg⟩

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
  simp only [hxs.isRegular_iff_map_ne_top]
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

/-- **Hochster's weakly functorial criterion for big Cohen–Macaulay algebras.** Let `R → S` be a
local homomorphism of Noetherian local rings `(R, 𝔪)` and `(S, 𝔫)`, with systems of parameters
`xs` of `R` and `ys` of `S`. An `R`-algebra `T` maps to an `R`-algebra `B` on which `xs` is a
regular sequence, together with an `S`-algebra map `S ⊗[R] B → C` to an `S`-algebra `C` on which
`ys` is a regular sequence, if and only if no double sequence of algebra modifications is bad:
`𝔫 U ≠ U` for every sequence `T → T'` with respect to `xs` followed by a sequence
`S ⊗[R] T' → U` with respect to `ys`. The map `S ⊗[R] B → C` is the same as a commutative square
of ring maps `R → B → C`, `R → S → C`. -/
theorem exists_algHom_isRegular_tensorProduct_iff (hxs : IsSystemOfParameters R xs) {S : Type w}
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] {ys : List S} (hys : IsSystemOfParameters S ys) {T : Type v}
    [CommRing T] [Algebra R T] :
    (∃ (B : Type v) (_ : CommRing B) (_ : Algebra R B) (_ : T →ₐ[R] B) (C : Type (max w v))
      (_ : CommRing C) (_ : Algebra S C) (_ : S ⊗[R] B →ₐ[S] C),
      RingTheory.Sequence.IsRegular B xs ∧ RingTheory.Sequence.IsRegular C ys) ↔
    ∀ (T' : Type v) [CommRing T'] [Algebra R T'] (f : T →ₐ[R] T'), IsModificationSequence xs f →
      ∀ (U : Type (max w v)) [CommRing U] [Algebra S U] (g : S ⊗[R] T' →ₐ[S] U),
        IsModificationSequence ys g → (maximalIdeal S).map (algebraMap S U) ≠ ⊤ := by
  rw [← exists_algHom_isWeaklyRegular_tensorProduct_iff]
  simp only [hxs.isRegular_iff_map_ne_top, hys.isRegular_iff_map_ne_top]
  refine ⟨fun ⟨B, _, _, α, C, _, _, γ, ⟨hB, _⟩, hC⟩ ↦ ⟨B, _, _, α, C, _, _, γ, hB, hC⟩,
    fun ⟨B, _, _, α, C, _, _, γ, hB, hC, h𝔫⟩ ↦
      ⟨B, _, _, α, C, _, _, γ, ⟨hB, fun h𝔪 ↦ h𝔫 ?_⟩, hC, h𝔫⟩⟩
  -- `𝔪 B = B` would give `𝔪 C = C` along `B → C`, while `𝔪 C ⊆ 𝔫 C ≠ C` since `R → S` is local.
  have hcomp : ((γ : S ⊗[R] B →+* C).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toRingHom).comp (algebraMap R B) =
      (algebraMap S C).comp (algebraMap R S) := by
    ext r
    simp [-Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply R S (S ⊗[R] B)]
  have h𝔪C := congrArg (Ideal.map ((γ : S ⊗[R] B →+* C).comp
    (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toRingHom)) h𝔪
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, Ideal.map_top] at h𝔪C
  exact top_le_iff.1 (h𝔪C ▸ Ideal.map_mono (map_maximalIdeal_le (algebraMap R S)))

end IsSystemOfParameters

end TauCeti
