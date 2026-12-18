/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Flat

/-!
# Nilpotent `p`-curvature connections and the canonical `p`-curvature filtration

Following Katz ([Kat70, Corollary 5.5, Definition 5.6, Proposition 5.7], [Kat72, (3.1.2)–(3.1.3)]),
a connection `c : ModuleConnection (KaehlerDifferential.D R A) M` in exponential characteristic `p`
is **nilpotent of exponent `≤ ν`** (`c.IsNilpotentPCurvature p ν`) if every `ν`-fold composition
`ψ(D₁) ∘ ⋯ ∘ ψ(D_ν)` of its `p`-curvature endomorphisms vanishes.

This file develops the basic API for `IsNilpotentPCurvature` and constructs the canonical
decreasing `p`-curvature filtration `pCurvatureFiltration c p : ℕ → Submodule A M`, defined by
`F^0 = ⊤` and `F^{i+1} = ⨆ D, (F^i).map (c.pCurvature p D)`.

## Main definitions

* `TauCeti.ModuleConnection.IsNilpotentPCurvature`: vanishing of all `ν`-fold products of
  `p`-curvature endomorphisms.
* `TauCeti.ModuleConnection.pCurvatureFiltration`: the canonical decreasing filtration by iterated
  `p`-curvature images.

## Main results

* `TauCeti.ModuleConnection.isNilpotentPCurvature_iff`,
  `TauCeti.ModuleConnection.IsNilpotentPCurvature.prod_eq_zero`: unfolding and elimination lemmas
  for `IsNilpotentPCurvature`.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_zero_iff`: `IsNilpotentPCurvature p 0` holds iff
  `M` is subsingleton.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_one_iff`: `IsNilpotentPCurvature p 1` holds iff
  `c.pCurvature p D = 0` for every `D`.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.mono`: monotonicity in the exponent `ν`.
* `TauCeti.ModuleConnection.IsHorizontal.prod_pCurvature`: horizontal maps intertwine iterated
  products of `p`-curvature endomorphisms.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_injective`,
  `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_surjective`: closure under
  horizontal subobjects and quotients.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_of_filtration`: a decreasing filtration of length
  `ν` whose graded pieces have vanishing `p`-curvature implies `IsNilpotentPCurvature p ν`.
* `TauCeti.ModuleConnection.pCurvatureFiltration_eq_span`: closed span characterization of
  `pCurvatureFiltration c p k`.
* `TauCeti.ModuleConnection.pCurvatureFiltration_eq_bot_iff`: `F^ν = ⊥ ↔ IsNilpotentPCurvature p ν`.
* `TauCeti.ModuleConnection.evalDerivation_mem_pCurvatureFiltration`: for a flat connection over
  an algebra with a finite basis of exact differentials, every `F^i` is horizontal.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_iff_exists_horizontal_filtration`: Katz's
  characterization of nilpotent connections by finite horizontal filtrations with vanishing graded
  `p`-curvature ([Kat70, Proposition 5.7]).

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §5 (Corollary 5.5, Definition 5.6, Proposition 5.7).
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (3.1.2)–(3.1.3).
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section Nilpotent

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- A connection `c` has **nilpotent `p`-curvature of exponent `≤ ν`** if every `ν`-fold product
of `p`-curvature endomorphisms `c.pCurvature p D` vanishes in `Module.End A M`. -/
def IsNilpotentPCurvature (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p ν : ℕ) [ExpChar A p] : Prop :=
  ∀ l : List (Derivation R A A), l.length = ν → (l.map (c.pCurvature p)).prod = 0

variable (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

/-- Characterization of `IsNilpotentPCurvature` by vanishing of `ν`-fold products of
`p`-curvature endomorphisms. -/
theorem isNilpotentPCurvature_iff (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔
      ∀ l : List (Derivation R A A), l.length = ν → (l.map (c.pCurvature p)).prod = 0 :=
  Iff.rfl

/-- Elimination lemma for `IsNilpotentPCurvature`: every `ν`-fold product of `p`-curvature
endomorphisms vanishes. -/
theorem IsNilpotentPCurvature.prod_eq_zero {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {p ν : ℕ} [ExpChar A p] (hc : c.IsNilpotentPCurvature p ν)
    {l : List (Derivation R A A)} (hl : l.length = ν) :
    (l.map (c.pCurvature p)).prod = 0 :=
  hc l hl

/-- Nilpotence of exponent `0` holds if and only if the underlying module is trivial
(`Subsingleton M`). -/
theorem isNilpotentPCurvature_zero_iff :
    c.IsNilpotentPCurvature p 0 ↔ Subsingleton M := by
  constructor
  · intro h
    have h1 : (1 : Module.End A M) = 0 := by
      simpa using h.prod_eq_zero (l := []) rfl
    refine ⟨fun x y ↦ ?_⟩
    have hx : x = 0 := by simpa using LinearMap.congr_fun h1 x
    have hy : y = 0 := by simpa using LinearMap.congr_fun h1 y
    rw [hx, hy]
  · intro h l _
    ext m
    exact Subsingleton.elim _ _

/-- Nilpotence of exponent `1` holds if and only if the `p`-curvature vanishes identically. -/
theorem isNilpotentPCurvature_one_iff :
    c.IsNilpotentPCurvature p 1 ↔ ∀ D : Derivation R A A, c.pCurvature p D = 0 := by
  constructor
  · intro h D
    simpa using h.prod_eq_zero (l := [D]) rfl
  · intro h l hl
    rcases List.length_eq_one_iff.mp hl with ⟨D, rfl⟩
    simp [h D]

variable {c p}

/-- Nilpotence of `p`-curvature is monotone in the exponent `ν`. -/
theorem IsNilpotentPCurvature.mono {ν₁ ν₂ : ℕ} (h : ν₁ ≤ ν₂)
    (hc : c.IsNilpotentPCurvature p ν₁) : c.IsNilpotentPCurvature p ν₂ := by
  intro l hl
  have hsplit : l = l.take ν₁ ++ l.drop ν₁ := (List.take_append_drop ν₁ l).symm
  rw [hsplit, List.map_append, List.prod_append, hc.prod_eq_zero (by simp [hl, h]), zero_mul]

/-- A horizontal map intertwines iterated products of `p`-curvature endomorphisms. -/
theorem IsHorizontal.prod_pCurvature
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (p : ℕ) [ExpChar A p] (l : List (Derivation R A A)) (m : M) :
    f ((l.map (c.pCurvature p)).prod m) = (l.map (c'.pCurvature p)).prod (f m) := by
  induction l with
  | nil => simp
  | cons D l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← hf.pCurvature p D, ih]

/-- If `f : M →ₗ[A] N` is an injective horizontal map and `c'` is nilpotent of exponent `≤ ν`,
then `c` is nilpotent of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.of_horizontal_injective
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hinj : Function.Injective f) {ν : ℕ}
    (hc' : c'.IsNilpotentPCurvature p ν) : c.IsNilpotentPCurvature p ν := by
  intro l hl
  ext m
  apply hinj
  rw [LinearMap.zero_apply, map_zero, hf.prod_pCurvature p l m, hc'.prod_eq_zero hl,
    LinearMap.zero_apply]

/-- If `f : M →ₗ[A] N` is a surjective horizontal map and `c` is nilpotent of exponent `≤ ν`,
then `c'` is nilpotent of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.of_horizontal_surjective
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hsurj : Function.Surjective f) {ν : ℕ}
    (hc : c.IsNilpotentPCurvature p ν) : c'.IsNilpotentPCurvature p ν := by
  intro l hl
  ext n
  rcases hsurj n with ⟨m, rfl⟩
  rw [← hf.prod_pCurvature p l m, hc.prod_eq_zero hl, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

private theorem prod_pCurvature_mem_of_shift (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] {ν : ℕ} (F : ℕ → Submodule A M)
    (hshift : ∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1))
    (l : List (Derivation R A A)) {i : ℕ} (hi : i + l.length ≤ ν) {m : M} (hm : m ∈ F i) :
    (l.map (c.pCurvature p)).prod m ∈ F (i + l.length) := by
  induction l with
  | nil => simpa using hm
  | cons D l ih =>
    have hi1 : i + l.length < ν := by
      have : (D :: l).length = l.length + 1 := rfl
      omega
    have hres := hshift (i + l.length) hi1 D (Submodule.mem_map_of_mem (ih (le_of_lt hi1)))
    simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.length_cons,
      add_assoc] using hres

/-- **Filtration shift implies nilpotence** ([Kat70, Corollary 5.5], [Kat72, (3.1.2)–(3.1.3)]):
if `F : ℕ → Submodule A M` satisfies `F 0 = ⊤`, `F ν = ⊥`, and every `p`-curvature operator
shifts `F i` into `F (i + 1)` for `i < ν`, then `c` has nilpotent `p`-curvature of
exponent `≤ ν`. -/
theorem isNilpotentPCurvature_of_filtration (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] {ν : ℕ} (F : ℕ → Submodule A M) (h0 : F 0 = ⊤) (hν : F ν = ⊥)
    (hshift : ∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) :
    c.IsNilpotentPCurvature p ν := by
  intro l hl
  ext m
  have hm0 : m ∈ F 0 := by rw [h0]; trivial
  have hmν := prod_pCurvature_mem_of_shift c p F hshift l (by omega) hm0
  rw [zero_add, hl, hν] at hmν
  exact hmν

variable (c p)

/-- The canonical decreasing **`p`-curvature filtration** on `M`: `F^0 = ⊤` and
`F^{i+1} = ⨆ D, (F^i).map (c.pCurvature p D)`. -/
noncomputable def pCurvatureFiltration : ℕ → Submodule A M
  | 0 => ⊤
  | i + 1 => ⨆ D : Derivation R A A, (pCurvatureFiltration i).map (c.pCurvature p D)

/-- The zeroth step of `pCurvatureFiltration` is `⊤`. -/
@[simp]
theorem pCurvatureFiltration_zero : c.pCurvatureFiltration p 0 = ⊤ := (rfl)

/-- Recursive formula for `pCurvatureFiltration (i + 1)`. -/
theorem pCurvatureFiltration_succ (i : ℕ) :
    c.pCurvatureFiltration p (i + 1) =
      ⨆ D : Derivation R A A, (c.pCurvatureFiltration p i).map (c.pCurvature p D) := (rfl)

/-- Every `p`-curvature operator maps `F^i` into `F^{i+1}`. -/
theorem map_pCurvature_le_pCurvatureFiltration_succ (i : ℕ) (D : Derivation R A A) :
    (c.pCurvatureFiltration p i).map (c.pCurvature p D) ≤ c.pCurvatureFiltration p (i + 1) :=
  le_iSup (fun E : Derivation R A A ↦ (c.pCurvatureFiltration p i).map (c.pCurvature p E)) D

/-- The canonical `p`-curvature filtration is decreasing (`F^{i+1} ≤ F^i`). -/
theorem pCurvatureFiltration_succ_le (i : ℕ) :
    c.pCurvatureFiltration p (i + 1) ≤ c.pCurvatureFiltration p i := by
  induction i with
  | zero => exact le_top
  | succ i ih =>
    rw [pCurvatureFiltration_succ, pCurvatureFiltration_succ]
    exact iSup_mono fun D ↦ Submodule.map_mono ih

/-- The canonical `p`-curvature filtration is antitone. -/
theorem pCurvatureFiltration_antitone : Antitone (c.pCurvatureFiltration p) :=
  antitone_nat_of_succ_le (c.pCurvatureFiltration_succ_le p)

/-- Membership of iterated `p`-curvature products in `pCurvatureFiltration`. -/
theorem prod_pCurvature_mem_pCurvatureFiltration (l : List (Derivation R A A)) (m : M) :
    (l.map (c.pCurvature p)).prod m ∈ c.pCurvatureFiltration p l.length := by
  simpa using prod_pCurvature_mem_of_shift c p (ν := l.length) (c.pCurvatureFiltration p)
    (fun i _ D ↦ c.map_pCurvature_le_pCurvatureFiltration_succ p i D)
    l (i := 0) (by omega) (m := m) (by simp)

/-- Closed span characterization of `pCurvatureFiltration c p k`: it is the `A`-submodule spanned
by all `k`-fold products `(l.map (c.pCurvature p)).prod m`. -/
theorem pCurvatureFiltration_eq_span (k : ℕ) :
    c.pCurvatureFiltration p k =
      Submodule.span A {y : M | ∃ (l : List (Derivation R A A)) (m : M),
        l.length = k ∧ y = (l.map (c.pCurvature p)).prod m} := by
  apply le_antisymm
  · induction k with
    | zero =>
      intro m _
      exact Submodule.subset_span ⟨[], m, rfl, by simp⟩
    | succ k ih =>
      rw [pCurvatureFiltration_succ, iSup_le_iff]
      intro D
      refine le_trans (Submodule.map_mono ih) ?_
      rw [Submodule.map_span_le]
      rintro _ ⟨l, m, hl, rfl⟩
      refine Submodule.subset_span ⟨D :: l, m, by simp [hl], ?_⟩
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
  · rw [Submodule.span_le]
    rintro _ ⟨l, m, hl, rfl⟩
    rw [← hl]
    exact c.prod_pCurvature_mem_pCurvatureFiltration p l m

/-- `pCurvatureFiltration p ν = ⊥` if and only if `c` has nilpotent `p`-curvature of exponent
`≤ ν`. -/
theorem pCurvatureFiltration_eq_bot_iff (ν : ℕ) :
    c.pCurvatureFiltration p ν = ⊥ ↔ c.IsNilpotentPCurvature p ν := by
  rw [pCurvatureFiltration_eq_span, eq_bot_iff, Submodule.span_le, isNilpotentPCurvature_iff]
  constructor
  · intro h l hl
    ext m
    exact h ⟨l, m, hl, rfl⟩
  · rintro h _ ⟨l, m, hl, rfl⟩
    simp [h l hl]

/-- For a flat connection over an algebra whose Kähler differentials admit a finite basis of exact
differentials, every step of `pCurvatureFiltration` is **horizontal** (stable under all covariant
derivatives `c.evalDerivation E`). -/
theorem evalDerivation_mem_pCurvatureFiltration {ι : Type*} [Finite ι]
    {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    (hc : c.IsFlat) (i : ℕ) (E : Derivation R A A) {m : M}
    (hm : m ∈ c.pCurvatureFiltration p i) :
    c.evalDerivation E m ∈ c.pCurvatureFiltration p i := by
  induction i generalizing m with
  | zero => exact Submodule.mem_top
  | succ i ih =>
    rw [pCurvatureFiltration_succ] at hm ⊢
    refine Submodule.iSup_induction (p := fun D : Derivation R A A ↦
      (c.pCurvatureFiltration p i).map (c.pCurvature p D)) (motive := fun x ↦
        c.evalDerivation E x ∈ ⨆ D : Derivation R A A,
          (c.pCurvatureFiltration p i).map (c.pCurvature p D)) hm
      (fun D y hy ↦ ?_) (by simp) (fun x y ihx ihy ↦ ?_)
    · rcases hy with ⟨z, hz, rfl⟩
      have hcomm := hc.commute_evalDerivation_pCurvature hs p D E
      have heq : c.evalDerivation E (c.pCurvature p D z) =
          c.pCurvature p D (c.evalDerivation E z) := by
        simpa only [mul_apply_eq_comp, LinearMap.restrictScalars_apply] using
          LinearMap.congr_fun hcomm.eq z
      rw [heq]
      exact c.map_pCurvature_le_pCurvatureFiltration_succ p i D (Submodule.mem_map_of_mem (ih hz))
    · rw [map_add]
      exact Submodule.add_mem _ ihx ihy

/-- **Katz's characterization of nilpotent connections** ([Kat70, Proposition 5.7]): for a flat
connection over an algebra with a finite basis of exact differentials, `c` has nilpotent
`p`-curvature of exponent `≤ ν` if and only if `M` admits a finite decreasing horizontal filtration
`F` with `F 0 = ⊤`, `F ν = ⊥`, and `(F i).map (c.pCurvature p D) ≤ F (i + 1)` for all `i < ν` and
all `D`. -/
theorem isNilpotentPCurvature_iff_exists_horizontal_filtration {ι : Type*} [Finite ι]
    {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    (hc : c.IsFlat) (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔
      ∃ F : ℕ → Submodule A M,
        Antitone F ∧ F 0 = ⊤ ∧ F ν = ⊥ ∧
        (∀ i (E : Derivation R A A) m, m ∈ F i → c.evalDerivation E m ∈ F i) ∧
        (∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) := by
  constructor
  · intro hnilp
    refine ⟨c.pCurvatureFiltration p, c.pCurvatureFiltration_antitone p,
      c.pCurvatureFiltration_zero p, (c.pCurvatureFiltration_eq_bot_iff p ν).mpr hnilp,
      fun i E m hm ↦ c.evalDerivation_mem_pCurvatureFiltration p hs hc i E hm,
      fun i _ D ↦ c.map_pCurvature_le_pCurvatureFiltration_succ p i D⟩
  · rintro ⟨F, _, h0, hν, _, hshift⟩
    exact isNilpotentPCurvature_of_filtration c p F h0 hν hshift

end Nilpotent

end TauCeti.ModuleConnection
