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

* `TauCeti.ModuleConnection.isNilpotentPCurvature_zero_iff`: `IsNilpotentPCurvature p 0` holds iff
  `M` is subsingleton.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_one_iff`: `IsNilpotentPCurvature p 1` holds iff
  `c.pCurvature p D = 0` for every `D`.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.mono`: monotonicity in the exponent `ν`.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_injective`,
  `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_surjective`: closure under
  horizontal subobjects and quotients.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_of_filtration`: a decreasing filtration of length
  `ν` whose graded pieces have vanishing `p`-curvature implies `IsNilpotentPCurvature p ν`.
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

/-- Nilpotence of exponent `0` holds if and only if the underlying module is trivial
(`Subsingleton M`). -/
theorem isNilpotentPCurvature_zero_iff :
    c.IsNilpotentPCurvature p 0 ↔ Subsingleton M := by
  constructor
  · intro h
    have h1 : (1 : Module.End A M) = 0 := by
      simpa using h [] rfl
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
    simpa using h [D] rfl
  · intro h l hl
    rcases List.length_eq_one_iff.mp hl with ⟨D, rfl⟩
    simp [h D]

variable {c p}

/-- Nilpotence of `p`-curvature is monotone in the exponent `ν`. -/
theorem IsNilpotentPCurvature.mono {ν₁ ν₂ : ℕ} (h : ν₁ ≤ ν₂)
    (hc : c.IsNilpotentPCurvature p ν₁) : c.IsNilpotentPCurvature p ν₂ := by
  intro l hl
  have hsplit : l = l.take ν₁ ++ l.drop ν₁ := (List.take_append_drop ν₁ l).symm
  rw [hsplit, List.map_append, List.prod_append, hc (l.take ν₁) (by simp [hl, h]), zero_mul]

/-- If `f : M →ₗ[A] N` is an injective horizontal map and `c'` is nilpotent of exponent `≤ ν`,
then `c` is nilpotent of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.of_horizontal_injective
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hinj : Function.Injective f) {ν : ℕ}
    (hc' : c'.IsNilpotentPCurvature p ν) : c.IsNilpotentPCurvature p ν := by
  have hcomm : ∀ (l : List (Derivation R A A)) (m : M),
      f ((l.map (c.pCurvature p)).prod m) = (l.map (c'.pCurvature p)).prod (f m) := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons D l ih =>
      intro m
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← hf.pCurvature p D, ih]
  intro l hl
  ext m
  apply hinj
  rw [LinearMap.zero_apply, map_zero, hcomm l m, hc' l hl, LinearMap.zero_apply]

/-- If `f : M →ₗ[A] N` is a surjective horizontal map and `c` is nilpotent of exponent `≤ ν`,
then `c'` is nilpotent of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.of_horizontal_surjective
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hsurj : Function.Surjective f) {ν : ℕ}
    (hc : c.IsNilpotentPCurvature p ν) : c'.IsNilpotentPCurvature p ν := by
  have hcomm : ∀ (l : List (Derivation R A A)) (m : M),
      (l.map (c'.pCurvature p)).prod (f m) = f ((l.map (c.pCurvature p)).prod m) := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons D l ih =>
      intro m
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hf.pCurvature p D]
  intro l hl
  ext n
  rcases hsurj n with ⟨m, rfl⟩
  rw [hcomm l m, hc l hl, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- **Filtration shift implies nilpotence** ([Kat70, Corollary 5.5], [Kat72, (3.1.2)–(3.1.3)]):
if `F : ℕ → Submodule A M` satisfies `F 0 = ⊤`, `F ν = ⊥`, and every `p`-curvature operator
shifts `F i` into `F (i + 1)` for `i < ν`, then `c` has nilpotent `p`-curvature of
exponent `≤ ν`. -/
theorem isNilpotentPCurvature_of_filtration (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p : ℕ) [ExpChar A p] {ν : ℕ} (F : ℕ → Submodule A M) (h0 : F 0 = ⊤) (hν : F ν = ⊥)
    (hshift : ∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) :
    c.IsNilpotentPCurvature p ν := by
  have hstep : ∀ (l : List (Derivation R A A)) (i : ℕ), i + l.length ≤ ν →
      ∀ m ∈ F i, (l.map (c.pCurvature p)).prod m ∈ F (i + l.length) := by
    intro l
    induction l with
    | nil =>
      intro i _ m hm
      simpa using hm
    | cons D l ih =>
      intro i hi m hm
      have hlen : (D :: l).length = l.length + 1 := rfl
      have hi1 : i + l.length < ν := by omega
      have hmid : (l.map (c.pCurvature p)).prod m ∈ F (i + l.length) :=
        ih i (le_of_lt hi1) m hm
      have hres := hshift (i + l.length) hi1 D (Submodule.mem_map_of_mem hmid)
      simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, hlen, add_assoc] using hres
  intro l hl
  ext m
  have hm0 : m ∈ F 0 := by rw [h0]; trivial
  have hmν := hstep l 0 (by omega) m hm0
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
  induction l with
  | nil => simp
  | cons D l ih =>
    have hmem : (c.pCurvature p D) ((l.map (c.pCurvature p)).prod m) ∈
        c.pCurvatureFiltration p (l.length + 1) :=
      c.map_pCurvature_le_pCurvatureFiltration_succ p l.length D (Submodule.mem_map_of_mem ih)
    simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.length_cons] using hmem

/-- `pCurvatureFiltration p ν = ⊥` if and only if `c` has nilpotent `p`-curvature of exponent
`≤ ν`. -/
theorem pCurvatureFiltration_eq_bot_iff (ν : ℕ) :
    c.pCurvatureFiltration p ν = ⊥ ↔ c.IsNilpotentPCurvature p ν := by
  constructor
  · intro hbot
    exact isNilpotentPCurvature_of_filtration c p (c.pCurvatureFiltration p)
      (c.pCurvatureFiltration_zero p) hbot
      (fun i _ D ↦ c.map_pCurvature_le_pCurvatureFiltration_succ p i D)
  · intro hnilp
    have hle : ∀ k : ℕ, c.pCurvatureFiltration p k ≤
        Submodule.span A {y : M | ∃ (l : List (Derivation R A A)) (m : M),
          l.length = k ∧ y = (l.map (c.pCurvature p)).prod m} := by
      intro k
      induction k with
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
    rw [eq_bot_iff]
    refine le_trans (hle ν) ?_
    rw [Submodule.span_le]
    rintro _ ⟨l, m, hl, rfl⟩
    simp [hnilp l hl]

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
