/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.RingTheory.Derivation.PCurvature.Flat

/-!
# Nilpotent `p`-curvature connections and the canonical `p`-curvature filtration

This file defines nilpotent `p`-curvature of exponent `≤ ν` (`c.IsNilpotentPCurvature p ν`) for a
connection `c : ModuleConnection (KaehlerDifferential.D R A) M` in exponential characteristic `p`
via `Module.End.wordKer (c.pCurvature p) ν = ⊤`, equivalently vanishing of every `ν`-fold
composition `ψ(D₁) ∘ ⋯ ∘ ψ(D_ν)` of its `p`-curvature endomorphisms ([Kat70, Proposition 5.7];
see also [Kat72, (3.1.2)–(3.1.3)]). For any flat connection (with no coordinate or basis
assumption), Katz's filtration definition ([Kat70, Definition 5.6]) is recovered by
`isNilpotentPCurvature_iff_exists_horizontal_filtration`.

This file develops the basic API for `IsNilpotentPCurvature` and constructs the canonical
decreasing `p`-curvature filtration `pCurvatureFiltration c p : ℕ → Submodule A M`, defined by
`F^0 = ⊤` and `F^{i+1} = ⨆ D, (F^i).map (c.pCurvature p D)`.

## Main definitions

* `TauCeti.ModuleConnection.IsNilpotentPCurvature`: `Module.End.wordKer (c.pCurvature p) ν = ⊤`
  (equivalently, vanishing of all `ν`-fold products of `p`-curvature endomorphisms).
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
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_injective`,
  `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_surjective`: closure under
  horizontal subobjects and quotients.
* `TauCeti.ModuleConnection.pCurvatureFiltration_le`: minimality of `pCurvatureFiltration` among
  filtrations starting at `⊤` and shifted by every `p`-curvature operator.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_of_filtration`: a filtration with `F 0 = ⊤` and
  `F ν = ⊥` that every `p`-curvature operator shifts down one step implies
  `IsNilpotentPCurvature p ν`.
* `TauCeti.ModuleConnection.pCurvatureFiltration_eq_span`: span characterization of
  `pCurvatureFiltration c p k`.
* `TauCeti.ModuleConnection.pCurvatureFiltration_eq_bot_iff`: `F^ν = ⊥ ↔ IsNilpotentPCurvature p ν`.
* `TauCeti.ModuleConnection.evalDerivation_mem_pCurvatureFiltration`: for any flat connection,
  every `F^i` is horizontal.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_iff_exists_horizontal_filtration`: Katz's
  characterization of nilpotent flat connections by finite horizontal filtrations with vanishing
  graded `p`-curvature ([Kat70, Proposition 5.7]).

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

/-- A connection `c` has **nilpotent `p`-curvature of exponent `≤ ν`** if
`Module.End.wordKer (c.pCurvature p) ν = ⊤`, equivalently every `ν`-fold product of `p`-curvature
endomorphisms `c.pCurvature p D` vanishes in `Module.End A M`. This takes Katz's product
characterization ([Kat70, Proposition 5.7]) as the definition; for any flat connection, the
horizontal-filtration definition of [Kat70, Definition 5.6] is recovered by
`isNilpotentPCurvature_iff_exists_horizontal_filtration`. -/
def IsNilpotentPCurvature (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p ν : ℕ) [ExpChar A p] : Prop :=
  Module.End.wordKer (c.pCurvature p) ν = ⊤

variable (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

/-- Characterization of `IsNilpotentPCurvature` by vanishing of `ν`-fold products of
`p`-curvature endomorphisms. -/
theorem isNilpotentPCurvature_iff (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔
      ∀ l : List (Derivation R A A), l.length = ν → (l.map (c.pCurvature p)).prod = 0 := by
  rw [IsNilpotentPCurvature, Submodule.eq_top_iff']
  simp only [Module.End.mem_wordKer_iff, LinearMap.ext_iff, LinearMap.zero_apply]
  exact ⟨fun h l hl m ↦ h m l hl, fun h m l hl ↦ h l hl m⟩

/-- Elimination lemma for `IsNilpotentPCurvature`: every `ν`-fold product of `p`-curvature
endomorphisms vanishes. -/
theorem IsNilpotentPCurvature.prod_eq_zero {c : ModuleConnection (KaehlerDifferential.D R A) M}
    {p ν : ℕ} [ExpChar A p] (hc : c.IsNilpotentPCurvature p ν)
    {l : List (Derivation R A A)} (hl : l.length = ν) :
    (l.map (c.pCurvature p)).prod = 0 :=
  (c.isNilpotentPCurvature_iff p ν).mp hc l hl

/-- Nilpotence of exponent `0` holds if and only if the underlying module is trivial
(`Subsingleton M`). -/
@[simp]
theorem isNilpotentPCurvature_zero_iff :
    c.IsNilpotentPCurvature p 0 ↔ Subsingleton M := by
  rw [IsNilpotentPCurvature, Module.End.wordKer_zero, eq_comm, Submodule.eq_bot_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ by rw [h x trivial, h y trivial]⟩, fun _ x _ ↦ Subsingleton.elim x 0⟩

/-- Nilpotence of exponent `1` holds if and only if the `p`-curvature vanishes identically. -/
@[simp]
theorem isNilpotentPCurvature_one_iff :
    c.IsNilpotentPCurvature p 1 ↔ ∀ D : Derivation R A A, c.pCurvature p D = 0 := by
  rw [isNilpotentPCurvature_iff]
  constructor
  · intro h D
    simpa using h [D] rfl
  · intro h l hl
    rcases List.length_eq_one_iff.mp hl with ⟨D, rfl⟩
    simp [h D]

variable {c p}

/-- Nilpotence of `p`-curvature is monotone in the exponent `ν`. -/
theorem IsNilpotentPCurvature.mono {ν₁ ν₂ : ℕ} (h : ν₁ ≤ ν₂)
    (hc : c.IsNilpotentPCurvature p ν₁) : c.IsNilpotentPCurvature p ν₂ :=
  top_le_iff.mp (hc.ge.trans (Module.End.monotone_wordKer _ h))

/-- If `f : M →ₗ[A] N` is an injective horizontal map and `c'` is nilpotent of exponent `≤ ν`,
then `c` is nilpotent of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.of_horizontal_injective
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hinj : Function.Injective f) {ν : ℕ}
    (hc' : c'.IsNilpotentPCurvature p ν) : c.IsNilpotentPCurvature p ν := by
  have hg : ∀ D, f ∘ₗ c.pCurvature p D = c'.pCurvature p D ∘ₗ f :=
    fun D ↦ LinearMap.ext fun m ↦ (hf.pCurvature p D m).symm
  rw [IsNilpotentPCurvature, ← Module.End.comap_wordKer_of_injective hg hinj, hc',
    Submodule.comap_top]

/-- If `f : M →ₗ[A] N` is a surjective horizontal map and `c` is nilpotent of exponent `≤ ν`,
then `c'` is nilpotent of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.of_horizontal_surjective
    {c' : ModuleConnection (KaehlerDifferential.D R A) N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (hsurj : Function.Surjective f) {ν : ℕ}
    (hc : c.IsNilpotentPCurvature p ν) : c'.IsNilpotentPCurvature p ν := by
  have hg : ∀ D, f ∘ₗ c.pCurvature p D = c'.pCurvature p D ∘ₗ f :=
    fun D ↦ LinearMap.ext fun m ↦ (hf.pCurvature p D m).symm
  have hle := Module.End.map_wordKer_le hg ν
  rw [hc, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj] at hle
  exact top_le_iff.mp hle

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

/-- `pCurvatureFiltration` is the smallest filtration starting at `⊤` that every `p`-curvature
operator shifts by one step. -/
theorem pCurvatureFiltration_le {ν : ℕ} (F : ℕ → Submodule A M) (h0 : F 0 = ⊤)
    (hshift : ∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) :
    ∀ i ≤ ν, c.pCurvatureFiltration p i ≤ F i := by
  intro i hi
  induction i with
  | zero => rw [pCurvatureFiltration_zero, h0]
  | succ i ih =>
    rw [pCurvatureFiltration_succ]
    exact iSup_le fun D ↦ (Submodule.map_mono (ih (by omega))).trans (hshift i (by omega) D)

/-- Membership of iterated `p`-curvature products in `pCurvatureFiltration`. -/
theorem prod_pCurvature_mem_pCurvatureFiltration (l : List (Derivation R A A)) (m : M) :
    (l.map (c.pCurvature p)).prod m ∈ c.pCurvatureFiltration p l.length := by
  induction l with
  | nil => simp
  | cons D l ih =>
    simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.length_cons] using
      c.map_pCurvature_le_pCurvatureFiltration_succ p l.length D (Submodule.mem_map_of_mem ih)

/-- Span characterization of `pCurvatureFiltration c p k`: it is the `A`-submodule spanned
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
    simpa using h ⟨l, m, hl, rfl⟩
  · rintro h _ ⟨l, m, hl, rfl⟩
    simp [h l hl]

/-- **Filtration shift implies nilpotence** ([Kat70, Corollary 5.5], [Kat72, (3.1.2)–(3.1.3)]):
if `F : ℕ → Submodule A M` satisfies `F 0 = ⊤`, `F ν = ⊥`, and every `p`-curvature operator
shifts `F i` into `F (i + 1)` for `i < ν`, then `c` has nilpotent `p`-curvature of
exponent `≤ ν`. -/
theorem isNilpotentPCurvature_of_filtration {ν : ℕ} (F : ℕ → Submodule A M) (h0 : F 0 = ⊤)
    (hν : F ν = ⊥)
    (hshift : ∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) :
    c.IsNilpotentPCurvature p ν := by
  rw [← pCurvatureFiltration_eq_bot_iff, eq_bot_iff, ← hν]
  exact c.pCurvatureFiltration_le p F h0 hshift ν le_rfl

/-- For any flat connection, every step of `pCurvatureFiltration` is **horizontal** (stable under
all covariant derivatives `c.evalDerivation E`). -/
theorem evalDerivation_mem_pCurvatureFiltration (hc : c.IsFlat) (i : ℕ) (E : Derivation R A A)
    {m : M} (hm : m ∈ c.pCurvatureFiltration p i) :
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
      have hcomm := hc.commute_evalDerivation_pCurvature (p := p) D E
      have heq : c.evalDerivation E (c.pCurvature p D z) =
          c.pCurvature p D (c.evalDerivation E z) := by
        simpa only [mul_apply_eq_comp, LinearMap.restrictScalars_apply] using
          LinearMap.congr_fun hcomm.eq z
      rw [heq]
      exact c.map_pCurvature_le_pCurvatureFiltration_succ p i D (Submodule.mem_map_of_mem (ih hz))
    · rw [map_add]
      exact Submodule.add_mem _ ihx ihy

/-- **Katz's characterization of nilpotent connections** ([Kat70, Proposition 5.7]): for any flat
connection `c`, `c` has nilpotent `p`-curvature of exponent `≤ ν` if and only if `M` admits a
finite decreasing horizontal filtration `F` with `F 0 = ⊤`, `F ν = ⊥`, and
`(F i).map (c.pCurvature p D) ≤ F (i + 1)` for all `i < ν` and all `D`. -/
theorem isNilpotentPCurvature_iff_exists_horizontal_filtration (hc : c.IsFlat) (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔
      ∃ F : ℕ → Submodule A M,
        Antitone F ∧ F 0 = ⊤ ∧ F ν = ⊥ ∧
        (∀ i (E : Derivation R A A) m, m ∈ F i → c.evalDerivation E m ∈ F i) ∧
        (∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) := by
  constructor
  · intro hnilp
    refine ⟨c.pCurvatureFiltration p, c.pCurvatureFiltration_antitone p,
      c.pCurvatureFiltration_zero p, (c.pCurvatureFiltration_eq_bot_iff p ν).mpr hnilp,
      fun i E m hm ↦ c.evalDerivation_mem_pCurvatureFiltration p hc i E hm,
      fun i _ D ↦ c.map_pCurvature_le_pCurvatureFiltration_succ p i D⟩
  · rintro ⟨F, _, h0, hν, _, hshift⟩
    exact isNilpotentPCurvature_of_filtration c p F h0 hν hshift

end Nilpotent

end TauCeti.ModuleConnection
