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
`IsFlat.isNilpotentPCurvature_iff_exists_horizontal_filtration`.

This file develops the basic API for `IsNilpotentPCurvature` and constructs the canonical
decreasing `p`-curvature filtration `pCurvatureFiltration c p : ℕ → Submodule A M`, given by
`F^0 = ⊤` and `F^{i+1} = ⨆ D, (F^i).map (c.pCurvature p D)`. It is `Module.End.wordRange` for the
family `c.pCurvature p`, so its minimality and its description as a span are
`Module.End.wordRange_le` and `Module.End.wordRange_eq_span`.

## Main definitions

* `TauCeti.ModuleConnection.IsNilpotentPCurvature`: `Module.End.wordKer (c.pCurvature p) ν = ⊤`
  (equivalently, vanishing of all `ν`-fold products of `p`-curvature endomorphisms).
* `TauCeti.ModuleConnection.pCurvatureFiltration`: the canonical decreasing filtration by iterated
  `p`-curvature images.

## Main results

* `TauCeti.ModuleConnection.isNilpotentPCurvature_def`,
  `TauCeti.ModuleConnection.isNilpotentPCurvature_iff`,
  `TauCeti.ModuleConnection.IsNilpotentPCurvature.prod_eq_zero`: definition restatement, unfolding,
  and elimination lemmas
  for `IsNilpotentPCurvature`.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_zero_iff`: `IsNilpotentPCurvature p 0` holds iff
  `M` is subsingleton.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_one_iff`: `IsNilpotentPCurvature p 1` holds iff
  `c.pCurvature p D = 0` for every `D`.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.mono`: monotonicity in the exponent `ν`.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_injective`,
  `TauCeti.ModuleConnection.IsNilpotentPCurvature.of_horizontal_surjective`: closure under
  horizontal subobjects and quotients.
* `TauCeti.ModuleConnection.isNilpotentPCurvature_of_filtration`: a filtration with `F 0 = ⊤` and
  `F ν = ⊥` that every `p`-curvature operator shifts down one step implies
  `IsNilpotentPCurvature p ν`.
* `TauCeti.ModuleConnection.pCurvatureFiltration_eq_bot_iff`: `F^ν = ⊥ ↔ IsNilpotentPCurvature p ν`.
* `TauCeti.ModuleConnection.IsFlat.evalDerivation_mem_pCurvatureFiltration`: for any flat
  connection, every `F^i` is horizontal.
* `TauCeti.ModuleConnection.IsFlat.isNilpotentPCurvature_iff_exists_horizontal_filtration`: Katz's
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
`IsFlat.isNilpotentPCurvature_iff_exists_horizontal_filtration`. -/
def IsNilpotentPCurvature (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (p ν : ℕ) [ExpChar A p] : Prop :=
  Module.End.wordKer (c.pCurvature p) ν = ⊤

variable (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]

/-- Restatement of `IsNilpotentPCurvature` in terms of `Module.End.wordKer`. -/
theorem isNilpotentPCurvature_def (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔ Module.End.wordKer (c.pCurvature p) ν = ⊤ :=
  (Iff.rfl)

/-- Characterization of `IsNilpotentPCurvature` by vanishing of `ν`-fold products of
`p`-curvature endomorphisms. -/
theorem isNilpotentPCurvature_iff (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔
      ∀ l : List (Derivation R A A), l.length = ν → (l.map (c.pCurvature p)).prod = 0 := by
  rw [isNilpotentPCurvature_def, Submodule.eq_top_iff']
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
  rw [isNilpotentPCurvature_def, Module.End.wordKer_zero, eq_comm, Submodule.eq_bot_iff]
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
  rw [isNilpotentPCurvature_def, ← Module.End.comap_wordKer_of_injective hg hinj,
    (c'.isNilpotentPCurvature_def p ν).mp hc',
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
`F^{i+1} = ⨆ D, (F^i).map (c.pCurvature p D)`. It is the filtration `Module.End.wordRange` of the
family of all `p`-curvature operators. -/
noncomputable def pCurvatureFiltration : ℕ → Submodule A M :=
  Module.End.wordRange (c.pCurvature p)

/-- The `p`-curvature filtration is `Module.End.wordRange` for the family of all `p`-curvature
operators. -/
theorem pCurvatureFiltration_def :
    c.pCurvatureFiltration p = Module.End.wordRange (c.pCurvature p) := (rfl)

/-- The zeroth step of `pCurvatureFiltration` is `⊤`. -/
@[simp]
theorem pCurvatureFiltration_zero : c.pCurvatureFiltration p 0 = ⊤ := by
  rw [pCurvatureFiltration_def, Module.End.wordRange_zero]

/-- Recursive formula for `pCurvatureFiltration (i + 1)`. -/
theorem pCurvatureFiltration_succ (i : ℕ) :
    c.pCurvatureFiltration p (i + 1) =
      ⨆ D : Derivation R A A, (c.pCurvatureFiltration p i).map (c.pCurvature p D) := by
  rw [pCurvatureFiltration_def, Module.End.wordRange_succ]

/-- `pCurvatureFiltration p ν = ⊥` if and only if `c` has nilpotent `p`-curvature of exponent
`≤ ν`. -/
theorem pCurvatureFiltration_eq_bot_iff (ν : ℕ) :
    c.pCurvatureFiltration p ν = ⊥ ↔ c.IsNilpotentPCurvature p ν :=
  Module.End.wordRange_eq_bot_iff _ ν

/-- **Filtration shift implies nilpotence** ([Kat70, Corollary 5.5], [Kat72, (3.1.2)–(3.1.3)]):
if `F : ℕ → Submodule A M` satisfies `F 0 = ⊤`, `F ν = ⊥`, and every `p`-curvature operator
shifts `F i` into `F (i + 1)` for `i < ν`, then `c` has nilpotent `p`-curvature of
exponent `≤ ν`. -/
theorem isNilpotentPCurvature_of_filtration {ν : ℕ} (F : ℕ → Submodule A M) (h0 : F 0 = ⊤)
    (hν : F ν = ⊥)
    (hshift : ∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) :
    c.IsNilpotentPCurvature p ν := by
  rw [← pCurvatureFiltration_eq_bot_iff, eq_bot_iff, ← hν]
  exact Module.End.wordRange_le h0 hshift le_rfl

variable {c} in
/-- For any flat connection, every step of `pCurvatureFiltration` is **horizontal** (stable under
all covariant derivatives `c.evalDerivation E`). -/
theorem IsFlat.evalDerivation_mem_pCurvatureFiltration (hc : c.IsFlat) (i : ℕ)
    (E : Derivation R A A) {m : M} (hm : m ∈ c.pCurvatureFiltration p i) :
    c.evalDerivation E m ∈ c.pCurvatureFiltration p i :=
  Module.End.map_mem_wordRange (g := (c.evalDerivation E).toAddMonoidHom)
    (fun D z ↦ by
      simpa only [mul_apply_eq_comp, LinearMap.restrictScalars_apply,
        LinearMap.toAddMonoidHom_coe] using
        LinearMap.congr_fun (hc.commute_evalDerivation_pCurvature p D E).eq z) hm

variable {c} in
/-- **Katz's characterization of nilpotent connections** ([Kat70, Proposition 5.7]): for any flat
connection `c`, `c` has nilpotent `p`-curvature of exponent `≤ ν` if and only if `M` admits a
finite decreasing horizontal filtration `F` with `F 0 = ⊤`, `F ν = ⊥`, and
`(F i).map (c.pCurvature p D) ≤ F (i + 1)` for all `i < ν` and all `D`. -/
theorem IsFlat.isNilpotentPCurvature_iff_exists_horizontal_filtration (hc : c.IsFlat) (ν : ℕ) :
    c.IsNilpotentPCurvature p ν ↔
      ∃ F : ℕ → Submodule A M,
        Antitone F ∧ F 0 = ⊤ ∧ F ν = ⊥ ∧
        (∀ i (E : Derivation R A A) m, m ∈ F i → c.evalDerivation E m ∈ F i) ∧
        (∀ i < ν, ∀ D : Derivation R A A, (F i).map (c.pCurvature p D) ≤ F (i + 1)) := by
  constructor
  · intro hnilp
    refine ⟨c.pCurvatureFiltration p, Module.End.antitone_wordRange _,
      c.pCurvatureFiltration_zero p, (c.pCurvatureFiltration_eq_bot_iff p ν).mpr hnilp,
      fun i E m hm ↦ hc.evalDerivation_mem_pCurvatureFiltration p i E hm,
      fun i _ D ↦ Module.End.map_wordRange_le_succ (c.pCurvature p) i D⟩
  · rintro ⟨F, _, h0, hν, _, hshift⟩
    exact isNilpotentPCurvature_of_filtration c p F h0 hν hshift

end Nilpotent

/-- Any connection whose horizontal sections span `M` has nilpotent `p`-curvature of exponent
`≤ 1`. -/
theorem IsNilpotentPCurvature.of_span_eq_top {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {c : ModuleConnection (KaehlerDifferential.D R A) M} {p : ℕ} [ExpChar A p]
    (h : Submodule.span A {m : M | c m = 0} = ⊤) : c.IsNilpotentPCurvature p 1 :=
  (c.isNilpotentPCurvature_one_iff p).mpr fun D ↦ pCurvature_eq_zero_of_span_eq_top c p D h

/-- The canonical connection on `A` itself (`(KaehlerDifferential.D R A).moduleConnection`) has
nilpotent `p`-curvature of exponent `≤ 1`. -/
theorem isNilpotentPCurvature_moduleConnection {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (p : ℕ) [ExpChar A p] :
    (KaehlerDifferential.D R A).moduleConnection.IsNilpotentPCurvature p 1 :=
  (isNilpotentPCurvature_one_iff _ p).mpr fun D ↦ pCurvature_moduleConnection p D

end TauCeti.ModuleConnection
