/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Semisimplifications that are sums of two linear characters

Let `ρ` be a finite-dimensional representation of a monoid `G` over a field `k`. When `ρ` is an
extension of the line of a linear character `χ₂` by the line of a linear character `χ₁`, its
semisimplification is the sum `χ₁ ⊕ χ₂` of the two lines. For a two-dimensional `ρ` this is the
situation of a `G`-stable line on which `G` acts through `χ₁` with quotient `χ₂`, the shape of the
restriction of an ordinary two-dimensional Galois representation to a decomposition group.

The pair `{χ₁, χ₂}`, the Jordan–Hölder characters of `ρ`, is determined by `ρ`: two sums of two
lines with equivalent semisimplifications have the same characters up to order. An irreducible
representation has no semisimplification of this form, since it is its own semisimplification and
a sum of two lines has the first line as a proper nonzero subrepresentation.

## Main results

* `Representation.nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_exact`: an
  extension of `χ₂` by `χ₁` has semisimplification `χ₁ ⊕ χ₂`.
* `Representation.nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_finrank_eq_two`:
  the same for a two-dimensional representation with a stable line of weight `χ₁` on whose
  quotient `G` acts through `χ₂`.
* `Representation.nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff`: the Jordan–Hölder
  characters are unique up to order.
* `nonempty_semisimplification_prod_ofLinearCharacter_equiv_prod_ofLinearCharacter_iff`:
  the semisimplification of `χ₁ ⊕ χ₂` is `ψ₁ ⊕ ψ₂` exactly when the pairs agree up to order.
* `Representation.isEmpty_equiv_semisimplification_prod_ofLinearCharacter_of_isIrreducible`: an
  irreducible representation is not a sum of two lines up to semisimplification.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {ρ : Representation k G V} {χ₁ χ₂ ψ₁ ψ₂ : G →* kˣ}

/-- **The semisimplification of an extension of two lines.** If `ρ` is an extension of the line
of `χ₂` by the line of `χ₁`, that is, there is a short exact sequence `0 → χ₁ → ρ → χ₂ → 0` of
representations, then the semisimplification of `ρ` is the sum `χ₁ ⊕ χ₂`. -/
theorem nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_exact
    (f : IntertwiningMap (ofLinearCharacter χ₁) ρ) (g : IntertwiningMap ρ (ofLinearCharacter χ₂))
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Nonempty (ρ.semisimplification.Equiv ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂))) :=
  let ⟨e⟩ := nonempty_equiv_semisimplification_prod_of_exact f g hf hg hfg
  let ⟨e₁⟩ := nonempty_equiv_semisimplification_of_isIrreducible (ρ := ofLinearCharacter χ₁)
  let ⟨e₂⟩ := nonempty_equiv_semisimplification_of_isIrreducible (ρ := ofLinearCharacter χ₂)
  ⟨e.trans (e₁.prodCongr e₂)⟩

/-- **The semisimplification of a two-dimensional representation with a stable line.** If `ρ` is
two-dimensional and has a nonzero vector `v` of weight `χ₁` such that `G` acts on the quotient by
the line through `v` through `χ₂`, that is `ρ g x - χ₂ g • x` lies on the line for all `g` and
`x`, then the semisimplification of `ρ` is `χ₁ ⊕ χ₂`. -/
theorem nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_finrank_eq_two
    (hV : finrank k V = 2) {v : V} (hv : v ≠ 0)
    (hv₁ : v ∈ ρ.weightSpace ((Units.coeHom k).comp χ₁))
    (h₂ : ∀ g x, ρ g x - (χ₂ g : k) • x ∈ k ∙ v) :
    Nonempty (ρ.semisimplification.Equiv ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂))) := by
  -- The stable line through `v`, on which `G` acts through `χ₁`.
  let W := lineSubrepresentation ρ v fun g ↦ ⟨χ₁ g, mem_weightSpace.mp hv₁ g⟩
  have hW : W.toSubmodule = k ∙ v := toSubmodule_lineSubrepresentation ..
  have hW₁ : finrank k W.toSubmodule = 1 := by rw [hW, finrank_span_singleton hv]
  have hW₂ : finrank k (V ⧸ W.toSubmodule) = 1 := by
    have := W.toSubmodule.finrank_quotient_add_finrank
    omega
  have hirr₁ := isIrreducible_of_finrank_eq_one W.toRepresentation hW₁
  have hirr₂ := isIrreducible_of_finrank_eq_one W.quotient hW₂
  obtain ⟨e₁⟩ := (hirr₁.nonempty_equiv_ofLinearCharacter_iff χ₁).mpr fun g ↦ by
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hW ▸ hx)
    simp [mem_weightSpace.mp hv₁ g, smul_comm c]
  -- `G` acts on the quotient by that line through `χ₂`.
  obtain ⟨e₂⟩ := (hirr₂.nonempty_equiv_ofLinearCharacter_iff χ₂).mpr fun g ↦ by
    ext x
    have h := (Submodule.Quotient.eq W.toSubmodule).mpr (hW ▸ h₂ g x)
    have hq := W.mkQ.isIntertwining _ _ g x
    rw [Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply] at hq
    simpa [← hq] using h
  obtain ⟨e⟩ := W.nonempty_equiv_semisimplification_prod_quotient
  obtain ⟨e₁'⟩ := nonempty_equiv_semisimplification_of_isIrreducible (ρ := W.toRepresentation)
  obtain ⟨e₂'⟩ := nonempty_equiv_semisimplification_of_isIrreducible (ρ := W.quotient)
  exact ⟨e.trans ((e₁'.trans e₁).prodCongr (e₂'.trans e₂))⟩

/-- **The Jordan–Hölder characters are unique up to order.** If the semisimplification of `ρ` is
`χ₁ ⊕ χ₂`, then it is `ψ₁ ⊕ ψ₂` exactly when the pairs `(χ₁, χ₂)` and `(ψ₁, ψ₂)` agree up to
order. -/
theorem nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff
    (h : Nonempty (ρ.semisimplification.Equiv
      ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)))) :
    Nonempty (ρ.semisimplification.Equiv ((ofLinearCharacter ψ₁).prod (ofLinearCharacter ψ₂))) ↔
      χ₁ = ψ₁ ∧ χ₂ = ψ₂ ∨ χ₁ = ψ₂ ∧ χ₂ = ψ₁ := by
  obtain ⟨e⟩ := h
  rw [← nonempty_equiv_prod_ofLinearCharacter_iff]
  exact ⟨fun ⟨e'⟩ ↦ ⟨e.symm.trans e'⟩, fun ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

/-- The semisimplification of the sum of the lines of `χ₁` and `χ₂` is the sum of the lines of
`ψ₁` and `ψ₂` exactly when the pairs `(χ₁, χ₂)` and `(ψ₁, ψ₂)` agree up to order. -/
@[simp]
theorem nonempty_semisimplification_prod_ofLinearCharacter_equiv_prod_ofLinearCharacter_iff :
    Nonempty (((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).semisimplification.Equiv
        ((ofLinearCharacter ψ₁).prod (ofLinearCharacter ψ₂))) ↔
      χ₁ = ψ₁ ∧ χ₂ = ψ₂ ∨ χ₁ = ψ₂ ∧ χ₂ = ψ₁ :=
  nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff
    ((nonempty_equiv_semisimplification_iff _).mpr inferInstance)

/-- **An irreducible representation is not a sum of two lines up to semisimplification.** If `ρ` is
irreducible, its semisimplification is not equivalent to the sum of the lines of `χ₁` and `χ₂`, for
any linear characters `χ₁` and `χ₂`. -/
theorem isEmpty_equiv_semisimplification_prod_ofLinearCharacter_of_isIrreducible [ρ.IsIrreducible]
    (χ₁ χ₂ : G →* kˣ) :
    IsEmpty (ρ.semisimplification.Equiv ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂))) :=
  let ⟨e₀⟩ := nonempty_equiv_semisimplification_of_isIrreducible (ρ := ρ)
  ⟨fun e ↦ not_isIrreducible_prod _ _ ((e₀.symm.trans e).isIrreducible ‹_›)⟩

end Representation
