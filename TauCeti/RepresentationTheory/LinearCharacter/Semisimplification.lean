/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Semisimplification
public import TauCeti.RepresentationTheory.WeightSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.LinearCharacter.Intertwining
import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace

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
* `Representation.nonempty_equiv_semisimplification_prod_ofLinearCharacter_self_iff`: the
  semisimplification of `χ₁ ⊕ χ₂` is `ψ₁ ⊕ ψ₂` exactly when the pairs agree up to order.
* `Representation.isEmpty_equiv_semisimplification_prod_ofLinearCharacter`: an irreducible
  representation is not a sum of two lines up to semisimplification.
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
  -- The inclusion of the line through `v`.
  let f := (intertwiningMapOfLinearCharacterEquiv χ₁ ρ).symm ⟨v, hv₁⟩
  have hf (c : k) : f c = c • v := intertwiningMapOfLinearCharacterEquiv_symm_apply_apply ..
  -- The quotient by that line is one-dimensional; identify it with `k`.
  have hQ : finrank k (V ⧸ k ∙ v) = finrank k k := by
    have := Submodule.finrank_quotient_add_finrank (k ∙ v)
    rw [finrank_span_singleton hv, hV] at this
    rw [finrank_self]
    omega
  let φ : V →ₗ[k] k := (LinearEquiv.ofFinrankEq _ _ hQ).toLinearMap ∘ₗ (k ∙ v).mkQ
  have hker : LinearMap.ker φ = k ∙ v := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have hφ : Function.Surjective φ :=
    (LinearEquiv.ofFinrankEq _ _ hQ).surjective.comp (k ∙ v).mkQ_surjective
  -- Since `G` acts on the quotient through `χ₂`, `φ` is an intertwining map to the line of `χ₂`.
  let q : IntertwiningMap ρ (ofLinearCharacter χ₂) :=
    φ.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦ by
      have h := LinearMap.mem_ker.mp (hker ▸ h₂ g x)
      rw [map_sub, map_smul, sub_eq_zero] at h
      rw [ofLinearCharacter_apply, h, smul_eq_mul]
  refine nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_exact f q
    (fun a b hab ↦ smul_left_injective k hv (by simpa only [hf] using hab))
    (fun c ↦ (hφ c).imp fun x hx ↦ by rw [LinearMap.toIntertwiningMap, hx]) fun x ↦ ?_
  -- The kernel of `q` is the line through `v`, the range of `f`.
  rw [LinearMap.toIntertwiningMap, ← LinearMap.mem_ker, hker, Submodule.mem_span_singleton]
  simp only [Set.mem_range, hf]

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
theorem nonempty_equiv_semisimplification_prod_ofLinearCharacter_self_iff :
    Nonempty (((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂)).semisimplification.Equiv
        ((ofLinearCharacter ψ₁).prod (ofLinearCharacter ψ₂))) ↔
      χ₁ = ψ₁ ∧ χ₂ = ψ₂ ∨ χ₁ = ψ₂ ∧ χ₂ = ψ₁ :=
  nonempty_equiv_semisimplification_prod_ofLinearCharacter_iff
    (nonempty_equiv_semisimplification_prod_ofLinearCharacter_of_exact
      (IntertwiningMap.inl k _ _) (IntertwiningMap.snd k _ _) (fun _ _ h ↦ congrArg Prod.fst h)
      (IntertwiningMap.snd_surjective _ _) Function.Exact.inl_snd)

/-- **An irreducible representation is not a sum of two lines up to semisimplification**: it is
its own semisimplification, and the projection of a sum of two lines onto the first line is a
nonzero intertwining map that is not injective. -/
theorem isEmpty_equiv_semisimplification_prod_ofLinearCharacter [ρ.IsIrreducible]
    (χ₁ χ₂ : G →* kˣ) :
    IsEmpty (ρ.semisimplification.Equiv ((ofLinearCharacter χ₁).prod (ofLinearCharacter χ₂))) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨e₀⟩ := nonempty_equiv_semisimplification_of_isIrreducible (ρ := ρ)
  let E := e₀.symm.trans e
  let p := (IntertwiningMap.fst k _ _).comp E.toIntertwiningMap
  have hp (x : V) : p x = (E x).1 := by
    rw [IntertwiningMap.comp_apply, IntertwiningMap.fst_apply, Equiv.coe_toIntertwiningMap]
  rcases IsIrreducible.bijective_or_eq_zero p with hb | h0
  · -- `p` kills the nonzero vector corresponding to `(0, 1)`.
    have h : p (E.symm (0, 1)) = p 0 := by
      rw [hp, E.apply_symm_apply, map_zero]
    have := congrArg E (hb.1 h)
    rw [E.apply_symm_apply, map_zero] at this
    exact one_ne_zero (congrArg Prod.snd this)
  · -- `p` takes the vector corresponding to `(1, 0)` to `1`.
    have h := DFunLike.congr_fun h0 (E.symm (1, 0))
    rw [hp, E.apply_symm_apply] at h
    exact one_ne_zero h

end Representation
