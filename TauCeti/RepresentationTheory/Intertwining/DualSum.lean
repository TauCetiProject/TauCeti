/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.Intertwining.Cancellation
public import TauCeti.RepresentationTheory.Intertwining.KrullSchmidt
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# A representation plus its dual, up to Krull–Schmidt

Let `ρ` and `σ` be finite-dimensional representations of a group `G` over a field `k`. If the
sums `ρ ⊕ ρ^∨` and `σ ⊕ σ^∨` with their duals are equivalent, then `ρ` and `σ` have a common
summand `α` and summands `β`, `β^∨` that are dual to each other: `ρ ≅ α ⊕ β` and `σ ≅ α ⊕ β^∨`
(`Representation.Equiv.exists_equiv_prod_and_equiv_prod_dual`). No semisimplicity is assumed.

The proof is the Krull–Schmidt argument. A nonzero finite-dimensional representation splits off a
summand `υ` whose intertwining endomorphisms form a local ring
(`Representation.exists_isCompl_isLocalRing`). Such a summand of a direct sum is a retract of one of
the two factors (`Representation.Equiv.exists_comp_eq_id_or_exists_comp_eq_id`), and a
retract splits off (`Representation.IntertwiningMap.equivProdKer`). So `υ` is a summand of `σ` or of
`σ^∨`; the summand `υ ⊕ υ^∨` then cancels from both sides
(`Representation.nonempty_prod_equiv_prod_iff`), and induction on the dimension finishes the proof.

For three-dimensional representations with trivial determinant this pins `σ` down: one of `α`
and `β` has dimension at most one, and comparing determinants makes it self-dual, so `σ ≅ ρ` or
`σ ≅ ρ^∨` (`Representation.nonempty_prod_dual_equiv_prod_dual_iff`). This is the fact about `GL₃`
behind the injectivity, up to duality, of the parameter map from `SL₃` to `G₂`: the
seven-dimensional representation of `G₂` restricts to `SL₃` as `1 ⊕ Std ⊕ Std^∨`.

## Main results

* `Representation.Equiv.exists_equiv_prod_and_equiv_prod_dual`: the Krull–Schmidt comparison of
  `ρ ⊕ ρ^∨` with `σ ⊕ σ^∨`.
* `Representation.nonempty_prod_dual_equiv_prod_dual_iff`: for representations of dimension at
  most three with trivial determinant, `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨` exactly when `σ ≅ ρ` or `σ ≅ ρ^∨`.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for G₂*, Forum Math. Pi 11 (2023), e28,
  proof of Lemma 2.4(i), for the comparison of `1 ⊕ φ ⊕ φ^∨` with `1 ⊕ φ' ⊕ φ'^∨`.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, Section I.4, for the Krull–Schmidt theorem.
-/

public section

universe u

open Module

namespace Representation

variable {k : Type u} [Field k] {G : Type*} [Group G]

/-- A splitting `ρ ≅ α ⊕ β` gives `ρ ⊕ ρ^∨ ≅ (α ⊕ α^∨) ⊕ (β ⊕ β^∨)`. -/
private noncomputable def prodDualEquivOfEquivProd {V A B : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] {ρ : Representation k G V}
    {α : Representation k G A} {β : Representation k G B} (e : ρ.Equiv (α.prod β)) :
    (ρ.prod ρ.dual).Equiv ((α.prod α.dual).prod (β.prod β.dual)) :=
  (e.prodCongr (e.dual.trans (dualProdEquiv α β))).trans (Equiv.prodProdProdComm α β α.dual β.dual)

/-- Regrouping a splitting `χ ≅ υ ⊕ ψ` of which the second summand splits as `ψ ≅ α ⊕ β`. -/
private noncomputable def prodEquivOfEquivProd {X U Y A B : Type*} [AddCommMonoid X]
    [Module k X] [AddCommMonoid U] [Module k U] [AddCommMonoid Y] [Module k Y] [AddCommMonoid A]
    [Module k A] [AddCommMonoid B] [Module k B] {χ : Representation k G X}
    {υ : Representation k G U} {ψ : Representation k G Y} {α : Representation k G A}
    {β : Representation k G B}
    (eχ : χ.Equiv (υ.prod ψ)) (eψ : ψ.Equiv (α.prod β)) : χ.Equiv ((υ.prod α).prod β) :=
  (eχ.trans ((Equiv.refl υ).prodCongr eψ)).trans (Equiv.prodAssoc υ α β).symm

/-- The base case of `Representation.Equiv.exists_equiv_prod_and_equiv_prod_dual`: in dimension zero
both representations vanish. -/
private theorem exists_equiv_prod_and_equiv_prod_dual_of_subsingleton {V W : Type u}
    [AddCommGroup V] [Module k V] [Subsingleton V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {ρ : Representation k G V} {σ : Representation k G W}
    (e : (ρ.prod ρ.dual).Equiv (σ.prod σ.dual)) :
    ∃ (A B : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : FiniteDimensional k A)
      (_ : AddCommGroup B) (_ : Module k B) (_ : FiniteDimensional k B)
      (α : Representation k G A) (β : Representation k G B),
      Nonempty (ρ.Equiv (α.prod β)) ∧ Nonempty (σ.Equiv (α.prod β.dual)) := by
  have hW : finrank k W = 0 := by
    have := e.toLinearEquiv.finrank_eq
    simp only [Module.finrank_prod, Subspace.dual_finrank_eq,
      finrank_zero_of_subsingleton] at this
    omega
  have : Subsingleton W := Module.finrank_zero_iff.1 hW
  exact ⟨V, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ, ρ, ⟨Equiv.ofSubsingleton _ _⟩, ⟨Equiv.ofSubsingleton _ _⟩⟩

/-- **The cancellation step.** If `ρ ≅ υ ⊕ ρ₁`, `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨`, and `υ` is a retract of `σ`
with retraction `g`, then `ρ₁ ⊕ ρ₁^∨ ≅ κ ⊕ κ^∨` for the complement `κ = ker g` of `υ` in `σ`: the
common summand `υ ⊕ υ^∨` cancels. -/
private theorem nonempty_prod_dual_equiv_ker_prod_dual {U V V₁ W : Type*} [AddCommGroup U]
    [Module k U] [FiniteDimensional k U] [AddCommGroup V] [Module k V] [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {υ : Representation k G U} {ρ₁ : Representation k G V₁} {σ : Representation k G W}
    (eρ : ρ.Equiv (υ.prod ρ₁)) (e : (ρ.prod ρ.dual).Equiv (σ.prod σ.dual))
    (f : IntertwiningMap υ σ) (g : IntertwiningMap σ υ) (h : g.comp f = .id υ) :
    Nonempty ((ρ₁.prod ρ₁.dual).Equiv (g.ker.toRepresentation.prod g.ker.toRepresentation.dual)) :=
  (nonempty_prod_equiv_prod_iff (υ.prod υ.dual)).1
    ⟨(prodDualEquivOfEquivProd eρ).symm.trans
      (e.trans (prodDualEquivOfEquivProd (IntertwiningMap.equivProdKer f g h)))⟩

/-- **Krull–Schmidt for a representation plus its dual.** If `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨` for
finite-dimensional representations `ρ` and `σ` of a group, then `ρ ≅ α ⊕ β` and `σ ≅ α ⊕ β^∨` for
some finite-dimensional representations `α` and `β`. -/
theorem Equiv.exists_equiv_prod_and_equiv_prod_dual {V W : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (e : (ρ.prod ρ.dual).Equiv (σ.prod σ.dual)) :
    ∃ (A B : Type u) (_ : AddCommGroup A) (_ : Module k A) (_ : FiniteDimensional k A)
      (_ : AddCommGroup B) (_ : Module k B) (_ : FiniteDimensional k B)
      (α : Representation k G A) (β : Representation k G B),
      Nonempty (ρ.Equiv (α.prod β)) ∧ Nonempty (σ.Equiv (α.prod β.dual)) := by
  -- `σ` embeds in `σ ⊕ σ^∨ ≅ ρ ⊕ ρ^∨`, so it is finite-dimensional.
  have : FiniteDimensional k W := Module.Finite.of_injective
    (e.symm.toLinearMap ∘ₗ LinearMap.inl k W _) (e.symm.injective.comp LinearMap.inl_injective)
  obtain ⟨n, hn⟩ : ∃ n, finrank k V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V W with
  | _ n ih =>
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact exists_equiv_prod_and_equiv_prod_dual_of_subsingleton e
  -- Split off a summand `υ` with local endomorphism ring: `ρ ≅ υ ⊕ ρ₁`.
  obtain ⟨S, T, hST, hloc⟩ := ρ.exists_isCompl_isLocalRing
  set υ := S.toRepresentation
  set ρ₁ := T.toRepresentation
  let eρ : ρ.Equiv (υ.prod ρ₁) := Subrepresentation.equivProdOfIsCompl hST
  have hS : Nontrivial S.toSubmodule := (subsingleton_or_nontrivial _).resolve_left fun _ =>
    zero_ne_one (α := IntertwiningMap υ υ)
      (IntertwiningMap.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  have hlt : finrank k T.toSubmodule < n := by
    have := Submodule.finrank_add_eq_of_isCompl (Subrepresentation.isCompl_toSubmodule.2 hST)
    have := Module.finrank_pos_iff (R := k).2 hS
    omega
  -- `υ` is a retract of `σ` or of `σ^∨`.
  have e' : ((υ.prod (ρ₁.prod ρ.dual))).Equiv (σ.prod σ.dual) :=
    (Equiv.prodAssoc υ ρ₁ ρ.dual).symm.trans ((eρ.symm.prodCongr (.refl _)).trans e)
  rcases e'.exists_comp_eq_id_or_exists_comp_eq_id with ⟨f, g, h⟩ | ⟨f, g, h⟩
  · -- If `σ ≅ υ ⊕ κ`, then `ρ₁ ⊕ ρ₁^∨ ≅ κ ⊕ κ^∨` and `υ` joins the common summand.
    obtain ⟨e₁⟩ := nonempty_prod_dual_equiv_ker_prod_dual eρ e f g h
    obtain ⟨A₁, B₁, _, _, _, _, _, _, α₁, β₁, ⟨eρ₁⟩, ⟨eκ⟩⟩ := ih _ hlt e₁ inferInstance rfl
    refine ⟨S.toSubmodule × A₁, B₁, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
      υ.prod α₁, β₁, ⟨prodEquivOfEquivProd eρ eρ₁⟩,
      ⟨prodEquivOfEquivProd (IntertwiningMap.equivProdKer f g h) eκ⟩⟩
  · -- If `σ^∨ ≅ υ ⊕ κ`, the same argument applies to `σ^∨`, and `υ` joins the dual summand.
    let e'' : (ρ.prod ρ.dual).Equiv (σ.dual.prod σ.dual.dual) :=
      e.trans ((Equiv.prodComm σ σ.dual).trans ((Equiv.refl _).prodCongr (dualDualEquiv σ)))
    obtain ⟨e₁⟩ := nonempty_prod_dual_equiv_ker_prod_dual eρ e'' f g h
    obtain ⟨A₁, B₁, _, _, _, _, _, _, α₁, β₁, ⟨eρ₁⟩, ⟨eκ⟩⟩ :=
      ih _ hlt (W := g.ker.toSubmodule) (σ := g.ker.toRepresentation) e₁ inferInstance rfl
    -- `σ^∨ ≅ υ ⊕ (α₁ ⊕ β₁^∨) ≅ β₁^∨ ⊕ (υ ⊕ α₁)`, and dualising gives `σ ≅ β₁ ⊕ (υ ⊕ α₁)^∨`.
    let eσ : σ.dual.Equiv (β₁.dual.prod (υ.prod α₁)) :=
      (prodEquivOfEquivProd (IntertwiningMap.equivProdKer f g h) eκ).trans
        (Equiv.prodComm (υ.prod α₁) β₁.dual)
    refine ⟨B₁, S.toSubmodule × A₁, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
      β₁, υ.prod α₁, ⟨(prodEquivOfEquivProd eρ eρ₁).trans (Equiv.prodComm (υ.prod α₁) β₁)⟩,
      ⟨(dualDualEquiv σ).trans ((eσ.dual.trans (dualProdEquiv _ _)).trans
        ((dualDualEquiv β₁).symm.prodCongr (.refl _)))⟩⟩

/-- **A representation of dimension at most one with determinant character of order dividing
two is self-dual.** In dimension one `g` acts by the scalar `det β(g)`, and on the dual by its
inverse, which is the same scalar. -/
theorem nonempty_equiv_dual_of_finrank_le_one {B : Type*} [AddCommGroup B] [Module k B]
    [FiniteDimensional k B] {β : Representation k G B} (hB : finrank k B ≤ 1)
    (hβ : β.detChar ^ 2 = 1) : Nonempty (β.Equiv β.dual) := by
  -- Every element acts by the scalar `det β(g)`.
  have hscalar (g : G) : β g = (β.detChar g : k) • LinearMap.id := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hB with hB | hB
    · have : Subsingleton B := Module.finrank_zero_iff.1 hB
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
    · exact LinearMap.ext fun v => by
        simpa using LinearMap.apply_eq_det_smul_of_finrank_eq_one hB (β g) v
  have hinv (g : G) : (β.detChar g⁻¹ : k) = β.detChar g := by
    have h2 : β.detChar g * β.detChar g = 1 := by simpa [sq] using congr($hβ g)
    rw [map_inv, inv_eq_of_mul_eq_one_right h2]
  refine ⟨.mk (LinearEquiv.ofFinrankEq B (Module.Dual k B) (by simp)) fun g => ?_⟩
  rw [hscalar, dual_apply, hscalar, hinv]
  ext v w
  simp [Module.Dual.transpose_apply]

/-- **A three-dimensional representation with trivial determinant is determined up to duality by
its sum with its dual.** For finite-dimensional representations `ρ` and `σ` of dimension at most
three with trivial determinant characters, `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨` exactly when `σ ≅ ρ` or
`σ ≅ ρ^∨`. -/
theorem nonempty_prod_dual_equiv_prod_dual_iff {V W : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (hV : finrank k V ≤ 3) (hρ : ρ.detChar = 1)
    (hσ : σ.detChar = 1) :
    Nonempty ((ρ.prod ρ.dual).Equiv (σ.prod σ.dual)) ↔
      Nonempty (σ.Equiv ρ) ∨ Nonempty (σ.Equiv ρ.dual) := by
  refine ⟨fun ⟨e⟩ => ?_, ?_⟩
  · obtain ⟨A, B, _, _, _, _, _, _, α, β, ⟨eρ⟩, ⟨eσ⟩⟩ := e.exists_equiv_prod_and_equiv_prod_dual
    -- `det α · det β = 1 = det α · (det β)⁻¹`, so `det α = det β` has order dividing two.
    have hαβ : α.detChar * β.detChar = 1 := by rw [← detChar_prod, ← eρ.detChar_eq, hρ]
    have hab : α.detChar = β.detChar :=
      mul_inv_eq_one.1 (by rw [← detChar_dual, ← detChar_prod, ← eσ.detChar_eq, hσ])
    -- One of `α` and `β` has dimension at most one, and is therefore self-dual.
    have hdim : finrank k A + finrank k B ≤ 3 := by
      rw [← Module.finrank_prod, ← eρ.toLinearEquiv.finrank_eq]
      exact hV
    by_cases hB : finrank k B ≤ 1
    · obtain ⟨eβ⟩ := nonempty_equiv_dual_of_finrank_le_one hB
        (by simpa [sq, hab] using hαβ)
      exact .inl ⟨(eσ.trans ((Equiv.refl α).prodCongr eβ.symm)).trans eρ.symm⟩
    · obtain ⟨eα⟩ := nonempty_equiv_dual_of_finrank_le_one (β := α) (by omega)
        (by simpa [sq, ← hab] using hαβ)
      exact .inr ⟨(eσ.trans (eα.prodCongr (Equiv.refl _))).trans
        ((dualProdEquiv α β).symm.trans eρ.dual.symm)⟩
  · rintro (h | h) <;> obtain ⟨e⟩ := h
    · exact ⟨e.symm.prodCongr e.symm.dual⟩
    · exact ⟨(Equiv.prodComm ρ ρ.dual).trans (((Equiv.refl _).prodCongr (dualDualEquiv ρ)).trans
        (e.symm.prodCongr e.symm.dual))⟩

end Representation
