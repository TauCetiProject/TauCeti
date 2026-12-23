/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.Intertwining.Cancellation
public import TauCeti.RepresentationTheory.Intertwining.Center
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.KrullSchmidt.Existence

/-!
# A representation plus its dual, up to Krull–Schmidt

Let `ρ` and `σ` be finite-dimensional representations of a group `G` over a field `k`. If the
sums `ρ ⊕ ρ^∨` and `σ ⊕ σ^∨` with their duals are equivalent, then `ρ` and `σ` have a common
summand `α` and summands `β`, `β^∨` that are dual to each other: `ρ ≅ α ⊕ β` and `σ ≅ α ⊕ β^∨`
(`Representation.exists_equiv_prod_and_equiv_prod_dual`). No semisimplicity is assumed.

The proof is the Krull–Schmidt argument. A nonzero finite-dimensional representation splits off a
summand `υ` whose intertwining endomorphisms form a local ring
(`Subrepresentation.exists_isCompl_isLocalRing`): by Fitting's lemma
`TauCeti.isLocalRing_end_of_isIndecomposable`, an indecomposable summand of the `k[G]`-module
`ρ.asModule` does. Such a summand of a direct sum is a retract of one of the two factors
(`Representation.exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod`), and a retract splits off
(`Representation.IntertwiningMap.equivProdKer`). So `υ` is a summand of `σ` or of `σ^∨`; the
summand `υ ⊕ υ^∨` then cancels from both sides (`Representation.nonempty_prod_equiv_prod_iff`), and
induction on the dimension finishes the proof.

For three-dimensional representations with trivial determinant this pins `σ` down: one of `α`
and `β` has dimension at most one, and comparing determinants makes it self-dual, so `σ ≅ ρ` or
`σ ≅ ρ^∨` (`Representation.nonempty_prod_dual_equiv_iff`). This is the fact about `GL₃` behind
the injectivity, up to duality, of the parameter map from `SL₃` to `G₂`: the seven-dimensional
representation of `G₂` restricts to `SL₃` as `1 ⊕ Std ⊕ Std^∨`.

## Main definitions

* `Representation.Equiv.prodComm`, `Representation.Equiv.prodAssoc`,
  `Representation.Equiv.prodProdProdComm`: the commutativity and associativity equivalences of
  direct sums of representations.
* `Representation.dualProdEquiv`: the dual of a direct sum is the direct sum of the duals.
* `Representation.dualDualEquiv`: a reflexive representation is equivalent to its double dual.
* `Representation.IntertwiningMap.equivProdKer`: a retract splits off with complement the kernel
  of the retraction.

## Main results

* `Representation.exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod`: a summand with local
  endomorphism ring of a direct sum is a retract of one of the two factors.
* `Subrepresentation.exists_isCompl_isLocalRing`: a nonzero finite-dimensional representation
  has a summand with local endomorphism ring.
* `Representation.exists_equiv_prod_and_equiv_prod_dual`: the Krull–Schmidt comparison of
  `ρ ⊕ ρ^∨` with `σ ⊕ σ^∨`.
* `Representation.nonempty_prod_dual_equiv_iff`: for representations of dimension at most three
  with trivial determinant, `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨` exactly when `σ ≅ ρ` or `σ ≅ ρ^∨`.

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

/-! ### Direct sums and duals -/

namespace Equiv

section Prod

variable {A G V W X Y : Type*} [Semiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W] [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module A Y]

/-- **The direct sum of representations is commutative**: swapping the two factors. -/
noncomputable def prodComm (ρ : Representation A G V) (σ : Representation A G W) :
    (ρ.prod σ).Equiv (σ.prod ρ) :=
  .mk (LinearEquiv.prodComm A V W) fun _ => LinearMap.ext fun _ => rfl

@[simp]
theorem prodComm_apply (ρ : Representation A G V) (σ : Representation A G W) (v : V × W) :
    prodComm ρ σ v = v.swap :=
  (rfl)

/-- **The direct sum of representations is associative.** -/
noncomputable def prodAssoc (ρ : Representation A G V) (σ : Representation A G W)
    (τ : Representation A G X) : ((ρ.prod σ).prod τ).Equiv (ρ.prod (σ.prod τ)) :=
  .mk (LinearEquiv.prodAssoc A V W X) fun _ => LinearMap.ext fun _ => rfl

@[simp]
theorem prodAssoc_apply (ρ : Representation A G V) (σ : Representation A G W)
    (τ : Representation A G X) (v : (V × W) × X) :
    prodAssoc ρ σ τ v = (v.1.1, (v.1.2, v.2)) :=
  (rfl)

/-- Exchanging the middle factors of a direct sum of four representations:
`(ρ ⊕ σ) ⊕ (τ ⊕ π) ≅ (ρ ⊕ τ) ⊕ (σ ⊕ π)`. -/
noncomputable def prodProdProdComm (ρ : Representation A G V) (σ : Representation A G W)
    (τ : Representation A G X) (π : Representation A G Y) :
    ((ρ.prod σ).prod (τ.prod π)).Equiv ((ρ.prod τ).prod (σ.prod π)) :=
  .mk (LinearEquiv.prodProdProdComm A V W X Y) fun _ => LinearMap.ext fun _ => rfl

@[simp]
theorem prodProdProdComm_apply (ρ : Representation A G V) (σ : Representation A G W)
    (τ : Representation A G X) (π : Representation A G Y) (v : (V × W) × X × Y) :
    prodProdProdComm ρ σ τ π v = ((v.1.1, v.2.1), (v.1.2, v.2.2)) :=
  (rfl)

end Prod

end Equiv

section Dual

variable {A G V W : Type*} [CommSemiring A] [Group G] [AddCommMonoid V] [Module A V]
  [AddCommMonoid W] [Module A W]

/-- **The dual of a direct sum is the direct sum of the duals**: a linear form on `V × W` is the
pair of its restrictions to `V` and to `W`. -/
noncomputable def dualProdEquiv (ρ : Representation A G V) (σ : Representation A G W) :
    (ρ.prod σ).dual.Equiv (ρ.dual.prod σ.dual) :=
  .mk (Module.dualProdDualEquivDual A V W).symm fun g => LinearMap.ext fun f => by
    ext <;> simp [Module.Dual.transpose_apply]

@[simp]
theorem dualProdEquiv_apply (ρ : Representation A G V) (σ : Representation A G W)
    (f : Module.Dual A (V × W)) :
    dualProdEquiv ρ σ f = (f ∘ₗ LinearMap.inl A V W, f ∘ₗ LinearMap.inr A V W) :=
  (rfl)

/-- **A reflexive representation is equivalent to its double dual**, by evaluation. Over a field
this applies to every finite-dimensional representation. -/
noncomputable def dualDualEquiv (ρ : Representation A G V) [Module.IsReflexive A V] :
    ρ.Equiv ρ.dual.dual :=
  .mk (Module.evalEquiv A V) fun g => LinearMap.ext fun v => LinearMap.ext fun f => by
    simp [Module.Dual.transpose_apply]

@[simp]
theorem dualDualEquiv_apply (ρ : Representation A G V) [Module.IsReflexive A V] (v : V)
    (f : Module.Dual A V) : dualDualEquiv ρ v f = f v :=
  (rfl)

end Dual

/-! ### Retracts and the exchange property -/

section Retract

variable {k G U V W X : Type*} [CommSemiring k] [Monoid G] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  {υ : Representation k G U} {σ : Representation k G W}

namespace IntertwiningMap

/-- **A retract splits off.** If `g ∘ f = 1` for intertwining maps `f : υ → σ` and `g : σ → υ`,
then `σ ≅ υ ⊕ ker g`, by `w ↦ (g w, w - f (g w))`. -/
noncomputable def equivProdKer (f : IntertwiningMap υ σ) (g : IntertwiningMap σ υ)
    (h : g.comp f = .id υ) : σ.Equiv (υ.prod g.ker.toRepresentation) :=
  have hgf (u : U) : g (f u) = u := by simpa using congr($h u)
  have hker (w : W) : w - f (g w) ∈ g.ker.toSubmodule := by
    simp [hgf]
  .mk
    { toFun w := (g w, ⟨w - f (g w), hker w⟩)
      invFun p := f p.1 + p.2
      map_add' w w' := by ext <;> simp; abel
      map_smul' c w := by ext <;> simp [smul_sub]
      left_inv w := by simp
      right_inv p := by
        have hp : g p.2 = 0 := p.2.property
        ext <;> simp [hgf, hp] }
    fun γ => LinearMap.ext fun w => by
      ext
      · simp [g.isIntertwining]
      · simp [g.isIntertwining, f.isIntertwining, Subrepresentation.coe_toRepresentation_apply]

@[simp]
theorem equivProdKer_apply_fst (f : IntertwiningMap υ σ) (g : IntertwiningMap σ υ)
    (h : g.comp f = .id υ) (w : W) : (equivProdKer f g h w).1 = g w :=
  (rfl)

@[simp]
theorem coe_equivProdKer_apply_snd (f : IntertwiningMap υ σ) (g : IntertwiningMap σ υ)
    (h : g.comp f = .id υ) (w : W) : ((equivProdKer f g h w).2 : W) = w - f (g w) :=
  (rfl)

@[simp]
theorem equivProdKer_symm_apply (f : IntertwiningMap υ σ) (g : IntertwiningMap σ υ)
    (h : g.comp f = .id υ) (p : U × g.ker.toSubmodule) :
    (equivProdKer f g h).symm p = f p.1 + p.2 :=
  (rfl)

end IntertwiningMap

/-- A unit composite `g ∘ f` makes `υ` a retract: `g` followed by the inverse of `g ∘ f` is a
retraction of `f`. -/
private theorem exists_comp_eq_id_of_isUnit {Y : Type*} [AddCommGroup Y] [Module k Y]
    {π : Representation k G Y} (f : IntertwiningMap υ π) (g : IntertwiningMap π υ)
    (hu : IsUnit (g.comp f)) :
    ∃ (f : IntertwiningMap υ π) (g : IntertwiningMap π υ), g.comp f = .id υ :=
  ⟨f, (↑hu.unit⁻¹ : IntertwiningMap υ υ).comp g, hu.val_inv_mul⟩

/-- **The exchange property of a local summand.** If `υ` has a local ring of intertwining
endomorphisms and `υ ⊕ τ ≅ σ₁ ⊕ σ₂`, then `υ` is a retract of `σ₁` or of `σ₂`.

The identity of `υ` is the sum of its two composites through `σ₁` and through `σ₂`, and in a local
ring one of the two summands of a unit is a unit. -/
theorem exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod {τ : Representation k G V}
    {σ₁ : Representation k G W} {σ₂ : Representation k G X} [IsLocalRing (IntertwiningMap υ υ)]
    (e : (υ.prod τ).Equiv (σ₁.prod σ₂)) :
    (∃ (f : IntertwiningMap υ σ₁) (g : IntertwiningMap σ₁ υ), g.comp f = .id υ) ∨
      ∃ (f : IntertwiningMap υ σ₂) (g : IntertwiningMap σ₂ υ), g.comp f = .id υ := by
  -- The composites of `υ → υ ⊕ τ ≅ σ₁ ⊕ σ₂` with the projection onto `σᵢ` and back.
  set f₁ := (IntertwiningMap.fst k σ₁ σ₂).comp (e.toIntertwiningMap.comp (.inl k υ τ))
  set g₁ := (IntertwiningMap.fst k υ τ).comp (e.symm.toIntertwiningMap.comp (.inl k σ₁ σ₂))
  set f₂ := (IntertwiningMap.snd k σ₁ σ₂).comp (e.toIntertwiningMap.comp (.inl k υ τ))
  set g₂ := (IntertwiningMap.fst k υ τ).comp (e.symm.toIntertwiningMap.comp (.inr k σ₁ σ₂))
  have hsum : g₁.comp f₁ + g₂.comp f₂ = 1 := by
    ext u
    have := congrArg Prod.fst (e.symm_apply_apply (u, 0))
    have hsplit : e (u, 0) = ((e (u, 0)).1, 0) + (0, (e (u, 0)).2) := by simp
    rw [hsplit, map_add] at this
    have hinl (u : U) : IntertwiningMap.inl k υ τ u = (u, 0) := (rfl)
    have hinl' (w : W) : IntertwiningMap.inl k σ₁ σ₂ w = (w, 0) := (rfl)
    have hinr' (x : X) : IntertwiningMap.inr k σ₁ σ₂ x = (0, x) := (rfl)
    simpa [f₁, g₁, f₂, g₂, IntertwiningMap.comp_apply, hinl, hinl', hinr'] using this
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (hsum ▸ isUnit_one)).imp
    (exists_comp_eq_id_of_isUnit f₁ g₁) (exists_comp_eq_id_of_isUnit f₂ g₂)

end Retract

end Representation

/-! ### Summands with local endomorphism rings -/

namespace Subrepresentation

open scoped MonoidAlgebra

variable {k G W : Type*} [Field k] [Monoid G] [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [Nontrivial W]

/-- **A nonzero finite-dimensional representation has a summand with local endomorphism ring**:
an indecomposable summand of `ρ.asModule`, whose `k[G]`-linear endomorphisms form a local ring by
Fitting's lemma. The local ring is nonzero, so the summand is nonzero. -/
theorem exists_isCompl_isLocalRing (ρ : Representation k G W) :
    ∃ ρ₁ ρ₂ : Subrepresentation ρ, IsCompl ρ₁ ρ₂ ∧
      IsLocalRing (Representation.IntertwiningMap ρ₁.toRepresentation ρ₁.toRepresentation) := by
  have : Nontrivial ρ.asModule := inferInstanceAs (Nontrivial W)
  obtain ⟨N, Q, hNQ, hN⟩ := TauCeti.exists_isCompl_isIndecomposableModule (A := k[G])
    (M := ρ.asModule)
  set ρ₁ := ofSubmodule' N
  refine ⟨ρ₁, ofSubmodule' Q, subrepresentationSubmoduleOrderIso.symm.isCompl_iff.1 hNQ, ?_⟩
  have hρ₁ : TauCeti.IsIndecomposableModule k[G] ρ₁.toRepresentation.asModule :=
    hN.of_linearEquiv ρ₁.asModuleEquivAsSubmodule.symm
  have := TauCeti.isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩) hρ₁
  let e := (Representation.IntertwiningMap.equivAlgEnd ρ₁.toRepresentation).symm.toRingEquiv
  have : Nontrivial (Representation.IntertwiningMap ρ₁.toRepresentation ρ₁.toRepresentation) :=
    e.symm.toEquiv.nontrivial
  exact IsLocalRing.of_surjective (e : Module.End k[G] ρ₁.toRepresentation.asModule →+* _)
    e.surjective

end Subrepresentation

/-! ### Comparing `ρ ⊕ ρ^∨` with `σ ⊕ σ^∨` -/

namespace Representation

section KrullSchmidt

variable {k : Type u} [Field k] {G : Type*} [Group G]

/-- Two representations on zero-dimensional spaces are equivalent. -/
private noncomputable def equivOfSubsingleton {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Subsingleton V] [Subsingleton W] (ρ : Representation k G V)
    (σ : Representation k G W) : ρ.Equiv σ :=
  .mk (LinearEquiv.ofSubsingleton V W) fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _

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

/-- The base case of `Representation.exists_equiv_prod_and_equiv_prod_dual`: in dimension zero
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
    inferInstance, ρ, ρ, ⟨equivOfSubsingleton _ _⟩, ⟨equivOfSubsingleton _ _⟩⟩

/-- **The cancellation step.** If `ρ ≅ υ ⊕ ρ₁`, `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨`, and `υ` is a retract of `σ`
with retraction `g`, then `ρ₁ ⊕ ρ₁^∨ ≅ κ ⊕ κ^∨` for the complement `κ = ker g` of `υ` in `σ`: the
common summand `υ ⊕ υ^∨` cancels. -/
private theorem nonempty_prod_dual_equiv_ker {U V V₁ W : Type*} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {υ : Representation k G U}
    {ρ₁ : Representation k G V₁} {σ : Representation k G W} (eρ : ρ.Equiv (υ.prod ρ₁))
    (e : (ρ.prod ρ.dual).Equiv (σ.prod σ.dual)) (f : IntertwiningMap υ σ)
    (g : IntertwiningMap σ υ) (h : g.comp f = .id υ) :
    Nonempty ((ρ₁.prod ρ₁.dual).Equiv (g.ker.toRepresentation.prod g.ker.toRepresentation.dual)) :=
  (nonempty_prod_equiv_prod_iff (υ.prod υ.dual)).1
    ⟨(prodDualEquivOfEquivProd eρ).symm.trans
      (e.trans (prodDualEquivOfEquivProd (IntertwiningMap.equivProdKer f g h)))⟩

/-- **Krull–Schmidt for a representation plus its dual.** If `ρ ⊕ ρ^∨ ≅ σ ⊕ σ^∨` for
finite-dimensional representations `ρ` and `σ` of a group, then `ρ ≅ α ⊕ β` and `σ ≅ α ⊕ β^∨` for
some finite-dimensional representations `α` and `β`. -/
theorem exists_equiv_prod_and_equiv_prod_dual {V W : Type u} [AddCommGroup V] [Module k V]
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
  obtain ⟨S, T, hST, hloc⟩ := Subrepresentation.exists_isCompl_isLocalRing ρ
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
  rcases exists_comp_eq_id_or_exists_comp_eq_id_of_equiv_prod e' with ⟨f, g, h⟩ | ⟨f, g, h⟩
  · -- If `σ ≅ υ ⊕ κ`, then `ρ₁ ⊕ ρ₁^∨ ≅ κ ⊕ κ^∨` and `υ` joins the common summand.
    obtain ⟨e₁⟩ := nonempty_prod_dual_equiv_ker eρ e f g h
    obtain ⟨A₁, B₁, _, _, _, _, _, _, α₁, β₁, ⟨eρ₁⟩, ⟨eκ⟩⟩ := ih _ hlt e₁ inferInstance rfl
    refine ⟨S.toSubmodule × A₁, B₁, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance,
      υ.prod α₁, β₁, ⟨prodEquivOfEquivProd eρ eρ₁⟩,
      ⟨prodEquivOfEquivProd (IntertwiningMap.equivProdKer f g h) eκ⟩⟩
  · -- If `σ^∨ ≅ υ ⊕ κ`, the same argument applies to `σ^∨`, and `υ` joins the dual summand.
    let e'' : (ρ.prod ρ.dual).Equiv (σ.dual.prod σ.dual.dual) :=
      e.trans ((Equiv.prodComm σ σ.dual).trans ((Equiv.refl _).prodCongr (dualDualEquiv σ)))
    obtain ⟨e₁⟩ := nonempty_prod_dual_equiv_ker eρ e'' f g h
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
    · obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hB (β g)
      rw [coe_detChar_apply, hc, LinearMap.det_smul, LinearMap.det_id, hB, pow_one, mul_one]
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
theorem nonempty_prod_dual_equiv_iff {V W : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (hV : finrank k V ≤ 3) (hρ : ρ.detChar = 1)
    (hσ : σ.detChar = 1) :
    Nonempty ((ρ.prod ρ.dual).Equiv (σ.prod σ.dual)) ↔
      Nonempty (σ.Equiv ρ) ∨ Nonempty (σ.Equiv ρ.dual) := by
  refine ⟨fun ⟨e⟩ => ?_, ?_⟩
  · obtain ⟨A, B, _, _, _, _, _, _, α, β, ⟨eρ⟩, ⟨eσ⟩⟩ := exists_equiv_prod_and_equiv_prod_dual e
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
        (by rw [sq]; nth_rw 1 [← hab]; exact hαβ)
      exact .inl ⟨(eσ.trans ((Equiv.refl α).prodCongr eβ.symm)).trans eρ.symm⟩
    · obtain ⟨eα⟩ := nonempty_equiv_dual_of_finrank_le_one (β := α) (by omega)
        (by rw [sq]; nth_rw 2 [hab]; exact hαβ)
      exact .inr ⟨(eσ.trans (eα.prodCongr (Equiv.refl _))).trans
        ((dualProdEquiv α β).symm.trans eρ.dual.symm)⟩
  · rintro (h | h) <;> obtain ⟨e⟩ := h
    · exact ⟨e.symm.prodCongr e.symm.dual⟩
    · exact ⟨(Equiv.prodComm ρ ρ.dual).trans (((Equiv.refl _).prodCongr (dualDualEquiv ρ)).trans
        (e.symm.prodCongr e.symm.dual))⟩

end KrullSchmidt

end Representation
