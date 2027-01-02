/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Semisimple.Restriction
public import TauCeti.RepresentationTheory.Semisimplification
import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
import TauCeti.LinearAlgebra.Semisimple
import TauCeti.RepresentationTheory.AsGroupHom
import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.LeftCoset
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Semisimplicity of induced representations

Let `N ≤ H ≤ G` with `N` normal in `G`, and let `ρ` be a finite-dimensional semisimple
representation of `H` over a field `k`. If the index `[G : N]` is invertible in `k` (so finite),
the induced representation `Ind_H^G ρ` is semisimple
(`Representation.isSemisimpleRepresentation_ind`). Neither `G` nor `H` need be finite, and `ρ` need
not factor through a finite quotient of `H`.

The proof restricts to `N` and then ascends by the relative Maschke theorem
(`Representation.isSemisimpleRepresentation_of_comp_subtype`). For `s ∈ G`, the generators
`⟦s ⊗ a⟧` of `Ind_H^G ρ` span an `N`-stable subspace, the image of the `N`-equivariant map
`a ↦ ⟦s ⊗ a⟧` out of `ρ` restricted along `n ↦ s n s⁻¹`
(`Representation.indV_mk_comp_conjNormal`). That restriction is semisimple because the restriction
of `ρ` to the normal subgroup `N` of `H` is
(`Representation.isSemisimpleRepresentation_comp_subtype`), and these images span `Ind_H^G ρ`
(`Representation.iSup_range_indV_mk_eq_top`). This step, that `Res_N Ind_H^G ρ` is semisimple
whenever `Res_N ρ` is, needs neither finite index nor finite dimension and is stated separately
(`Representation.isSemisimpleRepresentation_ind_comp_subtype`). This is the averaging argument
run over `G ⧸ N` after Mackey's formula `Res_N Ind_H^G ρ = ⊕_{s ∈ G/H} {}^s (Res_N ρ)`, in the
form that needs only the spanning images rather than the direct sum. The two facts about the
generator maps hold over any commutative ring and live with the rest of the generator API in
`TauCeti.RepresentationTheory.Induction.Basic`.

Over any field and for any finite-index `H`, the semisimplification of `Ind_H^G ρ` depends only on
that of `ρ`: `(Ind_H^G ρ)^ss ≅ (Ind_H^G (ρ^ss))^ss`
(`Representation.nonempty_equiv_semisimplification_ind_semisimplification`). Induction from a
finite-index subgroup is exact, so `Ind_H^G` of a composition series of `ρ` is a filtration of
`Ind_H^G ρ` whose subquotients are induced from the composition factors. Under the hypotheses on
`N ≤ H` above, `Ind_H^G (ρ^ss)` is semisimple, so induction commutes with semisimplification:
`(Ind_H^G ρ)^ss ≅ Ind_H^G (ρ^ss)` (`Representation.nonempty_equiv_semisimplification_ind`).

Conversely, along any injective homomorphism, if `Ind ρ` is semisimple then so is `ρ`
(`Representation.isSemisimpleRepresentation_of_ind`): an equivariant projection of `Ind ρ` onto the
image of `Ind S`, for a subrepresentation `S` of `ρ`, restricts through the generators `⟦1 ⊗ a⟧`
and the equivariant retraction `Representation.IndV.retract` to one of `ρ` onto `S`.

The corresponding statement for single operators is that `Ind_H^G ρ` acts by semisimple operators if
`ρ` does and the index of the normal core of `H` is invertible in `k`
(`Representation.isSemisimple_ind_apply`). It does not assume that `ρ` is
semisimple as a representation.

## Main results

* `Representation.isSemisimpleRepresentation_ind_comp_subtype`: if the restriction of `ρ` to `N`
  is semisimple, so is the restriction of `Ind_H^G ρ` to `N`, with no finiteness assumption.
* `Representation.isSemisimpleRepresentation_ind`: induction from a subgroup containing a normal
  subgroup of invertible index preserves semisimplicity.
* `Representation.nonempty_equiv_semisimplification_ind_semisimplification`: for any finite-index
  `H`, `(Ind_H^G ρ)^ss ≅ (Ind_H^G (ρ^ss))^ss`.
* `Representation.nonempty_equiv_semisimplification_ind`: when `H` contains a normal subgroup `N`
  of `G` with `[G : N]` invertible in `k`, the semisimplification of `Ind_H^G ρ` is `Ind_H^G` of
  the semisimplification of `ρ`.
* `Representation.isSemisimpleRepresentation_of_ind`: conversely, along an injective
  homomorphism, a representation whose induction is semisimple is semisimple.
* `Representation.isSemisimple_coind_apply`, `Representation.isSemisimple_ind_apply`: if `ρ` acts by
  semisimple operators, then so do the representations coinduced and induced from `ρ`, if the index
  of the normal core of `H` is invertible in `k`.
-/

public section

namespace Representation

variable {k G U : Type*} [Field k] [Group G] [AddCommGroup U] [Module k U]
  {H N : Subgroup G} [N.Normal]

/-- **Restricting an induced representation to a normal subgroup preserves semisimplicity.** Let
`N ≤ H ≤ G` with `N` normal in `G`. If the restriction of `ρ` to `N` is semisimple, then so is the
restriction of `Ind_H^G ρ` to `N`. No finiteness of the index or of the dimension is needed. -/
theorem isSemisimpleRepresentation_ind_comp_subtype (ρ : Representation k H U) (hNH : N ≤ H)
    [hres : IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hNH))] :
    IsSemisimpleRepresentation ((ind H.subtype ρ).comp N.subtype) := by
  -- The conjugate of `Res_N ρ` by `s` is semisimple, and the generator map at `s` intertwines it
  -- into `Res_N Ind ρ`.
  let f (s : G) : IntertwiningMap
      (ρ.comp ((Subgroup.inclusion hNH).comp (MulAut.conjNormal s).toMonoidHom))
      ((ind H.subtype ρ).comp N.subtype) :=
    ⟨IndV.mk H.subtype ρ s, fun n ↦ indV_mk_comp_conjNormal ρ hNH s n⟩
  have hf (s : G) : ((f s).range).toRepresentation.IsSemisimpleRepresentation := by
    have : IsSemisimpleRepresentation (ρ.comp ((Subgroup.inclusion hNH).comp
        (MulAut.conjNormal s).toMonoidHom)) := by
      rw [← MonoidHom.comp_assoc]
      exact (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff
        (MulAut.conjNormal s).toMonoidHom (MulAut.conjNormal s).surjective _).mpr hres
    exact (f s).isSemisimpleRepresentation_range
  exact isSemisimpleRepresentation_of_iSup_eq_top hf (iSup_range_indV_mk_eq_top _ ρ)

/-- **Induction preserves semisimplicity when a normal subgroup of invertible index is contained in
the inducing subgroup.** Let `N ≤ H ≤ G` with `N` normal in `G` and `[G : N]` invertible in `k` (so
finite). The induced representation of a finite-dimensional semisimple representation of `H` is
semisimple. -/
theorem isSemisimpleRepresentation_ind (ρ : Representation k H U) (hNH : N ≤ H)
    [NeZero (N.index : k)] [FiniteDimensional k U] [ρ.IsSemisimpleRepresentation] :
    (ind H.subtype ρ).IsSemisimpleRepresentation := by
  -- The restriction of `ρ` to `N`, along the inclusion `N → H`, is semisimple.
  have hres : IsSemisimpleRepresentation (ρ.comp (Subgroup.inclusion hNH)) := by
    have := isSemisimpleRepresentation_comp_subtype ρ (N.subgroupOf H)
    have e : ρ.comp (Subgroup.inclusion hNH) =
        (ρ.comp (N.subgroupOf H).subtype).comp
          (Subgroup.subgroupOfEquivOfLe hNH).symm.toMonoidHom :=
      MonoidHom.ext fun _ ↦ rfl
    rw [e, MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      (Subgroup.subgroupOfEquivOfLe hNH).symm.surjective]
    infer_instance
  have := isSemisimpleRepresentation_ind_comp_subtype ρ hNH
  exact isSemisimpleRepresentation_of_comp_subtype _ N

/-- **The semisimplification of an induced representation depends only on the semisimplification
of the inducing one.** For a finite-index subgroup `H` and a finite-dimensional representation `ρ`
of `H`, over any field, `(Ind_H^G ρ)^ss ≅ (Ind_H^G (ρ^ss))^ss`. Induction from a finite-index
subgroup is exact, so `Ind_H^G` of a composition series of `ρ` is a filtration of `Ind_H^G ρ` whose
subquotients are induced from the composition factors of `ρ`. -/
theorem nonempty_equiv_semisimplification_ind_semisimplification (ρ : Representation k H U)
    [H.FiniteIndex] [FiniteDimensional k U] :
    Nonempty ((ind H.subtype ρ).semisimplification.Equiv
      (ind H.subtype ρ.semisimplification).semisimplification) := by
  induction hn : Module.finrank k U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  by_cases hρ : ρ.IsSemisimpleRepresentation
  · -- A semisimple `ρ` is equivalent to `ρ^ss`, and so are the induced representations.
    obtain ⟨e⟩ := ρ.nonempty_equiv_semisimplification_iff.mpr hρ
    exact nonempty_equiv_semisimplification_of_equiv (Equiv.ind H.subtype e.symm)
  -- Otherwise `ρ` has a subrepresentation `X` other than `⊥` and `⊤`.
  obtain ⟨X, hX₀, hX₁⟩ : ∃ X : Subrepresentation ρ, X ≠ ⊥ ∧ X ≠ ⊤ := by
    by_contra! h
    exact hρ ⟨fun X ↦ (eq_or_ne X ⊥).elim (fun hX ↦ ⟨⊤, hX ▸ isCompl_bot_top⟩)
      fun hX ↦ ⟨⊥, h X hX ▸ isCompl_top_bot⟩⟩
  -- Both `X` and `U / X` have smaller dimension, so the statement holds for them.
  have hX₀' : X.toSubmodule ≠ ⊥ := fun h ↦ hX₀ (Subrepresentation.toSubmodule_injective h)
  have hX₁' : X.toSubmodule ≠ ⊤ := fun h ↦ hX₁ (Subrepresentation.toSubmodule_injective h)
  have hsum := Submodule.finrank_quotient_add_finrank X.toSubmodule
  have hpos := Submodule.one_le_finrank_iff.mpr hX₀'
  obtain ⟨eX⟩ := ih _ (hn ▸ Submodule.finrank_lt hX₁') X.toRepresentation rfl
  obtain ⟨eQ⟩ := ih _ (by omega) X.quotient rfl
  -- Induce the short exact sequence `0 → X → U → U / X → 0` and split its semisimplification.
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_prod_of_exact (X.subtype.ind H.subtype)
    (X.mkQ.ind H.subtype) (X.subtype.ind_injective H.subtype_injective X.subtype_injective)
    (X.mkQ.ind_surjective H.subtype X.mkQ_surjective)
    (X.subtype.ind_exact H.subtype_injective X.mkQ X.exact_subtype_mkQ)
  -- On the other side, `U^ss ≅ X^ss ⊕ Q^ss`, so `(Ind U^ss)^ss ≅ (Ind X^ss ⊕ Ind Q^ss)^ss`, which
  -- splits along the product.
  obtain ⟨e₂⟩ := X.nonempty_equiv_semisimplification_prod_quotient
  obtain ⟨e₃⟩ := nonempty_equiv_semisimplification_of_equiv
    ((Equiv.ind H.subtype e₂).trans (indProdEquiv _ _ _))
  obtain ⟨e₄⟩ := nonempty_equiv_semisimplification_prod_of_exact
    (IntertwiningMap.inl k (ind H.subtype X.toRepresentation.semisimplification)
      (ind H.subtype X.quotient.semisimplification))
    (IntertwiningMap.snd k _ _) LinearMap.inl_injective (IntertwiningMap.snd_surjective _ _)
    -- The underlying maps of `IntertwiningMap.inl` and `IntertwiningMap.snd` are `LinearMap.inl`
    -- and `LinearMap.snd`.
    Function.Exact.inl_snd
  exact ⟨e₁.trans ((eX.prodCongr eQ).trans (e₄.symm.trans e₃.symm))⟩

/-- **Induction commutes with semisimplification** when a normal subgroup of invertible index is
contained in the inducing subgroup. Let `N ≤ H ≤ G` with `N` normal in `G` and `[G : N]` invertible
in `k`. For a finite-dimensional representation `ρ` of `H`, the semisimplification of `Ind_H^G ρ`
is equivalent to `Ind_H^G` of the semisimplification of `ρ`. -/
theorem nonempty_equiv_semisimplification_ind (ρ : Representation k H U) (hNH : N ≤ H)
    [H.FiniteIndex] [NeZero (N.index : k)] [FiniteDimensional k U] :
    Nonempty ((ind H.subtype ρ).semisimplification.Equiv
      (ind H.subtype ρ.semisimplification)) := by
  -- `Ind_H^G (ρ^ss)` is semisimple, so it is its own semisimplification.
  have := isSemisimpleRepresentation_ind ρ.semisimplification hNH
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_ind_semisimplification ρ
  obtain ⟨e₂⟩ := (ind H.subtype ρ.semisimplification).nonempty_equiv_semisimplification_iff.mpr this
  exact ⟨e₁.trans e₂⟩

/-- **A representation whose induction is semisimple is semisimple.** Along an injective
homomorphism `φ : G' →* G`, if `Ind_{G'}^G ρ` is semisimple then so is `ρ`; no finiteness of the
index or of the dimension is needed. -/
theorem isSemisimpleRepresentation_of_ind {G' : Type*} [Group G'] {φ : G' →* G}
    (hφ : Function.Injective φ) (ρ : Representation k G' U)
    [(ind φ ρ).IsSemisimpleRepresentation] : ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_forall_exists_equivariant_projection]
  intro S
  -- An equivariant projection `Q` of `Ind ρ` onto the image of `Ind S`, evaluated on the
  -- generators `⟦1 ⊗ a⟧` and followed by the retraction `⟦φ x ⊗ a⟧ ↦ ρ x⁻¹ a`, is an equivariant
  -- projection of `ρ` onto `S`.
  let ι := S.subtype.ind φ
  obtain ⟨Q, hQid, hQG⟩ := Subrepresentation.exists_equivariant_projection ι.range
  refine S.exists_equivariant_projection_of_retract (fun g ↦ ind φ ρ (φ g)) (IndV.mk φ ρ 1)
    (IndV.retract hφ ρ) (ι.range.toSubmodule.subtype ∘ₗ Q)
    (fun a ↦ by simpa using IndV.retract_mk hφ ρ 1 a)
    (fun g a ↦ (ind_apply_map_mk_one φ ρ g a).symm) (IndV.retract_ind_apply hφ ρ)
    (fun g x ↦ by simpa using hQG (φ g) x) (fun a ha ↦ ?_) fun a ↦ ?_
  · have hι : ι (IndV.mk φ _ 1 ⟨a, ha⟩) = IndV.mk φ ρ 1 a := by
      rw [IntertwiningMap.ind_mk, Subrepresentation.coe_subtype]
    simpa using congrArg Subtype.val (hQid ⟨IndV.mk φ ρ 1 a, IndV.mk φ _ 1 ⟨a, ha⟩, hι⟩)
  -- The retraction is natural, so it carries the image of `Ind S` into `S`.
  obtain ⟨y, hy⟩ := (Q (IndV.mk φ ρ 1 a)).property
  rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hy]
  simp [ι, IntertwiningMap.retract_ind]

/-- **Induction preserves semisimplicity of the operators.** Suppose that the index of the normal
core of `H` is invertible in `k`; in characteristic zero this says that `H` has finite index in `G`.
If `H` acts on the finite-dimensional representation `ρ` by semisimple operators, then `G` acts on
the representation coinduced from `ρ` by semisimple operators. -/
theorem isSemisimple_coind_apply {ρ : Representation k H U} [FiniteDimensional k U]
    (hn : (H.normalCore.index : k) ≠ 0) (hρ : ∀ h, Module.End.IsSemisimple (ρ h)) (g : G) :
    Module.End.IsSemisimple (ρ.coind H.subtype g) := by
  have : H.normalCore.FiniteIndex := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le H.normalCore_le
  let e := coindVEquivPi H ρ
  have : Module.Finite k (coindV H.subtype ρ) := .equiv e.symm
  -- It suffices to prove that a power of the operator is semisimple. A power of `g` lies in the
  -- normal core, whose elements act componentwise, by operators of `ρ`.
  rw [← asGroupHom_apply, ← LinearMap.GeneralLinearGroup.isSemisimple_def,
    ← LinearMap.GeneralLinearGroup.isSemisimple_pow_iff hn, ← map_pow,
    LinearMap.GeneralLinearGroup.isSemisimple_def, asGroupHom_apply,
    e.isSemisimple_iff _ (e.conj (ρ.coind H.subtype (g ^ H.normalCore.index)))
      (LinearMap.ext fun f ↦ by simp [-map_pow]),
    coindVEquivPi_conj_coind_of_mem_normalCore _ _ (H.normalCore.pow_index_mem g)]
  exact .piMap fun _ ↦ hρ _

/-- **Induction preserves semisimplicity of the operators**, in the tensor model: the statement of
`Representation.isSemisimple_coind_apply` for `ind`. -/
theorem isSemisimple_ind_apply {ρ : Representation k H U} [FiniteDimensional k U]
    (hn : (H.normalCore.index : k) ≠ 0) (hρ : ∀ h, Module.End.IsSemisimple (ρ h)) (g : G) :
    Module.End.IsSemisimple (ind H.subtype ρ g) := by
  classical
  have : H.normalCore.FiniteIndex := ⟨fun h ↦ hn (by rw [h, Nat.cast_zero])⟩
  have : H.FiniteIndex := Subgroup.finiteIndex_of_le H.normalCore_le
  exact ((indCoindEquiv ρ).toLinearEquiv.isSemisimple_iff _ _
    ((indCoindEquiv ρ).isIntertwining' g)).2 (isSemisimple_coind_apply hn hρ g)

end Representation
