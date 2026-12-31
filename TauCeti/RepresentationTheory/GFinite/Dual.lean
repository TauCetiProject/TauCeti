/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Admissible
import TauCeti.RepresentationTheory.Admissible.Quotient
import TauCeti.RepresentationTheory.Irreducible.Dual
import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# `G`-finite linear forms on a semisimple representation

Let `ρ` be a semisimple representation of a group `G` on a vector space `V`, in general of infinite
dimension. The dual `ρ.dual` on `Dual k V` is too large for duality: it is neither locally finite
nor does its dual give back `V`. This file studies the representations `τ` which consist of
`G`-finite linear forms, that is, every vector of `τ` is `G`-finite and there is an injective
intertwining map `i : τ → ρ.dual`. The largest one is `ρ.dual.gFiniteSubrepresentation`.

Such a `τ` is again semisimple, and it has finite multiplicities if `ρ` has. In that case every
`G`-finite linear form on `τ` is evaluation at a vector of `V`. Together with the fact that the
`G`-finite linear forms separate the `G`-finite vectors, this gives the biduality of admissible
`(𝔤, K)`-modules (`TauCeti/RepresentationTheory/GKModule/Contragredient/Biduality.lean`). No
topology on `G` or `V` and no assumption on the field is needed.

Finite multiplicities cannot be dropped: if `G` is trivial, then every linear form is `G`-finite,
and an infinite-dimensional space is not its own double dual.

## Main statements

* `Representation.IsGFinite.exists_dual_apply_ne_zero`: the `G`-finite linear forms on a semisimple
  representation separate the `G`-finite vectors from `0`.
* `Representation.IntertwiningMap.isSemisimpleRepresentation_of_injective_dual`: a representation on
  `G`-finite linear forms on a semisimple representation is semisimple.
* `Representation.HasFiniteMultiplicities.of_injective_dual`: it has finite multiplicities if the
  given representation has.
* `Representation.HasFiniteMultiplicities.exists_forall_apply_eq`: in that case, its `G`-finite
  linear forms are the evaluations at vectors.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 3.
-/

public section

open Module

namespace Representation

variable {k G V U : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U]
  [Module k U] {ρ : Representation k G V} {τ : Representation k G U}

/-- **The `G`-finite linear forms separate points**: on a nonzero `G`-finite vector of a semisimple
representation, some `G`-finite linear form does not vanish. -/
theorem IsGFinite.exists_dual_apply_ne_zero [ρ.IsSemisimpleRepresentation] {v : V}
    (hv : ρ.IsGFinite v) (h0 : v ≠ 0) : ∃ f : Dual k V, ρ.dual.IsGFinite f ∧ f v ≠ 0 := by
  obtain ⟨S, hS, hvS⟩ := (ρ.isGFinite_iff_exists_subrepresentation v).1 hv
  -- Compose a linear form on the finite-dimensional `S` with an equivariant projection onto `S`.
  obtain ⟨p, hp, hpG⟩ := S.exists_equivariant_projection
  let q : IntertwiningMap ρ S.toRepresentation :=
    p.intertwiningMap_of_isIntertwiningMap ρ S.toRepresentation fun g v ↦ Subtype.ext (hpG g v)
  obtain ⟨h, hh⟩ : ∃ h : Dual k S.toSubmodule, h ⟨v, hvS⟩ ≠ 0 := by
    by_contra! H
    exact h0 (congrArg Subtype.val ((forall_dual_apply_eq_zero_iff k _).1 H))
  refine ⟨q.dualMap h, (IsGFinite.of_finiteDimensional h).map q.dualMap, ?_⟩
  rw [IntertwiningMap.dualMap_apply_apply]
  simpa [q, hp ⟨v, hvS⟩] using hh

/-! ### Restriction to finite-dimensional spaces of linear forms -/

/-- For a finite-dimensional space `U` of linear forms on `V`, every linear form on `U` is
evaluation at a vector of `V`. -/
private theorem dualHomEquiv_surjective [FiniteDimensional k U] {i : IntertwiningMap τ ρ.dual}
    (hi : Function.Injective i) : Function.Surjective (dualHomEquiv τ ρ i) := by
  intro φ
  obtain ⟨v, hv⟩ := (LinearMap.flip_surjective_iff₁ (B := i.toLinearMap)).2 hi φ
  exact ⟨v, LinearMap.ext fun u ↦ by simpa using LinearMap.congr_fun hv u⟩

private theorem isSemisimpleRepresentation_of_injective_dual_of_finiteDimensional
    [ρ.IsSemisimpleRepresentation] [FiniteDimensional k U] {i : IntertwiningMap τ ρ.dual}
    (hi : Function.Injective i) : τ.IsSemisimpleRepresentation :=
  have := (dualHomEquiv τ ρ i).isSemisimpleRepresentation_of_surjective (dualHomEquiv_surjective hi)
  (dualDualEquiv τ).isSemisimpleRepresentation_iff.2 inferInstance

/-- **Locally finite spaces of linear forms on a semisimple representation are semisimple.** -/
theorem IntertwiningMap.isSemisimpleRepresentation_of_injective_dual
    [ρ.IsSemisimpleRepresentation] (i : IntertwiningMap τ ρ.dual) (hi : Function.Injective i)
    (hτ : ∀ u, τ.IsGFinite u) : τ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_iSup_eq_top (σ := τ.cyclicSubrepresentation) (fun u ↦ ?_)
    (eq_top_iff.2 fun u _ ↦ Submodule.mem_iSup_of_mem u (mem_cyclicSubrepresentation_self u))
  have : FiniteDimensional k (τ.cyclicSubrepresentation u).toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation]
    exact (isGFinite_iff _ u).1 (hτ u)
  refine isSemisimpleRepresentation_of_injective_dual_of_finiteDimensional
    (i := i.comp (τ.cyclicSubrepresentation u).subtype) fun _ _ h ↦ Subtype.ext (hi ?_)
  simpa using h

namespace HasFiniteMultiplicities

/-- **Locally finite spaces of linear forms on a semisimple representation with finite
multiplicities have finite multiplicities.** -/
theorem of_injective_dual [ρ.IsSemisimpleRepresentation] (hρ : ρ.HasFiniteMultiplicities)
    (i : IntertwiningMap τ ρ.dual) (hi : Function.Injective i) (hτ : ∀ u, τ.IsGFinite u) :
    τ.HasFiniteMultiplicities := by
  refine τ.hasFiniteMultiplicities_iff.2 fun S hS ↦ ?_
  have := hS.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : S.toSubmodule)
  have : FiniteDimensional k S.toSubmodule :=
    hS.finiteDimensional_of_isGFinite ((S.isGFinite_toRepresentation_iff u).2 (hτ u)) hu
  -- An intertwining map `S → τ` is an invariant pairing of `S` and `V`, that is, a map `V → S^*`.
  have := hS.dual
  have : FiniteDimensional k (IntertwiningMap ρ S.toRepresentation.dual) :=
    hρ.finiteDimensional_intertwiningMap_right S.toRepresentation.dual
  -- Instance search does not find this instance through the module structure of the dual.
  let _ : AddCommGroup (IntertwiningMap ρ S.toRepresentation.dual) :=
    IntertwiningMap.instAddCommGroup ρ S.toRepresentation.dual
  refine Module.Finite.of_injective ((dualHomEquiv S.toRepresentation ρ).toLinearMap ∘ₗ
    IntertwiningMap.llcomp S.toRepresentation _ _ i)
    ((dualHomEquiv S.toRepresentation ρ).injective.comp fun φ φ' h ↦ ?_)
  exact IntertwiningMap.ext (LinearMap.ext fun u ↦ hi congr($h u))

/-- **The `G`-finite linear forms on a locally finite space `U` of linear forms on `V` are the
evaluations at the vectors of `V`**, if the representation on `V` is semisimple with finite
multiplicities. -/
theorem exists_forall_apply_eq [ρ.IsSemisimpleRepresentation] (hρ : ρ.HasFiniteMultiplicities)
    (i : IntertwiningMap τ ρ.dual) (hi : Function.Injective i) (hτ : ∀ u, τ.IsGFinite u)
    {l : Dual k U} (hl : τ.dual.IsGFinite l) : ∃ v, ∀ u, i u v = l u := by
  -- `E` is finite-dimensional and contains `l`, and `S` is the `E`-isotypic component of `V`.
  obtain ⟨E, hE, hlE⟩ := (τ.dual.isGFinite_iff_exists_subrepresentation l).1 hl
  let S := ρ.isotypicComponent E.toRepresentation
  have : FiniteDimensional k S :=
    hρ.finiteDimensional_isotypicComponent (W := E.toSubmodule) E.toRepresentation
  -- It is enough that `l` vanishes on the forms which vanish on `S`.
  suffices h : ∀ u, (∀ v ∈ S, i u v = 0) → l u = 0 by
    let Φ := S.map i.toLinearMap.flip
    have hl : l ∈ Φ.dualCoannihilator.dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator l).2 fun u hu ↦ h u fun v hv ↦ ?_
      simpa using (Submodule.mem_dualCoannihilator u).1 hu _ (Submodule.mem_map_of_mem hv)
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hl
    obtain ⟨v, -, hv⟩ := hl
    exact ⟨v, fun u ↦ by simpa using LinearMap.congr_fun hv u⟩
  intro u hu
  obtain ⟨P, hP, huP⟩ := (τ.isGFinite_iff_exists_subrepresentation u).1 (hτ u)
  -- On the finite-dimensional `P` containing `u`, every form in `E` is evaluation at a vector of
  -- `V`, and these vectors can be chosen equivariantly. Then they lie in `S`, on which `u`
  -- vanishes.
  let j : IntertwiningMap P.toRepresentation ρ.dual := i.comp P.subtype
  obtain ⟨s, hs⟩ := (dualHomEquiv _ ρ j).exists_comp_eq_id_of_surjective
    (dualHomEquiv_surjective fun _ _ h ↦ Subtype.ext (hi (by simpa [j] using h)))
  let ψ : IntertwiningMap E.toRepresentation P.toRepresentation.dual :=
    P.subtype.dualMap.comp E.subtype
  let e : E.toSubmodule := ⟨l, hlE⟩
  let p : P.toSubmodule := ⟨u, huP⟩
  have h1 : dualHomEquiv _ ρ j (s (ψ e)) = ψ e := by
    rw [← IntertwiningMap.comp_apply, hs, IntertwiningMap.id_apply]
  have h2 : dualHomEquiv _ ρ j (s (ψ e)) p = 0 := by
    simpa [j, p] using hu _ (apply_mem_isotypicComponent (s.comp ψ) e)
  simpa [ψ, e, p] using (LinearMap.congr_fun h1 p).symm.trans h2

end HasFiniteMultiplicities

end Representation
