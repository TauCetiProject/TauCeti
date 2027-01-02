/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
import TauCeti.LinearAlgebra.Eigenspace.Aeval

/-!
# Schur's lemma for admissible `(𝔤, K)`-modules and infinitesimal characters

Let `M` be an irreducible admissible `(𝔤, K)`-module over an algebraically closed field `k`. Every
endomorphism of `M` as a `(𝔤, K)`-module is a scalar. The proof uses admissibility in place of a
countability hypothesis: every vector is `K`-finite, so `M` contains an irreducible
`K`-subrepresentation `σ`, and `Hom_K(σ, M)` is a nonzero finite-dimensional space on which the
endomorphism acts by composition. An eigenvector `φ` for an eigenvalue `c` gives a nonzero vector
in the eigenspace of `f` for `c`, which is a `(𝔤, K)`-submodule, hence everything.

The centre `Z(U(𝔤))` of the enveloping algebra acts on `M` by endomorphisms of the Lie module
(`TauCeti.UniversalEnvelopingAlgebra.centralAction_lie`). When these also commute with `K`, which
holds when `Ad(K)` fixes `Z(U(𝔤))`, the centre acts by scalars, so an irreducible admissible
`(𝔤, K)`-module has an infinitesimal character.

## Main definitions

* `TauCeti.GKModule.centralActionHom`: the action of a central element of `U(𝔤)` that commutes with
  `K`, as an endomorphism of a `(𝔤, K)`-module.

## Main statements

* `TauCeti.GKModule.IsIrreducible.injective_of_ne_zero`,
  `TauCeti.GKModule.IsIrreducible.surjective_of_ne_zero`: a nonzero morphism out of an irreducible
  `(𝔤, K)`-module is injective, and one into an irreducible `(𝔤, K)`-module is surjective.
* `TauCeti.GKModule.IsIrreducible.of_surjective`: a nonzero quotient of an irreducible
  `(𝔤, K)`-module is irreducible.
* `TauCeti.GKModule.IsIrreducible.bijective_iff_apply_ne_zero` tests an isomorphism
  between irreducible modules on one nonzero vector.
* `TauCeti.GKModule.exists_ne_zero_apply_eq_smul`: an endomorphism of a nonzero admissible
  `(𝔤, K)`-module over an algebraically closed field has an eigenvector.
* `TauCeti.GKModule.IsIrreducible.apply_eq_smul_of_apply_eq_smul`: an endomorphism of an
  irreducible `(𝔤, K)`-module that has an eigenvector is a scalar.
* `TauCeti.GKModule.IsIrreducible.exists_forall_apply_eq_smul`: **Schur's lemma** for irreducible
  admissible `(𝔤, K)`-modules over an algebraically closed field.
* `TauCeti.GKModule.IsIrreducible.existsUnique_units_forall_apply_eq_smul` identifies
  the unique scalar unit acting as a given automorphism in this setting.
* `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter`: an irreducible admissible
  `(𝔤, K)`-module on which `K` commutes with the centre has an infinitesimal character.
* `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_isIntegral`: the same without
  admissibility, when every central element satisfies a polynomial equation on the module.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.GKModule

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V}

section Nonzero

variable {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {N : GKModule Ad W}

/-- **Schur's lemma, injectivity**: a morphism out of an irreducible `(𝔤, K)`-module that is nonzero
at some vector is injective. -/
theorem IsIrreducible.injective_of_ne_zero (hM : M.IsIrreducible) (φ : Hom M N) {v : V}
    (hv : φ v ≠ 0) : Function.Injective φ :=
  Hom.ker_eq_bot_iff.1 <| (hM.eq_bot_or_eq_top φ.ker).resolve_right fun h ↦
    hv (Hom.mem_ker.1 (h ▸ GKSubmodule.mem_top v))

/-- **Schur's lemma, surjectivity**: a morphism into an irreducible `(𝔤, K)`-module that is nonzero
at some vector is surjective. -/
theorem IsIrreducible.surjective_of_ne_zero (hN : N.IsIrreducible) (φ : Hom M N) {v : V}
    (hv : φ v ≠ 0) : Function.Surjective φ :=
  Hom.range_eq_top_iff.1 <| (hN.eq_bot_or_eq_top φ.range).resolve_left fun h ↦
    hv (GKSubmodule.mem_bot.1 (h ▸ Hom.mem_range.2 ⟨v, rfl⟩))

/-- A morphism between irreducible modules is bijective exactly when it is nonzero
on a specified nonzero vector. -/
theorem IsIrreducible.bijective_iff_apply_ne_zero (hM : M.IsIrreducible)
    (hN : N.IsIrreducible) (φ : Hom M N) {v : V} (hv : v ≠ 0) :
    Function.Bijective φ ↔ φ v ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hM.injective_of_ne_zero φ h,
    hN.surjective_of_ne_zero φ h⟩⟩
  rw [← map_zero φ]
  exact h.1.ne hv

/-- A nonzero quotient of an irreducible `(𝔤, K)`-module is irreducible. -/
theorem IsIrreducible.of_surjective [Nontrivial W] (hM : M.IsIrreducible) (φ : Hom M N)
    (hφ : Function.Surjective φ) : N.IsIrreducible := by
  refine IsIrreducible.mk fun S hS ↦ (GKSubmodule.comap_eq_top_iff hφ).1 ?_
  exact (hM.eq_bot_or_eq_top _).resolve_left fun h ↦ hS (GKSubmodule.eq_bot_of_comap_eq_bot hφ h)

end Nonzero

/-- Over an algebraically closed field, an endomorphism of a nonzero admissible `(𝔤, K)`-module has
an eigenvector. No irreducibility is assumed. -/
theorem exists_ne_zero_apply_eq_smul [IsAlgClosed k] [Nontrivial V]
    (hadm : M.ρ.HasFiniteMultiplicities) (f : Hom M M) :
    ∃ (c : k) (v : V), v ≠ 0 ∧ f v = c • v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨σ, hσ0, hσ⟩ := exists_isIrreducible_subrepresentation_of_isGFinite (M.isGFinite v) hv
  have := (hasFiniteMultiplicities_iff _).1 hadm σ hσ
  -- `f` acts on the nonzero finite-dimensional space `Hom_K(σ, M)` by composition.
  let F := IntertwiningMap.llcomp σ.toRepresentation M.ρ M.ρ f.toIntertwiningMap
  have : Nontrivial (IntertwiningMap σ.toRepresentation M.ρ) :=
    ⟨⟨σ.subtype, 0, (Subrepresentation.subtype_eq_zero_iff σ).not.2 hσ0⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue F
  obtain ⟨φ, hφ⟩ := hc.exists_hasEigenvector
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! h
    exact hφ.2 (IntertwiningMap.ext (LinearMap.ext h))
  exact ⟨c, φ w, hw, by
    simpa [F, ← IntertwiningMap.comp_def] using congrArg (fun ψ : IntertwiningMap _ _ ↦ ψ w)
      (Module.End.mem_eigenspace_iff.1 hφ.1)⟩

/-- If an endomorphism of an irreducible `(𝔤, K)`-module has an eigenvector, then it is the scalar
given by the eigenvalue. -/
theorem IsIrreducible.apply_eq_smul_of_apply_eq_smul (hM : M.IsIrreducible) {f : Hom M M} {c : k}
    {w : V} (hw : w ≠ 0) (hfw : f w = c • w) (v : V) : f v = c • v := by
  -- The eigenspace of `f` for `c` is a `(𝔤, K)`-submodule containing `w ≠ 0`, hence everything.
  have hN : f.eigenspace c = ⊤ :=
    (hM.eq_bot_or_eq_top _).resolve_left fun h ↦
      hw (GKSubmodule.mem_bot.1 (h ▸ Hom.mem_eigenspace.2 hfw))
  exact Hom.mem_eigenspace.1 (hN ▸ GKSubmodule.mem_top v)

/-- **Schur's lemma for admissible `(𝔤, K)`-modules.** Over an algebraically closed field, an
endomorphism of an irreducible admissible `(𝔤, K)`-module is a scalar. -/
theorem IsIrreducible.exists_forall_apply_eq_smul [IsAlgClosed k] (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) (f : Hom M M) : ∃ c : k, ∀ v, f v = c • v := by
  have := hM.nontrivial
  obtain ⟨c, w, hw, hfw⟩ := exists_ne_zero_apply_eq_smul hadm f
  exact ⟨c, hM.apply_eq_smul_of_apply_eq_smul hw hfw⟩

/-- Over an algebraically closed field every bijective endomorphism of an irreducible
admissible module acts by multiplication by a unique scalar unit. -/
theorem IsIrreducible.existsUnique_units_forall_apply_eq_smul [IsAlgClosed k]
    (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities)
    (f : Hom M M) (hf : Function.Bijective f) : ∃! c : kˣ, ∀ v, f v = (c : k) • v := by
  have := hM.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨a, ha⟩ := hM.exists_forall_apply_eq_smul hadm f
  have h : a ≠ 0 := by
    intro h
    exact (hM.bijective_iff_apply_ne_zero hM f hv).mp hf (by rw [ha, h, zero_smul])
  refine ⟨Units.mk0 a h, ha, fun b hb ↦ Units.ext ?_⟩
  exact smul_left_injective k hv ((hb v).symm.trans (ha v))

/-- The action on `M` of an element of the centre of `U(𝔤)` that commutes with `K`, as an
endomorphism of the `(𝔤, K)`-module. -/
noncomputable def centralActionHom (M : GKModule Ad V)
    (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤))
    (hz : ∀ (g : K) (v : V), M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) :
    Hom M M :=
  ⟨{ centralAction k 𝔤 V z with map_lie' := centralAction_lie z _ _ }, fun g v ↦ by
    simpa only [LieModuleHom.coe_mk] using (hz g v).symm⟩

@[simp]
theorem centralActionHom_apply (M : GKModule Ad V)
    (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤))
    (hz : ∀ (g : K) (v : V), M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (v : V) : M.centralActionHom z hz v = centralAction k 𝔤 V z v := by
  simp only [centralActionHom, Hom.coe_mk, LieModuleHom.coe_mk]

/-- **An irreducible admissible `(𝔤, K)`-module has an infinitesimal character** when `K` commutes
with the action of the centre `Z(U(𝔤))`, as it does when `Ad(K)` fixes `Z(U(𝔤))`. Every central
element acts by a scalar by Schur's lemma, and these scalars form an algebra character. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter [IsAlgClosed k] (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities)
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ := by
  refine exists_hasInfinitesimalCharacter_iff.2 fun z ↦ ?_
  simpa only [centralActionHom_apply] using
    hM.exists_forall_apply_eq_smul hadm (M.centralActionHom z fun g ↦ hZ g z)

/-- **An irreducible `(𝔤, K)`-module on which every element of the centre of `U(𝔤)` satisfies a
nonzero polynomial equation has an infinitesimal character** when `K` commutes with the centre.
Admissibility is not needed. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_isIntegral [IsAlgClosed k]
    (hM : M.IsIrreducible)
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (hint : ∀ z, IsIntegral k (centralAction k 𝔤 V z)) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ := by
  have := hM.nontrivial
  refine exists_hasInfinitesimalCharacter_iff.2 fun z ↦ ?_
  -- The operator of `z` is a root of a nonzero polynomial, so it has an eigenvector.
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨c, -, hc⟩ := Module.End.exists_isRoot_hasEigenvalue_of_aeval_apply_eq_zero
    (IsAlgClosed.splits _) (minpoly.ne_zero (hint z)) hv
    (LinearMap.congr_fun (minpoly.aeval _ _) v)
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  let f := M.centralActionHom z fun g ↦ hZ g z
  have hf (v : V) : f v = centralAction k 𝔤 V z v := M.centralActionHom_apply ..
  refine ⟨c, fun v ↦ ?_⟩
  rw [← hf]
  exact hM.apply_eq_smul_of_apply_eq_smul hw.2 ((hf w).trans hw.apply_eq_smul) v

end TauCeti.GKModule
