/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CenterFinite
public import TauCeti.RepresentationTheory.GKModule.Subquotient
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RepresentationTheory.Admissible.Quotient
import TauCeti.RepresentationTheory.GKModule.Length
import TauCeti.RepresentationTheory.GKModule.Schur
import TauCeti.RepresentationTheory.Isotypic.Decomposition
import TauCeti.RingTheory.Ideal.FiniteCodimension

/-!
# Finite length of Harish-Chandra modules

Let `M` be a `(𝔤, K)`-module over an algebraically closed field, and suppose that `K` commutes with
the action of the centre `Z = Z(U(𝔤))`. If an ideal of finite codimension of `Z` kills `M`, then
every irreducible subquotient `N' / N` of `M` has an infinitesimal character `χ : Z → k`, and only
finitely many characters `χ` occur.

So `M` has finite length as soon as, for each `χ` separately, the irreducible subquotients with
infinitesimal character `χ` are all seen by one finite-dimensional subspace `E` of `M`: for each of
them, `E` contains a vector of `N'` outside `N`. If `M` is admissible and `K` acts semisimply, it is
enough that one finite-dimensional representation of `K` has a nonzero map to each of these
subquotients. For instance, it is enough that finitely many `K`-types suffice to meet every
irreducible `(𝔤, K)`-module with infinitesimal character `χ`, which holds in particular if there are
only finitely many of these modules up to isomorphism.

Under this hypothesis, the following hold:

* an admissible `M` is a Harish-Chandra module, that is, finitely generated over `𝔤`, if and only if
  its annihilator in `Z` has finite codimension;
* a Harish-Chandra module has finite length.

The hypothesis is verified for `(𝔤𝔩₂(ℂ), O(2))` in
`TauCeti/RepresentationTheory/GL2/FiniteLength.lean`.

## Main statements

* `TauCeti.GKModule.exists_hasInfinitesimalCharacter_quotient_comap_incl_of_covBy`: an irreducible
  subquotient of `M` has an infinitesimal character, which vanishes on the annihilator of `M`.
* `TauCeti.GKModule.exists_finiteDimensional_forall_covBy`: if for each infinitesimal character
  a finite-dimensional subspace sees the irreducible subquotients with this character, then one
  finite-dimensional subspace sees all irreducible subquotients.
* `TauCeti.GKModule.exists_finiteDimensional_forall_intertwiningMap_ne_zero`: a finite-dimensional
  subspace that sees all subquotients to which a given finite-dimensional representation of `K` has
  a nonzero map.
* `TauCeti.GKModule.isHarishChandraModule_iff_finiteDimensional_quotient_ker_centralAction`:
  finite generation is equivalent to the finiteness of the action of the centre.
* `wellFoundedLT_and_wellFoundedGT_of_finiteDimensional_quotient_ker_centralAction`, in the
  namespace `TauCeti.GKModule`: finite length from the finiteness of the action of the centre.
* `TauCeti.GKModule.IsHarishChandraModule.wellFoundedLT_and_wellFoundedGT`,
  `TauCeti.GKModule.IsHarishChandraModule.wellFoundedLT_and_wellFoundedGT_of_intertwiningMap`:
  Harish-Chandra modules have finite length.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.
* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.GKModule

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V}

local notation "Z" => Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)

/-- **Infinitesimal characters of subquotients.** Let `M` be a module on which `K` commutes with the
centre and every central element satisfies a nonzero polynomial equation, for instance because the
annihilator of `M` in the centre has finite codimension. For consecutive `(𝔤, K)`-submodules
`N ⋖ N'`, the subquotient `N' / N` has an infinitesimal character `χ`, and `χ` vanishes on the
central elements that kill `M`. -/
theorem exists_hasInfinitesimalCharacter_quotient_comap_incl_of_covBy [IsAlgClosed k]
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (hint : ∀ z : Z, IsIntegral k (centralAction k 𝔤 V z)) {N N' : GKSubmodule M} (h : N ⋖ N') :
    ∃ χ : Z →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ ∧
        RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V) ≤
          RingHom.ker (χ : Z →+* k) := by
  have hirr := isIrreducible_quotient_comap_incl_of_covBy h
  have := hirr.nontrivial
  have hker := (ker_centralAction_le_of_injective N'.incl.toLieModuleHom (by simp)).trans <|
    ker_centralAction_le_of_surjective (N.comap N'.incl).mkQ.toLieModuleHom
      (by simpa using (N.comap N'.incl).mkQ_surjective)
  obtain ⟨χ, hχ⟩ := hirr.exists_hasInfinitesimalCharacter_of_isIntegral
    (fun g z ↦ map_centralAction_of_surjective _ (N.comap N'.incl).mkQ_surjective
      (map_centralAction_of_injective _ N'.incl_injective (hZ g z)))
    fun z ↦ by
      -- A polynomial that kills the operator of `z` on `M` also kills it on `N' / N`.
      obtain ⟨p, hp, hpz⟩ := hint z
      refine ⟨p, hp, ?_⟩
      rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at hpz ⊢
      have := hker (by rwa [RingHom.mem_ker, RingHom.coe_coe])
      rwa [RingHom.mem_ker, RingHom.coe_coe] at this
  exact ⟨χ, hχ, hχ.ker_centralAction_eq ▸ hker⟩

/-- **Subspaces that see the irreducible subquotients.** Let `M` be a module on which `K` commutes
with the centre, with annihilator of finite codimension in the centre. Suppose that for each `χ` a
finite-dimensional subspace of `M` contains, for all consecutive `(𝔤, K)`-submodules `N ⋖ N'` such
that `N' / N` has infinitesimal character `χ`, a vector of `N'` outside `N`. Then one
finite-dimensional subspace does so for all `N ⋖ N'`. -/
theorem exists_finiteDimensional_forall_covBy [IsAlgClosed k]
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    [FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V))]
    (hE : ∀ χ : Z →ₐ[k] k, ∃ E : Submodule k V, FiniteDimensional k E ∧
      ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' →
        HasInfinitesimalCharacter k 𝔤 (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ →
          ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    ∃ E : Submodule k V, FiniteDimensional k E ∧
      ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' → ∃ v ∈ E, v ∈ N' ∧ v ∉ N := by
  choose E hEfin hE using hE
  -- Instance search does not identify the ring structures on `Z` behind the two quotients, so the
  -- finiteness is passed explicitly.
  have := (@Ideal.finite_setOf_le_ker k Z k _ _ _ _ _ _
    (RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V)) ‹_›).to_subtype
  refine ⟨⨆ χ : {χ : Z →ₐ[k] k | RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V) ≤
    RingHom.ker (χ : Z →+* k)}, E χ, inferInstance, fun N N' h ↦ ?_⟩
  obtain ⟨χ, hχ, hker⟩ := exists_hasInfinitesimalCharacter_quotient_comap_incl_of_covBy hZ
    (@AlgHom.isIntegral_apply_of_finite_quotient_ker _ _ _ _ _ _ _ _ (centralAction k 𝔤 V) ‹_›) h
  obtain ⟨v, hv, hvN⟩ := hE χ h hχ
  exact ⟨v, Submodule.mem_iSup_of_mem (p := fun χ : {χ : Z →ₐ[k] k | RingHom.ker
    (centralAction k 𝔤 V : Z →+* Module.End k V) ≤ RingHom.ker (χ : Z →+* k)} ↦ E χ) ⟨χ, hker⟩ hv,
    hvN⟩

/-- **Subquotients seen by a finite-dimensional representation of `K`.** Let `M` be an admissible
module with semisimple action of `K`, and let `τ` be a finite-dimensional representation of `K`.
Then there is a finite-dimensional subspace of `M` that contains, for all `(𝔤, K)`-submodules `N`
and `N'` such that `τ` has a nonzero map to `N' / (N ∩ N')`, a vector of `N'` outside `N`. -/
theorem exists_finiteDimensional_forall_intertwiningMap_ne_zero
    [M.ρ.IsSemisimpleRepresentation] (hM : M.ρ.HasFiniteMultiplicities) {U : Type*}
    [AddCommGroup U] [Module k U] [FiniteDimensional k U] (τ : Representation k K U) :
    ∃ E : Submodule k V, FiniteDimensional k E ∧ ∀ (N N' : GKSubmodule M)
      (f : IntertwiningMap τ ((M.submodule N').quotient (N.comap N'.incl)).ρ), f ≠ 0 →
        ∃ v ∈ E, v ∈ N' ∧ v ∉ N := by
  have := hM.finiteDimensional_of_finiteDimensional τ
  refine ⟨M.ρ.isotypicComponent τ, range_evalTensor M.ρ τ ▸ inferInstance, fun N N' f hf ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (IntertwiningMap.ext (LinearMap.ext h))
  obtain ⟨s, hs⟩ := exists_intertwiningMap_mkQ_eq_and_notMem N N'
  exact ⟨s (f u), by
    simpa using apply_mem_isotypicComponent (N'.incl.toIntertwiningMap.comp (s.comp f)) u,
    (s (f u)).property, (hs _).2 hu⟩

section FiniteLength

variable [IsAlgClosed k]

/-- **Finite generation and `Z`-finiteness.** Let `M` be an admissible module on which `K` commutes
with the centre. Suppose that for each `χ` a finite-dimensional subspace of `M` contains, for all
consecutive `(𝔤, K)`-submodules `N ⋖ N'` such that `N' / N` has infinitesimal character `χ`, a
vector of `N'` outside `N`. Then `M` is finitely generated over `𝔤` if and only if its annihilator
in the centre has finite codimension. -/
theorem isHarishChandraModule_iff_finiteDimensional_quotient_ker_centralAction
    (hM : M.ρ.HasFiniteMultiplicities)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (hE : ∀ χ : Z →ₐ[k] k, ∃ E : Submodule k V, FiniteDimensional k E ∧
      ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' →
        HasInfinitesimalCharacter k 𝔤 (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ →
          ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    M.IsHarishChandraModule ↔
      FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V)) := by
  refine ⟨fun h ↦ h.finiteDimensional_quotient_ker_centralAction hZ, fun _ ↦ ?_⟩
  obtain ⟨E, _, h⟩ := exists_finiteDimensional_forall_covBy hZ hE
  exact (isHarishChandraModule_iff _).2 ⟨hM, exists_lieSpan_eq_top_of_forall_covBy h⟩

/-- **Finite length from `Z`-finiteness.** Let `M` be a module on which `K` commutes with the
centre, with annihilator of finite codimension in the centre. Suppose that for each `χ` a
finite-dimensional subspace of `M` contains, for all consecutive `(𝔤, K)`-submodules `N ⋖ N'` such
that `N' / N` has infinitesimal character `χ`, a vector of `N'` outside `N`. Then the `(𝔤,
K)`-submodules of `M` satisfy both chain conditions. Admissibility is not needed. -/
theorem wellFoundedLT_and_wellFoundedGT_of_finiteDimensional_quotient_ker_centralAction
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    [FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V))]
    (hE : ∀ χ : Z →ₐ[k] k, ∃ E : Submodule k V, FiniteDimensional k E ∧
      ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' →
        HasInfinitesimalCharacter k 𝔤 (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ →
          ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    WellFoundedLT (GKSubmodule M) ∧ WellFoundedGT (GKSubmodule M) :=
  let ⟨_, _, h⟩ := exists_finiteDimensional_forall_covBy hZ hE
  wellFoundedLT_and_wellFoundedGT_of_forall_covBy h

namespace IsHarishChandraModule

/-- **Harish-Chandra modules have finite length.** Let `M` be a Harish-Chandra module on which `K`
commutes with the centre. Suppose that for each `χ` a finite-dimensional subspace of `M` contains,
for all consecutive `(𝔤, K)`-submodules `N ⋖ N'` such that `N' / N` has infinitesimal character `χ`,
a vector of `N'` outside `N`. Then the `(𝔤, K)`-submodules of `M` satisfy both chain conditions. -/
theorem wellFoundedLT_and_wellFoundedGT (hM : M.IsHarishChandraModule)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (hE : ∀ χ : Z →ₐ[k] k, ∃ E : Submodule k V, FiniteDimensional k E ∧
      ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' →
        HasInfinitesimalCharacter k 𝔤 (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ →
          ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    WellFoundedLT (GKSubmodule M) ∧ WellFoundedGT (GKSubmodule M) := by
  have := hM.finiteDimensional_quotient_ker_centralAction hZ
  exact wellFoundedLT_and_wellFoundedGT_of_finiteDimensional_quotient_ker_centralAction hZ hE

/-- **Harish-Chandra modules have finite length, by `K`-types.** Let `M` be a Harish-Chandra module
with semisimple action of `K`, commuting with the centre. Suppose that for each `χ` there is a
finite-dimensional representation `τ χ` of `K`, for instance a finite sum of `K`-types, with a
nonzero map to every irreducible subquotient of `M` with infinitesimal character `χ`. Then the
`(𝔤, K)`-submodules of `M` satisfy both chain conditions. -/
theorem wellFoundedLT_and_wellFoundedGT_of_intertwiningMap
    [M.ρ.IsSemisimpleRepresentation] (hM : M.IsHarishChandraModule)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    {U : (Z →ₐ[k] k) → Type*} [∀ χ, AddCommGroup (U χ)] [∀ χ, Module k (U χ)]
    [∀ χ, FiniteDimensional k (U χ)] (τ : ∀ χ, Representation k K (U χ))
    (hτ : ∀ χ ⦃N N' : GKSubmodule M⦄, N ⋖ N' →
      HasInfinitesimalCharacter k 𝔤 (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) χ →
        ∃ f : IntertwiningMap (τ χ) ((M.submodule N').quotient (N.comap N'.incl)).ρ, f ≠ 0) :
    WellFoundedLT (GKSubmodule M) ∧ WellFoundedGT (GKSubmodule M) :=
  hM.wellFoundedLT_and_wellFoundedGT hZ fun χ ↦
    let ⟨E, hE, h⟩ :=
      exists_finiteDimensional_forall_intertwiningMap_ne_zero hM.hasFiniteMultiplicities (τ χ)
    ⟨E, hE, fun N N' hN hχ ↦ let ⟨f, hf⟩ := hτ χ hN hχ; h N N' f hf⟩

end IsHarishChandraModule

end FiniteLength

end TauCeti.GKModule
