/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.StablyPseudoCoherent

/-!
# Pseudoflat modules

Let `A` be a commutative topological ring. The predicate `TauCeti.Huber.IsPseudoFlat A B m`
tests whether tensoring with `B` preserves the inclusion of the relations of a finite free
presentation whenever the quotient is stably `m`-pseudocoherent. This is the vanishing of
the first Tor group for that quotient. We work directly with the tensor test throughout.

* `IsPseudoFlat.injective_rTensor` applies to finite projective presentations in any universe.
* `IsPseudoFlat.iff_injective_rTensor` gives the equivalent test in the universe of the ring.
* `IsPseudoFlat.of_flat` and `IsPseudoFlat.mono` give flat modules as examples and allow
  increasing the index `m`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  Definition 2.4.4 and Remark 2.4.5. We use the stably pseudocoherent test objects throughout.
-/

public section

namespace TauCeti.Huber

universe u

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (B : Type*) [AddCommMonoid B] [Module A B] (m : ℕ∞)

/-- An `A`-module `B` is `m`-pseudoflat if the inclusion of the kernel of any finite free
presentation of a stably `m`-pseudocoherent module stays injective after tensoring with `B`. -/
@[mk_iff]
structure IsPseudoFlat : Prop where
  /-- The finite free test for pseudoflatness. -/
  out (n : ℕ) (K : Submodule A (Fin n → A)) :
    IsStablyPseudoCoherent A ((Fin n → A) ⧸ K) m → Function.Injective (K.subtype.rTensor B)

namespace IsPseudoFlat

variable {A B m}

/-- Flat modules are `m`-pseudoflat for every `m`. -/
@[simp]
theorem of_flat [Module.Flat A B] : IsPseudoFlat A B m :=
  ⟨fun _ K _ ↦ Module.Flat.rTensor_preserves_injective_linearMap K.subtype K.subtype_injective⟩

/-- Increasing the index reduces the class of modules on which injectivity must be tested. -/
theorem mono {n : ℕ∞} (h : IsPseudoFlat A B m) (hmn : m ≤ n) : IsPseudoFlat A B n :=
  ⟨fun d K hK ↦ h.out d K (hK.mono hmn)⟩

/-- The test applies to a finite projective presentation in any universe. Pull back the
relations to a finite free cover and use a section to split the map on relations. -/
theorem injective_rTensor (h : IsPseudoFlat A B m) {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] (K : Submodule A P)
    (hK : IsStablyPseudoCoherent A (P ⧸ K) m) : Function.Injective (K.subtype.rTensor B) := by
  obtain ⟨d, p, hp⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hps (x : P) : p (s x) = x := LinearMap.congr_fun hs x
  have hL : IsStablyPseudoCoherent A ((Fin d → A) ⧸ K.comap p) m := by
    have e := (K.mkQ.comp p).quotKerEquivOfSurjective (K.mkQ_surjective.comp hp)
    rw [LinearMap.ker_comp, Submodule.ker_mkQ] at e
    exact hK.of_equiv e.symm
  let i : K →ₗ[A] K.comap p := s.restrict fun x hx ↦ by
    rwa [Submodule.mem_comap, hps]
  let j : K.comap p →ₗ[A] K := p.restrict fun _ hx ↦ hx
  have hji : j.comp i = LinearMap.id := by
    ext x
    simp [i, j, hps]
  have hi : Function.Injective (i.rTensor B) :=
    LinearMap.injective_of_comp_eq_id _ (j.rTensor B) (by
      rw [← LinearMap.rTensor_comp, hji, LinearMap.rTensor_id])
  have sq : (K.comap p).subtype.comp i = s.comp K.subtype := by
    ext x
    simp [i]
  intro x y hxy
  apply hi
  apply h.out d _ hL
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, sq]
  simp only [LinearMap.rTensor_comp_apply, hxy]

/-- Equivalently, test submodules of finite projective modules in the universe of the ring.
The forward implication in arbitrary universes is `IsPseudoFlat.injective_rTensor`. -/
theorem iff_injective_rTensor : IsPseudoFlat A B m ↔
    ∀ (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
      (K : Submodule A P), IsStablyPseudoCoherent A (P ⧸ K) m →
        Function.Injective (K.subtype.rTensor B) :=
  ⟨fun h _ _ _ _ _ ↦ h.injective_rTensor, fun h ↦ ⟨fun d ↦ h (Fin d → A)⟩⟩

end IsPseudoFlat

end TauCeti.Huber
