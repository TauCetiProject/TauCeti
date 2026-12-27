/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.ModuleTopology.StablyPseudoCoherent
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Pseudoflat modules

Let `A` be a commutative topological ring. The predicate `TauCeti.Huber.IsPseudoFlat A B m`
tests whether tensoring with `B` preserves the inclusion of the relations of a finite free
presentation whenever the quotient is stably `m`-pseudocoherent. This is the vanishing of
the first Tor group for that quotient. We work directly with the tensor test throughout.

* `IsPseudoFlat.of_equiv` transports pseudoflatness along a linear equivalence.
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

/-- An `m`-pseudoflat module is `n`-pseudoflat for every `n ≥ m`. -/
theorem mono {n : ℕ∞} (h : IsPseudoFlat A B m) (hmn : m ≤ n) : IsPseudoFlat A B n :=
  ⟨fun d K hK ↦ h.out d K (hK.mono hmn)⟩

/-- Pseudoflatness is preserved by linear equivalences. -/
theorem of_equiv {B' : Type*} [AddCommMonoid B'] [Module A B'] (e : B ≃ₗ[A] B')
    (h : IsPseudoFlat A B m) : IsPseudoFlat A B' m := by
  refine ⟨fun n K hK x y hxy ↦ ?_⟩
  have hinj := (e.symm.lTensor K).injective
  rw [← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_lTensor] at hinj
  apply hinj
  apply h.out n K hK
  rw [← LinearMap.lTensor_rTensor_comm, ← LinearMap.lTensor_rTensor_comm, hxy]

/-- If `B` is `m`-pseudoflat, `P` is finite projective and `P ⧸ K` is stably
`m`-pseudocoherent, then `K ⊗[A] B → P ⊗[A] B` is injective. -/
theorem injective_rTensor (h : IsPseudoFlat A B m) {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] (K : Submodule A P)
    (hK : IsStablyPseudoCoherent A (P ⧸ K) m) : Function.Injective (K.subtype.rTensor B) := by
  obtain ⟨d, p, s, hp, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  have hps (x : P) : p (s x) = x := LinearMap.congr_fun hs x
  have hL : IsStablyPseudoCoherent A ((Fin d → A) ⧸ K.comap p) m :=
    hK.of_equiv (p.quotientComapEquivOfSupEqTop K
      (by rw [LinearMap.range_eq_top.2 hp, top_sup_eq])).symm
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
