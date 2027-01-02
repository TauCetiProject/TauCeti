/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Maximal
import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Base change of orders

Let `A` be a domain with fraction field `F` and `Λ` an `A`-order in an `F`-algebra `E`. Let `S` be
an extension of `A` and `L` a field containing `S`. If the `L`-algebra `E'` is the base change
`S ⊗[A] E`, then `S Λ` is an `S`-order in `E'`. Examples of `S` are the localizations of `A`, and
its completions when `A` is a Dedekind domain.

An `S`-subalgebra of `E'` that contains `S Λ` spans `E'`, so it is an order as soon as it is
finitely generated as an `S`-module. Hence `S Λ` is a maximal order exactly when it is maximal among
the `S`-subalgebras that are finitely generated as `S`-modules, a condition which can be stated in
`S ⊗[A] E` without reference to `E'`.

## Main results

* `Subalgebra.fg_toSubmodule_baseChange`: the base change of a subalgebra that is finitely generated
  as a module is finitely generated as a module.
* `TauCeti.IntegralOrder.IsOrder.map_baseChange`: the base change of an order, read in an
  `L`-algebra isomorphic to `S ⊗[A] E`, is an `S`-order.
* `TauCeti.IntegralOrder.maximal_baseChange_iff_isMaximalOrder_map`: it is a maximal order exactly
  when the base change is maximal among the `S`-subalgebras of `S ⊗[A] E` that are finitely
  generated as `S`-modules.
-/

public section

open Submodule TensorProduct

/-- The base change of a subalgebra that is finitely generated as a module is finitely generated as
a module. -/
theorem Subalgebra.fg_toSubmodule_baseChange {A E : Type*} [CommSemiring A] [Semiring E]
    [Algebra A E] {Λ : Subalgebra A E} (hΛ : (Subalgebra.toSubmodule Λ).FG) (S : Type*)
    [CommSemiring S] [Algebra A S] : (Subalgebra.toSubmodule (Λ.baseChange S)).FG := by
  obtain ⟨s, hs⟩ := hΛ
  rw [Subalgebra.toSubmodule_baseChange, ← hs, baseChange_span]
  exact fg_span (s.finite_toSet.image _)

namespace TauCeti.IntegralOrder

variable {A F E S L E' : Type*} [CommRing A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Ring E] [Algebra A E] [Algebra F E] [IsScalarTower A F E] [CommRing S]
  [Algebra A S] [FaithfulSMul A S] [Field L] [Algebra S L] [FaithfulSMul S L] [Ring E']
  [Algebra L E'] [Algebra S E'] [IsScalarTower S L E'] {Λ : Subalgebra A E}

/-- **The base change of an order is an order.** Let `A → S` be an injective homomorphism and `L` a
field containing `S`. If the `L`-algebra `E'` is the base change `S ⊗[A] E`, the base change of an
`A`-order of `E` is an `S`-order of `E'`. -/
theorem IsOrder.map_baseChange (hΛ : IsOrder F Λ) (e : S ⊗[A] E ≃ₐ[S] E') :
    IsOrder L ((Λ.baseChange S).map (e : S ⊗[A] E →ₐ[S] E')) := by
  have : IsDomain A := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  refine isOrder_iff.2 ⟨(Module.Finite.iff_fg (N := Subalgebra.toSubmodule
    ((Λ.baseChange S).map (e : S ⊗[A] E →ₐ[S] E')))).2 ?_, eq_top_iff.2 fun y _ ↦ ?_⟩
  · rw [Subalgebra.map_toSubmodule]
    exact (Subalgebra.fg_toSubmodule_baseChange
      (Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ).1 hΛ.finite) S).map _
  · obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨a, ha, haz⟩ := (Subalgebra.toSubmodule Λ).exists_ne_zero_smul_mem_baseChange F
      hΛ.span_eq_top z
    have ha' : algebraMap S L (algebraMap A S a) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective S L)).2 <|
        (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A S)).2 ha
    refine (smul_mem_iff _ ha').1 (subset_span ?_)
    rw [algebraMap_smul, ← map_smul, algebraMap_smul]
    exact Subalgebra.mem_map.2 ⟨_, haz, rfl⟩

/-- **Maximality of the base change of an order.** The base change of an order is maximal among the
`S`-subalgebras of `S ⊗[A] E` that are finitely generated as `S`-modules exactly when, read in an
`L`-algebra `E'` isomorphic to `S ⊗[A] E`, it is a maximal `S`-order. -/
theorem maximal_baseChange_iff_isMaximalOrder_map (hΛ : IsOrder F Λ) (e : S ⊗[A] E ≃ₐ[S] E') :
    Maximal (fun Γ : Subalgebra S (S ⊗[A] E) ↦ (Subalgebra.toSubmodule Γ).FG) (Λ.baseChange S) ↔
      IsMaximalOrder L ((Λ.baseChange S).map (e : S ⊗[A] E →ₐ[S] E')) := by
  have hfg := Subalgebra.fg_toSubmodule_baseChange
    (Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ).1 hΛ.finite) S
  refine ⟨fun h ↦ ⟨hΛ.map_baseChange e, fun Γ hΓ hle y hy ↦ ?_⟩,
    fun h ↦ ⟨hfg, fun Γ hΓ hle x hx ↦ ?_⟩⟩
  · -- the preimage of `Γ` is finitely generated as an `S`-module
    have hcomap : Γ.comap (e : S ⊗[A] E →ₐ[S] E') ≤ Λ.baseChange S := by
      refine h.2 ?_ (Subalgebra.map_le.1 hle)
      convert ((Module.Finite.iff_fg (N := Subalgebra.toSubmodule Γ)).1 hΓ.finite).map
        e.symm.toLinearMap using 1
      ext x
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    exact Subalgebra.mem_map.2 ⟨e.symm y, hcomap (by simpa using hy), by simp⟩
  · -- the image of `Γ` is an order, since it contains the base change of `Λ`
    have hle' := Subalgebra.map_mono (f := (e : S ⊗[A] E →ₐ[S] E')) hle
    have : Module.Finite S (Γ.map (e : S ⊗[A] E →ₐ[S] E')) :=
      (Module.Finite.iff_fg (N := Subalgebra.toSubmodule (Γ.map (e : S ⊗[A] E →ₐ[S] E')))).2 <| by
        rw [Subalgebra.map_toSubmodule]
        exact hΓ.map _
    obtain ⟨y, hy, hyx⟩ := h.2 ((hΛ.map_baseChange e).of_le hle') hle'
      (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
    exact e.injective hyx ▸ hy

end TauCeti.IntegralOrder
