/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Torsion.Essential
import TauCeti.RingTheory.Artinian.LocalRing
import TauCeti.RingTheory.MatlisDuality.Finite

/-!
# Artinian modules over a Noetherian local ring and their socles

Let `R` be a Noetherian local ring with maximal ideal `𝔪`. An `R`-module `M` is Artinian exactly
when every element of `M` is killed by a power of `𝔪` and the socle `M[𝔪]` is finitely generated,
that is, finite-dimensional over the residue field (`TauCeti.isArtinian_iff_finite_socle`).

For the nontrivial direction, let `E` be the injective hull of the residue field, an Artinian
module. The socle embeds into a finite power `Eⁿ`, and this embedding extends to a map `M → Eⁿ`,
which is injective because `M[𝔪]` is essential in the `𝔪`-power-torsion module `M`.

## References

* The Stacks Project, Section 47.7, Matlis duality, Tag 08Z1.
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Section 3.2.
-/

public section

open IsLocalRing Submodule

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The socle of a module over a local ring is Artinian as soon as it is finitely generated. -/
private theorem isArtinian_socle [Module.Finite R (torsionBySet R M (maximalIdeal R))] :
    IsArtinian R (torsionBySet R M (maximalIdeal R)) := by
  let := Ideal.Quotient.field (maximalIdeal R)
  have : Module.Finite (R ⧸ maximalIdeal R) (torsionBySet R M (maximalIdeal R)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact isArtinian_of_surjective_algebraMap (R := R ⧸ maximalIdeal R)
    Ideal.Quotient.mk_surjective

/-- **Artinian modules are the power-torsion modules with finite socle.** A module over a
Noetherian local ring with maximal ideal `𝔪` is Artinian if and only if each of its elements is
killed by a power of `𝔪` and its socle, the submodule killed by `𝔪`, is finitely generated. -/
theorem isArtinian_iff_finite_socle [IsNoetherianRing R] :
    IsArtinian R M ↔ (maximalIdeal R).primaryComponent M = ⊤ ∧
      Module.Finite R (torsionBySet R M (maximalIdeal R)) := by
  refine ⟨fun _ ↦ ⟨primaryComponent_maximalIdeal_eq_top_of_isArtinian R M, ?_⟩, fun ⟨h, _⟩ ↦ ?_⟩
  · let := Ideal.Quotient.field (maximalIdeal R)
    have : IsArtinian (R ⧸ maximalIdeal R) (torsionBySet R M (maximalIdeal R)) :=
      isArtinian_of_tower R inferInstance
    have : IsNoetherian (R ⧸ maximalIdeal R) (torsionBySet R M (maximalIdeal R)) :=
      IsSemiprimaryRing.isNoetherian_iff_isArtinian.2 this
    exact Module.Finite.trans (R ⧸ maximalIdeal R) _
  · have := isArtinian_socle R M
    obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveEnvelope R (ResidueField R)
    have := hι.moduleInjective
    have := hι.isArtinian
    obtain ⟨n, g, hg⟩ := IsArtinian.exists_injective_linearMap_pi (R := R) (E := E)
      (M := torsionBySet R M (maximalIdeal R))
      fun _ hm ↦ exists_apply_ne_zero_of_injective hι.injective hm
    obtain ⟨f, hf⟩ := Module.Injective.extension_property R (Fin n → E) _ _
      (torsionBySet R M (maximalIdeal R)).subtype (injective_subtype _) g
    refine isArtinian_of_injective f ((injective_iff_disjoint_torsionBySet_ker h).2 ?_)
    refine disjoint_def.2 fun x hx hfx ↦ ?_
    have hgx : g ⟨x, hx⟩ = 0 := by rw [← hf]; exact hfx
    exact congrArg Subtype.val ((injective_iff_map_eq_zero g).1 hg _ hgx)

end TauCeti
