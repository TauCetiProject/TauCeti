/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Basic
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Basic
import TauCeti.RepresentationTheory.Admissible.Quotient
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Subquotients of admissible and Harish-Chandra modules

Let `M` be a `(𝔤, K)`-module. When the action of `K` on `M` is semisimple, a quotient of an
admissible `M` is admissible, since as a representation of `K` it is isomorphic to a
subrepresentation. When `𝔤` is finite-dimensional, `U(𝔤)` is Noetherian by the
Poincaré--Birkhoff--Witt theorem, so a `(𝔤, K)`-submodule of a finitely generated `M` is finitely
generated. Hence Harish-Chandra modules with semisimple `K`-action are closed under submodules,
quotients and subquotients; in particular every irreducible subquotient of a Harish-Chandra module
is admissible.

The action of a compact Lie group `K` on a compatible module is semisimple
(`TauCeti.GKModule.IsCompatible.isSemisimpleRepresentation`, in
`TauCeti/RepresentationTheory/GKModule/Compatible/Semisimple.lean`).

## Main statements

* `LieSubmodule.exists_finset_lieSpan_eq_of_finiteDimensional`: a Lie submodule of a finitely
  generated module over a finite-dimensional Lie algebra over a field is finitely generated.
* `TauCeti.GKModule.hasFiniteMultiplicities_quotient`: a quotient of an admissible module with
  semisimple `K`-action is admissible.
* `TauCeti.GKModule.IsHarishChandraModule.submodule`,
  `TauCeti.GKModule.IsHarishChandraModule.quotient`,
  `TauCeti.GKModule.IsHarishChandraModule.subquotient`: submodules, quotients and subquotients of a
  Harish-Chandra module are Harish-Chandra modules.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra

/-- **A Lie submodule of a finitely generated module over a finite-dimensional Lie algebra is
finitely generated**, because the enveloping algebra is Noetherian. -/
theorem LieSubmodule.exists_finset_lieSpan_eq_of_finiteDimensional {k 𝔤 V : Type*} [Field k]
    [LieRing 𝔤] [LieAlgebra k 𝔤] [FiniteDimensional k 𝔤] [AddCommGroup V] [Module k V]
    [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {s : Finset V}
    (hs : lieSpan k 𝔤 (s : Set V) = ⊤) (N : LieSubmodule k 𝔤 V) :
    ∃ t : Finset V, lieSpan k 𝔤 (t : Set V) = N := by
  let := asModule k 𝔤 V
  have := isScalarTower_asModule k 𝔤 V
  have hc := asModule_ι_smul k 𝔤 V
  have : Module.Finite (UniversalEnvelopingAlgebra k 𝔤) V :=
    ⟨⟨s, by rw [← lieSubmoduleOrderIso_lieSpan hc, hs, map_top]⟩⟩
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (lieSubmoduleOrderIso hc N)
  exact ⟨t, (lieSubmoduleOrderIso hc).injective ((lieSubmoduleOrderIso_lieSpan hc _).trans ht)⟩

namespace TauCeti.GKModule

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V]
  [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V}

/-- The action of `K` on a `(𝔤, K)`-submodule is semisimple if it is on the whole module. -/
theorem isSemisimpleRepresentation_submodule [M.ρ.IsSemisimpleRepresentation]
    (N : GKSubmodule M) : (M.submodule N).ρ.IsSemisimpleRepresentation :=
  (⟨N.toLieSubmodule.toSubmodule.subtype, fun g ↦ LinearMap.ext fun v ↦
    M.submodule_ρ_apply_coe N g v⟩ : IntertwiningMap (M.submodule N).ρ M.ρ)
      |>.isSemisimpleRepresentation_of_injective Subtype.val_injective

/-- The quotient of an admissible `(𝔤, K)`-module with semisimple `K`-action by a
`(𝔤, K)`-submodule is admissible. -/
theorem hasFiniteMultiplicities_quotient [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) (N : GKSubmodule M) :
    (M.quotient N).ρ.HasFiniteMultiplicities :=
  hM.of_surjective
    (⟨(LieSubmodule.Quotient.mk' N.toLieSubmodule).toLinearMap, fun g ↦ LinearMap.ext fun v ↦
      (M.quotient_ρ_apply_mk N g v).symm⟩ : IntertwiningMap M.ρ (M.quotient N).ρ)
    (LieSubmodule.Quotient.surjective_mk' N.toLieSubmodule)

namespace IsHarishChandraModule

/-- A `(𝔤, K)`-submodule of a Harish-Chandra module is a Harish-Chandra module, for
finite-dimensional `𝔤`. -/
theorem submodule [FiniteDimensional k 𝔤] (hM : M.IsHarishChandraModule) (N : GKSubmodule M) :
    (M.submodule N).IsHarishChandraModule := by
  classical
  obtain ⟨s, hs⟩ := hM.exists_lieSpan_eq_top
  obtain ⟨t, ht⟩ := LieSubmodule.exists_finset_lieSpan_eq_of_finiteDimensional hs N.toLieSubmodule
  refine (isHarishChandraModule_iff _).2
    ⟨hasFiniteMultiplicities_submodule hM.hasFiniteMultiplicities N,
    t.subtype (· ∈ N.toLieSubmodule), eq_top_iff.2 fun x _ ↦ ?_⟩
  have himage : N.toLieSubmodule.incl ''
      (t.subtype (· ∈ N.toLieSubmodule) : Set N.toLieSubmodule) = (t : Set V) := by
    ext v
    have hv (h : v ∈ t) : v ∈ N.toLieSubmodule := ht.le (LieSubmodule.subset_lieSpan h)
    simpa using hv
  have hx : (x : V) ∈ (LieSubmodule.lieSpan k 𝔤
      (t.subtype (· ∈ N.toLieSubmodule) : Set N.toLieSubmodule)).map N.toLieSubmodule.incl := by
    rw [LieSubmodule.map_lieSpan, himage, ht]
    exact x.property
  obtain ⟨y, hy, hyx⟩ := (LieSubmodule.mem_map _).1 hx
  rwa [Subtype.ext hyx] at hy

/-- The quotient of a Harish-Chandra module with semisimple `K`-action by a `(𝔤, K)`-submodule is a
Harish-Chandra module. -/
theorem quotient [M.ρ.IsSemisimpleRepresentation] (hM : M.IsHarishChandraModule)
    (N : GKSubmodule M) : (M.quotient N).IsHarishChandraModule := by
  classical
  obtain ⟨s, hs⟩ := hM.exists_lieSpan_eq_top
  refine (isHarishChandraModule_iff _).2
    ⟨hasFiniteMultiplicities_quotient hM.hasFiniteMultiplicities N,
    s.image (LieSubmodule.Quotient.mk' N.toLieSubmodule), ?_⟩
  rw [Finset.coe_image, ← LieSubmodule.map_lieSpan, hs, LieModuleHom.map_top,
    LieModuleHom.range_eq_top]
  exact LieSubmodule.Quotient.surjective_mk' N.toLieSubmodule

/-- **Subquotients of Harish-Chandra modules.** For finite-dimensional `𝔤`, a subquotient of a
Harish-Chandra module with semisimple `K`-action is a Harish-Chandra module. In particular it is
admissible. -/
theorem subquotient [FiniteDimensional k 𝔤] [M.ρ.IsSemisimpleRepresentation]
    (hM : M.IsHarishChandraModule) (N : GKSubmodule M) (N' : GKSubmodule (M.submodule N)) :
    ((M.submodule N).quotient N').IsHarishChandraModule :=
  have := isSemisimpleRepresentation_submodule N
  (hM.submodule N).quotient N'

end IsHarishChandraModule

end TauCeti.GKModule
