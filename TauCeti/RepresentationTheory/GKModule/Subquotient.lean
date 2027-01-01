/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.Algebra.Lie.Basic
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

* `TauCeti.GKModule.hasFiniteMultiplicities_quotient`: a quotient of an admissible module with
  semisimple `K`-action is admissible.
* `TauCeti.GKModule.IsHarishChandraModule.submodule`,
  `TauCeti.GKModule.IsHarishChandraModule.quotient`,
  `TauCeti.GKModule.IsHarishChandraModule.subquotient`: submodules (for finite-dimensional `𝔤`),
  quotients (with semisimple `K`-action) and subquotients (for finite-dimensional `𝔤`, with
  semisimple `K`-action) of a Harish-Chandra module are Harish-Chandra modules.
* `TauCeti.GKModule.isIrreducible_quotient_comap_incl_of_covBy`: for consecutive
  `(𝔤, K)`-submodules `N ⋖ N'`, the subquotient `N' / N` is irreducible.
* `TauCeti.GKModule.exists_intertwiningMap_mkQ_eq_and_notMem`: if `K` acts semisimply on `N'`, then
  the projection `N' → N' / (N ∩ N')` has a `K`-equivariant section, which sends nonzero vectors
  outside `N`.
* `TauCeti.GKModule.isSemisimpleRepresentation_submodule`: the action of `K` on a
  `(𝔤, K)`-submodule is semisimple if it is on the whole module (an instance).

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.GKModule

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V]
  [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V}

/-- The action of `K` on a `(𝔤, K)`-submodule is semisimple if it is on the whole module. -/
instance isSemisimpleRepresentation_submodule [M.ρ.IsSemisimpleRepresentation]
    (N : GKSubmodule M) : (M.submodule N).ρ.IsSemisimpleRepresentation :=
  (⟨N.toLieSubmodule.toSubmodule.subtype, fun g ↦ LinearMap.ext fun v ↦
    M.submodule_ρ_apply_coe N g v⟩ : IntertwiningMap (M.submodule N).ρ M.ρ)
      |>.isSemisimpleRepresentation_of_injective Subtype.val_injective

/-- The quotient of an admissible `(𝔤, K)`-module with semisimple `K`-action by a
`(𝔤, K)`-submodule is admissible. -/
theorem hasFiniteMultiplicities_quotient [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) (N : GKSubmodule M) :
    (M.quotient N).ρ.HasFiniteMultiplicities :=
  hM.of_surjective N.mkQ.toIntertwiningMap
    (by simpa only [Hom.coe_toIntertwiningMap] using N.mkQ_surjective)

/-- **Consecutive submodules have an irreducible quotient**: if no `(𝔤, K)`-submodule lies strictly
between `N < N'`, then the subquotient `N' / N` is irreducible. -/
theorem isIrreducible_quotient_comap_incl_of_covBy {N N' : GKSubmodule M} (h : N ⋖ N') :
    ((M.submodule N').quotient (N.comap N'.incl)).IsIrreducible := by
  have hN {v : N'.toLieSubmodule} : v ∈ N.comap N'.incl ↔ (v : V) ∈ N := by
    rw [GKSubmodule.mem_comap, GKSubmodule.coe_incl]
  obtain ⟨v, hv, hvN⟩ := exists_mem_notMem_of_lt h.lt
  have : Nontrivial (N'.toLieSubmodule ⧸ (N.comap N'.incl).toLieSubmodule) :=
    ⟨(N.comap N'.incl).mkQ ⟨v, hv⟩, 0, fun h0 ↦ hvN <| hN.1 <| by
      rwa [← Hom.mem_ker, GKSubmodule.ker_mkQ] at h0⟩
  refine IsIrreducible.mk fun X hX ↦ ?_
  let Y := X.comap (N.comap N'.incl).mkQ
  let Z := (N'.incl.comp Y.incl).range
  have hZ {w : V} : w ∈ Z ↔ ∃ hw : w ∈ N', (N.comap N'.incl).mkQ ⟨w, hw⟩ ∈ X := by
    simp only [Z, Hom.mem_range, Hom.comp_apply, GKSubmodule.coe_incl]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨y.val.property, GKSubmodule.mem_comap.1 y.property⟩,
      fun ⟨hw, hX⟩ ↦ ⟨⟨⟨w, hw⟩, GKSubmodule.mem_comap.2 hX⟩, rfl⟩⟩
  have hNZ : N ≤ Z := fun w hw ↦ hZ.2 ⟨h.le hw, by
    have : (N.comap N'.incl).mkQ ⟨w, h.le hw⟩ = 0 := by
      rw [← Hom.mem_ker, GKSubmodule.ker_mkQ]
      exact hN.2 hw
    rw [this]
    exact zero_mem X.toLieSubmodule⟩
  have hZN' : Z ≤ N' := fun w hw ↦ (hZ.1 hw).1
  obtain hE | hE := h.eq_or_eq hNZ hZN'
  · refine absurd (GKSubmodule.ext fun q ↦ ?_) hX
    obtain ⟨w, rfl⟩ := (N.comap N'.incl).mkQ_surjective q
    have hZN : (w : V) ∈ Z ↔ (w : V) ∈ N := iff_of_eq (congrArg ((w : V) ∈ ·) hE)
    rw [GKSubmodule.mem_bot, ← Hom.mem_ker, GKSubmodule.ker_mkQ, hN, ← hZN, hZ]
    exact ⟨fun h ↦ ⟨w.property, h⟩, fun h ↦ h.2⟩
  · refine GKSubmodule.ext fun q ↦ ?_
    obtain ⟨w, rfl⟩ := (N.comap N'.incl).mkQ_surjective q
    simpa using (hZ.1 (hE.ge w.property)).2

/-- **Lifting from a subquotient.** If `K` acts semisimply on `N'`, then the projection
`N' → N' / (N ∩ N')` has a `K`-equivariant section `s`, and `s` sends every nonzero vector to a
vector of `N'` outside `N`. -/
theorem exists_intertwiningMap_mkQ_eq_and_notMem (N N' : GKSubmodule M)
    [(M.submodule N').ρ.IsSemisimpleRepresentation] :
    ∃ s : IntertwiningMap ((M.submodule N').quotient (N.comap N'.incl)).ρ (M.submodule N').ρ,
      ∀ q, (N.comap N'.incl).mkQ (s q) = q ∧ (q ≠ 0 → (s q : V) ∉ N) := by
  obtain ⟨s, hs⟩ := (N.comap N'.incl).mkQ.toIntertwiningMap.exists_comp_eq_id_of_surjective
    (by simpa using (N.comap N'.incl).mkQ_surjective)
  have hsq (q) : (N.comap N'.incl).mkQ (s q) = q := by simpa using congr($hs q)
  refine ⟨s, fun q ↦ ⟨hsq q, fun hq hN ↦ hq ?_⟩⟩
  rw [← hsq q, ← Hom.mem_ker, GKSubmodule.ker_mkQ, GKSubmodule.mem_comap]
  simpa using hN

namespace IsHarishChandraModule

/-- A `(𝔤, K)`-submodule of a Harish-Chandra module is a Harish-Chandra module, for
finite-dimensional `𝔤`. -/
theorem submodule [FiniteDimensional k 𝔤] (hM : M.IsHarishChandraModule) (N : GKSubmodule M) :
    (M.submodule N).IsHarishChandraModule := by
  obtain ⟨s, hs⟩ := hM.exists_lieSpan_eq_top
  exact (isHarishChandraModule_iff _).2
    ⟨hasFiniteMultiplicities_submodule hM.hasFiniteMultiplicities N,
    N.toLieSubmodule.incl.exists_finset_lieSpan_eq_top_of_injective
      N.toLieSubmodule.injective_incl ⟨s, hs⟩⟩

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
  (hM.submodule N).quotient N'

end IsHarishChandraModule

end TauCeti.GKModule
