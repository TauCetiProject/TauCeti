/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.JointModule
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.JointModule

/-!
# The Satake systems of automorphic representations of `GL_n`

Let `F` be a number field with Weil group `W_F`, which acts trivially on the dual group `GL_n(ℂ)` of
`GL_n`. At almost all finite places `v` an automorphic representation `π` of `GL_n(𝔸_F)` has a
Satake class `c_v(π)`. It is the class of `(t, Fr_v)`, where `t` is the semisimple matrix given by
the eigenvalues of the Hecke operators on the `GL_n(𝒪_v)`-fixed vectors, in the unitary
normalization (`Representation.HasSatakeParameter`), and `Fr_v` is the arithmetic Frobenius element.
This file defines the set of the families `v ↦ c_v(π)` for all automorphic representations `π`.

The local Weil maps `W_{F_v} → W_F` come from an embedding of the separable closure of `F` in that
of `F_v` at every finite place `v`. Another choice of embeddings transports the families to
conjugates.

The automorphic forms are those of automorphic data `d` (`TauCeti.AdelicPoints.AutomorphicData`).
They are a module for the Lie algebra under the hypothesis
`TauCeti.AdelicPoints.AutomorphicData.HasReductiveCartanDatum` on `d`. It is not proved here that
data with this property exist for `GL_n`.

## Main definitions

* `TauCeti.AdelicPoints.AutomorphicData.automorphicSatakeSystems`: the systems of Satake classes of
  all automorphic representations of `GL_n`.

## Main results

* `TauCeti.AdelicPoints.AutomorphicData.satakeSystem_mem_automorphicSatakeSystems`: the system of
  every irreducible admissible subquotient of the module of automorphic forms belongs to the set.
* `TauCeti.AdelicPoints.AutomorphicData.conj_automorphicSatakeSystems`: the transport of the systems
  to other embeddings of separable closures.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§10 and 15.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField TauCeti.ClassFieldTheory
  TauCeti.GKModule.CommutingAction
open TauCeti.Langlands.LGroup (LocalClasses)
open scoped TauCeti.CommHopfAlgCat TensorProduct
open TauCeti.GeneralLinear (coordinateHopfAlgebra)
open scoped NumberField NumberField.InfinitePlace.Completion

namespace TauCeti

open PointTopology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (F) in
/-- At every finite place an embedding of the separable closure of `F` in that of `F_v`. -/
abbrev Langlands.LocalEmbeddings : Type :=
  ∀ v : HeightOneSpectrum (𝓞 F), SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)

variable (n) in
/-- The families of local classes at the finite places of `F` for the trivial action of `W_F` on
`GL_n(ℂ)`. The homomorphisms are the local Weil maps of the embeddings `j v`, and the inertia groups
are the kernels of the degree. -/
abbrev Langlands.GLLocalClasses (j : Langlands.LocalEmbeddings F) : Type :=
  ∀ v : HeightOneSpectrum (𝓞 F),
    LocalClasses (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F)
      (weilDegree (v.adicCompletion F)).ker ℂ

namespace AdelicPoints.AutomorphicData

variable {d : AutomorphicData F (coordinateHopfAlgebra F n)} (hd : d.HasReductiveCartanDatum)
  (j : Langlands.LocalEmbeddings F)

/-- **The Satake systems of all automorphic representations** of `GL_n`: the families
`v ↦ c_v(π)`, where `π` runs through the irreducible admissible subquotients of the joint module of
automorphic forms. The classes lie over the arithmetic Frobenius elements. -/
def automorphicSatakeSystems : Set (Langlands.GLLocalClasses n j) :=
  (d.automorphicFormsAction hd).satakeSystems
    (fun v ↦ ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F))
    (fun v ↦ (weilDegree (v.adicCompletion F)).ker) fun v ↦ weilFrobenius (v.adicCompletion F)

/-- The systems of all automorphic representations are the Satake systems of the joint module of
automorphic forms. -/
theorem automorphicSatakeSystems_def :
    d.automorphicSatakeSystems hd j = (d.automorphicFormsAction hd).satakeSystems
      (fun v ↦ ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F))
      (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
      fun v ↦ weilFrobenius (v.adicCompletion F) :=
  (rfl)

variable {hd j} in
/-- Membership in the Satake systems of all automorphic representations, which are written as
quotients of stable submodules of the module of automorphic forms. -/
theorem mem_automorphicSatakeSystems_iff {c : Langlands.GLLocalClasses n j} :
    c ∈ d.automorphicSatakeSystems hd j ↔
      ∃ U, ∃ (hU : (d.automorphicFormsAction hd).IsStable U), ∃ T,
        ∃ (hT : ((d.automorphicFormsAction hd).submodule U hU).IsStable T),
        (((d.automorphicFormsAction hd).submodule U hU).quotient
          T hT).IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd) ∧
        (((d.automorphicFormsAction hd).submodule U hU).quotient T hT).satakeSystem
          (fun v ↦ ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F))
          (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
          (fun v ↦ weilFrobenius (v.adicCompletion F)) = c := by
  rw [automorphicSatakeSystems_def, mem_satakeSystems_iff]

/-- **The Satake system of every automorphic representation**, in any universe, belongs to the
Satake systems of all automorphic representations. -/
theorem satakeSystem_mem_automorphicSatakeSystems {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel F (coordinateHopfAlgebra F n))
      (∀ w, InfiniteLocalPoints F (coordinateHopfAlgebra F n) w)) V]
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel F (coordinateHopfAlgebra F n))
      (∀ w, InfiniteLocalPoints F (coordinateHopfAlgebra F n) w)) V]
    {N : GKModule ((Lie.complexAd (infinitePointsModel F (coordinateHopfAlgebra F n))
      (∀ w, InfiniteLocalPoints F (coordinateHopfAlgebra F n) w)).comp
        d.compactSubgroupAtInfinity.subtype) V}
    {B : N.CommutingAction (FiniteAdelicPoints (𝓞 F) F (coordinateHopfAlgebra F n))}
    (h : B.IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd)) :
    B.satakeSystem
        (fun v ↦ ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F))
        (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
        (fun v ↦ weilFrobenius (v.adicCompletion F)) ∈ d.automorphicSatakeSystems hd j := by
  rw [automorphicSatakeSystems_def]
  exact h.satakeSystem_mem ..

variable {j} in
/-- **Transport to conjugates.** If the local Weil map of `j' v` is the conjugate of the one of
`j v` by `u v`, then the transports of the Satake systems for `j` are the Satake systems for
`j'`. -/
theorem conj_automorphicSatakeSystems {j' : Langlands.LocalEmbeddings F}
    {u : HeightOneSpectrum (𝓞 F) → GlobalWeilGroup F}
    (hu : ∀ v w, ((j' v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F) w =
      u v * ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F) w *
        (u v)⁻¹) :
    (fun c v ↦ (c v).conj (hu v)) '' d.automorphicSatakeSystems hd j =
      d.automorphicSatakeSystems hd j' := by
  rw [automorphicSatakeSystems_def, automorphicSatakeSystems_def]
  exact conj_satakeSystems hu

end AdelicPoints.AutomorphicData

end TauCeti
